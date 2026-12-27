import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 29140078338053) (lf 1116978477548503068) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 1035944469373648980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616103) (lf 7674611223571009454092) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 3539315) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 864790090944610356) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 1103509461182251016) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929839) (lf 882790193923620890) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 963872580610506763) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 1035927977370370102) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027423888) (lf 7453115184498247565320) (lf 14027423888) (lf 14027423888)) (node (lf 2007229) (lf 792724797640802342) (lf 2007229) (lf 2007229))) (node (node (lf 8043618171440365453450) (lf 116557561593940) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 1026926275673751616) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 8560172030501967134728) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178785))) (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1026938370301657174) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805189808295) (lf 8560226075896518934540) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479093893) (lf 954848892238331932) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 8634058110177997701172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 134703462531104) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 936833390257569818) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 105562176749632) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796951) (lf 102262098165818) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698569875) (lf 7674521149379438624776) (lf 14698569875) (lf 14698569875)) (node (lf 794689) (lf 8560226090190170095654) (lf 794689) (lf 794689))) (node (node (lf 846763051944411276) (lf 119856096477274) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732417495893935570974) (lf 116554675683400) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 105784551419033653416149022) (lf 6272559594774731063308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375405))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 864785693971841068) (lf 11879637129) (lf 11879637129)) (node (lf 57729259987013) (lf 1053967664244621408) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 891794094777892884) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 864791188845625398) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 134701315375142) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 108856349229088) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 9060483144) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 954868679756546112) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 891787497707929608) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260681) (lf 909834881834975288) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 136347495694347) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 126450683084872) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7674521151578461880332) (lf 7181492323) (lf 7181492323)) (lf 3359031))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 1053936877919010860) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 1117019159479058534) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 8191120063133374562326) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879456905) (lf 954863185889493046) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 954863183003811894) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 1103509465343000646) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 7305658340891777351716) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 1035940073541779532) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 8634031095177303195712) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761493) (lf 7453250292487068925960) (lf 1761493) (lf 1761493)) (node (lf 3227925) (lf 8191246189211708604484) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 136348770959472) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 855760899175350284) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935)))) (node (node (node (node (lf 548869) (lf 3440973) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 954848890426392604) (lf 12148056227) (lf 12148056227)) (node (lf 125908377247941) (lf 1026937270790029396) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 891789696731381772) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 918833285130944564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058123378647646346) (lf 1103496267310956556) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503521126143666995278) (lf 7453223280784909303834) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013756563) (lf 1026922976333217803) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112869908) (lf 1116992771199991862) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107619411) (lf 630578722004631560) (lf 6107619411) (lf 6107619411)) (node (lf 134156258083004) (lf 891803990382542886) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 18143888236557) (lf 117656804655190) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 9150639008433912496192) (lf 12953559197) (lf 12953559197)) (node (lf 14832853205) (lf 8191246156226359771144) (lf 14832853205) (lf 14832853205)) (lf 3293473))) (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 810742498443296812) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 1053959968065929302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 7010456383720266088468) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 85769423388683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 1035926877187604532) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1103478676735262756) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 8560172040397571784730) (lf 974899) (lf 974899))) (node (node (lf 14295474325) (lf 1035933476472012864) (lf 14295474325) (lf 14295474325)) (node (lf 31339772698647) (lf 954865383100809274) (lf 31339772698647) (lf 31339772698647)) (node (lf 186922681647124) (lf 693629111553441800) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195139) (lf 7674728333653995716650) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 125351037239307) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 116555749425224) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 7231790286609372577804) (lf 14967070927) (lf 14967070927)) (lf 3522861))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 94565516771372) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 126451354222688) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835916005) (lf 693636809745448982) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302667) (lf 954862082686615563) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8412580088802280210486) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 1103490772168654896) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 7382433824) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 125353654517832) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 1026926274868215872) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967038163) (lf 6125057697579801018376) (lf 14967038163) (lf 14967038163)) (node (lf 3195149) (lf 1044943972181000248) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 125351842578443) (lf 14966579355) (lf 14966579355)) (node (lf 4362477601) (lf 1035953265466703944) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (lf 3277113))) (node (node (node (lf 1368199) (lf 3539307) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129758144315562) (lf 7453367393773962166294) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 1204243) (lf 100062001020939) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 8486466144289054965814) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 134704133947472) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023607) (lf 891802890870915108) (lf 2023607) (lf 2023607))) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 963875879816708160) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 891787497708126216) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 8191291225207982391364) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 819740901605031964) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1026932871938179148) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 7231862344203410636812) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 9150548916650155622428) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276964839618) (lf 1117009263874408532) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214755541699262988326) (lf 7453340366678639755276) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 98963563282484) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 1103509461987557396) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143398363182) (lf 6494019610548032061466) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004465157) (lf 1116994971229945914) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996995733) (lf 864793390553235514) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430150867) (lf 5682272789415183171592) (lf 14430150867) (lf 14430150867)) (node (lf 16510599358) (lf 1044926379994841126) (lf 16510599358) (lf 16510599358))) (node (node (lf 1279039888305635340) (lf 1035945571099918422) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 112156629106760) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 8191291192222633558024) (lf 14832803997) (lf 14832803997)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 9150404810258172526636) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044291) (lf 119854284406874) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 81367618813972) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385035) (lf 864785690750451723) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 1026919678603984948) (lf 7449485359) (lf 7449485359)) (node (lf 130305886822541) (lf 1103509463061299236) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 936838887815544864) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626117) (lf 105562445316160) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 1026922976333529146) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 7305604282303086018568) (lf 14295916741) (lf 14295916741)) (node (lf 3318163) (lf 891809487940681776) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 126453166162016) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 117655261069384) (lf 12819325103) (lf 12819325103)) (node (lf 1004422578034032798) (lf 8191020978444014092300) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260721))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342116) (lf 9150539918246993887276) (lf 127555161342116) (lf 127555161342116)) (node (lf 57729796874249) (lf 136347495825504) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093924) (lf 882787994900365334) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695879) (lf 1026919677798285323) (lf 1695879) (lf 1695879)) (node (lf 1369129474381430828) (lf 918834384642572342) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731143) (lf 134703328297016) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 936857579513495584) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 7516782603) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 8043699256020504772672) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577650887) (lf 7674584199774221926408) (lf 16577650887) (lf 16577650887)) (node (lf 3162383) (lf 1044949469739221048) (lf 3162383) (lf 3162383))) (node (node (lf 35736342749213) (lf 1053968765702455398) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624304816) (lf 1053968763756265544) (lf 106115624304816) (lf 106115624304816)) (node (lf 15772475619) (lf 7231817308207136849932) (lf 15772475619) (lf 15772475619)) (lf 3440955))) (node (node (node (lf 1188989884648439812) (lf 3309935) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6862972516324592599178) (lf 7527091336166825705524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 1103475376321282056) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 8560181045397803286550) (lf 15906726093) (lf 15906726093))) (node (node (lf 5570207763) (lf 1035927978913873974) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 9150566945342316298294) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226540220488) (lf 5534653800828964536328) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2039929) (lf 1044925280483213348) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 116557293027412) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 8634058116775067467840) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 74774173122568) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 7674755370644922777670) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 9150422815860589019164) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1026932872743518284) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 747674507715854348) (lf 130307497435301) (lf 130307497435301)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 1035913683048071196) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 1035945568885276758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288199) (lf 7453376395475658784780) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887797121271134789642) (lf 136348770959367) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 103915460010125) (lf 954862084565925940) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495239061920104460) (lf 1103496267982045206) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 7674611231267590848538) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981046450943836164) (lf 918839882200645643) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098977826827436180) (lf 102261024423994) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698602707) (lf 6272568599774962565128) (lf 14698602707) (lf 14698602707)) (node (lf 991329) (lf 8560172046994641551398) (lf 991329) (lf 991329))) (node (node (lf 103914386186381) (lf 119853210615819) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148527) (lf 112157702848584) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 5682263784414951669772) (lf 53332690034775) (lf 53332690034775)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 7822284272944942678060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 1035947768579670106) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243913) (lf 936830091722489876) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647199) (lf 94567328907308) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1116991671688364084) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 1103489671985922086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 909818389160312864) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957683957892) (lf 116557292929096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 1026922977138868282) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 738665108095631368) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 7674728336952530599984) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 7516979211) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 1035947767908483144) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457250336) (lf 675616913677795340) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 127555161325704) (lf 981879284283686956) (lf 127555161325704) (lf 127555161325704)) (node (lf 12101532530700077006856) (lf 9150639028225121796196) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1630363545429098538) (lf 7674584207470803320854) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7600842271574581133446) (lf 864791188308672523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 1116992771199664182) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 1103496271069052996) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 999913472794427424) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237129) (lf 981896874993221643) (lf 1237129) (lf 1237129)) (node (lf 1405189058732695606) (lf 9150503900445091135552) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 118211661586583) (lf 7305658325498614562824) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 7674728344649111994430) (lf 3293455) (lf 3293455))) (node (node (lf 1297089471455674396) (lf 1117021358502264843) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 4765294659) (lf 1117021358502264904) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 693631315811188748) (lf 15772442787) (lf 15772442787)) (lf 3162431))) (node (node (node (lf 1187977) (lf 3391859) (lf 1187977) (lf 1187977)) (node (lf 8633913991695749628042) (lf 837768494254080052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 1103490769484300296) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 936831193247776790) (lf 15906480301) (lf 15906480301))) (node (node (lf 82814444134824463330082835) (lf 1116992772475125814) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388643) (lf 100063075106870) (lf 12282388643) (lf 12282388643)) (node (lf 114912791199888) (lf 6124949611188743929864) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130793) (lf 8560181053094384680996) (lf 16712130793) (lf 16712130793))) (node (node (lf 120409073901723) (lf 1053958870097805396) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 1035933474257371200) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 7305793433487435923464) (lf 122610245066907) (lf 122610245066907)) (lf 3473693)) (node (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 963886876006727764) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 7010528436916257636364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 918820092333621276) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1053958868151566420) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 765688909849247756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 8633941016587685855284) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 134699302109192) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897071) (lf 891797393312579610) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9150620988537844842550) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 7674476113383164837896) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 8191147093527231856678) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539877081226) (lf 1117009263874179083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 9150611986836148224064) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 882780301137838088) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211553))) (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1035913683719208988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 9150611998930776129622) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108013067185963206) (lf 5682272796012252938260) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 112711552966797) (lf 981870486713761803) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 981883682330198068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 134704133701664) (lf 112713566560397) (lf 112713566560397)) (node (lf 7583965233) (lf 999883785980280858) (lf 7583965233) (lf 7583965233))) (node (node (lf 117110136283283) (lf 105559559241739) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638441930791) (lf 1116994970222919738) (lf 34638441930791) (lf 34638441930791)) (node (lf 8043744303020015894674) (lf 8191029983444245594120) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1729448235124916288) (lf 936839989340799014) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 990878240020267148) (lf 1117012562409111563) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732417495893667069982) (lf 1026937269984591944) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440941))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (node (lf 15637815463) (lf 9150449846254446313516) (lf 15637815463) (lf 15637815463)) (node (lf 40136939708425) (lf 125351842578528) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 936830091722686484) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1302673) (lf 864790088797028363) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 7527136373262611120182) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 1103490771766001706) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 111055640920096) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 6443040779) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855784546461073558) (lf 963875879145504832) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12618104422856248672278) (lf 936823494652723208) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293449) (lf 936856480001851448) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550798358) (lf 136348770959456) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953509409) (lf 128649974775880) (lf 35737953509409) (lf 35737953509409)) (node (lf 6913024067) (lf 8191029985643268849676) (lf 6913024067) (lf 6913024067)) (lf 3424567))) (node (node (node (lf 581639) (lf 3441003) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 94565516967980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829040083011) (lf 1117021358502314090) (lf 58829040083011) (lf 58829040083011)) (node (lf 129207851638955) (lf 8191147084731138834454) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14026940553) (lf 963870384875814966) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 8412670160794827784246) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750412361) (lf 134703462858822) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 7674593222366639472676) (lf 16712130743) (lf 16712130743))) (node (node (lf 32437539397651) (lf 112157702848523) (lf 32437539397651) (lf 32437539397651)) (node (lf 32439015923739) (lf 954868681635692608) (lf 32439015923739) (lf 32439015923739)) (node (lf 2040023) (lf 7674611221371986198536) (lf 2040023) (lf 2040023)) (node (lf 3162391) (lf 8560181070686570725444) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 774704904257503260) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 963882477960216652) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 882782497342226444) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 15369281699) (lf 9150539909450900865052) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 909804095509299212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3473785) (lf 1663115) (lf 1663115)) (node (lf 1351106279510409228) (lf 954862082686779444) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058124478159274122) (lf 1103509461450686476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143666995246) (lf 6272640667264605274138) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161240211) (lf 1053944576715079738) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 864793387868880954) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839151123) (lf 5682263782215928414216) (lf 5839151123) (lf 5839151123)) (node (lf 16577716415) (lf 909818389160460326) (lf 16577716415) (lf 16577716415))) (node (node (lf 15944730714125) (lf 117654187327499) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 1116998268758130752) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 8560181037701221892104) (lf 14832853197) (lf 14832853197)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 7084369473998944649260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 1117010363386036310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108013067185733798) (lf 7231817312605183361044) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7527046286980976582794) (lf 1116978477548142603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 1053941275965521972) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 1103490771363348516) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 7674737332057157451802) (lf 811091) (lf 811091))) (node (node (lf 12147925125) (lf 1053947873035026443) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508503) (lf 963872581281824826) (lf 65424767508503) (lf 65424767508503)) (node (lf 1531270608053633044) (lf 6272586614173472079880) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 8560172049193664806954) (lf 3227907) (lf 3227907))) (node (node (lf 990895282651824268) (lf 125353654517856) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575599) (lf 1117009263874179144) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 7305577262904345001996) (lf 14967070879) (lf 14967070879)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 918828889500385324) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 1117019159478976608) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257893) (lf 7305604289999667413014) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433739) (lf 963869282075574283) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8486367065097252634678) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1103496269726875696) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 891820483057057824) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 126452897726536) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220062870) (lf 1035933474257174592) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14430134471) (lf 738665109437841416) (lf 14430134471) (lf 14430134471)) (node (lf 3244301) (lf 108859033698360) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 125353654616164) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 1053967664244621384) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772459235) (lf 6493947545257412608012) (lf 15772459235) (lf 15772459235)) (lf 3309881))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 1035922479812231212) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 134699301470216) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062978719843958954) (lf 7674728322658879438870) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 100064887046198) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 963870383332311094) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 1103509466953613406) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781975) (lf 909817289648832548) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 963886874261880843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559979) (lf 963875880890449984) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 936823494652919816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 8560226106682844512324) (lf 3293463) (lf 3293463))) (node (node (lf 11476967587) (lf 9150404801462079504412) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1053954470105055308) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425541) (lf 7305649320498383061004) (lf 128108474425541) (lf 128108474425541)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 981870488190664732) (lf 11611185285) (lf 11611185285)) (node (lf 954875284410613892) (lf 981902372954128470) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118569510) (lf 7453367388276404027404) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125901) (lf 918833287546896436) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 7010528444612839030810) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801187861) (lf 1116994970222805003) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 9150449853951027707962) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 675614713043927048) (lf 14698586323) (lf 14698586323)) (node (lf 1818814) (lf 91266847539238) (lf 1818814) (lf 1818814))) (node (node (lf 1279038238836817932) (lf 117656804786262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 1026932871938015304) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 8560226073697495678984) (lf 14832738461) (lf 14832738461)) (lf 3260711))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 837764096207568940) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 1117012562409160794) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 855765297221861396) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647179) (lf 954857688331354156) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 9150611980239078457396) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898132676) (lf 1103478676869480486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023669) (lf 91263223513120) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 1116998268757737483) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 1035930175722487866) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832804037) (lf 7453178234893030866952) (lf 14832804037) (lf 14832804037)) (node (lf 3350935) (lf 936845484885475376) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 128649974775819) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 1117010363385823304) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 8559955859918876213260) (lf 53332689952801) (lf 53332689952801)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881714614408) (lf 963864885774172204) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101532530700077023300) (lf 1035953266137808996) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1925227) (lf 891795194289324054) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 98963563118603) (lf 1433759) (lf 1433759)) (node (lf 1369155862660497452) (lf 954863182198407222) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7449862223) (lf 134703462531128) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 1044943972181000224) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 9329049672) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023605) (lf 8412634137495366893632) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430036119) (lf 8560027915313891016712) (lf 14430036119) (lf 14430036119)) (node (lf 3211535) (lf 114356591919160) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793629) (lf 126451354222603) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953567408) (lf 126451354222664) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363)) (lf 3473723))) (node (node (node (lf 1188989884648439812) (lf 3342703) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8633859947400709554314) (lf 8043600170231632674868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 1103478674856214536) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 7674755344256643710998) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 1035927979182309430) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1026920777310273590) (lf 12148170915) (lf 12148170915)) (node (lf 12396716473473078771788) (lf 5682227753418909384712) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147497) (lf 90167335911460) (lf 8121147497) (lf 8121147497))) (node (node (lf 120409073885339) (lf 116557561462868) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 981890279399964736) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 7231979435594699227144) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277083) (lf 8191291226307494019142) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 864776895194464284) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 9150611993433217990732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229124) (lf 7453232280287582666764) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 85769423945756) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276964839556) (lf 1053959967663194198) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805324288167) (lf 7674737324360576057356) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739076749) (lf 963869282746941492) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495237412451287052) (lf 1103509462121775126) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211025) (lf 765696606430642202) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537312403) (lf 954868679756480523) (lf 10537312403) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 1026922976333332538) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 7231799291609604079624) (lf 14430134467) (lf 14430134467)) (node (lf 991297) (lf 7674737338654227218470) (lf 991297) (lf 991297))) (node (node (lf 121506572230797) (lf 119856096346202) (lf 121506572230797) (lf 121506572230797)) (node (lf 34638576148511) (lf 1117004865827602504) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034719) (lf 666609712812425228) (lf 53332690034719) (lf 53332690034719)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 864785692898099244) (lf 11879637157) (lf 11879637157)) (node (lf 1035945575865442438) (lf 9150639022727563657306) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500755017) (lf 738671706507608084) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 94565516541963) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 837769592691966006) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 1103490771497566246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 936839987327189024) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 116557561364552) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 747672307484590088) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 7674737344151785357360) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 9329049696) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 119854284357704) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 7231799293808627335180) (lf 1859683) (lf 1859683)) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9150566939844758159404) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1117018059967430756) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 8191093041535610290198) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 9731940489) (lf 100064618414134) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 918834387058524214) (lf 12953460911) (lf 12953460911)) (node (lf 13893198023) (lf 1103509465208782916) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 1044949469739221024) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220745) (lf 112156629106699) (lf 1220745) (lf 1220745)) (node (lf 1405189058732695604) (lf 7896161332227578953792) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 135804653068487) (lf 7674593206973476683784) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326223) (lf 8560172060188781084734) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225564) (lf 1117021359777448042) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5033730115) (lf 136347495825480) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 747674506507845644) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244351))) (node (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 864790089333997620) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 1103492968507588616) (lf 120410416439491) (lf 120410416439491)) (node (lf 1067481769849749676) (lf 765696601867157530) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 864793387331960843) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1116992771199860790) (lf 12282388627) (lf 12282388627)) (node (lf 114912791199888) (lf 630578718380752904) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905708437736) (lf 8560226089090658467876) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6862900449933387776138) (lf 1053958870366240852) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1053947873035288640) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 7453367386077380771848) (lf 122610245001371) (lf 122610245001371)) (lf 3490077)) (node (node (lf 8338730055520019054755) (lf 954848888547246108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 9150548947436481200212) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 7231889365801174908940) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 918820093407363100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 116555749523540) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808365639) (lf 855760899175546892) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155211) (lf 3375481) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 864790092018352180) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634004080183119200394) (lf 1103463281961631756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 61030076833871) (lf 909811792090497050) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013723795) (lf 102263910301754) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 1053942375879884854) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 8190984947447971807240) (lf 5839167571) (lf 5839167571)) (node (lf 1941693) (lf 855775192826708006) (lf 1941693) (lf 1941693))) (node (node (lf 1286173) (lf 1117009265149542484) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1035933474928508992) (lf 12953559221) (lf 12953559221)) (node (lf 990912328639266970) (lf 7453376393276635529224) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244321))) (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 9150620974244193681436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 1035945569556414550) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108013067185963174) (lf 6272586620770541846548) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 6346382602072256233604) (lf 85768349646859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 9150566944242804670516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 134705744511008) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 7305793443383040573466) (lf 974947) (lf 974947))) (node (node (lf 10537312389) (lf 105562445185088) (lf 10537312389) (lf 10537312389)) (node (lf 34638441930775) (lf 918836586081779770) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 8559964864919107715080) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 936842186350592042) (lf 3162371) (lf 3162371))) (node (node (lf 990895282651873428) (lf 1117012563684425818) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691405495) (lf 1035944469373550664) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913148743045081579550) (lf 666609714423037964) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 954857684640268332) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 1117018059967332448) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 8560172037099036901396) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433745) (lf 864790093830291508) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8043645207327418089526) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1103496269324222506) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 114354578456608) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044239291965446) (lf 9328918600) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220161190) (lf 981890277923422272) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104419007622332438) (lf 1044909887320227848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326217) (lf 999906875724562488) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 1035953267681312868) (lf 10671579287) (lf 10671579287)) (node (lf 4362543153) (lf 7516979272) (lf 4362543153) (lf 4362543153)) (node (lf 6913024035) (lf 6051225687487578062860) (lf 6913024035) (lf 6913024035)) (lf 3178809))) (node (node (node (lf 1122439) (lf 3457387) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1116987273641721900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1103458883646619656) (lf 58829979623499) (lf 58829979623499)) (node (lf 129758144512202) (lf 936831191234314262) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 14027202705) (lf 963870385144250422) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 954863184077553718) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 1103496271471706186) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023655) (lf 8191102056431446442020) (lf 2023655) (lf 2023655))) (node (node (lf 50031738724379) (lf 112159515082828) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 9150539929242110165056) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2040021) (lf 7674638242969750470664) (lf 2040021) (lf 2040021)) (node (lf 3211543) (lf 7674755369545411149892) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 774704905331245084) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 9150548943038434689100) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 891789696731185164) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 963856088607408156) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1035944470044786772) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 936825693676175372) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 963869282075738164) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 747682204297248794) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7748434236364146507923) (lf 102262098051083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 7822284280641524072506) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107586627) (lf 666607513789169672) (lf 6107586627) (lf 6107586627)) (node (lf 2015454) (lf 936839987327336486) (lf 2015454) (lf 2015454))) (node (node (lf 18143888187405) (lf 117657073090646) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058205) (lf 954875276826345544) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 891787500392595464) (lf 14832853149) (lf 14832853149)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3490135) (lf 1335435) (lf 1335435)) (node (lf 12282290339) (lf 819749696624312364) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 1026940568519573594) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 7305604288900155785236) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7527046286980775231620) (lf 1116978478823964700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 98963563479092) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 1103496268921569316) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 90163711868960) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 105560632983559) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 963872582355566650) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 7010456377123196321800) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 7674737340853250474026) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 126452897726560) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 981902372551442504) (lf 12953575583) (lf 12953575583)) (node (lf 14967038159) (lf 7453151215494289850380) (lf 14967038159) (lf 14967038159)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (node (lf 15637815433) (lf 954857685445673004) (lf 15637815433) (lf 15637815433)) (node (lf 44535120437257) (lf 128650377511008) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 8191048005539336503318) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695883) (lf 981883680853491723) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 864791191529979958) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 1103509463866605616) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 936856480001851424) (lf 2007253) (lf 2007253))) (node (node (lf 12282224791) (lf 128651921014856) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 105560633049152) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038151) (lf 7231862342004387381256) (lf 14967038151) (lf 14967038151)) (node (lf 3260685) (lf 936859778536783928) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1117018059967332359) (lf 14966579351) (lf 14966579351)) (node (lf 106115624304816) (lf 125351842578504) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789635) (lf 693631312187310092) (lf 15369789635) (lf 15369789635)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (node (lf 129204227498147) (lf 1116987273641852972) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 8191237156723686408214) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812111379) (lf 1026920779659116598) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 134705744560232) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 936838887815708708) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 981901273039798283) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 9150548936441364922432) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275530) (lf 999873890375630856) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 8560289157077627813956) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 837755299040804892) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 112157703012428) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 7674584201973245181964) (lf 125909316706469) (lf 125909316706469)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 9150566931048665137180) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878448541828) (lf 981902374027870294) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608643271) (lf 7674728317161321299980) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9887797112474035109892) (lf 3178881) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318390243469) (lf 9150503893848021368884) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1103473178237517846) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211049) (lf 7305676349792728727578) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801122309) (lf 1116994971498381370) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098981675319574692) (lf 954865381221662778) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14295916739) (lf 6051207670890045292552) (lf 14295916739) (lf 14295916739)) (node (lf 16510599358) (lf 7305793449980110340134) (lf 16510599358) (lf 16510599358))) (node (node (lf 86322065875085) (lf 117657073221718) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244511) (lf 1035940071326974024) (lf 35738356244511) (lf 35738356244511)) (node (lf 995415378645057692) (lf 936823496666382344) (lf 995415378645057692) (lf 995415378645057692)) (lf 3309863))) (node (node (node (lf 1597603) (lf 3473755) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 9150422824656682041388) (lf 15503646887) (lf 15503646887)) (node (lf 963883583311200390) (lf 1026940569324912730) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 57731273498697) (lf 882786895388737556) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385031) (lf 981879286095626284) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 1035926877858742324) (lf 4228243499) (lf 4228243499)) (node (lf 8117504253868195217548) (lf 134701314932774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 882796790993436704) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 1116998270033264704) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642841255) (lf 102262098362426) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295802005) (lf 7674539163777948139528) (lf 14295802005) (lf 14295802005)) (node (lf 3416479) (lf 999895880608186416) (lf 3416479) (lf 3416479))) (node (node (lf 6375612447) (lf 128652189450336) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 119853210615880) (lf 12819292335) (lf 12819292335)) (node (lf 6510338081) (lf 666609718046916620) (lf 6510338081) (lf 6510338081)) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 127554490237064) (lf 9150548925446248644652) (lf 127554490237064) (lf 127554490237064)) (node (lf 12101424440460528091144) (lf 9150621013826612281444) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 61030076604459) (lf 936831191234117654) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 1116991671687872523) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678124) (lf 100062001168438) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448523) (lf 134704133701688) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 108859033698336) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659209) (lf 954875280248963148) (lf 10134659209) (lf 10134659209)) (node (lf 1405158271937331252) (lf 8633995066380284166208) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16577650839) (lf 747672308692598792) (lf 16577650839) (lf 16577650839)) (node (lf 3244303) (lf 127550731649080) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 126453166243942) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953551024) (lf 1117019159478976584) (lf 12953551024) (lf 12953551024)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (lf 3506491))) (node (node (node (lf 145140366778374) (lf 3482023) (lf 145140366778374) (lf 145140366778374)) (node (lf 8633913991695816810634) (lf 819754094670823476) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 134699301666824) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 8191291199919214952470) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422740499) (lf 100063074762763) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 1035927976699232310) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078771784) (lf 630578716770140168) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8121032761) (lf 7305793448880598712356) (lf 8121032761) (lf 8121032761))) (node (node (lf 102815008776339) (lf 1026937272333533268) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 9150566950839874437184) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 7305766411889671651336) (lf 122610379350171) (lf 122610379350171)) (node (lf 3375389) (lf 8560226107782356140102) (lf 3375389) (lf 3375389))) (node (node (lf 15235080355) (lf 864776896805077020) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1117004865827897420) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 8191102043237306908684) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 1116978477548699676) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 117655261151318) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 909804097925365772) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479126669) (lf 810733698323546123) (lf 112710479126669) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 963869283820683316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1495239061920055308) (lf 134701180551200) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7584210993) (lf 7453277323980437848090) (lf 7584210993) (lf 7584210993))) (node (node (lf 12147925139) (lf 963875879145439243) (lf 12147925139) (lf 12147925139)) (node (lf 1098981675319459988) (lf 1035930175722291258) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (node (lf 925793) (lf 8560181054193896308774) (lf 925793) (lf 925793))) (node (node (lf 103914386137229) (lf 1026940568519524363) (lf 103914386137229) (lf 103914386137229)) (node (lf 96111964126363120197550110) (lf 963886874261880904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001999) (lf 6051198665889813790732) (lf 53332690001999) (lf 53332690001999)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 8486367059599694495788) (lf 11208532105) (lf 11208532105)) (node (lf 8486466157489704943750) (lf 1117012562409291866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 747678905762365460) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9961593105864873558022) (lf 94567329038380) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 7449600047) (lf 837769593765707830) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 1103496269055787046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 104457765847072) (lf 2023635) (lf 2023635))) (node (node (lf 47832446984211) (lf 117653516124167) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802505322663) (lf 1116994970223247418) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 74770549047304) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 936853181466918968) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 136347495694343) (lf 4228112407) (lf 4228112407)) (node (lf 35738356228145) (lf 1117012562409111624) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 7305586270103599759372) (lf 6913040483) (lf 6913040483)) (lf 3506485))) (node (node (node (lf 73735) (lf 3228009) (lf 73735) (lf 73735)) (node (lf 32438747504683) (lf 1026915279752134700) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 1053968764158951526) (lf 50033081294923) (lf 50033081294923)) (node (lf 1630361895557480490) (lf 747680005273993238) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456909) (lf 918834388870463542) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 9150503894947532996662) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 134703328641092) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 114356591919136) (lf 7986667575) (lf 7986667575))) (node (node (lf 10067542152) (lf 112159514951756) (lf 10067542152) (lf 10067542152)) (node (lf 1531963) (lf 954868680561950784) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 8560036922513145774088) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490067) (lf 7674737351848366751806) (lf 3490067) (lf 3490067))) (node (node (lf 1297089473536073758) (lf 136348502524016) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 6644342851) (lf 954875277631717452) (lf 6644342851) (lf 6644342851)) (node (lf 1876069) (lf 765688905285763084) (lf 1876069) (lf 1876069)) (lf 3277119))) (node (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 7527136372163099492404) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 1103496267042521096) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929895) (lf 84666153697306) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 102259413696523) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1026920778115612726) (lf 12550824099) (lf 12550824099)) (node (lf 114912791199888) (lf 7231754255613330292744) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007277) (lf 765703199876530214) (lf 2007277) (lf 2007277))) (node (node (lf 8043492070650799079562) (lf 116557293158484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 105560633245760) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 7674728314962298044424) (lf 120410684874907) (lf 120410684874907)) (lf 3522845)) (node (node (lf 1351717) (lf 85768350007324) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 981901274516242516) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 7305676342096147333132) (lf 1892455) (lf 1892455)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 954848889352650780) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 1117009263874277460) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 882782497342423052) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1269899) (lf 3408249) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458380) (lf 9150449850652492824628) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478226456714) (lf 1103473177566429196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076833839) (lf 936833390257373210) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 1026922978682372154) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869924) (lf 9150639002936354357302) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6107603027) (lf 8559919828922833928200) (lf 6107603027) (lf 6107603027)) (node (lf 1810621) (lf 882796790993584166) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236565) (lf 981902372551442443) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 1053947873438023744) (lf 12953559213) (lf 12953559213)) (node (lf 999919527894007962) (lf 7674737322161552801800) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1116978477548830748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 9150621006130030886998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044962122311188646) (lf 693635710233821204) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7526974222789667537028) (lf 85771235885084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 1026919677798645812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 1103473179177041956) (lf 130305886871693) (lf 130305886871693)) (node (lf 974931) (lf 7674728324857902694426) (lf 974931) (lf 974931))) (node (node (lf 12147990677) (lf 1026926274868150283) (lf 12147990677) (lf 12147990677)) (node (lf 65425170178103) (lf 9150503897146556252218) (lf 65425170178103) (lf 65425170178103)) (node (lf 186922681647172) (lf 675614718278418440) (lf 186922681647172) (lf 186922681647172)) (node (lf 3187075) (lf 999892582073303082) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873420) (lf 125353386082400) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575611) (lf 1053958868151468104) (lf 12953575611) (lf 12953575611)) (node (lf 14967070935) (lf 7010429357724455305228) (lf 14967070935) (lf 14967070935)) (lf 3506477))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 94564443029548) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 1053968763756265568) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044872) (lf 7674755343157132083220) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1695889) (lf 98960878764043) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 864791190456238134) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1103489672657010736) (lf 7449747535) (lf 7449747535)) (node (lf 1108019663920054450) (lf 122052099375136) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279781031942) (lf 125353386082376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107989974220161174) (lf 105559559307328) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12618104422856248573974) (lf 74774172925960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178765) (lf 936857579513495608) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 125351842578439) (lf 12819095707) (lf 12819095707)) (node (lf 4362543137) (lf 136347495694408) (lf 4362543137) (lf 4362543137)) (node (lf 7181459491) (lf 6125012663782550487052) (lf 7181459491) (lf 7181459491)) (lf 3227961))) (node (node (node (lf 1237127) (lf 3506539) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1026915280557473836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 1103463281693196296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129758144512170) (lf 7305793441184017317910) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 936845489248239752) (lf 981884780365135883) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 963870382258569270) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1103509466014089296) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023639) (lf 765702100364902436) (lf 2023639) (lf 2023639))) (node (node (lf 50031738740763) (lf 1117004865827602443) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 8043744292016778559552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16644751572) (lf 882780298319167496) (lf 16644751572) (lf 16644751572)) (node (lf 3227927) (lf 8560199085085080240196) (lf 3227927) (lf 3227927))) (node (node (lf 2886000675) (lf 819740900531290140) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 9150566957436944203852) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 936825693675978764) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3539277) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 963856089681149980) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 1053958868554301524) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 999876089398886412) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217674757) (lf 3219847) (lf 42334217674757) (lf 42334217674757)) (node (lf 97318390292621) (lf 98962489540660) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1103496267847827476) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666798638) (lf 8191102050933888303130) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220629) (lf 102263910432826) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 864793389479493690) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586579) (lf 666607515399782408) (lf 6107586579) (lf 6107586579)) (node (lf 2015422) (lf 999890383050047526) (lf 2015422) (lf 2015422))) (node (node (lf 1279039888305635348) (lf 1026938371845161046) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 981896874993221704) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 7674755336560062316552) (lf 14832804045) (lf 14832804045)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 819749697698054188) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 1035947767908532314) (lf 127007486173379) (lf 127007486173379)) (node (lf 1908841) (lf 7674539170375017906196) (lf 1908841) (lf 1908841))) (node (node (lf 253963) (lf 864785690750451719) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1116991671688233012) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 1103503965503078436) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 891802890870751264) (lf 679987) (lf 679987))) (node (node (lf 14295670933) (lf 105560632983563) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 9150548933142830039098) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 186922681532436) (lf 7231817306008113594376) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260675) (lf 8560199070791429079082) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 126450683084811) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 117654187327560) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 7674512144379207122956) (lf 14967038111) (lf 14967038111)) (lf 3244337))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 954857686519414828) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259970569) (lf 1117021358502264928) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 82467130441750) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302663) (lf 98962489376779) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 9150449851752004452406) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 134701986463792) (lf 6375989319) (lf 6375989319)) (node (lf 2007221) (lf 1044942872669356064) (lf 2007221) (lf 2007221))) (node (node (lf 14429708439) (lf 9060614216) (lf 14429708439) (lf 14429708439)) (node (lf 66524279136309) (lf 1116998268757803072) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038103) (lf 7305649318299359805448) (lf 14967038103) (lf 14967038103)) (node (lf 3326221) (lf 999913472794427448) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 1117018059967332363) (lf 14966841503) (lf 14966841503)) (node (lf 12953567420) (lf 1117018059967332424) (lf 12953567420) (lf 12953567420)) (node (lf 15369789603) (lf 7010456379322219577356) (lf 15369789603) (lf 15369789603)) (lf 3391803))) (node (node (node (lf 145136138895364) (lf 3285391) (lf 145136138895364) (lf 145136138895364)) (node (lf 129205167038635) (lf 7084369478396991160372) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813212455107) (lf 1103473177297993736) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726117) (lf 7674737329858134196246) (lf 15906726117) (lf 15906726117))) (node (node (lf 3422724115) (lf 1026920779927552054) (lf 3422724115) (lf 3422724115)) (node (lf 12282405043) (lf 981884781841825846) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292552) (lf 5460866824533992112136) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577650871) (lf 999889283538419748) (lf 16577650871) (lf 16577650871))) (node (node (lf 102815008792731) (lf 981901276328181844) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 981890278326222912) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275482) (lf 1044909887320424456) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 1044942873072304196) (lf 3162395) (lf 3162395))) (node (node (lf 15235063971) (lf 837755300114546716) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1117004865827766348) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 6272640659568023879692) (lf 128108474179749) (lf 128108474179749)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 1026906483659112476) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276495052932) (lf 1026938369496318038) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643239) (lf 8560172032700990390284) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887797121270128132100) (lf 9328918535) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 954862083492184116) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104516) (lf 1103486372377247766) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 7453250302382673575962) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836931262867980292) (lf 105562176553024) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098981675319574676) (lf 981886979388538938) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14295916691) (lf 6124994647185017716744) (lf 14295916691) (lf 14295916691)) (node (lf 991345) (lf 7674728331454972461094) (lf 991345) (lf 991345))) (node (node (lf 121506572230805) (lf 1117010363385823243) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356211759) (lf 1053954470104891464) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 864785691287486508) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 9150612001129799385178) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 891794094777696276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385055) (lf 94564442800139) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1053941276368257076) (lf 7449468971) (lf 7449468971)) (node (lf 8707800064226900869260) (lf 1103486373450989606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 891803990382395424) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 112159246352456) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841239) (lf 1116994970223116346) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 693629116787933192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 9060614240) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 1026940568519524424) (lf 12819292319) (lf 12819292319)) (node (lf 6510223393) (lf 6272568601973985820684) (lf 6510223393) (lf 6510223393)) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 127555161342088) (lf 981879283209945132) (lf 127555161342088) (lf 127555161342088)) (node (lf 12101532526851584983048) (lf 1053967664647323748) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1630363545429098570) (lf 7305649325995941199894) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 1116991672963498036) (lf 1695919) (lf 1695919)) (node (lf 1369155863667154990) (lf 100063074910262) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027448519) (lf 134705744511032) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 936859778536783904) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237141) (lf 954875280517398604) (lf 1237141) (lf 1237141)) (node (lf 1405189058262908980) (lf 918839884616663104) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 122609976631495) (lf 7231871349203642138632) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 7305793463174249873470) (lf 3260687) (lf 3260687))) (node (node (lf 1297071879269629980) (lf 128650377510923) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1597507) (lf 128650377510984) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7674539165976971395084) (lf 15772442819) (lf 15772442819)) (lf 3522875))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 8633913990596238000266) (lf 819754095744565300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 1103489669972656136) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 8560226081394077073430) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570224147) (lf 100064887177270) (lf 5570224147) (lf 5570224147)) (node (lf 12550856883) (lf 1053942375477149750) (lf 12550856883) (lf 12550856883)) (node (lf 14027440332) (lf 6051162634893771505672) (lf 14027440332) (lf 14027440332)) (node (lf 1693419988264484920) (lf 7674728330355460833316) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 120407194820755) (lf 1026937272601968724) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 1026926274868412480) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 7674701293364533772296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440925) (lf 936857581526843462) (lf 3440925) (lf 3440925))) (node (node (lf 12013887651) (lf 864776897878818844) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 963886874932985940) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 765688906225369100) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1026906484464451612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655337027) (lf 1117010363385905238) (lf 47833655337027) (lf 47833655337027)) (node (lf 127008828350631) (lf 8191291194421656813580) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 864776894657298443) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 9150548929844295155764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 134703328296992) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 855768595756941338) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408787) (lf 981890277923356683) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 1053944574500208698) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 7453160220494521352200) (lf 14698569923) (lf 14698569923)) (node (lf 925761) (lf 8191291208715307974694) (lf 925761) (lf 925761))) (node (node (lf 121506572181645) (lf 119854284357643) (lf 121506572181645) (lf 121506572181645)) (node (lf 11732417495893935570990) (lf 981901273039798344) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332690001951) (lf 6124985642184786214924) (lf 53332690001951) (lf 53332690001951)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 8633941012189639344172) (lf 15637733541) (lf 15637733541)) (node (lf 44535120453701) (lf 1035953265466703968) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 882786895388934164) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187979) (lf 1116987273641295883) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 9150422830154240180278) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 1103509463195516966) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 107756703383584) (lf 2023603) (lf 2023603))) (node (node (lf 47832447049751) (lf 119852807815179) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 918839882200711232) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 882780298318970888) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 891820483057057848) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 136348502524000) (lf 6375596055) (lf 6375596055)) (node (lf 35738356228129) (lf 125351037239368) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 7453160222693544607756) (lf 7181475939) (lf 7181475939)) (lf 3522869))) (node (node (node (lf 188423) (lf 3309929) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 1035922479141093420) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829174317131) (lf 9150639029324633423974) (lf 58829174317131) (lf 58829174317131)) (node (lf 130307900334251) (lf 7674593214670058078230) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 14026940557) (lf 954863185621057590) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 7896161326730020814902) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 1103496271203270726) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 747687701855387684) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 1026932874287022156) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 8486457142587358347328) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711868629) (lf 7305676339897124077576) (lf 16711868629) (lf 16711868629)) (node (lf 3195157) (lf 7674737355146901635140) (lf 3195157) (lf 3195157))) (node (node (lf 1297089473536073756) (lf 136347495825419) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 5033746499) (lf 954875278705459276) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 76969572302860) (lf 57731139018789) (lf 57731139018789)) (lf 3309887))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 8043645206227906461748) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 1103503963624030216) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929871) (lf 855768595756744730) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013707411) (lf 954865381221548043) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 9150611981338590085174) (lf 12550824083) (lf 12550824083)) (node (lf 14027440272) (lf 7305541231908302716936) (lf 14027440272) (lf 14027440272)) (node (lf 2007261) (lf 8191120071929467584550) (lf 2007261) (lf 2007261))) (node (node (lf 8043618172539944263818) (lf 116555749425163) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 1116998268757999680) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867210) (lf 8191237149027105013768) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522847)) (node (node (lf 29140078338083) (lf 85769423749148) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926090784102505085681668) (lf 1026937269984690260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 7453250294686092181516) (lf 61029942616135) (lf 61029942616135)) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p29984 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6438447998f320992843c5cd07e501be843806ea19f01fc076818702d143362eb80368fb322343ec83a2a19719c438447a590ea1e920d1c6750e1106860d18707034143261c58679053d1eb615783c105a11e6e3d6879aa11b1c740ee479d8bde10523b9c07f0ee510f6035843c8ee705b4133879d0ee51f7e42087dea0f30ae403081b920f242323cac3290f291e463c888830fb5200e3f088028edf22343b750c780fa0a0c0228092a0271c7c0ee40bd817a1a7c809422580c208923abc75701794316030832d2061430e07290c189ae036285fc0e509b2036285ec2db01b141e683c87daa177017481f50b98d3e13c285bc0d901ba06aa85ac7e90e7542ce02e806ea163123427d50af8c1a215e43c8856a15b1cec03a507fa0fe077284bc3df212d40c681880bca0330acc80c509b81ca1d423fec88f0ff91d4604482bf01b1121e045848680e7017405e8751111a1cec03980072039412e02e909a8fdb02f482581428eab02f43a88755111a220c39d87ed2137426c213448b8116122a855c06905820362854c44d09dd429e02e909aa14b0cb43ca50a38076025a84fc4c100ba0f7c84f50a180ba427e2238428a13b2044278509b801201c23adc75b0179426602e8142a12f195423650958726075a7cfc5b31f3d424e39f88148e5b0174396509184fa0b42847c7510179404e80982d6a03b40741124879912221e4358505580ba4152846c3610739422e39f87ae80eb017403a5055807e01ba824c3c105ad40b62d984f48f2b017482488410f2a088c00980072059412602e87430ed64152818d04904511f7643787dc8e53006405e90310e511e7e420879ea113035c27f47e791061f9a3f9c7e10fe540168029074a08b411405e47538ea602f2819c361017a40cc0b44f9f817a13d47cf87508ebf00f402e818700e21d7c08b5087a0de075a842c05d012601c4841c73f0e95420628485990add098e04082628f9f22443e7414180ba06c40eb814120ff1d9c3c2479d90de1e7283ec8190fc21d3a832c08501ba0a5483247318e622062808c0bd202201c23acc75901792076448881ca0f70ba41844fbf85d20d9a3ccc7991f7e0b4283cc8830f22406283bc23b068941d617483068ebf1d7c447873c8e67036c3995073911a1e62838c8830f2141be3c2873f91061cfa836c18703ad40de0309036a0d7017c05e904b028d1f3644987cca0d31e6c3d682d28e93223c3a45015a02a0b4a833c5e320471ac48118848a0cb014c0525063911e1e6a824d0490f21415e0309056a0c306bc0c4905f817a0254822c751111a1d1a3c6c28305a51cce042804d01491cc605e87330eb51c9e3c687950e4e1cc439d87f1208941763aa80bc8e5b02f43a887550e4e1cb439d87ed208b4114039505b91061fb282cc79510821fc282bc1e704494156037800502810b5616a80bca0a7024c16890518e921eb644787aca09f022c26a80d8a09b412c05e5047a08e02f23b3c8830ecd412e3b3904991061d52823c7571f62050216ac75905aa1ece39887b2a08b00242144763911a1d8a821c05f208300fc81fc06f207b02f4808d0110e7540ee4378772a05340a43c65039836e050281bc03d00dd40d6446878c8ee3223c3b847e9911a1fa2819c7712063223c3a9502f8f0207620bfc08702fd1da63b4886f0f2540b60a0806f20571d8c814c88d0e75409e3c19025911e1d7a811c89310ed406e044901a9f4b022c7d2502180be050280fc7310f2940763ca80bd0e621d6280dc2c704e9060e0438182a033079c11141838206060a80bc2d1202b02f4809c7ab202322343a8500f84920f52806c08703053fee7fd87cca01707cc0fa86c69fb30e247ec500982a20d22803c165031d401644387b791221eda800c6cf2001400e36c84250a81400617783169fff3ea401b4ffd8706049c7fe47c191261f027fec6c905e20c5a7fdc8930f693fe636682f1025e0c5a7fbc5070a5121ee43d86b09feb1ddc40fc889103d20be41788930ee920c636f870e8e6b15bc41887351052150a39cc739105e15b27f9c56f1fe30d9c7f7c837108e1f527f6c81b1fd7224c4174fe98ade3f9e3588833111221ea7f2c5411fc7206c413c893104d3f8618487378f7a1cdc41185289fbf3f6c36347b991121ee27eec6dd0a853f6e01880330bb53f662c98fd7813a069a7c6c6b51f193f561c487089fa70b1c1384fd1858a09ca7e7c58f0cea102425945018ce2162c23c84b289ef13dc06385009f9b14142934fcb803e00cc2094fc986ee0dec04481eb058e09ca7e3c55d0aae04327cdc3e91f353f1604584db07d2122a7e1c6cf070a0c527e0c2d30f1a3efe44687aa9f7b0e041bd4fbb89be07342ae85b09f7322343ec4fb7870e1c227dac06b086e1bac21a4fb38fde3ec643787689f5f185430c86c69f5b0dfc17883149f57033406880369f5307b40f786c69f4f01ac26d84349f4b1374245483b911a20ea7d1c4d909fd3e8627787e91f3f22344084f9d8dbe1b943284f9b8116136c2414f9381160f8c7c94f9989ae3e5e03583e1086d3e5626b84fe9f27127c26a84829f23135c21a4f8f8b260e3c3844f8d87123e2e2c987089f1307c41384f8788ca196a425c89110953e16080810b03493e0e085817c9f03145428b80369eff07c416282389efb16647bdc5090ad93de627484ed17dd) (ReplayFast.packedGroup 6 0x37c05451c580aa128c1f18412a3871aec2fa51c18f7e0c1a8dfc2f106f546f640e884b0bc21aac29351bb8a2614da8dcc4090a6d46de10c8318a36b0e1410c831ca367207c29351b1870a1c228d7c2ef063146b620485f8a3573fec83d51a98dde05441a34fbd84de3ef28d3c5cb0cc946962c584790afd468e2c691a182e616028cfc5cf006d467603f808322ea141c8cdc8332333207c2944133826614da8cbc5cf0b9a00da8cac3810e11464e09a831a93a71e943e949af93a626ba8c8c1130325463e3d48288a31b0da48c5c7cd0ee946261378666a30f09bc1ba518585d20da24e9c71d13a5460e0f58272a2fb020c03e917ca303020c0409176a2ff0b741e6517d89d612628bdc70b06ed45e603f807d03aa06428bbc5bf0cb945d628385708e2b1b9c38a517380c21fc482d901f20ba45c60078224a2df020c26688469fb3164c7ec838901b202140d3516d8b1616128b5c3e10869215e42b860ea21b075c8868092a2d30154053516787be11248ae5165855e0f041ce51638082113c03851618ba219928afc041088645762148e1da16a01c270cce1d0c1638628adc04d014d45660e2810302f5455e373870ea2ab0c948105153837a0cb481051518a9e054a882c66f220941a613e81e520d1453e01f8070a19b1764866514d8e120a5c171514b8b221c228a4c1a50b2602a21f6c3ed07d61b1a819c081056a40ca8a3c38d062945168148224a28743941b2514189ae10da89fc593034944f616182e2a27716640ec5139877e01ba89bc1e320aa40a4111513585de0c52899c4df087944c62628846a25f1c744f0512d87c2154c7c8512b80ce072c06c51298076113424a912780e2420c04a51258ce219aa891c5cb0be5437e15981e70102018482e875920e21e7c86f5079864641e2890c5bd0bcd447e15b905ca23b035c27c511b8ad205b288cc1cf077142fe16181cf217d445e1ec8426a22b154c0a9511381f6054a888c03d2165443e0ec8095221b1d243c1510b8536105a884c3292071441e19f83370d8d44162e5866aa2071d843a551018ed208a287fc69f0d1d43f61f090fb8a9a43e626f843485430a8480c50f785d20d9287ac495012943ce39081d6a1e300ec859401982863ec400c50ef89ae13e2876c3e1082543ae01a8414a1d31b243844fc1855a180434c8fc10449439e29e8146a05f211c817509d908e4272872c7d70d61438e33585cb0bb2087a870c3e10879437e1118267063e0d741dc50dd9f52087a86dc73f00e1436639787b4a1af0f6421450d581ae0ee2869c6e70e190a863c987c906a90a761508705053941a6155906904c9430e19490a3a0321da481c482d905a1dfa850c763207142661ae83bb0771425e01d8093211f224c3a550858e7e01d282cc5ef111f0f8420b479984fe0aac040888f000e1e62829c67305454126040827d03ca1e62821c2d30e3e0b42818d02b21650a6e1f383e50d8d0a6614d8298a05b42cc8159038a03b12c438448958f821ed2449c73f21650d2e2a9843486870d0c35f834a91234164214479985561e62447c07d20a52236030901c91130184818472780c61c9a441c1b120852206262902c90ff0abc824487d8106425a3afc0ed0ebd21ee03e908490ef01ac861487583624262439c4c3214121c603e90a280e30174038416980fe05a2111c0610445025e03e809684cb0204132416b80fe05aa0b6c07f02d910a60318428812701f40494469810611a2213c063084d10b6031842c8857018c215422780c2089a115c061045508a60308228828f017c0a3414380be050a0a2c05f0289119e041846688d7020c235409580fa025204cc07d013121be275849684cf0204133446d810611b2435c88910f5216644488589057222441547f791121fda3e1c8890f852136444884c900f2244403472b91061caa42ec88310b91f1e44187c68f17220c3c5476191061d82423c88d211d1c9644687248ff7223443547e3911a1fea0e1c7e303851f5e3f187d68f7f1f8c3df47a98fc61ea23bec7e30ef903e642380f8906f211c41b482d908e20b2411c84710452036423880c8ef7211c3bd486590ea219242dc87510b5202e43a880a8ff321d43fc484f90ea213a397c8930e5d2186449886090ab224c42a47e18fc221ca421c7e1108520663f0881890832104438485f9082217a3e5c8410f9520fe437883e8f9321bc3e4478790de1e1a3f2c88f0fc91c8e44a87228d632204358477f90fe1ac23aec87d0d611cbe43b86b083871dfc0e140f98eba03e200cc72f00311cae39580188e4b1c9400c406f80ba01ba80cc061203140e6079805f2071433e0d790ce9ff30dfc7fc4fd181123f427e9c0891fa53e460358f90a1a3038c7ca44838116120a056c085015902a604280a88beb1b2c2fa43198d9e0c6218dc6cf0635121604584848913022c244423980d208e213cc08904f109c6044827084e702241394275811209d27c4c0891f1109de0448276886f01ac21b415380ce054a053c085014d029604280a48157021405545f38d9617ca2fdc6cb0bf517de36585f68bf31b2c2fc45378d9a14da18bc6cf062d0c76367831c862b1b3c18a46fb8d921bea7c1c0871f0505f6043817c82f7021c0bd4181810e060221cc06b087110ee035843a886b01ac21a4fad8d9e3eb27d3c3e91f4d3dfe0348f7e8533)) (q (ReplayFast.packedGroup 6 0xeec04580850a0a225c45988a71336059412e87110e460e4444d870306ce12dc3e883f5236522ce2cc871d1341226e06680bf09fd225e07c80850112225c459889b1dfe09fc1408f0304923b92459c0891cc209fc1408e630492396a44dc08906523c9c13f82811e6a092477748979c1e370c1948df49053032c016864d0471107e29c80cd019216c417680871172226c45988b502ca141c2cc8ea30ade39341928ff0811f23ac71980f90116021c19886df083e160c2c285970a06023c45c871d1179023e37d8723019a02fc0458085005e007404484f90826023c450897312ae24ec04884e71c02385413083f911f1023e39183bb10521c740474723819a02fc0458085005e00743918879819a02fc04580850cea48d2414c6dd05da022c04488a7128a097444b89b1200620a443c85bd0b8226ac88289b4912f033405f808b010a00bc00e86490e4713fc20b84b484bb251444b80cd017e022c042807b005e0074044808712ba13e4209809107ee374470a8dfb1b76384c0db84c109d209744238722883f0cc447586dd05da0214017801d01121c0c2c58413083e251445c88a712e625741fb80910a0a34b46fd82611369107e2c5833101f21c7445e8981011f259429c80cd017e021403d802f003a0224043843509f2104c4a983f709ce3a9c7358f291ebe38540db80f300be097412f841f0842023c39448eb91d61c7447b4d2d81160224882866b135616ec1fe89858efe25ee411852692ef208c3bf48f992f644144bb48d78b2612e244cce311c4e06246d248378bc61f0e42787ba8aab0b9c1844511899a143e34888410eb114361018dc487bb16fc2f143318116021c2c4833086671efc41243318a26161207cc0c9244e48ac71985550056054c73f86e70ac622b447c89a505da05941b387d5106e03e4353856f031f165c38640f9a44e15549158e33019200ac0a9923f0ac622b447c82ed1a5a39fc4d2816506ce1f543bd87d30f4a1f443e1813b066203e40c9818f05960f2c199828b0a1d0cce08781fd060a0c7446b418f810e02240428dc9011600741ea8dcb0e0a0e1c1c288c104fa09846e290e313b503e69138e33019200ac0a9923f0ac623e4176813b0aaa48ac4568e7f134a05941b387d10f860cc43ea877b01f2063c19981130ac22612199c043021e032401581530ac60eec04388d7070a0c741ad87c90e8242cc1ea82471a5103e69138e33019200ac0a9923f0ac623e4176813b0aaa48ac4568e7f134a05941b387d10f860cc43dc83bb031a03e4712833311ae0e1418e83d5010e0d6c12387c91a161d048784333810a022418581fd0502230416e829c81f348ac71980c90056054c91f8563115a063491388f905da04ec2aa8e7f134a05941b387d10f860ccc11087d5106e207c3dc87d71132022c03d8089010e05542868d2b1a660acc0f3851111ae04bc4c285070a5a1ac407c856f07ba011c0da84cb0e51144618581fd0502093c287c2dd1181143691592331c6622b40c6922711f20bb409d8555019200ac0a9923f1cfe26940b283670fa21f0c19983310f721b9c1dd807b003a00b401d90b30e761d043e4835b06060c2c18081390a221b1c2dd886b0a1a143c90e4d2d877600ac0648153010a02240438563115a23e41768e051d3e3a4c6e783670fa21ee46f0810f02aa0f4c696803b21660b743a088c10f920a04185835aa483165c3884e9f805603240a981651cfe2692702c085010e381474f523f9c6600ac06481530ac648ba714c38b1c5115561c8802b0192054c2a785550e2148f61c3808501120b74151523b84c20da432c912f90ca1f4a4e1d12f1385466642785e09c4b021404480871b9239ec0c68e24a2cf13248b34ebd8a0e46643e84e7f8116021c28c85a70b0d38a610882a49bc302140438de11c5138ce38c87171375378675e8e3303163782714ce291cfd48e63e58742a3631b3c8d8523791261e1291ac4ff097148ce015801d0d9e1b3409c48958dae0bb41a78309112a0cc2918c389079d48be49a922d8e42270a915c085010e055c0d05227805603240a98563244e24526ebc18d030e375a914c70707a9489e38c89049c5338a40c68dce9d7b061c0c48da69c0b38140c48ebca44b015405452238d4a1aac2a0522183ee07e4363521f81020aac3ac521d80c2078c392442b8c1610aa90dc0f30fd9486615c81c120b9485e095831ca42b037414780a8a427071c1b8817aa4230afc146920f83d609c2906c6410c7a2f4a905c6370c7618cc5e652098a324682903c5bf0bcd257e02d910a926f481c49b83fb12bd481e1fe83f7128d4816248848f1b51480e70e8426a40319b43388482a3ff130c2238e1d085547f632a9068a3f700ec2488094a3f315ac23351f785860ee28fac6550d1d47ce04482c701b147c607580f31b3147be084900c8fdb017c3f6479180b600da1d1c79107451e6e15582d10f36098a132c2ab03ca09f413251ed89a217fc21451eb8d3e0b5a8f4c55323cf07140818152a3cb15348f1c4df0875472e26d91caa09b06c48268144a3c30bbc1c68316a3bf071c1b882c7077147761b88fd2a3b7037405451d98b26028c0d551d78b7a178a8eac5050a51419e2de9066a3a7049c18b51d1825e0c5a8e7c0fd02f5473606f84fca3970fa421b51c98bc2106e426886288231044011841aa38f) (ReplayFast.packedGroup 6 0x234c33a89630e2e259c934c64f0a55234e46989c9231f1c744d448d380fa0204469926912c619c44eb88bb2302080c8c78868a4d319e44b152678e2e22fa932c2f70689234e469871d116e19e44ad48d380fa020410182890f4221848c0871d12b619c44d948cf91a61c7446746a38d461262931c71d11a54986326825ca4bf0e9c387525d8752383a3aac7550006004490146078c0e089a92dc5cb0cde17d2900d2010ccd49661149257a05242ca393c6070e4d495602b813898ab18fc31c864318a9494e2239164a41718c431f863d17a92f265e7920b179137d60858df4a4a3078c15c8222a2b7036c8ad524f8a261602926c6c70536492e2ea8036a4930f847c8524787b6123c2334fd183e23f42922c2b906462222921c6710bae11dc3325139836644e291fc1e9047138c63058e30a467164c0d551b3831a46ca915c58f0a6d489e2838526a207010c881521d8ad216c290dc57b02f947660d887eca39301f40418df2a38306fc8dcc53d028546ce1418092a2cb4594226844f1ee945967af84511ec5457e2928412a2bb06c40375145831a0252881c18d221d25c60218970a1eb17cc871c6c10a6d436e69f8d43087e3502852c43f1a413c0e2228f02a0c31cec85950578506025a825c5a110861db2398c73109e540ae0f18222a00720943df830c9fe334cc37b4fe983ce22327f1c7c30bd13e2e15990569eef1ecc1684f359b1e124c6814f279d8a111c7604f239d96111c76649bf937e1c5c4db4f1f8dca18b23f7c7ef20b63ec482e800d02853c0e2208d7c9dff17242fa48e38d9e238a777c07f20c118ae15c90a48c4f18ac35d86269d4719e47db4e8388863d0a6f2c01108593436299870892e306344b84d0b9a163a0c0c58de49a1706340c38dd293a3163c8dc49c588f219924d6c32d057241324d3c679014612f24c8c1e31cc5263e1ef8466931306dc90d497d92fa343467781891a1525f64be8cf5031634a24bec18d030e33ca4bac2030bd125c604a91030231253e7728d68928f14142de88ec8c0f005c003915c8037159400d852b8dbe1bea00dc64f00350346020807108021f9439e401b8c9a158c751810f0036251c4e2898f1dde25d200dc52b129e3a8c2b1810f0a5626dc014801b082e18bc4be860709ce0fec29788211036213c41380d112c316f42f049418a0a400a068c99112c2141480183fb0c0e138406880cf00ca17844d5922313a2111c28085b11afd14ae751810f0df218bc03580690e3a25044b889a70ac60fec4c485050a56208440d884f104e178480185bb0c5a26b2777c50520063f8c8ea4ee5888e113479f4ea380ce01940ae4e9f8b1646c24c9c73b0fd2109a4bcc4ef0e3a13c24aac6771f6d253633b870892970f648af490f921e475a49cd08b05a524de2de91d70db6408a494c7e507fd1da61158769028d245e37186fa91e30e3c8ec48e3871a3e2a46fc58d0e11236e199907a8c0f1b7c03580650052006c2b285630df6181c3888ea31d3e36447b988db0752193c20b8f69088623c2303c0d10dbe0304014801b0df6181c46f84ff11c6193c20b48e380ca35ac0358f471e86110c326894b0c163d4a46fc0d1018201a427f8f0c8c0f034406084ff0dbe1bec06880cf0b6201ac03480670052006c41888df11b60ea41a482e50d8618b4471864f082e181c478c9410e42245a303c8f10c0e26b4390892891e3264c38e89888c0f01ac2128f771ebe181c476850512fa25d433e83f912f214044aa48ed8db220b480148e380d2238a46fc6df0df601a446f88e39e4601a40328d5b00d63c6c014801b0c9a193c20b8f170886252c49c894f126e19f4280894c91bf01ac03380650052006c1948d211cde39e4305864f082e39ac221864d1295236e46d88e311be109432688f091bf237c46d806b0052006c32788ed082e0fec7af4ea380d2019c74f8f1f1e9e0ca473a4e9f81a2030427f4e938e821fbc223904a9d1f06cc8b24e7fa0560512731c2ad11191c9e39382249cc31b0436281fa9cb70e041bb4e4d83c638c615d82249c4f13bc712d0db1029384e1f184829c1f1ba43874e05856241726fac579201937861c18f8a9b9f15ac0b64dcb80be06fc3ac4dc58a36370e1f886c69b8315ec7cd4559820e15640a94dbb90c21ed2699c6d70da21c6438b871b15f22df41d4870e9a5b0bb40b28fe8938720bc0c849b586fa1c224d8c6e50e1926ae1fd86a98b7e1782353c6a70d523f824d0c6e907521c424cdc3fb2379265623c84ba892f125c4c6c80d10a126062df91c90cad25ce17a8123063525be33e85c10cad259602a80ac92bb355478384431e11255e77e8f0b0caa3c4a4a2c5bf0bc6243e8e08852920b021404482dd04220a7247cc085010e0682475d14500e1023e04788bd920a1c7448748b98ba219b2047ce33011e270a45ac3251fe522ce1c8870e811f158c04788b28e47162c39148b3931a1c744ca48a78116021c2c685829143165c44dc6df0e19107e20f8dc1091e36ea20fc491092639aa047c08f0a72033406486df083e225e2d8870c9053011c87a441f87120214043858d034d097637086fa811f1b7c2b2808e81f30f7c394408f8df620a429c80cd0192023c2d888eb01f2021c12e88a112e625bc2cc81651d4639341948e8e84bb03e4475808f083e1bec4148539019a03242d882ed1c66))) (q (q (ReplayFast.packedGroup 6 0xbf617e82ff006d06a6043808503514bf62c892fca62b0ddc35f925ea6270e9c1e7531187221c42952d2a509754c3e25d80df09fd4c3657d834d16fd4c2e2b29296a6132be438f8ac6a60f1b5436b8ae6a60b035c2d850278232409c0ec5303874e1c42980c3e309091926324825ca52b04a40d546af8a061abc94a8536a4cb0e9493252ff869e0d4c56352fd825214da97dc6e305ee0e0c97cc3751fa2499297bc2f7075e0dda97ac2f7075e0dd2244c3e309112f2e97a863d0c862f2a97acc570c822f5a979c5d50d8d4bc602880dd01494bbe1bd8377058e09ca926c7b9109a0c2c2f383f5021e14da42cc6ed2499183e191886310b2183a976c97b0d514bae28292e987f626ac4bdc97b10a13fb61fb8feca5cf18bc29552e58db63f9a971cc450e422e0a970c7190e362dda96fc239049d4b7642087f0972f0ff41fd8b96a5b70fec29352d980b6105a8dec3fd23794b5e35986b50c454b564c88d9ea56b4ad442852d38dc60d120bcc1790766160435e8710a33f0b9c36d872e881b17ec2fa840d233d4b461738306a59f1bb41a452838f72207c941830aa59b0b9c1a68306a597014c05652c985ce0d3c18352778b1a0e0c93b4dc387de370a963c62f0df54b1618492b50f794b0e048849aa583080c0488288a57f1efc18552bd85ce0c2a95dc7c306154ade42888530f7e208c95b830aa573085414f52b78d5e14b295ac8230a5d1f065ac872117dd0cbe1c887c1065d4ace26a8484a5630ebc3748710a55f0ff47e652ad87d2136c242518ba322462c939519d822646727facff523a94aae37386c6a5531b8431652a78dd618b2949c38725254a9624584d509794a8e019848aa54318f431f8bd88267163c2058132a53f0d3c57e529d870e43a294dcfef06d14a668e9871d0e2e301a8e9cc050e3230428e8d1d123a54a5e94b871f0e361c846285297a52e1c6438b8b7ca52f2e2c38e8b7e950f2a1c38c871b15012a1e5578721150d4a560878308a5270b7415352918a3600da947c3f109153fee7fd90f6a51b208c428528b8b92192c3115289868e4a1e0e2810302f94a1644387b7103a0c24941c6af0a514a061d387129b8b3714245527f85ba085415352098db6482293dc03705fe49e628e86c6883716fc20d89aa9fdb141c8ba8fed0a4d49d63598708a4e346147fd90748837106c32e526d87f63f32929d25324cf1c7c3908aaca4a72a0438e8a84a48f10d43165219a4321c8438f8c4ca4332dec38e8b86a2870ba436c85bd228548365138113182148264358862a3a7301c38d8b5ca09b017c8265003a00614ba8e8c7210e322d928d3c1f1058a09e28d0c6df0e2133ae6528ceb0b66339a8c6c2e9231a064a487c631121d1e7602d879ca2a307348a85033837240ca391c3310e45455603e8e04a28b018490c505789c2494a7c4c04520ad3c0e2248f029b9f06ec6e749958b162652215c4d108553846319920c9bfb06f48aa487d899221f243dc03b10f537d6260924693af072490d49c9808645124d3c593134d258e1c291d092a30e348e9492f8c62475a486c58d241123d630589ae91a719bc8d348cf839237d245dc12723c11e9e1628f888d473cb479484431ac506460c886a30cde272446788d300fa020c04086731176080c14489630f4d219e029821e83231a8c46788d3091a01fc041807d0102499c4eb892f032237fc6ea88671fa222ec33d91c924da1f4c939890d06e2384438886e90dce23d48f3832d1b7d064649788cf0d46499c4eb88d3091a1c0c03e808124ea22ec33d926d0ef21f4c939890d032222a48d092791f8a121c2448dfd09aa0f8c7008dfb087e25420c8c07f00fa06440c98113021e25fc93784d5137216d42db8e1ea4df121c242851307c614da8d0c07f00fa3f448d080d709b609cc13a803503f212240b985811b8e37646e986bd24dd46862438485006a0fbc8d08276933f182c393492f919e1a8c93389d711a61234382927110ce267c06e88bb0cf626e493687d324e61c84486892f074e0f424cfc9d710ce234c246870300fe020c91280ab0152014445d867b24da1f4c41a9273121a49ec4cf857122ea140c29b897ea4fb16d40ec527b82e6160a938c8cf0d46499c4eb88d3091a01fc040927d018e121c242802310ce49c493d80aca4fb275c469848d00fe020493a80ab015200840118489090a035c139927ba4f222ec33d890d24da0ba43e98368a4f31c14381927782e61604362837aa4eb275c433c86711a549ce03f8081230949c606280c704e600d424252678d46275c46786a324cd49be305862d135d499e4698867091a22ec933867aa4db020c03e80810f4a202c4328289093619740fe83f50b7617042fb864b135d499e041807d0102463c4ef9267100a203c43087a90cba0a242dd85c103fa26bc37086490bee43f43115267810601f424c895109ce26e28c7c7191371219e041807d0cee27248c0886712c7203424d83f912a11a8e46786a30e3a258a4d9c2030511258e469808300fa02044d986730cde22dc4d4820305121e9c406849b07f2250a351c8d30d46020c4b1918112de26bc8c786e50cee499c935c6490df5258e469808300fa219c406849909d245f44a146a3810601f404089630cb621a443387a9101a1a8c143496380fa02044b1869d050d258e041807d0f4e203434d849891a7) (ReplayFast.packedGroup 6 0x6c49bb53bb889a4ee60208070a4071e4c3a090b3000e0892749ce93088e3ec443a8015000a480a4c4c07f13114ede9a78950a76b0e2c1088314a7671b9438753b1822641ea9d7c38b0e114eb602c8412a75711c42bf53a9879e4e9e1d683ab01b14c4e1be9312a74b199c3d3862ca747021404584ba958b021c045858494ff132c2b5898e94e729cc5628a7ea74305241a4539f847a0d22562c34f158929ce1a9835114e54e7635e86bf02194e6e06d80a8a65f4bfc99753998bf617d42e68412a72f06848f3815ca72b1b0c35d8346a7271dc439e539180f2039a4b9c40f12e54e3e289851720190a1613082849b7736ec32c538d880e145429b52798dd649e29c5c08701120dea9bdc08b26f54e261c6812703550dde0e78376a6570afc13a524ba4964caa9c3c2bf0ccd4e1615f8270a70709841b2534b81864d2a9c0c1eb04ed4dfe1788316a6fb071c806537b87c600da9bcc0d704e14dde0758142a6eb0b1c13c537387de120a79dc4df086d3ce629e89889acb359479c84431e754dc67938d3ca6df4cfc2c2536d807a01c29b4c3e1269d4d9e8a8815ca6cb041c363535f888a11446b446ef8dde49e2090c121006d4d4e1748984a6a30664384534f85e60bd401b4973871a101c4b9534785f24d1a9a6c14b02b94d1e17d8036a68b136427c4973826a25cc18d82f3006d4ce609a831ca66b1bbc80448d78146235a994c12706391d560318754a64f03fc08086c6a61319cc3844abb85d20b9c55d52fb8a4216028c4c67323112a4e54984e71521494e3789296a4971bac3124fe39fc60c1a68dce6b1a36111c73350d9a3ce0692779c283212d3bae34f87309dcf3b9c77986551dd53ff61f084389faf18d46304c158a0e141460a4beb85ce160a5bdc9bb0629290638d871714812a0e1fe8a8289e741f42794b7194da080c55c4b5196a2489a5b3c6dd15e12d5631a926118712bc62df820305ce4d92541c3fb17352a061fe83fb171d065e0cb830694c3174c9254a3f880614da013d335004d28ee5ba834d15e126ee1048217006d25162db8cac924b311438e8c5a924341f42774027804e4a5a486d3450f691dfe36e82e70efd1d761fe83fb1731009e99380270eba4ce45bb871f18851d7699c80270e3a1c845c047358a121cd2013c563004d04ce4868850804f009c3649339070604cc2c8936c832f1f0c9034133832e009c099875d14c1243641192268ebb24340cb813325f616fc3ae871f21b2298a486c6c9004e4dba3aeca3b15022da45ae8ac704061d72013c13324324bec984819724a6243438f8a6304064b343dd884f240e009c2af8c0507f64d3a013c19724a604cc486871f14c6080c4dd92fb261248642df892126a643643ae80271809243609992fb032e486451d8b7d124a24342af894526a2141c51f4925832e494c0998a3b0406249497d9309124248645b4875d16ba009c9b34a3fa6d22d1a3aec2e70b7e141436e875d109e4b9c1ee419787060bc45418133147e065c9a8871f243230142838beb269d2d469469206947f0bc41c18133147e2d74541c135062d28fe0998383032e4d445be82f12432141c9af4197870605cc5bd41338aca065a013c59102e6144c013858502664ca20cbc19726e23ff47eb92fb0ac628fa39cc739109128fe3908b51147e2d545418b7104064b9c9ad4b518b7e2d4428392e7268d2d463908b51158a2d9c53f83fd05ce1b749a641979fae065a9b8cfd70d924dbe99c83830b1a4db633d8708a68f1c849749357167d3ff6390871d16c5065e99c81969faf1c8438e8b631ffa3f5c2b18b6a9faf1c7439092fb159a494c1738fd716e6141c90c85bf0dba26141fd8b4c97d74b9c9744b7b85e24d1a530cb7b14c22aac10192fb15ee4b343de882317d6158c60d92af180525de4bb852ca6d71d5c41f85a0a5f30bdc97c494596ba2a5c5708203128a18fc5d053698c7e4ba29afcb47062e18fc1fd810f26bd436657c8c31155a307410182e70a121b7486c92cca6cf16fc5638b6f16d22df45408b470a121b7410182e70c7e4d96397884907b948ce050923290d70b9c36e886aa6c716fc32c532988ea0bf27ebc6c91bc2164c1c18173004e1b148b684a7034d251696687c307b9160e1018944804f164c2c1838326524bbc1bd8377004e0b1c1d98fd701b1160e2d484710b054d8626e85b08a4700d4291535f8a5a4a343544fc98c6a475a0cbc2f10d920e0c18a83170cf63f240cb8708a6bb0fb421e535b87fa489c9acd28d0bd14d5e1fe92eca67349a499c53558e3e30127f0c2e70a0e3f829a9cb69136f1c7c60e4921936e1c7c490535196de1c7c618534f968e1c7c5e2534d8a0a26129a5c0d509f11c4e06b91570b621c4a28dc51b25554d2626e8486a68f3f2418a53459fd615ba9a1c70303494d0635f86faa5f70ebc97d5315874e4c5299fc4dd09094cf61fb8fcca67718ec5c25321a6422aba98fc719263d4ce699a9296a66f17242fb5335874e48c2999c5070add4cc60108035082524362d3890ca65f2a041a88a74a61b173c10585f8a46b021404580bf019a48d297fd2ff26194cb617e8374a65710d43135329810e00b49774a8989d613b45445327874e20c2992c4872647137444d53218e3a2ae298fc71715594c762e0867d0cb14c6e547864315594c661bb837901120bf298bc0c70b61)) (q (ReplayFast.packedGroup 6 0x25164a28c9c822b231418281150d9a1b246038bab18225134314c4ed19ce0924656411585962fec4628305021e1bfc35987010d92044c08a823b048e05743148a9f16da06aca1583cf05ba02340af91e7072229549328b2f13a70a2c4e98fbe8c53043c123815d049208ec37f86cb0d6a1acc38086c90d9a1b3c2a9854f0c522acc0d5829500a6219c01a841718d633ac64a8bc698d71b2c3648c6b179e315462d4c6b8d92482c5ed83fb28ca3c0c6bc4ab38d922acc50e8a01144a18d46754115918a0c14089811517f6043c37f87011926069454f8c6b193d324e38086c919262a1c9ef8b6c99271b2464f8aed23ce324a64fccad193a327c64981590a9e31b46578ca1836a01ba649c15d192609041948ca6993f1b242db8afa97f7043ca3f8bfb150e51ea635c10f150e2a7a5fdd47f118a0c146519481021e1bfc36587010d921b348048bfb18462a7c5d981ab07f6014c9cf8c6b088e520c1e18c9f111e3282a41c6cb0d9a331c4478cc8a73f1acc35c8159273d402635986b92012054411e815ca90332a41e18c9ca8ff23141a686c90e422bea462c8c50d9e1b249904a878d661ae4804815104820572462c8c50e020f54543547d8d661ae48048151048a0572651cca30786332a462c71b118a46a2a3bc6cb0d6a1acc3648651247b090c31651a98d661c3264acc8128ee339a462c10f28f623142a7815c918b1ae438086cf118a0f3c8d48a6f0482056464a48c581c2019436782c3039e48f446285ad01b148f635986b9247a0904804523d81c201941d385ad247a4e9aa3dc6c90d9a159a841c5b3036a0772635cc6b078631ca438d08310e15196227845108923364a328cde99c3111c2268ce0950f1b3c3648a869957111c655547988e61992a33c7ab0ff61a4291ec6fd247a023a546ca9d09da2a32670d46719c151de2238ce0a8eb03ac0df8142996f1c5c5b54c978c5a194264acc95196e0ca464b4c95864a0c8c64a546fa8de307aa39c1e3044d51c638b8a0ea8df1c845b6498d893a26342f446ad8d5a0c1aa36d0b5278151ae2de9469a0461782a33ccdb28cb016ca284ccf85760ab4667546383c651861568224a8bf2ea438b8baaa8bb128c20c545b8b7a467aa2cc1131529515e3a4809495671b2c36486cf1566044c51054558d924a5a54fc6c90d9e2a7c36486cd17f6044c5085453943a044c60354518d961b34447544f8e3a2f1aa26c6cb0d921b346058c110c7e2eaa85bc6ff0e0242da1b4c2e904c20da2a25c5d10ccd5126366838f2295511e2a68fa6a88b0fbc2bb848aa2ff0e1c1d4917ea887488413950eb804243aaa20c051015950fe10a86770be950f626e916086ef07241bb543b8dca189242cd34710b150e602e805f00c63472a1bc1b7035e344a0edc5b303b550d602e82ab0ead503ea079054a8531b342c48708a737226c85f8830a04f03ac0d8902685471c0c38382a29fcb01349cd47398a0e16fc1fe85e108ca1ce273ecfcd0a0a3f926efd4291bbe062c73e54338e4213d2a18c28320e2410e3d79042a85f19d42fd542d8b2214daa15c7010dfe0692a14c18d1bbd509e36786c6a84b0efc83c499f89a2267aa11c4d7087550869d387109d030fe42f04dd19ba2062c0c38de29ba337440c68e809c5b38b46d5540584825012a0fce2b031238d2716ce37031238b26efcddf030e3732a0ec0630846211a049c03b0125506e0798142a8330e240d35417a44209c2a0ac4dd0af6384a91bd23703bd504e2f79340a82348847e9540fa1160b42a06c3df099210a2a05c10702a54c0626a9300a81305ec9ffc01f27fd0d9e1768366a80f07240bd540586760f4aa01c08100fe3722a00c5ed268102f615880bc8f37079413e879aa093368c6ce90491b414ffe0198414a7fb00d40198301053541fe0d8907f20414fee04082ab04fa405a9fcc5fd03c608929fbc0450129407602a80a501520e2480e53f589b60fa421e53f3a2e610a49f8c01127df005c44653eda7ba16142c085f727d70f8c99f52418cde49029e9c5c927a52b0e269869294fb0e1c8bf4a7194fa2b0c1a98a7094fb0d441a78a7c8aab044c2aa53e9825e0c7249cc93900e14f9e26084f0a683016c10f51c384324d0418a870523854f969a78037023a0c5a18dc37f06354f8e18a87050be94f861c293df87520f3a8f0c13523c14f7636085810b0a0fc499f53db89ba120a9ecc67121d14f5e27f84730975470e8e186faa7ab0e1489a53d38c9617d29e8c05b26f5473625091cca79f3fbc2b753cd8ad63a329e5c55b0aae4882808c05d20214f2630e8f96a78f00f4076818702d64e4c03853c5865240629e1c089058a03629e0c4c907be109a9dfc0ed035e05aa0fcc27504e207e4332524f8206275a873c1bf21cd49062e58666803726fc00d89dda77e277240ec589249d1fd640e87f4a2f70e449204543865240b20b9c6bf0d7a05cc8d1838322f5142e075850b0a85224626881e3112142060b29080a0df075c83780709ed7110c7b54fd58b223f524eec71d13b94efe38c89bf803626fa9bfcf090a7a3c3a00dc8a10035461e1c09186a4ff0e1c93f51b3808646ca8f5c2b123d54ca61c69328a35b19d48d649958ce22652823c37f26fd26b603089ac8a23020c28847ef80be411a25bc05f0fdd12d625b87030969494619192509123182c4488e30a77b) (ReplayFast.packedGroup 6 0x111c8a7873b108e0adc6da54b981c233bc0728daf1b3652846cf81f303ea00d40638c8525e610f22adcc850982130c2628dad1b5636c42ad93f4a943020415994a111054266155827d281e426413154b7889236ca7cfc4c51f3d52d62638daea967194c13c54b180ca038406c54afa0262202a56c07f0162000c6cc839d20de0d740c2817aa95703946d78d9b018e030c6d492052776113439d87450fc620646fa84ef0ad216cc2d88db0a95306cc1578846a94f368c03680e7216641540038d9d273e398c11f8d9ea94b112421490b5a16a01d2a51c081056a4172a4fd49f1b5e52862638db4a93f056467780bb097e054492c949da93236aa92cc31f190a45aca1184351b5217f437683ed00820ce492c8d9ea9373e9c6d6509b855a0acc6d1909b1b4152662688db4a92f0fa47c8479185361e42a4ac069190a41548598d9d007207a40208037053636a2a49d05d292306c4a44548f8676367aa46c24b1b394b568f285fd0c3a4b52a40c2ad2901522e1e181dca91305646cb5487807e459aa42c0130445520e1268da2a90309146cf547f84fa0b4aa3ed47d19de0eec1e18da328fe366403f888d03c6091c6ce547f81c20b0c7f48da100ca088404381c701b2477c18f8889010626bc6d684db049a189a7f4c0811fd151f6030947128fa4184040807f07760c7c6d091df1b314e7e02d8c85035a06d40d981b1035e36c46d38d971b3213642a78067010e040c2d891e70e1615e419b8fa9273d51f690187870f2a075c6cb818520c20c8c6d39471010201fc6d08d990206484aa38c847111a519639d80072165517604080831b4236b426a91f2a0c308a4444903500064182980c2bb0c161344110841d0496189c4d78da502b2366c6cb81b10652222200bc0171c6147ae24f93009f8b15ec7e2468b8c023e2c3cb87e10d16194c32a8dad23d63f12345c6990c020ab43455451838206e46d8857b1b3147ae8f5944d9b3250ae0d78d9aa3d715ec475cdb110db06d46cd485d8006003c4754073810613040394647a85647ac34f82b10bfe130c323886d0d21191e34f85ff088a217438d8646a85717fc158869f0986519a853cda305621a7c2618447285636cca2687f18fe21d0c85391eca89b17fca19c8410d2150ae1588447133e367c34f84c3047e367401f80710e861d143d9881928660b5a9f3c3c31b3517ae0af85eb27c7056467745eb839632142218447089236a46d78db30a9e13648a885b1003e00cc08281070e161b1c2f58415093e45b29efc54f1b614e7e14d8036a66b38c46d5531592621a5c34c8daf1b460b0c43b51aba3563efa1b5c36b071e3f4a971c38f013606aa970c129239d377e97092e29133377c44c52f38aa2152c363455b8aae156c805527fa47e0962932c5930965391e9328e47092636ba932c495091e36b2712ce25237d48be0288138a3eb015436586cd23e948b602c8138a3eb0f8ca2e51bf891e4f9a8cdc5390acd44ee0db8fb120761e1c0a1913b02d5438e83e84f0a12b04e4633502d80aa5142804c2b723e93fce3f684b714eb00542134a2d94ea28b41018af29f1f141c8cd856c9b0304240bd4ceb82ca3fca4eac03f205905a6079874b0e8e1d343b3876f0f0e40e484a81689397111c21f8d8092a700844a4c035082d24d609a8f8e926324c44e589488e6f1cdc1854931926a24c4675900921c6023c49a862f12a618ec4ea9165846a17243768624a1c7021c1be9314a01324d44988677010a49fa7c7c38d0b2206a2716c1270351272e49a86410c86272a4a4c93512a618f44a44d0b8cea342a714d0011209242e130890a9b9302140448e289217022c0428089010e02446ff8dc908ca05944854d0b8b1e10249d14ceb8e2e24d2498c71b0e2e24c265bc6791f1d24165b28905011d324e35f86c30c4524d69738c93196e497449a4cb7a5ce48b2649d2e7192648ba657c0910939324e6498c9f07a9324e1c3837d011d2dfe5bf838919260f52651c5c10a12467a0b1c62f0892459207cc4c901f105860b081630e51327e6498b7e993b342c7164c93874e31ae16e808e8193032c064808f0771301e317891697f706240ec4b838a6a105a5bfcb7f14fa023a5bfc089010e0df41bc4b658112021c1bf91be96b71b942e88622881b19d42064b2f8d761afc9f14ae3a396450425c4adf806a00cc18045f38cea17ca435c2112651195e284846510d6218c32b4ab38b1e102487191ac950f1b9497949d38066147c8b694070afd2516044808b2209231615280dd014d08362e7820d235918a62d390d2822b043c36688c5060a04541a78353128a274c5598a8715ca1b343658a8715c618f43668a8715a618a45704ab38e021b345ad93df15bd274e4a288c5022a0d4c1a78ab3196e231408a834f128a2acc4e9871715d5274e4a288c5022a0d3c0898ab328e21c041e783a5128a0b741c888c5060a04541a78ab30596043c37f81ab285602340af871714a6274c5964ab3821e2a1c54fc7190e2e2be24a2c70107aa231408a8353069e0c140878cb70e020f5436586b9128a4cd4a3e9009046a32c46548cad0d4238445c049458e322b1a08ac8c5060a043c37f86cb0e021b2436686fd0d9e2fec08a83d517062d940898b7f13f206ac5a783fb128a014c54f8cd9238a105c01a886711ae104254fc7010d920f545a784ed1715)))) (q (q (q (ReplayFast.packedGroup 6 0x36729f3c7ab1b5e053c9f38d9b073a367c03081ad05721d5c3c390c51b2e07346d885b328fb48040ee50c5873a367c9f381ad057243129f3c3a31b560e746cf80d5010601fc0588dad1b320fa40e281c71b2e369c1158539086918ae6cd87ab1b5e06b43158db10b6601d43a087450f0e2064a5749ad8e3e22020a7c5fd1b360e8c6d587ab1b5e0e746cf80d5086e10ec8e583e107d614e46d684b5010648140a78d97135a369c0e381cf1b32161c6d8856b171d0e8e3d58daf0746365c6cd84c3038a366403f81ad073a367c03081cb1b4e0ae44238811039a36c42d993e719de111c277848d0eae20fc06a85a30ad215ac6d690111c2601046d453e7874652222efc43f222d0e8e3d58daf09860e746cf81ad074614f46d881cf0392369c6cc91f105720cb403f87ee87471eac6d784c30746369c0e38d9913120e746cf82ad1b460e8c6d387ab1b5e366c2618e9319de0e746cf82471b3a369419485de87471eac6d78d9b09863a4c677839d1b3e0ae411586031b66092c6ce83a31b4946e61948da4a2ef010481f511b89a636d2848d22104f137f66d487d9893e13ea315c39d1b3e06b40e681cf1b2e18ac6d347b184f2122c1ae911a8d23472c6d6439d873a368c1208cef0d2236948bb947d1b4e36c43a087871b360efc8418daf0f57035406184fe873b0e746d24691839653021ced3e70f561d8c0d6839d0f5e1ec439f878728fa33bc6cd81dd0fb21a446d547d99b36035406191b91b4e1f646d885b329891f660e681c91b2e47c46fe4691848a36cc3d587fb298642442fe94c71b6a1f646cb81cd1b62134c1588690a12303540698239006a10da1cec2cb298653341ce8dab2996367412c861d1efe36841559090a99708fca65439da99a33bca3e873f00ba1eac3b194c3035a034c8dc8da7055e0b441ce823f247e36cc2fe91771b62133c82e801129490e7613d82af19de1eac3fd8fb9298606b40698d9d073a09f41928da11b2e07c47bf8273039a17f43298db1158636d2a66c245299753246d951b9835a072c0e381cf1b2e47c48dc8db08f571cec3d5947d19de09146d982411b4636946cd83c3299346346da54c781aa030c35094c589fe36ba8c6c2b1231951f6a3e8db327f708fc9fd547d81aa458c03a8da9089236ac8b58db50aa61f646cb439d877a0abca07839d04f609f4a3e54c3829a53066cb87d91b6951f66d0835d0f4d519611f8d9ca88b07243885177839a427c6cb4f3989a2134c2668dab1b62511c6d647d98fb23ce46cd47d9835a369c15e909f048a09046cd8db31b4636941e08699064a0b5c3ec87aa9e73071c0e78d991b6201fc79c8dcb89a609141208db31b46369415886990786372c3d982d69e73073c6d884d3038e366403f81ad01aa33bc8bb8f38a7f741546ce5395864a3692900c3bf1b49463634c82d6a13f04ec0ae4f399e72427c6d55177857a369c0e5815ca13f01fc4c490bb0a720104747d16b1b512b0642394648d1701ac49880d923e60b241618da11b3e368c04081e70ed21a2c7314a6f857612fc3484a378aee4804a22485f8396054a344c93105520394855887709aa36ac6da8dad0bfe0904677823b290e3672322c23b1b39126e261803f08a201c43a288190e86217c39d87fb0fd236d434b85ff23da13c4322909f07b2126c40288610d121a4415b917694571a5c34f8db30fbf090c6d147dd848209146d186471b65177e2ef87db8c1636d22efc1e31b3606c411387930bbe51f43e5c2bb1b691eb67d18db087470e8c6d780631b3606c426184231b3e0c941df85df0f5a1dac3b387df0f961e14a51835503ae0e8403f8757055e53021d0c1930eea1f348c283a08f5b366c0d88063204200343ab85f5857a36d22efcd9b03621e1c2db81dc88470c940f182b904461e4c8388fb120ba003481043a3864a366c1df81b10846367c0f182b90746088a211c0e3064a366c1df839103fa04ec2ef8da9048209146d183d30bea108c36181f5272a0c645158a6f04fa080c6d08ac9058a496c13945f5855e0c941df81fd036209ec14e87ad04b61ebc3d587b10ece1f1c7dc878720720d541ce918d03ad108e6d98325077e06c403185f508462b24560863f0c8221fc1ac87c90f61108e19283bf072206c409d8235084636843d3835d05ee3a3c1a387db0fba1b8c3e387b106b221fc31b8c551695108e031827d27f628dc2118a3c8beb07f492d85f51fa212ac6d084fb097e4fea2efc3251b360efc1c8813b29864e5412283f51b360efc1c881fd1b6617dc22085df169209041e954c384820f4c5608245088236caa60c2411b4544068808144a97f113ca19c43707c236a23b4c6011b690d2e6da869f098e17f415480d70a720d2c6cb805f037a08ac6cf82c51b4250cc90f422b837a017c196843120ba41ac8388013045510c6006800f0ed10d2e218834aa97b02040f38e62a9771a7c84e54b99b6a13442698dab294315346d85365836206cc8a7cd970676369a73fc33b02a604149b2488383ca0acc112455b81c233bc01f8d9b01ca36bc06281b12942367c44184c10986156c6d68dab04724fd418f85391cfe42ca441c0e119de03946d78d9b2942367c0d8803f0102031c0628c85229e36aca5c8239063e42cc441873b056a1d8c6d38145066a0cf429c935ca29f366c0708cef0362020402e80e51b5e) (ReplayFast.packedGroup 6 0x17aa00bc4191b3e005c6d081e7097e18846d380610206366403f8107027602ec074814f0e5a36ac26f84db1b62161c6d68db5037615ac32a87590eb62234346877321be407c4018601203211b46d991b50c9e2a8444a8c3a8e5b1cb46d784191b3e005c6d08db503ce12fc0818d99017638c430587971fd21fcc0dd8ac31b620f7c26e8dac8e5b005c6d084bf0832367c0818d990176135c26c8dab1b6a36c430581bb1fd1005e0818d99285612fc20c8d9f00c2040c6cc807f01761d6482e901f20b636d439684db09aa36ac6d7860b002e2b0e43993e28e5b040c6cc807f017612fc20c8d9f00c21d5c81d8db520ba416c3108da701d200c46d6868d04f20d746e78db109be36ac30583df085205242f5468d9b5a36d425f807f017601843ad880320ba416c3ac88410ca6234c236856b1b62137c26c8dab1b5e182c1ef868d085213a4234446d897e00cc00f846d08d60f6c24684151b51121624584850b161602310cdb5020636640dc84191b3e018403f80bb0e5a396c82e905b0c4214e42a98dab0c164fbc21646218206366403f80bb037210646cf80611cb61d644208033226636c4310860b087236aa310c0bb1586194c31051338832367c0818d9900fe06e472d8033226640c66d5860b1f3f49146d24e5b820a040c26984d1099a36c46d58dad1f8e4fd2396c6e50e5918860818d9903720e4420c8d9f020a02ec01886208e5b17f46da81031b3206e41c884191b3e041c08280bb0062321436385d10c4318846d08fe90d130414081803309a6131c2688db11b5e36ac7e38f908c4309e472d82728833052420c461f89a21f7467790a7088e090c39685ff1b65106608381050062321411c84191b5617d630f86210d8d106601882391b6a040c6cc80bb083a1a243778cef0bea06ec6d884dd09b236b46d78419214d27561ae94b28beb1bbc6778db509a2018c2fe807f0be91bbe6da84d100c6107403f904d048a366c6d18da51b6606bc1e187590f664632344cdb5004a00ac0a780d90d1233bc3ee80e31b5d1a2601882391b6a134403185fd0206366403f80bb285617d6396903f089200fc89c40bb817636d21cecdaf01c633bc2248074851b367403a823f296d02ee1ce8dab1f3e02ec1588da3051a36b41ef8241048633bc6d985ff294910666d58239047617f482682431b3a33bca438db2851b0ac46d1839d051a3e7c1548031083208e41218b5a88330a3415b8da10cc60ac46d182bd1b4e3e7c642831f05f60cec19e86c71b2e042c6cc823b048236744ea8cee873b36d415e8da700560aa4012814f083236b426d80d9051a3e7c019801f0062321415b82b1073a36846d186630bea08e431082df04e249ec73f815c8beb10646d684db051a0adc6d086631f3e321417d833d0dde08d49ae44199f3e02dc0748419063e17d46d3833b0d12365c6da82b7056236846d192111b3a0904677803f20624082860c0250056038c8604689875e106622d828d1f3e0aa4019801f004a00ac018814f190a08e42e891610c3a18846da88d30cda19c43398db3057a0ac41388da71b460bf498a8877047609043638daf1b3a33bc7c08451007e389420c8da8851b3e7c15480e9004a00ac0a78db5057a0adc1588da71b42368c8d38fd106e20d741468d991b3a090c16f82411b6603646778689007e36bc228849b00e236ac39d84df09b61dbc6d88dcf1b593e7e3e58d9e94df1c3435d866483eb29bc64281f303ea4bca537c0350871220e0da8f9e8dd7180415d82250f2e1f8453745598baa17f401a8031029e321496a8d9702a6156421986eb24423ea4805924b1b4236746cf824d19de51f444152d58bfa4b541178d9ea5ab48040f0802d029e0aec96a8081010636846d682bf03d6136c6ce94b119de5226112947da06a4f9e39d9054a5ab0aec26381e1111948060d88d9aa3e3017c030948f1b2d44e66ce911b847e36ca1d0c7410f921cec7dc81bd077e44e41d08354a1f7090c6d950d1898e0af482e50c58c1610a283fc9311b65413612682410c4d18ae26c80e309fd12de25b8426874743ec1d18db321a209346d183e91b5a020c6d784c11b36524496a948c874743ec1f48dad07c236a401784df1b3601940a790d11b5e12d472384c108964794a4885fd0746038485594b10ea2367c1548fe91b410e8e6d78da30d422e621cec14f05520ac4a588da2829f06b41ce8d9f0f5636bc0a78d9b074636c40e681cf0392365c6d38d9923e20ae4196807f0fde138c31543a38f5636bc6cd85b3098a0e746cf8061035a0e8c6cb81cb038a369c6cc82b900fe1d5c3c3947c87471eac6d784c51b360e8c6d5839d1b3e035483f81c71b4e0ae419690c50bfa10ec8e585391b5a020c826507f9b4a0e746cf907f19de446c1568da3048e36740f18d990f5636bc6cd85b3098a0e8c6d581ad01aa0ca4884876b0eda407c42182270bfa10ec8e585391b5a15ac2d0511b9b3201fc8f887ab1b5e13141ce8d9f035a46e43f7507f829e1eac6d783a31b560e746cf80d5089a36a47cb916b21fa17f429c85531b6236d46cb911b057608ac4c48da7038e36620a7c7ab1b5e053c2608dad098a36c41d194471b5518ae900907e829f1eac6d7814f1b3618ac67793e71b4e072c6cb81cf1b6216cc0e391f11b320e746cf8da50652442483f876b0786407c6d1824728e6)) (q (ReplayFast.packedGroup 6 0x17e219ec0e509fd0ad602e8f7f247e36846ce8081056a41020a5c3bd231904ee839814b027636820a5c4cd0fbe07c4164808300120b2c0a5823f1efe0cec8f88d97108e06dc6cc921306e247741b582790ce60a9a0a5c7e90106053c64285fd0c3a185c30d8dab00c60f7c21688470a7239fc9008d968277195409d87de828f40346cc413b84ca519205dc44923d900960a780692786368439d87fb126242ac6d18db50d321334804401787820772004c1471b56526400b8d97240200240128db4801300246cf813b063e0cf46d381471b561f6c0048d9f0296366400b8d9700be02ec0188fe9111a36840f1837123ba477c6ce921104f60eec80b8da2867b005c6cb80091b3e0cb409dcdb50012367c0a38dab0176182c4448025828e36ac0048d9f0c1604ec6d8814b1b3200cc0408083135e36846d684dd0af6122c3318f1e801304ec6d88009058a36846da80810176005c6cb805f0592369c0de875b1006009406b80e9029e1fb429c85b0804b052c6cc81471b5615a42bd887d1b5900266da8009004a051c6d580171b2e0cf46778e931b350026012800919de36d419ec1470fba36aa004c1471b56005c6cb8539004a02ec0748031067a4804004433d827636c40a58d99029e020c6d684dd0af616c2004c05f0fde1d6c85d831f0fe6002411c85fd10e5009609d8db1029636640a38dab002e365c02f80bb00660094015814f1b5e13646cd80d90362038c677833d0a7216c42b4857b1b5a020c1ef8753108e42ec3fe873b008200fc233839d1b523674246879d1b650cf609d8db1029636640a38dab002e365c05d80e90fda1d5404184431b5a36a42bd8f928277165c09d833d063e00c420c8d9f059226c411c433d8832367c09d82c9002e365c0df81471b5614f40a58d990216042405d80e900623214873876d0fe641ac0408083002236846d6842d06e217f48d382390cc60cf4363413b9b4e051c6d580e9002e365c09d90e70eda1fcc3b384191b3e06fc29e814b1b32042402f80bb006241aca5180111b4210b416285fd04721ba41a344318bfa379220cc0171b2e06fc0a38dab0a7a02ec1b0c7db22e64fc4216414b9b6a005c6cb814b1b3e46e420c414b8862005c6cb814b05920d846d3414b9b6a01fc00b8d97036e02ec02f815f029610c43ab8fb1028e36ac0748031029e08e418f82fb0c3e41ac873810d1b5e14e46d88521090b13642d84431828e52720a5c15f002e365c0db807f028e36ac02f80bb1b6a052c37784d1047e33bc42393e71b3910660a38dab09a2005c6cb807f036e03a405d87ee86c306dc03f805f017603a43ab8fb1027640820a5d39d1926188c360810c828f051c0a5813b1b4d052e00b8d9700be0d84642814b0832367c2188d99036e02ec03f861d1b6636d42fe814f262a143a236c4d71b5d10c6084810b0be9106600b8d972372051a1b0c033297236d47c894b4829700cc21b80171b2e02ec07484bf09be136c6d88dad037e020c3f680330a7210e20a3c14709be36c400b8d97097e06fc07480bb09b636b404187ee828f005c6cb80bb0066053c21a84370a7217f40a58daf028e33bc8608d9b036208cc8808d9e828f00cc21a851d0a7210dc00b8d9701d215346d881bf028e3ec42fe80171b2e02ec64292031b3e17d40848db51b32134c4c4414b806610d4a508033086e17f421a851d0a72005c6cb80bb01d232140df84c520d601fc2188d991b3e04242fa413b802e4e546cb40179b6a005c09d8da3057e0b046d08d9f02961e3c1b085fd1f150d860a5878f002e04ec6d182c11b3e0afc6d081e7266a005c09d8da302060b0c08280d7006610f47e387148297040c6cc80170276368c1618da7057e36841b082c11b3e079c20c80d7017603a401990630ee2099c0b686530caa15a42458dac8277052c6d5813b1b3e005c06b80330466154c21e414b8276367c0a58cef00ba040c6cc80170592369c1628da106c2106403f80bb09a21d643d9846d0782366a236c79b231a44e20a5c1031b32005c09d8d9f0592369c1628da106c2369c6cd83c10f3608f46ce413b8832005c06b81031b3201fc05d8033027636c4269814b19de11b46d584850bfa10da242cfe91b420b1c7cf8da688db182c4c893011b39052e20c80610206366403f80bb0eb2407c0a58dab158238c20a5c01701ae00cc0a5843482773ce40308419002e040c6cc807f020e041405d80330eb2407c09d8da70832040c6cc807f002e035c01990310aba10d209dc0d7018a0b1c6d081e71c6204ec6d544198206513209dc14f190a1a2c2ae8db31f5e10f200bcd9b1b6a1a240818d99035e04ec2368dad1b6a005c20c8d9f00c201fc05d80e9006600c43ab8759207621047f486931b42194c3d8413b827636ac2368dad0bfa154c9fa413b88da36b46da80170c42369c20c8d9f00c2040c6cc807f020e02ec019860b09a2366c0d787590276210424286530d2511b66da86211b4e10646cf80610206366403f80bb01d200c4266846d1b56182c6cd81af0eae1d6409d8fe9207621046d88da11b9e2754349446d9b6a053c00b86211b4e10646cf8061020636640838105017600cc642846d087a17f437286c70c2a36cc98a942b0a2111b66da84cd0832367c03081031b3201fc08280bb0a723f1c6d881bb0ad61d5c41f85a4827701fc44493f3063e) (ReplayFast.packedGroup 6 0x366a065c08100ba00fc13e81e500e21cec3a190730f66099413183a305a20e5433f884680d302ec1628da11b6a00e40068cef03ea36cc34c80691b3a41a41d186530caa1ebc6d6873f23d6458c6d44069807202ec0fa8db3004a003467782c91b4e36d411991cb1b4a36ac0a584490f661fc2012c1e9001a33bc05d82c51b4236d406b80cb00d200246d68655004a458c6d4805b006e0f841f38dab0cda11242ff823317a107d605d82c51b420b246d38db5007207d46d5861d239608dc6d641f581760b146d080810592369c6da82a900720034677805d09a207d42118dad23d60f8c24f8f930ca6490420a945100b61d646ce879f04c9108e05d82c91b4e0b146d08db5007208de1658655047e36941de904883eb02ec1648da7058a36841548039001a33bc6d48041088604ee0068cef047e01c46d28d9d0e860ef413e8f76817701a40a781f51b5e413c6d6813b017636aa09dc1f51b5e01a40a784d701b200bc4988db30c3a450205dc1f51b5e1eb401c800d19de02ec2248db31b6a21b4158800d19de01748b7873b27f502ee26480830072003467780bb1b6636d4158813b202200fca32413b801a33bc0e08da7027642b205dc3df001a33bc6da90b5017507d603480390596053c0fa8db31262036411b855b0aba36aa11bc00d19de36cc01c8009029e108c6d584df09b610cc6da8db11b5a08d41178153046e143a211c55d007107d60fa8dab083300e4165800d19de429c6da43a3855651fa0fac039001a33bc02e861d047e47946ce8db1007e13146da81f5056208e428891cb1b5a020c81f4237837e365a01cc0391b45019e22380748073019c01c8db3001a33bc12482431b3a367c01f8db524ae39320ddc44700e1019e0338d9f037608dc7ca8dae846f003467780391b6609246ce803f1b4a019c6cf85fd046e12fc26f84db1b6236b46da82bb047a36a41f084390aa6365c0df8794857f154c6cb423d89c211347238e2507b601c433e873b0fc611a211bc00d19de00e46d982491b3a00fc0338d9f1b4a17f40a78f971b521134038873b206a49446d382c300e506ee3ed8daa80e701ac06c802f086d019e87d8039801a33bc49880390bfa019c6cf841900e6187c6d5407385820034677846708d9019e3b4803980720034033815c807336d4498862f001a33bc0a781bb0072367c31380730ea203646d082c301023e2c6d39071206a1cec03a800d19de113c6d490fd1e7245146d84039837636d4498814f215600e46d5823d0c8900e616089310012053c43b84df085e36bc6d882bf00723eac11b8558857f003467782c11262053c43b8daf08a21a5c0388745103222046cd41bb92620034677814f0376367c20c82c10476367411e8dab10ee119c6d7423d801a33bc01f91671b5a135424d8dae837736d40068cef029e0aec03987511b423e2c81a873b037636ac26882248377003467794bf001a33bc0388041286501ce15d8931001a33bc0a780d7097e08946d5887709be136c6d78db11b5a1a5c22880730dd606ec0e081e71b32369c6d083712422078c6ce422588921c9a032ce7f1b4d00360328da30482367c3e58db5001a36cc498814f00ca368c11294b1097e09046cf8061048e36746cd86011c9a41c4a498db31b3e180404189af1b5a136c313422580ca368c1208d9f001a36cc6cd82a905860afc6da8da71b4218040d98f391fd101960068db31262366c032814f0bea36bc071842309ae03641548db5044a08f46cf8da500c218041e185eb074646346d887af0f66134c83891710eb108960068db31b6a1a6449880650bea36bc071814f0846135c06c82a90596366c6ce82251b3e4f0c16482331b4a0f4c6d0829d078617ac040827d20d222bc80a8685147908960068db30d320aa46cd860103c608947e0907104fa1ebc6d0887f058e369a30fc5ff1b69108e6d5800d1b6636d42ff869905621344a3384228beb366c6d283c302b2365c0d8861f0bea36aa30fc00d1b66366c30f81dd0f121ecca64461f9b3616cc1d18db08beb00346d9855d8c8e36d2211cd9b0aba0b5a006cd9b02b2365c02f81b1084636bc12682450496368c6cf8d9d1b4a52041e1832920561e4c838901f1f621e1c3d7902129160b5c00684e50eb1108ea418db502b2365c6cd80e30c5636c4269824b1b3a06c402f8065029e52041228d9f1b4a0ca4815842320e2369ca2e905c8bd752446cd45a5898610fc86b455d878636922adcda30d42136c6da8dad0ab607a40f88d9d23fa36822adc4db1b5a020c26f8db11b6a1a8425f8009047214442878cef1b3636946e583c31b2e02f4a02892c8a1f11442874511837e07048a7450f80ba020c15884bf29764044902803907c23eaa233d1e51b62321411d8d9d007e119c26d8db51b5a090c6d984510d2e01c4712873b1b521d8c1f084390a72154c2a585511b2e402c0df8239063e0512233c419048641fa20cc14f21560e8611d8d9d007e366c0728daf00120e847bf82431b4242cc6d98db50ab61d142288a2b1b2e206444091511b610e8687d80e51b5e366c6d29365063e0174004814f08a201d439d873f1f720e846cb833b1b4e0efca5690d11b690e860728daf08a208ec6ce80750e761d8c6cd8da5063e00fc2ad90391b4236641d081f11b4e0b7c8ee439d83c242646d041f383e60ce411c43478b96))) (q (q (ReplayFast.packedGroup 6 0x6040e4857e8a2335f42488d7a8a1f107c73444db807601140238d4c89370fb421a446d85924462206c031006a4cc4206841688cf016488544338c9a245a218c113200510ae02a910a884712f42c5848b0969106637287108817132c8fc41bb8376130c4c943d19c3a4f0207cc08301f10f36130931c8203040494843bd8cb244bc1b243a38ce64a721d0c0fd02f90e7e02880a6873b0fb421c4395a65e0e521a5ca8d153501960328c550696190431d8c52869731541a58c5a872b4bfc55743618ce227121a5c5dd18aa3f5a1a0c035248609da19dc371119d0ce68cb85f6863f0ff42f0431b881648aa162c38506390afe17782b582560c62159c38f03490abe1c5821122690a361c282ef27aa41dc1e6427d83924d82133c1c920190996365894c84c717442e58650847b245c9698243079908de1598fe8846703947d1422b85d2080c1b482611366062c18542258226236c29741f18b16079e36793ae82cf0e348c94151a4b64fb20a7d1490341052e86c815c828f19042f4413b8976032e06f80a481830e0c366914a817719e446b40b98cee08549e940af9c9206246dc406987120f42033c4a1238e008c9594065979238449058bda807301549bd402588e600363389160800f001c034400985e20c6a003c00700ca367a003c025028e00e43f48007001203946d780250a7200346778447085636d2032c009001a33bc11d8d9d007e001c0068cef00120e842fe80e51b5e009429c91ff028d00e639d8007001203946d78025001a33bc2a980671b55002601281471b4600246cf80250a724f7c15684cf10da0d82004c025028e003467780090e7641541464009804a05446d18539001236c401c82b11b6900e60068cef1b4641cc00380c5029e00e46d380650bfa49fc11f8f7f04720e746ce4065899e1fa40068cef00ba10b4008886d108d00e626787e9000e03140068cef00ba07044238431056900260049150804b001c06080bf001a33bc004814f190a054c18f949f004a36ac01c8da300ca367c19d83410672369c6d282af077a525439d87410e863ee43e487b306b20b4416b80af1b3a07a43c88da9129618dc88d40af84f60ef4157831f000e031413e8da103e209c41ae839e80cb00946d587db0072368c156800d19de00946d58009029e054ca4f831f000e252c1149061044a36a481a80af1b661ceca538d9a807300946d58009029e054ca4f831f000e003467780e51b5e111c01c8da70676367c03a873b206a1f6c3034039800e366c0d980251b56003467780e51b5e111c004814f02a60c7c02e8da5077e01d439d873f1b6a3ee4a5690d0804b00240a7800d19de054ca4f8007018e45ac01280e72956526a012c009029e054c00380c7018200346778c8501ca49646d18f912846426c15785d30dda01946cf4007817236ac09d800709be23aa003c0b91b5600946cf813b000e365c0de8da7029e01ac8f98da102ce1cec81a93c51b49001e0a580cb1b5e02ec05c8dab007200946cf82ad001a33bc004814f02a60c7c0b3873b206a088c11480070bfa4fd48708dad1b5208f46da41678296032c6d780b91b56003467793bb1d1d052e09d80b91b56052c6cb81bf2941052e05c81478aa636aa09dc0cb1b5e02ec05c8dab007200946cf82ad001a33bc09d8da900821134808885d010617f4348413b817236ac1f0813b1b4202240658daf017236ac0358039029e051c21b91f301b210d41a58da6828f02e46d584db1b5a020c0a384390bfa052a0a3c039004a367c156800d19de017405d80b91b56136c6d680830eb61f840658daf1b6a1a7c80a827b01ae04ec6d08c850d1e194c2a58551288504ee0658daf017602e46d58039004a367c156800d19de01747f4921f0bfa21048e58dad1b6a195487f40cb817236ac0068cef028e17f47cc8da90082032c44987fe819702e46d584d7028e17f421b83d7019636b46da814f00d608ac09d91f31b42195405d90b108d1051e0658dad1b6a02e46d584d7029e01ac115813b23e6368432a80251b3e079c05d8039055a00247c5878f20c61ff4133835d09f61234235856902ce051a115c0cb1b5a020c0a58039004a367c15680cb1b5a020c0068cef00ba02ec05c8dab0bfa3e648bb8da8829702ec01c80251b3e0ab40068cef00ba51c209dc14b1b4d032e05c8dab239617f401280b91b5600e40658da70176367c1568fa70a7208ac15f40cb817236ac1f484d7017601ac01c80251b3e053c8f98da11f22472c2fe94bd0aa6511c6cb81bf1b6102ee03480b91b5600240a7949f222902e6004814f019602e403480bb0a72527c0a940cb8012053c065813b063e08cc6cb81530a9e23aa119d201019507d626a87d8827700946cf84191b5e1f6c0068cef00720ab40658727088636a489b8d9d273e366a065c0251b3e1f6c01c82ad001a33bc004814f00d202ec29c8153063e418205dc0cb0992133c6d680bb1b61032e01c80251b3e0ab41b040bb883236bc26c800d19de02ec2218dfc817700e40128d9f055a0034677899f1b6901a66cb800d213d009601c82cb001a33bc6da80691b5e00948538daa804b01a46d780bb0592369c1628da10552035c01c800d19de00949e48da90082113409d4025817636d401c80691b5e0b246d382c51b420aa40068cef1b66114406582331b3a472c012414b8366) (ReplayFast.packedGroup 6 0x16644198d2d1056488a0e1c38b058a085c4b186c50fe6367405683d70ac215940fe82f505ca0e1480088bd1ff210bc2f1836715fe27344e78c4517e6308c5348bcf1442024400381c307ea14dc2c48181186e14240b285990e6a22d46e641c38122139c24e8809101e1fdc3d4845908a60a2c144803d22221084155825f0e7e28f40b0859f0736074c09f81c286cf258c36287f3058a0e2c6ce85650ac207f41c290010d4a0d9c5088a5517662f946758c1e8d4b28c457d8add13d633ac56c4367917a0e2c2b282c512c61b143f98d9d005207f41c28a3513de1afc1e785eb072229dc9d386a506ce2f9c50a8a5b186633ae1fc809109ce26321b3c36702ca241e4838a1c86cf14240c7836693df159445e896305ca28d41c28bc714020f3c2f5839114ee4e9c3528bbd0b321f0e2848cea8d4b16a440e45e38d4a14cc2f18851101a1f0c56c86dd17651f0e4f786dd142229545f287c3183d27be5188afb15ba27ac3e1c09109ce0fe424e453395fe1b74611442f8ac20e14800842f0e324c1a217c96300521afc1c28a35085e17ac9d484dd0e1910be4b186c500521b0c51a838513de1f0c29983f3085e27c62f593a88f870b144b186c50fe60e2c36686bf0d8627bc2b283850f861c2433d89f116b527be4b186c50d7e1b0c4f7853307e6362e8f2870c93df3fe44b186c507161fcc6ce856105ea0b942a585850e2e1c646218bc5189230c44448bed0a1227ba59dc84b1b263dac7ba4b27870a0f5251ac385025e38a24f8c23f192d22561638894920f1c7451348bd92c6159417a86c5025e0b147fc88bd0a6e50b4915858903020e2c10c8217015a241c59d8b23164e27c451a83f901223744003484ba0ae212c6c548bd825e0e2c45e49118e3a2cf2483c7191b3522f609782c500b6366c7fc88bd12c60bd46cb89111b3e00dc8da89069b3f15947fc84070e322cea488c12f058a016c1fa8d9b1ff222f44b1856503fa0bd43628d970e3228d4488803716461fcc6ce8b2713e2139c0488c93131936761c2812f200216442b08647834a06ac8f386469b373fe42b28d99966e1c5c59a4d9785e6258a2a3c5970a8d344633a84090b1e43d2677ccef0316062471c4cef800e061c6f34c93967a18fc5914bcb979631649508c62817b131c05e4c858e020f5262ac7a9050930ee0d0802720192fee20b84130cea3bfa5e4c71717a52e2e5b98b7d0b322daa199c52f02260cca5c1cb83169a1c5c5a74b838e361c7c5ed44b79c363dc42498f5e80233fcc00884b696ab01f40418dd4958715dc26e937295831c646214ab789821244277907d012d222e427888b1fe12aae7c085368a431b1c287c5210a3e00da20fc41f0a1e36fc24a8e7285ab0f0416a44f5898e1a7c27a4aa5870e0f52550d255245a17e24fac9f70e3a27d23f0c7e12726444254ad4371a5206c46884a8d870209bc82943458f4e406c1a24a79807e389a53bc1c706de3602539d0050ded29c631992ec947f11fc2c286c10cd921de0d081ab0b1a4df2067cd8110ee033c2c5883f269d0e2e1c58211063928f604082ab20b928ee1d3806894571afc361862492ef044c28283fd12ed27be4f785bd204527be31a85bd1d01275603c824e93a70e3c1c389f90e3e289a4e5c49b0c5927160b290070b6a4cca4cfc1c902fd264e1c389918ac64a5a4c7c71f1669262637383e1112610da3c6cf8920a21e324a7c033004604e24a6c1650a0e0d9e9e783668427016c82c4207840e084c01b49499f9648b246dc8db1fed0e4e1c98366925b36047ef817a91d72ca44f7811314f1235e9ff887c915f29c454a8b59069a2b72199c3330615225635f86b90d8a4242449c5ad0e19222638c8717183921fe082885e90fb152c2c2487782120602439c71d17e921b62b0843509be26c421c4859823e04b401b4149829221623b6c1af17f51ac62e886b08c8b19143b6485d835e4f1a425c445139520fe23a89d290070204a1a47ff898e42e2389c0d30e251fee264898e8bbf130c2ef41f18cf207c23f9c58f147d1fc62e8943a83df07bca0047ef807601c23f6c4d523991f860c393be8fbf19bc89147dd80fa500a0c1c1c503051f6e32791c28fb318fc5aa47cb8dc2491a389c3ab0e2505e62d581788f870f841f585368f63412c9bb47ad94e628ec552427d8af609f23cfc0571ffd1e762b091c48f3706dca0d47978fe61d1485947958ece41c4a429152812709fc049478980aa0f8c251841487970f2c3844773929e3d1a393c5bd0c661c9a18fc5bd255e18c4946831e8edb009c33c8de08ed32aac38e8ab68ebb0e242f547278e4e3f323acc72724d91d5e11683488eab1ba497b82f7075e4a22396c67923290ce610583388e4f466441047158cee0e1c16e92b88ddf1a147bf83748a5f044c29746ed9292087a1a9c5e30f861a321a8c353150a2ae41a88a7686a71bb4566835316111bb61a6834f17151bae2d4870c8d63458433686730f4d17562e885d504f11ab602c8b828d232b7c1f6468d85d20c2a345c64f122d1a261278685859208e233fc71d148d191e7f2815c851b0ea414646458ce237821a3c66f068d18862d3861f8a324692303c20310961edc35685e28beb1d745d483f917bd17ae17083d48ba7130c749455d836207622adc5bd0db21ac22acc2e91fc515461c283ce80d701ac9b4454b82f6)) (q (ReplayFast.packedGroup 6 0xc429141c384da1b1436086bd0d6e0d7c230845d0d6218b44d883ed0aae070a230cb5b0fe23e6c358435f9846517c13686c106be1c0c332845d8d7a2b0c386435f84da019432884610a0610441b583fd1d522e0c22e8bdb17a60d7c36985bd1eb651a41d482ed15ad11764e98ea907361c5c4288bbd104605942968b451402043c0d2426d86c649845c8836304da1c9c5d48ba3174a24ec58a8b9f0dbe1bfc381871f1682117441893230cd2226c92e8391282216b4569880d173a0bb43eb85090ab52036334866504b61b0c87b93b515151c9e1b18a7b07fa1c9c5dd8bd3244e208442792e712c11c9e5d58363169229ea349c71f0e3a2d1a22ec01b0e0e27c21b1c36307e3074c5ed43638e3a1c5c5e3426d84da116c1b186c90dbe4c8c24183f10d8e0b94930845d171e2e645c68b93172a141c2de871f167e226c92e859715a24b942b6450d8406044c1a9445da646120c01180350d92022c22e8b9f162a2ea45d18ba50b7a1824286869312ee2d02349c71f175114365228ba30e121c7c5a08389236227ec0568a8b043e02440b2850c8c131b2433983a303ce1c241c7860888bb116c22e8bb717762ee4540839b10a220344378bb48c13264c349445d88b6141c53d83fd08ba2f4c2de8985244e1b6c4108ad7109e301c4b0445d87fa489c410884f10160e6c5348bc086c7308c1368f9b06c611742e88f9b1e3e2d6c12182350dca26c433387050e1e0f54236445d8ba23c7c5ad8243046a1e9c37289b10e1e2a94236436384da3e6c5f3945f08ba194403284110a0e18245908bdb17a62f342fa86d30b7a3aa4795836328d11826283845d0ca20194208836b07fa3aa47b18f2b0e4e0d8c30489d38e2e2f52304c5bd28d218247b7472787fa2c74330c13307351176331866128be194403284110a0e11745ed8bd3179a17d439385bd0da6336c5d8946905ca4aaa22ec65100ca10441b583fd19b63aa47b18f6f08ba1e9c78c860b163a05945a2870888bb0ff466d8b0b02ca274c384426d84da11745a78b9197321c745c84b4f969e2eb65dd8bab8e3a2ed25a7c8b914f62d245a5cba90e3a2e825a4c6df07fa2d245e992271042213c96389609693489c410884f07361c745e04b4382662582541c01b13e129ee5e689f38e3a2efa4bbc01b0e0a27c2349c977176e2e7c5dd8bad150214143494977969230dc28383fd0d262c845e989ff15222ec417486d912ed1a4e5d98b430c622a0c38f82e914f511761368c23117210445f380650ca20daca2f86530a0e0ff479589f31d523d9c22e846106c619b47b785bb0bae0adca348f3b1ec61824349940c88c32c8c38c8b1884db09b4418846096871c7c5a54a838b7a51a438f86d916851186611826d15062f9c9d9841100ca19441b5945f0f4e194c1fe8f5b1ece27cc78c845d08c20ae43878f6f0dce478c7b1860b218a1a4e96e869286bf2c845ed8bd306be1b4ca354b458e2e1c7c5008389169d2c2e38b8b229507308c5d58c230ce645844e9865100ca1044541836a93a7274c1c7871713fd2a0ea2f867307fa336c384426d84b60e441368a830d921b7ca0886730746079c8b0870913262c2c5cc871f167d2c2e5858bbb0e3e2d12585cb49161630de5d4871f16812c2e2838b0b0e3e2c845e98a9117621b642de82e912ed2c2e5858a7b1696450c5a14b49979a2a1e38f8b48950709b41638c23186e09c40fb8a8715062f9a543ca870dfa4582541c2c704e2176420880650ca2199437e94170e162a0a61bcc23175719cc5d5838722c22f9c208945f0ca201941b583fd1d5205945908bb38e3e2c2a5d5c67317664c22136c2c704da1bf433994170dca1b7c7ce870b1756308e5cd871717312eae5d58be797762f9638b8bbc975701942088a8393e62a0c5d58bcf8e2e2ea25d5c3fd06d527ce7b68f670ad63aa21b5cbcf0e2e2f32136c2c703f209b45d586c907461c241b589f30e3e27fa5d5cbab17671ad43324bab84da3edc384836b13a61c6c4f94b7b815a2594028853695ff02b44b28053068d2b761c188de95b3080c4874a8397562a0c5e74a6997a621bc5ca4a5b8036433252ac11d147f006c5bd4a35803608244dd85d70a4128c61d492308673006c19c4a15803649dc8d1826b0a1d048600d8131024127be2e886730cda1e9c95445118a2233f24f5c4431e2d277625883ca939b00fc8ae49bf87b20ffa4b1c38907a9059e09a81670d8a50b245ecd3d1ada16cc6b548b588863b423acc3fb0b7a1d62145c09105151a962ca87088bc716248dd45338986109a22cc6772891110641086310b7a4662217c1b503b1108609a838d285a1b1418b439b8b7a18c42f0422b9092214c3e687a90f7e08aa131c6c706e6505a0e1c6e504c626c487c862c8053258c1628a3505ea159401489bb13ba26fa014c1c30052097e38b8ac10c82074e38c8bc48053070c1c2856512c61b143f982c50716367401481fd03a60d9c1cd863f17ea0fe412f439b8ac215944f78bb286cf2f1c31f8c5084bf15942738a6d144e024424e880f0f520a2c16583d483a722f41c58565058a258c36287f31b3a070c014856103fa0e148008a3515fe31145f98c2314d22f3c510853309ce02440e9849d100a203c7f587a921020a2461b825b04c20f3c2c48c590bd629dc51f93a683a728841fa84410a6e162461b85092102) (ReplayFast.packedGroup 6 0xfdc21845f38be60fd42188a1a929318bc99b8eff07ea19d44a48965168e0b9c962811314352d1e51789e915b6024408980069503190438c8a80968b0fdc5f84b43a53e2ac25a0c1cd0e212c5e36585ed162d2cfe06382e296432c8470783a90de21c6c38b933b17052c8e3788566880b10142f94b2184be18bc8b246258b92189258fc4090be52c7628b88e28bf724c431785f70bf61b042e685cf0e06216429b4b1b85ba258a471c21b041600da211c42311c602920a6c14d06852c5e29886c6962b3f6c9934b0b87124a520fcc1f90cd12bc62f1940910392b5e289858915ab21f407e858495a71b3428986c695230fd47e643b5876a036209bc137152110ae259842b09712b460e780d8958319040994aab8e323122552c71914352436486907a9523048c01b4a8b85c20f4a17dc2fb2741291637483af148a1d52543c71715811cde28281130e6d0afe10b82be95032efc3218c4294f712043324a7185da29261308a4894d316fc3e887d3109a1e9443285e71366124c32e4a618d9a3f52524c4650a12059494d85709387270c2b84133826615941b1490d82ca2432014c12f0051291e424886126c5291651a92f8940320c40e7930507710b7e16c82df01b127fe2d680d893f727ec4ff8491091e381a4ffcf41092a382a288c5111e6a123c24a8d0093f738347a684931e8527ce1d480c910dd224e373889293971b0436289ca9277071c0d2446185c224ea099c133262611824f8c0dd0155006e00d8aaa93df006c9d4452180361482287c01b0a1d1e7e00d879e840f006c1034859803621620a4c01b0291103600d840c8203006c08049d3803629824ddc01b209d00e600d80388f23006c3c8498180364f424bdc01b232d25ce00d90b69277006c85e48db8036508245cc01b2735228600d932c90df006c9d3480d80364eda3a8c01b27c91ce600d937a8e6b006c9a7472f803625ca393c01b268d1bce00d89ba85fb006c17e46eb80364c62358c01b0ea119fe00d91f28c5b006c7ec4621803642fa06cc01b01b100de00d80368767006c7c0437785e20dfc1d983772341146e2eb851a86bf0d7c335456d85e24ed2286ca5b2311125e2de898482672d2c099862d0b160d8c36f849708c215b4358867f179a27fc524862117ae16fc295862f0dd6143454846eb8b1615b45248bd704c20e149f083cf15ae0e44176856306ca1c9c5d8462188f2188433886eb22c22ec474f86f317a6141454883f50b7a1b649a9467f82660d8c31684610d62125c295862f13e61c7433f46f38ce211e42c5930f0a0119fe2c5856d148e27f43798bc30cfe16fc1c2850d151d1bce23c867122c23a7c5e08a8f0b7a1432358c13306c618b4230858b0ada125c1c4855b0de62f345248bd70a560f3c31783a90ac62b5c5d882ed0a0a1b743588af115211c9e28286dd21c91bce1b181330c5a162c230856d0ab60e2424b89f30e3a19fe5238bc30b7e09841e7839107522b5417683bd0cfa19fa358c5bf0a0a1b743979329109207f41ee466184060d4a316cb4b06c604cc33085a714f614ac3178b9107fa18b45d892af1042213c4b0926117a518b61fe871d0c5a2084427839b0cff49845e0466191360d8a304c609176118b695786098e3a2eba24bc497164115b633c929c8a930e447df452384f20b1c387428d8ba24e92099cb4b08c20d8c099828d17762c845e685070a4629242b1925d176214ac5e28ad70b321b74317854915222bc45eb855b13fe05944a681130e6a0c9446d455b8712164c9ec454996422eec1c283cf07220eb44a6855b13fd148e3648387196e27fc5e2856317620f3c2cc83910752253456b428d88c20d8c0998523092e0a3492e8bab13e619842b682ed0c121524089871d1fee291c31688248cc3141c295862f0ac60e242c9923127b20ea4304856d0cfe1c745d78b67178518b610192be8c131c74547428d82660d8c23084970dbe0e1414683cf075a156c5d583cf072215b42a488a11299156e1c2855a8adb1c7456a455b8b26254409391ef0349152638e89fc8a47117423044978e3a2c6222ec38708b90dae1b583dc88c31a4c5a687211789117616e83d487db513c5ed43a38e2e074a1b5cc5510a50d7e22e86c682672e440998bac83871414976413394f604cc0e18b4b04db11941fe8507244e206c7f588a10ad9070e53d81c302662e9c5cb926117ae19845e841339846517c0e181330dca09b41b583fd07462eec5eb8bdb0a0e16fc38d8b4d06be1bcc5a8898503fa0b941748fc315210e8e5f281c306d60e8c31e944e87470ff41d184650d52260434d849687471c5c5ec435f831e1ce2136cb1f16362c5c5908b230a0e18f49ab413386d60ff40998bbb17ae2f6c5e9850714e1070e5c88b4b175a29ec1fe81c304da057c283922710363fac450856e84db070c13685d10dca1c3438781cf119e4df48f780330d8e4f6c37e866484db308ca2f806506d604cc1fe8bbb16862f4a099c9d307fa0e6c0998be4838709b435b86bd0d821b140e1845d06be226c8b086b1276622e44f786731fa60fb49e584df0f950d7e5c8826d08ba1b041af87030cc90d7e0e1826d08ba2d3c1d18ba3174a16f4304835e8747070c136850307460ff42308b49177225ec1cd44618746070c5a48bba87472f34543826d038611745a783a306bf20c444d8fd30a92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356c6ab843f1ab112a618b833702b90d6e1ad92390ee511ee25782a288df11bc22684471e2911be4f58f1a85b333f4681843f19fd00263ed80090265058e0b18b3a819f0ca469d40af889a110c7374009801214ac1c285eb058a1f6c93086f908ba033c057867b164e09247e191350d8a1b0c1798905079e43a43a88a770b2a0b642b9847b11b50b6652a8586819f0e142f58fa3113502be16283850bd6117405284b50116083c23789ee80130eec057830306b61f143e387c90ec61e143a0852b070a002412683d480131f6c20884ab0b1612a431787db058a105c017803508220b641c285eb014a49847fe86cf0df20a6c00482ef019e23b2255c7db070a10444fe84ab21d127f63ed82c5082e0f8c1c285eb08220b64052862f07ca00cc017803524c23ff436786f90536002417780cf10fa23b6559831d02ae0f3c1c8868511da43c482a8ded088e37aa476c3f507762a54574908d11da16d44fe4ae99a2634ec8848d2895670e1480749fd95d22bc44764773a1e24444003406b80d627f2098c77302623a0c6b5431b8a6a100c18d4a419ea63d3432a8f24940f078c520946093fb35bc7a884471e9127b638e8c1893cf1b0c1f94137826e0c5a4d5d1e311351a061fd92b5135502be05785668aa3139c5fa40af870a02bc9ea900f122d08ce6248c1d084a2f12098cee5087e359a057c385015e055c1e78337062d02be295862f26264984057813113fa28644f38a07141a286c4f685c10cfa1b641768505084a42ba098c52b0c5e1f6c099871d15d102be36f870d0dbe4c4c9308ab311da1f6c8f2852b26260e1409982c5120a11742f583cf203602944f781310fba12fc99183d50aa20934124823328723b9c05781b103ba1e143c0873f108e1a0482a8d7091db2be46248c1d178a2cd460282ed0b8214140c788ec95671f6c44d9313070a04cc1e7813115652bc65788c0915fa2ce44a68c3495e31aa44248feb15e230549744af197f22ca48408bfc95670e142f58fa3058a11740528ab30aa216dc1194ab395663b12574ca1f141e4bac5044ab39d4206247064551870a154455983d48467056c1ea8d3d04663c9c76290fd157b113475f4ab3a08e0c74098906511312a0e54187db24c218bc2b1838507aa09247e1913505ca2acc5828c2918ba315c60786dd0b7a0fec282946895671c7460d8c03188e1d646204aa587f64d649364a8397861c745eb4a8198c61c746274a55a3ca0fca245d2b5073508365598d0b0812163c33a938d254a014c00d820d014a031c06f848b1f9d269e28989a707c6161251ccd0b156646b408f812d12f5285633b86cb11bd27fe20485e293e7238c9e9431b86360c5a4d3c51326de20724c9c9930e1102ee4d38739017506ee1ec81ba931328e45b18b5f079a2c3236ac67527a516be2d789fe85830b0411c41678432059a18dc6c5063505d617886d4805700ac0ba48a7874e27ca41fc8a714291cbe4c48ffc881b00b420643ef89ba0fba014c3850051059e397893502cd17362c5883e880b1734202489580fe2d5243fc36d11290cde19b887e8fe714543f9416180fe0582520c2ad286103e603180f8947f03cc89d4169837205a20ddc44703751036010840c946f06d489843ef87de28da2fdc45119c1076e0da81da84ef192c13b40298bf600a24e5c64b266d1cbe49a872e8adb1af44e542d9a76a15b410882dd219222541e942a5854e0a9416c827893ef035457845178d8a145c28a86f306311c6e1c2871a8b5b16b45414949871a4ce2450c4ff09691f8673080368e37224c541400985e21b3c8858467042e002218dc2f3026e0c6c39a420f8e6a083a37ad1570b5a21ba10ec14b0b2608720a5c38902951bae1c89230843b0e249cb85eb0151083e3a88031147d059e09a8167285a08741074295852a476a36ac37f14aa411a162c21702560b12319cc430c663122369c71715491aae26c870c839b0b9c55e41cb839a072c38842698ad61f820bac3810066007c45086eb04d205d406c4647a4fe095a1d1c6d3074518ee0e783ce826329dc0e391cf062d0486098821704120482098c38d228e0c74098873482430e340908735062d18de35585e687471b5436b8ae883a7044c9624069874601a45e4863703a50e8e034863b0c862aaa107c20f076501a603483a284ef172458f4069950202e4378929726262a040348277070a17ee10c93e884ef18bc54080690b922c7c3218b2104be1c645318a1b15f231345f68b3526360244130834f04ee086c9c080ad1bed09de372862f0b922c7c36685fb1dfe25943828df7079e14c4a08425f8b220e242b081290c8d058e0b18f031af2112c6c3406ba6be35ac2248f4680d3097c05c8069179e01a43218719180901a638b81d300d2097c10c806b0c5e097c0348643266e3bfc33a93310e361bd4520932916ae2e1c4b289f701223eb413b8b1104c237da498c219265101ae12f8069043218bc99b83850b9224c418a831d165e0164035862280d301a492945f387220f3a034c3a30c8601a4218c719155901a6218864304be2c8431787190dea17cc0fe802715f2298c6268b3525a209843dd87b50f4a1f3414290f705960e4403445f38dca1b2c99b8eff0e0619d41c4802727fa2fec9d68055035510c63218719155a18bc590825f0c861bd438c85c9129207f42f98a1b17da) (ReplayFast.packedGroup 6 0xd7c3518489026614ac317800906320c7436282f50e0e21f422d86bd0386106e2fa871d13d5070e90c841b12d22d8c0e18b6a88371c7c390841b16691af649a871f0e42310a2f3c1fd1bbe1f042f3885123a2208c7e6946e84a72e3c055835f0d4612241c582528913144c2c484890bc51a8e10c91b7063a1b1435f86c305ea1c1438385f910fa4fac386435f815600241c58b8f058a27e2172c0770e690b16500889a81570d7c05590010e0a46bc162852b047e1a8a162c0ab07160b1417285668d47082415f86e905f629ea1afc0ab07160b1417291af057e02b4374800906860dec29589ab049610440998421122a27d21adc4110266194403287510e723914754818b1c2d0b96177835e815714dc35e88c10a5626ac20880ab05ca01dc1258319063a1b1436182f305ea1c1c56283f3006d0b9646089ab09ee1af429b8411026600241c5813102ba22d43c891e725960b6621083c713e902ae46086bd026614dc208852b09ee18bc4d586df0ca60e2c5c7800906060d0c44b80ab05ca07f4104824904962d7c0988421116a28144a38d650d460f0c1ad879905b1251e27684e914050b961c5800911821b7c44b80ab06861af40998537082214ac317831905ca245449a89691716251a4b4c71d16ba2da43ac8b78926b2ddc38e8b80922b104438f8721160a290c50d47918716002418c82f305ea1e42485c38b00120c6418e86bf0d860bcc3828685112e2e1c12748c18d7a14dc1c58b8f04a704cc3a884110ca201941298e451c2e1ce40c68ece8e7328945088a0b0eb2288235ec5370fb6159a29bc00926150d7e1c586cf06320c5c10482170e0a1c1c35e8b5f06be1b042eb84150a6d1af635e86bb0a6e4ffc39c8664915b276c4568915118225a448589a487870f0c1df8d65227a24d24fcc9f90e3e2e5a4a3c9471676290a44bc0c3018e225a502ca13141228149ad8a1e94873744a0f80068f831f041fe91d08bcf179c90385bd18bd1a16342870e93f3290c4fc8acf16b22db45898b7514e22e225cbcc6317ea2c246158a6d144e30f45388b3c84a74b2c4f88733015602b412980c5004208e25cad01b0e1d2e4e1dc870e96bf3f4c3874b2783522d7a0b3c1670ca1120e33386690bae120a1a1c17f038e5112065d2a500a2032c05284b3018e4a3a162c219235e2c9c02c8fad025e0474998834305891e465ab864687e7143c1f9434194b60d0401b43438f4e3f4c9c28791068529ee55e808914b629ec01b45738ae61c324eac9d501b11e460aa824e8a2f145c00d94271fb61e42522cfad06fe2d9417786cf14892d8606584b2931326245b04b918ce21b940068fa705192e3e004925286f7002494b40d3a5de034c1d0437586f60dd41d048b5a1b63c8c22688b481a7034c139837586ea071c1bd4b8d81ae08e246bc58f2195122624488d68f231b3c3c88318970f4e1c1714995a21626542084b8393ae152a4a3ca23143e28244a38a0e8bd317a49038fc90c7e3172233c4670bd1265620b86bb068114064ca80cb0a012d3e383870527ae12f24fbc935087610e406b80c7006a2d3a244c48927d627dc937464782a6057214ac29501523f943234b67a70a093a5afc2f503562d2c0d280a90186403259dc5f51675191e062864693cf1b144f34b2784320d1a23bc5d706830d0423b4ab39fca06aa462c131164e11ba1f9c48107e5079e33993b50d86079c53d8594853f231414f475196ce2e0c6054467a40e2f2a160c217242d095612c82c104a90c56233831d062a04ac3618b5e88cf085c10c82090d9e2acc5ad86c30d76175c18b84670e361d425c1c3f707f62fca5b3c3f907f62f825a3cf79168d2d7e5598b5b8ce219925abc0d301862d3a5aac0d316a219443234b3f81ae2cfa5a5c2f10e6a0d045a5435586aa34f25a8c0d301860b8a5a7c2e325bd2cbe21d9379165d2d366028f8f18612d2e361873508ef11dc8924b498e3a30ca5a2c29d054e19cc848441b980a3134531826108352cee5a28c08960b310c1fd8c0495ef3c5c73583291e8527ae1fc83fb17b924165708af30d022bda450cafd160a1a04572471b810a022c05f80cd114100269f089050e360022150c46f026202bc19482a113d527f676d84471da524d649a8b3b088611347ae49359eb235cc2238f56884332744be84431ba2001c21081891c5512a68e588d2884338d42218e36870b00cc20b4009801212a41c289fd063900260938008863724d418d8420895312a40044b4797b62e6c2758bc68953049c2544b3b9aea10fc6bb400980520022597cfa70cd92c365868d54964f0ca4057cd1b015e429468e41378e6a04da588c58f09752ace0458477041d1806339929288fb11f430086031e9511f678485ff1e2500260048b26858b0d1c39c910480132acc16e82c505c23eb47e182f3270a4f5448287350d8600241c2847d0cd92ace2b38ab30a5511f623e89ee961b3c242238f0c95e33e9c4694abd8cce19a40458a5a9507016420b44a9870a12a41e749eb865227aa1aacabd1d890a8615083550f921d048788dfb089a3802255cedf1be20a0477e42d785ae422c85940098ace0024295446f88de12aa004c0091506159a574c7170e32313252ac619093527f612383d493d70d5415087c51a32428469545218d9e2d94178852080132c8c004856691db29b438e8a648957)) (q (ReplayFast.packedGroup 6 0x17048cf86af12ca1cbc7044181910e201c44280090e322ba454f8aad14c630c423292c307ea272c2b08c49194622220a8c5130b120cc42e4864b0dca272c0a88ad3080e103c53b810905fa2e0c20c4101a4a6002436585cb068e070c0c093311f96083c37385a702024c0c180420fa4a6165433786cb136a083a14ac5a72501070e59181818302494c337942906fa234c23f834724b6192c9208535055e070c0188294855f093403c88a707a50606929818105434c4c1074181868e1b2c3378d0d00120604138c7190e2e2a7c1a78aac8303494c1be834724822bfc389827100620604369853511310a7e43890f0852b05748ac9151103908b66068bf9084a2ea2107c3472662083a111c29f073e031413c42198c5e496c034421797c202445284211837e1ec2107d24111a609c406b8e12841b2c5c2f1420981864c5a0fdc71717d907c652383dc83572d645c4846516e906a62d788da82ef1c645314175a442148a0b3c3ab276504ee12d813788b64412097c6e50ce604bc8b041358dca19cc8b089b10e1e13741d685b0825f15cc7db412b98961c74630412792222cda091c12315da1b6458141238db61b74613412193fe0832073c87317dd032e389920e80130024930837a81571a64142400986f6158c1bd80cb208e043c3ed80090a5604cc31780ab1ff20a84823810f0e3e1af43908c050d023132055c0cb16ca02ac92181748197032c45d80cb024e00241bd86cf0156032c2c9838d21961f6c65b831b026626ac0d4831d062e04840fe86c5058a11d44f3916d07ea057c35e85e9109221443e688611046039c4c4926d023b2da438e8b6a81cf039c9368721136d039e38f8ae507262ca2065c12306f604ac15786e305de0d143ed80ab0d9e14ac0738537057e04740ab8349045a08fc89a87050e0e48d406585cd006d039e1bd852b0dc60bbc15787db01561b3c80091af0e0a1c1c1048217246a145c88580e7025d04ae091837b0fb602ac00486df11360b142e687230b5216ac09b81f1026a1ab4095820f0e0a2e4c0628fa3084504de1bd87db0d9e082410b850f0bb61cd4363413586f602ac00482c50e46173418c82e50f21048e0558123055e11dc1bd86e305de19c43ed86cf0a5614dc15f8315132a1c1c9d1812f235e04740ab8757068104be11f82fb0de5048e055837b0012048c0f882c4824702ac367812311ae0c52091c0ab0ce21c1c91a81230d860c441878b4b0cca01dc23c890a82470dec2b286df0fb602ac3678123042e0ad2091c9950246140444b4123814a2d3a080c5192555032e88580cb006e039e6e1813b0855032e01a822d019607ea069c5ab02ee4bea057c15310be2d02055c0ab015e0bc44a840af815621ac05588bb06f6158c1bd87db01560e3436780af0cf6237c36f852b112e4ca409382c10152092c9cb40af815e158c1bd40af815621ac05588bb0156254417986c30d7e0e3416081272652034c05784110ace2cbc295824b01ce163444b80a9272d039e17986c3024e0e347168b2707e62032069c931015502be2b280ab1292085c1088591026a47841c68167052a06aa055c0af0c520bd405780ab208e043c17893b51f5a085c10c820916ca0dec29586df135618bc11f824b082204cc29084f702ea04740ab85d7148a04ba057c0ab1f5a08245b29047042e02bc08082f1276a0dfc06983750d9e146c95581370cbe1a92057c0ab208e3eb4104821705e24ed41bf80d301ce048c10c8b8f06061d54295837713561bbc12584110266444c1d084f7118a11bc057813106ae22d43e287c903621d8c81a8741204240e400280132166088c15d8d3682470bc45b286cf02460ecc52d86df0d8d039e17a80ab1f5a0bc49da904706fe4b2c10c8b8f00121d5408e841101ce05f40ad8b5485eb3fe405542d98d0a093a129c091131902ae00489910155079e3908c04825f2314482871d114102ae055837b02b626ac3ed8133025e104427b88b50012079c295862f021e094c150c935243225a43408b6284a713dc20883c70261079e055811d025e04ac12993b50ce60bcc6e481e7006d094e055811d0256094c29586df02ae0b6415082ef069208b411f91350e0a29ea150c009015604bc12987db135614ac27b81330822056c45a82d902ae18bc36f9441023a04ac367830305ea1a1415088c5062628d447088f711de2374472831f11e50a860988b5703861a148e7824f05420efc8fb89f685eb1044057813100121b3c17985d90d8e140c1e3893512d22b345b185f5170a0cac190849685b3094c29580ab02ae1b7c08e812b05b20bbc1a487a7047e44d43828abc85b3094c00482c484a702ac097856681cf039c09941c39efe2d9a073c75100ca194470b87391d52062476740ab971e0024367838b0156070c17786e9057e46bc8db80ad01ce12242f3852b1356092c11f84f70e1e04cc88582fb02620edc0bd82d91169039e05581c305de1ba415f91af041240043838253068607f41c580ad236e2e3c00486cf02660e74885835b0a5618bc124824b09ee04c407388b5084227d450289470785094e8db838b171e15944568516838702ac004838b06be1a8c24482530a5626ac3178133082213dc0e181fd0492092c09886bd083617a4424885110c2208c17a89891f9a25a45b542f58e3e1c841e282331e6d070e12980ab0716) (ReplayFast.packedGroup 6 0x90c8b782bb19f113f60eb87830e920254886848d09221444140933123ba35820efc18509fa349c68f8d211a3a020c2228d250492090c68a8d1703c60aec718860b111a1e3c3c98a950e921e1c0ca81df19e2139c9fb44fd830a165422384fd007e415403792370e7a06bc27387491c9602540ca8dbc8b2b39e473784491cee09241218e591cbe41540f190291c6113f622384511cae0924738447d80de112401f8efa846b075c3c2873f08a2415477c4155a462073c27e862080e701cc2308a2b010e2dfc0aa8234883b10742ca824d0482091c23e8ef11e2222447aa45959ae217fc3058d6f048635522a8c54f0aa115ce26f85378a6e11822a8c1532226007c10e45498d2e13c229bc3890c7506861c4808b09ba18ec230415582aa44fc0aa81a089fb021c066862d09f914b623089d487db0fc438b852107d90fbe1c483ee87e314841f845239ff641ea290d2690265145e32786fa8a1f09846dd907a8a030ebc38744cf8c161344731449780c6020c264905c891317f450344738b2612e493280a1082d09d6013827483d707ac004821e8867080c8904431892a3e842d2442b8982123c854436f86de0c02211d015213a09ec2468fe488430dbc8f7435583c63b2415d83550bfa52221aacec500ba47948e58ec71d861314041842106aa3ff42a98e4f20aa06fc81e435581063b14262803f00da3afc1aa93bb091e29e4808873b0b361f8c6fa442185763b2220dc7630fd214f42678a7523810e1600f83848833031488e440f858620c2202d47328ae1e3a1fcc031003e087a1f9cf09099e3c3a1f7c6cb03450f1e6778e8719de375c71743c38812159a1dfc6c9196d0ede1db85cf163d0ede20288591a21086e51c80b8803710242c78a39261a086c00d924310b1079e0f3925d252d0ece020806e83cf1a2c0f3925d0d79068e2c981a2874b310c2748bbe8737057c2a44393a57624ba11ec2f7074a0df411e438d8e0a0f521c5c5bd0cc10dfe1fd839a86c30fec1b042a584060a921bbc2030e6d0d4e2de835286430e2419041e7a4ba079a1b0c4250db2063c73e41e786ee0d840f386930e3e1c741fd8b5c83cf17740f383fb02650dde1b08377252d0dee1018aa486ef1b8c2ee86fb0866158c099862f06ee1c7c38e8b7916d20bbc5ae437783ce0ddc4b0885110463f3460e872116d50dde5c287211891079e0f38b6286eb3c5c75390a31e510d963c987c906b10d8692e930a86bf2d1c628855117b50d6e17b83af230d0d5e2c78b61162108d611a92ce80af015c10f434f88c20f4a1a4c47303f105361db814c868f013c20b4345808a443a18fc0090387070c18f43438e16137c91e8622855f29842c98389025248c449d82ae863b4c4c047831c865f16a49d5431d8ce2164c1c4931321960f3c1ea8f8d05860eb418e832f02362d6c2398972863b19c47c6831d0c590c7e138831e86734a8c806432d9f521e7c1808dc2863f04041c483cf02020cb4366831f0c8a29841d682af8b260e2409482af034a12c49c7922a8657164c33c838924ea497c7c680a311e2506407e832b065f0d849be432d865a0eb4378832f062e224c2b3432f92c60402196d23102010cae93a870e86430494919431f9fe2221c98f86070e2e0c7c22e8a4a863f1c5c7f888870c0e04048de8b1b0202097c5274101801209c4080431d8ce251e218dc31707a504069298101038719040a3c5dd02650406004814702021b342c78ea303864c7c38b8719153e2fac531410188ba04020e1c45d02024c7c57481470b1e1b3433889b50386080c38c831c82030c6c18f8717149e04044f2431f8c0e221c7f8431b8bba1c5c7f88a99110e266c09941478bba00240a381fb8e3207ea152c22b07b9051e5608271028d073617481cc830343ac9a04147826606040fe83f91116051a111c223054908861fe852c8303494c05c8a8708ba002405c81810e3218f459080690c5e18cc5568a6315f21b943f882030dae0d3c17392c904421c3c19787b483031c64004831b262649740c0831d8e2e2cd4699827114e5060610181808637002498f4319874e4eca18bc2e105b6327c06c42bf8bba0afa18acae915010c462c489a685cb008417242b9865a0ae2187c6c107dd0bf600490dc85eb080c53442ef8c7e1d62172c02d06710b160898ebc85730ae43ca42c18e3a2ac215fc3f902650ad61588eea817302e492941a19fca0682111c05104450abe2c88b0a85434c9c55042338d961c2210cc15b156502e692e80b8841f0e2446f4177809e093a05cc0b9001209c205cca9f01721b2c0bb867724a6083c2c88fb6841f08cc107821924a605dc33b87150e2609e4998930c846702e40bb925305ba28ea10cc1770cee02e4a2486f1252e05dc1a38601238a234a107c0b9041e05de10c8009046602e4929931f0e2e0b9c01386d702ee1bdc38c8ae9110e2cd43e782610dd60d92119c6f1252e19bc05c86cb0712237c53082a08353224c0d4420f871e28520e1c71702ed060638b8a628203044c35392850ded02e692981010cee4a4c38a80b905ba456c7bf824e82030404004821902a31c5c2188a9f069e3fc444386d30f6e0d3c37885552531040638b81010e322fb2080c009043204041388ff082031b4c44387b7110a002438b8101030216240a886290e322ba454f8271155a298c62482330122))) (q (q (ReplayFast.packedGroup 6 0x16cc279422781263c3426381a321fa511c7838f0b089a020c2478d5501c2036c0ac8eb31e0237c472e81df0562017c0d890448347024c7868b0d1e12038406d8063098610fc2228f011be23acc7838f1100fa068c3a48f13056208663a981ef836207ae0ac8e5c8347013c0ef848d09223c2c1f181a3082614d471e41df9f12092c76f41a3834646cc2f78ede8127024c78941a783d63bf20d0c18503123a3407e921a82e3055c72e409381c6355406f8df1007606840d3895d00e2069c78484d102e23c3c0728f010562038c6aa805d01be37c403e8eb30e76024c42381af1d19069e0b88f0f03423c1c0728f010562038c6aa805d01be37c401d8eb30a9a3e9c78584cd09263bbc746809321e105c60728f010562038c6aa80df1be200ec03e81711d65025e3f78d5481271cf43a4873b03423c1c0728f010562038c6aa805d01be37c401d807d1d66069ca5488471e0a06c472e8103012e124c785857b249e060c0c2809303a30dc477e4097812e025413f818524263bf20d3c0e501c6037c6f88eb303423c1c0d3873d0e92031c05f8cb509a213347848f0b07d237047e2857b091a272410491cb1f6a38f42ab87f10c2a4c9c3cf41a78e861ecc39e87490e7e3c041588d5500ba3b7c8d98f89218e0a0c71e8493030a06241688f0b1d1a074407e915513ae134c78741a183423c2426880e51e020ac40718d5501be37c401d807d034e42ec75980df01ca038c0618cb5036a06cc0d781b11e1e3c147468e5d090a479c2ba8579220e055c1d7915927124b8c0f7824e834f3acc0d381b503623c3c2a78e5c834f068478484d101ca3c0415880e31aaa037c6f8803b00fa42ea0d1c4150d5a12344e48e3c8343039478082b101c6355406f8df1007601f475990fd1e1e05c626981b5217505566488708829f1b24322413ba4c2300209bc215026e50bc3658677027650fc35d86fb252d04ee1c382dd027504de22e81368283483455c413b8e1212bc15341378c9e4a5a098d3b10f6a3fac3e6917502764612086c25b026e15c2085c5ef082101de26c8ad080e71b04361810c80d714c420b40258102447a009c1e71686316a002c2e105b60fb40aa8005004a0924121824d00264dc47568d3d06aa3aca009c389079e073c0f38b7f0ae6009412682430492001416e855100263b546a08eb71d5e394c15d8329226d004e012824d05ba0e241e781cf03ce15440ae812907da0b6c170815516fe15cca3b8005116a090c124818500d6111c72a8edd1d623aec1948013007e182c2468593080a40746f3406b804a093416e8389079e073c0f3855102ba04a45bf83ed05b60b840aa857328ee001445a8243049206146a38d391a76004c0f18e31091a164c3c783cb0e9212c49fb8cf4804b01cc16d82e107da0554002806b0ae6009403b8449088a350a03bced108a23502039c2db05c20fb40aa800500d615cc4fe80251a8901ae0f38b7e800b0014012c2db05c201dc1268025048e0b740d0904d00d60354039810b02624c4c06a8593201a233c197413187120b6c16e81a100ee09341238025209a01ac06a82e100e6042c2c98031006604247c281310dfa19d43388141079d04c616d82dd034201dc1268247004a413403580d505c20554039810b0066164c1c4823314c211ca085c15b071208647f287030dfe16442ba9399079e10840988031006605c408581f90283176c38586c6826321dc61d83710cd101ce1c4815b029d01ae29b815b11f10096120824d05b60b841c482dd09be48c40e78072800b0b8416e9231000a137c4534013802600740178412800b28c400283ed05b60b840aa806b026248c40e7838905ba00245bf855102ba51dc08d81290026164c0d183cb0d5a12c401a81a706de3e7414d40138712104432785ad0acd001691881cf05ba079c2a89231039e079c5bf8461097e0b8416d83ed02aa06840c282dd077605740ef81b100264574002803f007601040a08329004a089c2288343046a08ec78e43438492090c77042279c36337c7af819f203900962238449004a08ec1248f20804b111c23e82431dc5004e1dd81a107da0b6c17081552462079c5bf81cf08c212fc0ae81df0252049408d80131b2a361c6c78083004a35441138d5b0486058c206825513a60d0a113c1b103c60aec305888c804b361c6ca81e7047609246ad8d930c4e180c19482bb160208a4321836480270eec0d083ed05b60b840aa923103ce2dfc0e78461097e05740ef81b1287206140eb87850f021d9c838802508de111400984fd0476090c6a940138652051481084250026089a27ecd4904923572237cd8d1b0a353c8b782bb04763562012c3bb030a06841f682db05c2055491881e716fe073c23084bf02ba077c0d881d70f0204a4a1c82dd03fa11bc6c68d8522de0aec15b8d591abe090c7bf8fd102c6496c012841088df0eec0c281a107da0b6c17081552462079c5bf81cf08c212fc0ae81df0362075c3c187490f0a1d9c3c08129024a043ca1c82dd088a11bc2ca84fd0b35165600280452042341c194859488df11142d7843f05ba0b84054819f0b4a020c42383cb0962212c6c18243057611ba2d7d4771901169663d89dd1af5166e1f68597030a50642c6859b012a13a427384911699166e6798d07221216561218cf889fb06140eb8781032a13f46808d071a12) (ReplayFast.packedGroup 6 0x3aca005c01100161b142b480170b02162c3838703103a161c74680f3030a02fc75981871c7a03fc0289441245e0c4c178873505e61204111401781e606140498f0d00223c3c262800b0186042453b817b1e0a0dcc0e08efd002e37c406d80dd1aaa3c0475988030b660f043c381dc802f002c079818514ee3c1408480c302f60dcc77e80111e1e07040498f0d098a005c78080e11aaa017405b94a2802f002c079818514ee3c140088f0f0382024c7868eb30b66011c00b40f381e63aca0d0c495124220a2079c0111e1e06d40498f0d0b660764023c0111e1e06d40498f0d0b6613143c080399076168a008c00b0346024c78680111d66077c01c8f07044e35549dc80410e761cf43b78749008e3a340d0882920de03cc6f841a1802208240d08df11d66011c74681871c7a014400580ff00723c1c11382830346024c6aa93b90e761f8c0fb8f0d017e15a46fa8f0b07d21cd4436922e808f00e478381a30126089c6aa93b90e761f8c0fb800b1e1a030c084817d13ae011a0d0c0391e0e068c04982271aaa4ee439d87e303ee3acc0058f0d018606240d08e8d1e1604240be85691be9089e75980db1be208d40c6822683ef00e478381a301263c340c281f704c63a340c280391e0e002c0088eb303be068c0498f0d1aaa4ee402091290e7641bc6f8876f01e7037478083c104123c142b4833702d603cc72e4263830a00e4783800b00223acc0ef86c30d7e1b140d180931e1a031465a832f1aaa01749dc91290e7e37c406e82830136027478082631b823bf478584c114790cbe0c2823580723c1c0d180931e1a07de07080db1e0237c424a8355105100e601c80791aa9077e0d981b11e0a0cdc72e41a1831a06820ddc85d1d1900e675981bb1cba06c4036805d0016024c78690fd1e12130c19780dd1e0208d439f8a3d1dfa07dc0ef808300fe3c2c74681090071077e0368eb321fa3c2419780dd1e0201740dd8e5d0362024c78684c3046a1cfc11941bb80da017475980110016068c0498f0d01860cdc08281531e0a0be40ab8e3d007a43f40388f090e76130c19780dd00723c0478580832951011e2b48df51e1500460dd80110a9a3c22008c0111e0e036c6f8804701263c3424a85390bbe1fac3fe874903bd06ee29c80111e0e024c7868d550a9a3c2402081ba8023024c7868011098643f47844235834601d2008c53901263c342a6854f1cba00446aa83431d65004678481a301c23c0475981b1046a00421a1c54d06863c220d0c1a11c79077e06d8df11d66272471e80c3012a077c0c281890ad20dbe1d08e8c8017002c0498f0d01c23c040d18f130d3e0fc20a3c14708010d563a788190ffe3c4a113c15b1c79002e00582d1044e3c24759832f9be235540498f0d0986068c05b8785102a0cbc783835509de1db4246849106cb3a34a0a8f0a86ab024c2db8f0c83bf030c4e480950ff6077a197c4c3092a25e2168c2d1065d0d0e29c854f0ba63972197c1a307e10b4606e8f0101260b44786428381ba3c0406d8d5501263c3478481a3008201c439d87450e7e206414182d18d3e3c4a141c0931e1a1fa42ef85391d66037478084c300c6068c8df8f0b04fa3a3403f81af0467381478942278016031c65a8227046637c406d80dd04ad08ce65a80c70016089c78890fd1e0e068c0498f0d092a08cc78080e11aaa0a0c789823b898e1522119c00b01263c3465a80c7044e3c440d186a107e1089e2a68a5523c5002e0498f0d1e1e002c04bc5b31d65002e787800b1e12025c6f880931e1a13140d18f13044e3c040708d5504663c2c248828309dd08ce78982271e0203846aa8eb300c6068c0498f0d046608ec4408283816e205211dc2271e023acc0da80e11aaa024c78684c50346031c34184311e0e02dc40a883d09de168c24685691c2502de0d180b684673554759807d01263c340d18a370e761fba113c07d00c6024c78681a305621a7c4418eb2812f3c3c06e8f0101263c340d182331d66036c6aa80931e1a068c141823a8017002c1688f0f0016025c6aa80e1048102de39f87ee812f025c78580b701263c3426281a3018e0cbc39d874510762064277848d092a3e6c1138f06865f068c3f7409781263c3426281a3065e205439f82351e02037407080971be10cbe0d180931e1a13bc24882d19be20a0e06e8241846a3c02005c0931e1a3c3c0d1800b1be2036c06e8f010466355475980931e1a068c11dc05d102a204439f8a37000601c2119c4f51e25002e0498f0d1e1e13140d180c700fa002c72e805f037e211c3ad8811108613bc246849509223c1c7858f9b044f15a42d0853922d5002e759807d01263c3478784c503460314113853904661f8c51b805d0002002c6aa80e11e023e9c7858491156e11a413d828304fe194c76f91831df908ce0d180931e1a031c40884ef092a45ac78342279e1e06d403e80931e1a13140d18233108e4dac408856909de123424882268467068c2a9893c83bf38f40d08f0a8347024c78680c70346077c78884510896355478380e101b645ac87e8f011be23acc29c85531e1e1a842d981b51cba017c119823585623c4a119c0931e1a131403e873126d612342488569044f3e6c78541df8346031c789822703be3c1c7cb86190e19077e1138f0f01263c34263844d1aaa038406d8f011be23acc34f849503be)) (q (ReplayFast.packedGroup 6 0x11e04b8d5500863c34023845104923c42023c097008e3552021c043012f004471e81a10029010e02190971aa9010e0b88d55002238f400a80eb1cba03b474681c503463c34021808d000212ac35890b30e7a1d248fd8f0b012e13740c440159e1a004471e8043022e355400a8f0b211e47ea00ac1171aaa068c00a8fa7161a011e7598f0d034616dc023411783460fd478680111c7a013c75981591cba046478484c3022e3c2c1f181bf002a05a20dfc1b10086440c813848d22bd05a60458f0d0b663c3c26e827d1d1a05a40dbc4e709d60fc20b4c05f002238f40218001012a3bbc0b482a915a23c1208bc4c300be010c03e849107be02544b8874b0e8e1d843b3872b0fc6045c9de82eb08d214ec29f85c7130904660d18eb302b239740d88f0d002238f487e81191e1e3e9c2d98f0b0922440a0d1cf0d1e0e44a44148d550e9a1e1c0ac8eb31cba16dc2ae41a181d607aa08cc0111c7a010c2a685531e1e39740cf80eb0eca1d248128829012a0464783848d0a4a013c876419f802238f429c855328ea397204bc001012e07d458641719aaa3b7c7798f00802b025c00a8f0d02db127c079401582da35542b0801482db05b4784853902e239742a781899e1e3acc0088e3d031a16cc02341718ba63aca00ad1c51be205b41f18f09098614e40278413091a004471e81591d6639744e481b1002a1d1a0b6c3e309c214e40088e3d161a013c3ce8561082637c47598159091a272472e874b0ece4ef204bd4471e1e3e9c000816d1f3615a404b81f51e19025e29c80111c7a13142a98e5d012e08420b6cfa70a7212342518df102da154c72e416d802238f40df93770eca1d244e48eb2828b004471e818d1cba06c40a2848d1392440c3a6878721e5051672e812902870004877934526fd04a60d880111c7a063400093bd0eca1d9c3a48785139212349a2927d1e1d03d60088e3d094203846f8874b0e9a1d2403e87670f0e04a474680f502b2525c72e8539277904a60088e3d031a06bc879876c81eb004471e80f5039215ec24285390a9e03de9de8e5c81eb3c2403180111c7a000478783f3036a031c3a99377055239740e289ba81e7135400084fa81d300448888e3c81c3004471e848d0942036e4e48df081a3397407591c0818f14f40f540c3891a124420980551be102fe9dd9093085502dea238f0e808f1fbc02387411e1e1e1c21740938aa62c3200ac7e90ec6109c00a8142808f00ec3f7873d0e821d243c3809523f61db42468364808b421440a40178986205424b8f1304760094158848d09223bf478092151be10046759815b008e004400b8044802300447838001091a0e7c6f8849501263c32022c04502b635540088f070dbe04cc2ee926b01a2362c1ec8f0881334d142468146808f056c6aa80111e0e061404c8f0d008e44a46f84047808e06140ce8195033e3a3403f81af07e2056c0008cb51aaa017402093bb20de1cec3a083bb0f0e0764272884705520b3c8a68f008133000405b8e8d013202fc39d87e31f4613dc27f87ed1e1e135c7858f09091a29fa05fc0111e0e056c6aa8041002e01c204cc0111e0e056c6aa8041030a026205bc0111e0e056c6aa8041030a065404ccdf1012602543a5873f002e1fba049c001091a124c9a5841913763c2a022c15b06c6005e0088f070002011c4ae8f951e19004600080451f46004400b889b0acd0116008801702b6011458685210acd005e0228f090a72056c6aa801702ae3acc72e85d309ee3c3200bc539008a3c246aa80931e1a055c72e8eb31aaa12b46f8849f1e16005c22484c907be47242468099085a43c40d8873b283a1d8c3f18875028a11a407a80f70db6170434388568133355401d8796812714e40228f091d66174c0b8404580b2004465a888f07c2104c24680451d1a024c04c803101d203fc07d8e5d016e172493c93270dc2159a05bc1b707c2472c21c84371e7612a4785853901ae12fc787879b0ad61d943b887fd02da11ac1ae827912ad0266004922c8127004402c83e10826223c2c988790236004402c888f07c200dc4bd801100b2223c0c280451d1a32d487e815b02ae3c3c6aa8e5d1d6628fc049821303da4bcc7fe85670dc21892049c74120aa3b7a022c01100b2223c04380fd12f60f842098675008a164c0ca89f315c5011602c888f07c2104c33a800915410046008848d0ac20112008c0111e1a14d478380470a4a15840ad8d5500824eec39e87e5137e0ffc78483db1f4e3c2a023c44d02b63552022c5351e0e00447868525008e3c240ad8fa71aaa3c2c22680412776123c1ed8044808f14d478380111e1a1494000843f07b204a40ad839f1aaa37c402093bb092a0116494873c8023004427b4017a8da1fba008c48d0a6a3c1c0ad8d550a4a000475980111f2a2572008c04100e21cec39e87630fca26fc1ff8f0907ae005426b84350a72154c43a8e5c8017438c04a400180020b446f8400180223c3c75980931e1a16cc26281a300fa005c27788131022205c3a487870016076c04a8001008a00ec51b8edf1aaa091c78082cd0131002e0238e3d1d66002c061818503120dba00bc0931e1a125400b8f06808f024c78680111e1e3acc2d984c50346010c0c681a11e0e005c4908094802f002c0498f0d018e12342488e131e15002e2b480f3002e3a340058df10312) (ReplayFast.packedGroup 6 0x2402584ef102a205c3f3878707fe07640898a8e803301740128e5c801b003401c8017036a00ac78580111c7a01147848497005e1d9c00c404580023e52017c00d002238f401c8f070096005c0da802b1e16125c82d873f00e24f040218d54803325740ac80c701ed00360068d550032000429c80431e123e4415484d7005e03640228e8d038e05aa022c00d1aaa005c00c81591cba00ac78580391e0e0f6c0088e3d030e28fc400840b091a050a021c0c7002d003603680190a7200e4783802b000232d4021844f12ba3c4426b843b09f61864789800d09360af415b8f0510fe3bf2021c03900da006429c82a900223c1c00b8001008a3c2426b8f91005e0364021815c808b00ac78584cb12963c4c34183f0808700ac78581c5279a010a00cc0111c7a00e4783804b00563c2c00c8e5d008a35540238f0912ba0f42023c2a90002135c2a98f91005e44ac0b5404583d6006605a82a900563c2c01c8f0707b6004471e804b002e132c0da808301d64ef400c87650ffa01146aa81291be2090402681e100563c2c1238edf03ca3bf4147921504e612343298468808b3ec43a080e88073011472e8017007204a46f884ad09ed00e629c853d007101160158f0b002e132c0da8083002238f40ac8d55007a011474680470ad2060c85d8f13057a0adc0e88f04808f44b478481591aaa004471e802b1e16444439d87e30ff6123427b40459aaa004471e802b1e1609a400b4039a4923c22012c1591aa9005e787802b1e16020c01c8f0900c6005c0128f0d161a11140f78f11049a3c0478983c90179009678780011f45005e78780111c7a000402380171aaa00f4038873d0e92009426c84f9091a12b406d4025802238f478780171aaa00f4038874510321cec39f804700723c2478680151be201540228e5d03620092022cf0f008e00546f88055010a3c34022860900723c240158f0b09920f7c0088e3d002e355401e80710e761fa421486d90e8a206439f8063010632d401281af03be06cc7468f050206479c19f8f130536181401b81e10e4a03bc078882d0a1500960158f0b09920f7c3f4842900c6020c42382331e023c4c01286831dfa024c278401780ee00546f88f0d008e07bc027806d00563c2c01c8f0907be132403180831e26021c780824d083a3c44a06905b002d021e158869f084500560088e3d031a005203bc001008e056426c84f9095a025a023c08709b200ac78580391e1213241ef8f07008e1e0c3b2873d002238f40258063010600040388d5503de1d4c15481591cba03ac8108099010a036403b81c91e0a3a341cb906c8133021c0088e3d1e0e012c0158f0b00723c241ef80470e7a01c46aa8159012f05146f8408780563c2c01c8f0909920f7c783804710261cf4043842900c6020c78693b9237e355410c86831e25021e0158f0b00723c241ef87eb008f1f940088e3d009600ac7858001008e026478640478fca123c0a3404580723c240158f0b002238f429c854f2782045c72e4039a3ca4984022854d09be10d41f580230002004401c90fd0ace178ca168fbb0b62029c0ae81c91be2226408c4045a3ca153426f843500221fcc93085668073137c27f402b805600e405b402b805637c475980111c7a063400a80471e0e012c079848d01ea35544ae912680733acc0158df1002238f40c6801509aa00047d3819f0eca1d2407084f880573acc0768f0f036a00e42508f0d01da129c25280471e0e32d402281850056021c39d93bb1aaa264c399402b8056025a076c02b288e3c22022ceb31e1e05a42d981d88057004471e8eb300563a340c381af00fe0114076803909423c3424680471e0e022c0008149055203640e7816b9e0a0af47894149887e130c031909d0e3a40ba015c039094e129465a935101da00040458045039203642bd89d7133e007c05283b10055011601c84a11e1a011c783843f09863acc2468f0f0b6613bc40a804520b605246aa40ed8072128478680471e0e10fc2618eb3091a004471e84dd08e23c3c0b481b50b6607642778185030e2044746841b250e397201cceb3008e3c1c0088e3d000203cc78680ed01aa12fc26e8f0f02d206d42d981d9030a061c8ad80a71d1a355400f93bb02fa1cec2b4803881db03cc7868eb3008e3c1c0088e3d02da03b429c854d0a9e3c2472e84c3087e445c08bcfb3277903b604b81171aaa3f9413d915b030a01340798f0d0986018c0b68eb3002238f413e8e8d056601fc07681af0b1a16c40e78f0520663bf490a8f131e020af434f82d4822f03cc78684c3008e3c1c1ec8063022e05b42cb8eb3002238f4025845b2776252c39d87e90ede177c36c827d1d1a01fc07681af030e1d7c0b590cf0e4a3dec28482e90b8a3f9a0b6ceb301e63c340238f071e1e06d42d9816903b207740c2915b1aaa113402289ac82d31e040438097008e3c1c3c2873f2776355482d8f0f0293031c2ef4117808e3c1c21f80979f4e3c22049c48d2429021e29c80471e0e1fa43b185df1e1215340cf8f0e808f004471e80471be205b400a818d1d65011e02a80010946029c91283e3082611643c44043802238f40e281bb1d65005604b804704ae011c78080971aaa068c021805b002238f400a80ed1d1a03ac72e85ef010e21ec13d827f034d021e02d8087196a2c3404983e1042610e48f385310291)))) (q (q (q (ReplayFast.packedGroup 6 0x1572006c0090d92003403b883100061b7c004807f0106020474b8b95058e06440fc408b80121b2403bc1990336028a006c83100fa020c0408dff112a079c8ef40039136000c0e788308007026c00680030d920efc03b84dd26924f6c2d881e7011501de36f86c9112a47bc46786c7013e16c42af800900ed027e03e8083010237fc06b84df0baa26bc70c8df303ce3dfa006c14f000601f4041809f010237fc135826f112a003441840a383221c2204fc09b00064c8c03d8487151a09bc3ee816f05bd026e1c7814280070e3c36480090262000c004813701460e3c364807f0106020403b859128924c2414993251d2d01de03f80830136266403b8015012645d47f792728137027c04d8721123d026e03f8083013645d204fc7211235026e04d87211185026e41c87d724e6003e39088fa800704dc04f80a304f61b240078003016201ec03f80830102051c04d93251d2e0a44147813b1d123a742ee82050f16410a09dc07b0d9204dc04d813b0d79026e04d809f071e16340bc8add107e0a4c2d483790762036209dc07b013e051c051807f010602049928e970526512409d41479f7a0bfc286413b80fe020c04093251d2e3a141478e9d0792246448f891b04da24aa09bc19b071e1b2409d8708805301fc041807d026e051c0b389a30052260c8ba88390efa05a44898009074e23548c89231115505a6041807f026e051c0b389a30052260c8ba88390fae49cc00488d48053051c09b81671346020c0148f7d0ac2265a014c137028e059c01488d510721f5c93993131225059e004807f00fa158c2b28167119a261c49f896d0a0a4c4c48192730fa21f5440f877b25b64cf48c8899d12b20fbc45141678aca158c0a488390fae059c939931302d1059e0a488331056207c46588c7119214242cc92db1282059c4684169829220cc415881f11fe240447e85070b324b6c4a0890902cf19244d7414980fe020c8ba8f7d12d5051e09b89c11332158c4c5850900fe020c0048571012620e43eb92732626018a0a2c1912851050e36488df027700240c8413780fe01f40048137027623540a1891324e61f4c3ea87a510161dec0a288ab2322064c0c88983021e178c0a386cd0b123edc45f414787ea020c03e80811366273c961840912cd051600488d50286244c93987d310ca202c3d2807d010205144e789b3230222fc4ec832b12ce45f44ef4145871200243658130828700241be83a7052a265c0a188ab02e61c3a0a1c8d500fe01f40c894291306044c7fa9190827704ec0049262827700240c886c9041e04ec38e88a88277159403f807d0286064c09d87768287044c38e897e8277207c03f807d03261dd43e692730ac64c4c47f91d5120104de004807f00fa27040498137114a04ec45b8387032250a400a8563022646447fa898a827700240498137114a1b7c09d856500fe01f400a811323224a0c3bb413b8406145c4d441378d9200241c481318322237a094c0d7069103be0778092811700240454123863e2a1a08cc50102e900664a28018822f0c1c04940c5818a4222081ceb51bb6124c75c40f78bde257a07ac64f182d03ce21c843b006a2e32078c6310c6a0fc2077d07b00c503b63908c1c81d31c7c62440e7a80e29dc8d040e180b60bf206dc71d002901ae1f2806a81a307ec07340c79a160eda061c3a3024502fe01882e4817b4c7c55c40b78bba119a05ac1130a0e0594486917b2355029e10a81370171025e0f3839481272a3c98f8aaf0126193c5538aad012e2aa498f8aaf0ac62a6c2b2809985de005204bd31f24c22aba049d31f0a562aba00ec6e524be0072025c2030b7e0ba4130907524e2065c3dd87b500961e9443287cd1366196432e90f70316124c15e84cd0372417a045cadf0a3502269899296810f22cc9c1406380c6366203bc98f161d01b62b2801480c7158c59585650a562c6400a86f90c9a018c5998821109e193c598837f1669018e58c801524da145c598405f8076010470b404f89be1c32026c21701225162023d25303561eb445784650ed20d3458340458e220cdc363404382ca04c201cc009264100be13082ed0db6170433e83cd0c1e0ef2016c57d1f050076365816713621b9400e402b8d962552012c6f103ce070c1a8402383ce0d4200ec66f24820a34a1e87a7282e155c2b64019805a022400e808b043e19cc3354017806a008c10f4015802a29349aa845d16b900560f3801525ce4a6200acae100122a5c94c86df05ce301409d86fb0db62e843278bff0406243c2de8fc91092209c42a856317ee109430883290a8e226a008c6f521a500361b8937480033acc0088e3d0002005c0da800d1e1a00542d98df1004a3c1c00c848d22d206140ec87850ece00ac784803901a100ae0068f0d002a37c40128f0700020064246916900aa02a41c7802b1e160f8406184150b22099200cc02f00be0062017c017001a3c342d9802b1e16132c0da8083005e28dc3988781202500be78982b1005e3c0201cc00d1e1200e40ac8b0c807300ac78583df0e7e416c0068f0d002238f4299804326da3552017c2a9001a00546f880251e0e01540008cb5057a0adc7828efd242a0a3c25884af07960b8a012c00d002e3c342d9802b1e16132c0da8083002238f41ed848f017e3554012844b1e2205641268e5d1e02017c15a8f12804b) (ReplayFast.packedGroup 6 0x32b20a1c1370d961b3463e86a107da04342228c7718f21044816888f091a319402d8c8318da04ee158878c826f1c0436491a909b213fc2f592968267113c1f6413188860fb2091c3fb07d9045e36586c90ca10436227844b18f902e605c947a81a70c947ee40b9a8aa02e416d82e101a502e60f394550d721c0405c40ff88920fb2069c6b30351032e24689c881734e2c63540838106024a055c0150e3a302204cc5dd015604cc18a9261005602e438e8c470132158c60d40b9a4c231741b08563185102ae00a871d181d029e04990f700c501a6007925280571b9c36f8566804f11047e6401198b602f459e8b7106a5003e06980a7001e0044069802b07de49740348027147201a40048150801f003c92f4011a4ba4c4c06985cb0056003c33a8011128a1c3c386866524820eac1d684dd0f4e14b2008c0d3041600ac23b80d3128a004458e8b2301a600ac0088477128a1474471401181a625142e5800f0d96002436383010172004403c80aa8173003c069802b0d96172c00486c706024c9c4e88b228057497406980b9262600ac0348026805700ac06980b92626032a007c6e701a61bc40079313021a0eac920920f01fe02e2086d313001e043408b4119849a0f4a08bc0d3005602e4065c0cb24810436069800f0dce1aec37883d3078619bc3ef82490bf1003e374800904e2002401586e70dca1ba403486d10dee221437887190e2e4c7c18a8a9f001e22246518c3081a74974091402b9c66034c01583a91515034e06985ab0b5221bc1a74005800a258a069c9a100570c7c0158a86804f07f4013402b80561bc43148566804f0024013402b8b120cc428986cb0012086c0869313005617bc2f1811f15aa02cc1d683a925c22074385832c816709241e9402b8b12031c27b821b021a144c059802b0bc6056c56a92ad02c60fb2059c7df00571b2c2c4821b0be226d42f68407021a00ac19888e301a6045c33280b308fe0d3a08bc535081207f400480690622360410686e9004f09c400480271fe1043628986cb041e17c497e40ff9472159a07ec9ed1849036e06d8b628183145484340b384163f4c92040b18d960a82055c0ff2699012e35a86cb192d000e001804a8147000c26740a1800642ea04fc0030e51027600191d88137000c423408b80064172041ca89152502060318719024d01fe3e68feb02ca04348c2407d90be057203dc203106e4b3203bc1c703924682039c06d24d230d2036c07718621c842b2807b00fa036c5d6871d0c7e01b4039837b14ad01f603d8565175a00245518bfd16e629641fd87d9040625d442888230a5e284c5188aef05ce49842b18c39182a24da03dc07716e60024551917f15de0b9c5d6856517fa0fec9308c390b7a1b6c2b18c15130901de2b280db175a1c7403982ef24c230ba039c71d0ac6304a036c0090e3a024a013c719110e1edc01340678e3a2dba014c5531f4d009e0498abb022d003e38b8aaa801b02ac28740038006463c38b80038012003c00180270aca0032001c029001e002446180031162003403e80810ef21e944d99269124d003e38f87211371000e00685650012003c001802900fe020c03e806d119a230c44e809300ce141c0ea89c280db079c039800f005201dc03d919d00da247c1a688e680f725b400a891b029220bc8bc40778ac60032036c07f00fa46448ce877711ce1ee42aa4027800600a403f807d113e230c8c8891a801f003c014800924ce230a007c027001a00a403f807d060601cc00788fb0702051448d919102261ddc40f91d50ac62472007c721001a003c039802900fe01f449180770f7a1dec8c8806c80ef0d342aa806c801f009c00686c90dbe003c03188e907024bdc97a835b256215e408c400f804e00a400783030322003436480290702465403b872111b101de97b8575256101ce00188a5000600a4390889e804f000c01380730e422292039c00d0aca01cc03f807d0012024c8c5801480e71c84013406780122322013c00d000600a403f807d113e002446192730faa1dec8c885651235000e001800d805224cc38f89de800700a4004800d07061b2400185910145000e0138003001a053c390807f0106266400a89431fda256a013c009001a1b240134003801a1b24001891f0012009e0c88adc8007000c458800d004e002403f808300fa020446181910182246c8ba8833106a207c3d289b3124e158c327891d15221f7a006c89b106201dc001800d01161f7499186df00121b2403d81cf00e6019c2d393251b8a3e9404e83b515bd019e03f808100ee000c006808b0fba01cc0338e991d36073c99186df001201ec2d8858d01364f7404e80d9058639ec748869f0b6e26e204dc30f0d921b1c0f3808100fe3a6c56f846d1d161f2c4d793f50c163a52039c00d000601dc045808100fe3a6c36f800900e6026c0c88666813701fc04085d10bb226bc9fa8e950c163a2c0f3868480e7022c3ee932300121b2403d85a70322199c24185d90b26432c0508341033a153c039408ba6461b7c364807f00fa1e9c5ca86631062073ca08867f158615dc04e85b11b8e37642ab92a711ea374a03bc6df00061b2403b889b10620ceca084077801a022c9918185016602c403e8081113615ec13e81c90306099c19c85391b6e03f432980071c0637749de876b0ece21043c2868f0e3a)) (q (ReplayFast.packedGroup 6 0x78453741d583aa073c007421988aa0fb210bc45707d9085622983ec842310fc1f6420f888a0fb2106c4e307d9082e22683ec8413112c1f6420589da0fb20fdc42507d907e631f83ec82ff15a40bf400f8b02003a0fbc585001d07d6238800e83df11e400741ed88fe003a0f5c481001d07a623a800e83cb16ac00741e18b52003a0efc51f001d07762c6800e83b3162400741d58a32003a084ca31063903d607a81a28037251400d40e78212039a094c6710251030620380c0826b1b8c17d401b8cde006a097c12f026907460fe86d50255032e00480ca829f053c21b40cb8196105a04ec09d0d09021e174808683130ba41738188839f169c007416d891a116c232800f15ae05b2034c06928a5071e034892480bf01a402f401180d200420e2c069120d00e60348038828301a40a0412b80d204aa0e1c06911d907060348b70837f01a490641bb80d20d7a0dcc06906cd06be0348c92835b01a44de41ab80d227820d4c06906b1069e0348c2a834701a460f41a180d22fd20cfc06917dd06760348a1c833701a4513419980d229920cbc06918a1064e0348afa832301a459e418980d22afa0c3c0691611060e289800e82fb0bdc0384179a0ea23ac18641758c3e003a0b9c5e3001d05c62bf800e82df0fdc1f6416d8622178a0b5ca3102d3097c0b3c00500561c320b1c6170c3601c2093c06b024d05565148113149d0386697856b1af5002e00580e082a3002c58a40f7801603da0a7c00b0d21011600580448293002c9844145801605d2097c00b025d04ee005839c826f002c5a2412780160bf208bc00b1d450456005892c821b002c396410180160f2a065c00b27f902ee005910a8173002c4da409d8016402a03ac00b053101ce0058fb680e3002c363406d80161c22033c00b0c89017e3bb819302ca049a006c5bf20f61eec3d282e9040600342c1404d8b16003a025c00b196d011e3a480ca806b18e41f6401789d20fb2007c017001e01cc61e400f8e3e003c0334017a4a6003e007801716921c5c007402987fa18dc110400f802e003c61e401780e61c74934806d1859004e05880068017004c0ac800a802746a40058013002e18ac96b80b90dfa002c37f86cb0e021b24366806519da326c6668ce70562131c0ad8ca502aa03ac8cd809c802f005c009c0132351005e00586b30d92091402540138d921b342a6856680170fb400580b9049e1b2c3668029002631dc1c28411026e31f40058c6f0dfe1b2437e86cf25b2016c01a83e107c6005c63c84b901760a442618445245e31c46408c670ca231d42fe81e7022a08dc29c81ad02a64d9c634853d18fd004e09b802918fa013405c86cb0d921b343678c830d3e31d40f380230026258c1fd8101182100a6026800b026e1b2c3648071197a0ab402f8cd90886043466f8ce70ca217f466c804101721bfc35a86c90dfa1b3c35b8cd503ce42cc39d903504520ca464c802923d2339425986650b0a3214023405f826e002c0388cbd0dfe1b2c36486cd0dfa1b3c2088385022e337c2248ce70ca217f402f92d900b600d41f18017097202ec148922d198a01d4647405f8d961b2409b8ce70ca217f40058cbd009a017c65641178d961b342088137001632f402686ff0dfa0f8481692d915c632242448cac80e3013400586cb0d9a1134223845100e232fc65c8cbb082240b4109848d190e329c66082b10d3e1e32038c447089a013409b80b90d961b2436780710bf619442fe811719a2337434f8144822f1bfc36586cd0dfa1b3c208838525b2016c109803507c6005c25c80bb0522253c6618c8d00eb3e2c814903680e3002c05c824e80bf51f4a31404d801604dc05c86cb0d921b346658c731966013439d903507da11342238451198e332466682130ca232a466793f8809b01d405c93bb198e1b2c366844719920f848168a830ee5002e05c804d0016045c12c404d83ce07a400586b30d0900960348a6c801704dc05c86cb0e021b2436686fd0d9e04ec0a4800b004a320463e861d047e31e464183ed18ea0a9c636843f0d3e31dc05e8023070a0154182896321290096005827b029204dc012861d047e0fb40b3804d19d2335415883c5281d013636486cf088e338c66982b10d3e503c1dd8022804b04dc005827b029204ec6738ced0d6a1acc158869f0c460b4c03887af19621cfc2fd8074801708bc0a4813b026e1bfc36587010d921b3437e86cf02c6053c30e8ce719da0ac4263869f00e232c42fd934110ce015c66b805f19b6322c25e8155002624e424a800b004a0132038c69f05621b2c3668071089a336c208902d091a1e346454071807e1b24367869f017a0ac4365893900e2080c3a28c5b10321c6427a414f826e058c0a4813b029e08fc1f6816702a2338c2238ce882cf32ac656415187da1b2c35a86cd0dfa054466f84d10886336482a84110e761cf424687e30e923e2464491f50cca33947e883df08d2195466241518d961b2436784470d3e05446694163829204ec09b86cb0d921b3c6408c7d047e320c63a8c6d0d3e0546009802516e1053e64a83ec829304ec09b80b9199a332c639861d1992051e22383ec828b3214011413b817204ec63981371996050e22883ec827704dc09d86990d4233a209dc143026e1b2c36683ed021a11242288cdf19b2223c208902d00b633a42468c890276) (ReplayFast.packedGroup 6 0x1f340c3877f0b7e17040e3812b08ba4f4c01287050be64e0a009c029002e474c00480bd252e008c0df91d5104a079c3df845d04e60074009402380124a5c05e845d004500a694b845d008600e4001871d00da061406082e9002e06840df802523a6024402d8315002600a40e3405b834201b40128091002e474c0c281bf03560304174800900564a5c02d868d03ce07f40c3807304e2017c09540738db617043868597039e059411b405f912625dc9e9405b802e00ac060835d0f6a1ee43e6805f00b64e0a011c023021101b602781c480b7073c988404fa52e005c0b340438466000a00bc0030ac208cc00b929714622c6c12f40178006030401c82e9002e1664284804301a21c740e281c321021f0c5248833062a20ac08481e701a6061a021c039002e4a5c001859901820ba40e287c3072229f200bc0c100720ba494b81d90306005c1c38265029201cc0e383150b7e06ec06881c5057e013c24e8809109a49342f081fd008618bc8ad829704b1013e94b838704ca071c0a483150b7e0304174808d008602dc92688530fa21efc53e868d0722062c7df4043a52e0e1c060835d03fa29f411183ab053a04dc8d38f9d04a1005e00b801d81a2071404881c2802f060c0ec8b7b002e001c00180d10ac213dc0dd853502b638546818de7057e04cc09885b5038e388470d8e1f0c96478a00bc0030386071438e80d1030607645bd80390012030494b83bb021e04440b983f509ee06ec24e8809101e1fdc3d48267060a0a2c1448ded055609840c082d7062a086400e80ba801f152c0fb400d83f600d410a4003832e000c22e929680074a5c004800d01820d740f3808f0006005c18a8093033e066455d819304c2003c0219231033a024402782890f461e843dc87cd10c21a348c2865b00d2057c0b6404f81220c54130835d03fa0c141e982cb265627c41438df9000e1e84191832510c237bc6db865b0cb2090c8ac80fb0b7617dc0b6922c801f067c00b831501820e449c187d30f4a21941e6812b0dca003c0fe93d30e0a17ac437804f2515003e1308289050a0244165896303390036007812b001a00144d8400d802e0c5406081990012024c92e8193001a09840d6819f06ba0674048805b01de148c3dd87b507220e643d288650f9a010c14491850cb608040ff846308be058202dc199033e06740488009012601a40c181d916f6099a007c00d002e000c18a80c10332002404982e90cfa1704287923b021e057c02d8069030607649c6800e80b70e240ee81a4801b005c001831501820664004809304c20ba40cf835d08ca003443188690f721f5c83d9075230a029c08781fd02be05941c8819d071228c40c9804300b604ac2e082410cae08ec2b081a280b74d0c9e940438cfa098c387400d862a1194060826106ba0f347c3812b0dca4a2c3258b95255a1a5479740038182002400b8315038e010c04981ad0332000c0064043838e005c18a80c103ce010c095920b032600bc0cc40438012005c18a81c701821b94049819f0332098417a8086802f002402181e70182024c04b819f08ba06640b4819d0122016c0368017038e2014093807f0ac214240d1405b88ba05a40ce819900b6071c036c1bb0372094a02dc199033e06740488009012619bc00e8aff024e07b40958561087604d40d14043a52e1174060835d00124a5c07382e90332010c0e38ad9040604ac83a86e50ba226c43da870f0f9a0e44053825b0cda512c26e87050bd6229a021d29701ce06640cf866f003a04ac02181ed00da2bfc0ce8091024e158402d81a3087a04d627b81bb03f6386a093c199033e06740488069002501b61c4806c80874a5c07380c1024e068c2b09299008604d2093d29701ce067c0608509024e04d60b5819c824f0664048807f100a005a073c009012503060609296802700ac00485cb0cde2bfc00940c1a626020200bc017195e126415f845b08ca071c4698314817707ec095405b8ac207ac57880c0808b013408b4019851e09aa005c9170bde002c02d80090cf21594376400b922e17bc02d86e300161b0c05d400b922e17bc005805b0dc6049a005c00b0012006448b823f026a490c103400b922e17bc02d820f00164b64393858f2469002e20189170bde08fc09a820f05f2260437186c500160bdc00483bf029a039c0a28563245a0a8c25c81f7043e01140ae420f922e17bc02d86e30177159405d40ff844203fc1078d6a844308846b7428f851a359c0a38f3e851b08441058d68850708bc71f400f83ee4cfc007402984060ff418592b70f7a208c014427f809a07bc259427d840600e2129c0d1057e00e4068820304a509ce0e381c30072080c138830b0e3a0b9c0c94271838e070405e92bd030d08ae0e181c5007208ac040426f9da23d1c7ae8f1b284a3cb2136ced91dae15ac743426b9e8635ac0988f4684d30da418a4109a52e0684012816b033602440848aff04cf06ec27b8e0c821304249898190821305ac0d0819b004a071c10190750f761e9414582cb2582096c427838d289604ac15f8432804700240f38023021205a2131c6e5025509062e0920912dd01b60ee806c8477141c94c42378a0e3f9c9994235834608ce38e81a6845f343c0988e408453065c7be81a6844f07640b8422385ba4a5a110c1471ea1087e26c921c843707bc5ad41ed83da))) (q (q (ReplayFast.packedGroup 6 0x80c01a403b800600ac00a8a1b1432285c0918563004e283200ec0030dbe145c930801d01024c4c03182e9000a00ec50d8a19142e2b6422e80348077000c01580150dbe020405a822507ea048c0b78be90ce209fc0f7804d007307b4027401d88ba000c9898063000a14ac01c864f000600ac00a8081142e310c52e8c410226498461f867d0b82143c0f3801d15e500e6040862f0056026401a826104060a941b581f10d3a286a01ac0030056005404089e314c6044c9308a5f0246122a017c64f000500161c483d5000a0924043400587120f5416e800307120f54002824d0a550016001802b24c20014327868b04aa103405f4005800600142b18039005e13dc9308389079e0f5401a818500560eec208803b00324fd44fd80510086381c75f8f4509b63282021c20b008501466b68d4b1a7a22f467d81b50689010e6b58f4f011a3b1201dc003000a158c93081850776079c10e81570076010c0288131008201bc4d58ed080df01bc8ae81b51ce901460f38d911a0635446908d43036a136c0eb910d0f0a0a043e38d6303523dfc1948d5a8087079c00483bb04160824021882919ea33dc6838d0519e2090c2d98cf9065228b2021c74b0e9a1f1c3c381a9008635146898243019d010e0ed81d70362348a01dc0810776010c01d8cfd1a9a35fc69f84db036a16cc886910f04060e9201dc051007e00ec6f44051828e079c859873d0e821d243c387c9035201447288ecb1bc60ca49fa80f302060252028d15d210639b2021cd7d1d9a39ac4e68ef6807300bc1c483cf07aa00d4001801f07120f3c2b1812502ba21dc11e885e806b0374054801f00a2079c001856300f900be1c483cf075a000c0338b1b03ce023c1f7875d000a49841c483cf07aa0b0c2ad82750642158c2c9818500560eec06c86df0a5601b44d5932301960924121824d005e01a400c814b02ae046c0ca8089007200d41368043011b06d41d94039811a038401c81471dea399c752803f0a85023610582111b0a15ac6984089819a07d40b881df0fc1020600180810dbe145c00482c10125020600480930e3a000c043864d0012024c0158a99024601fc54e85050a4e208442d87f9109e020455a86d903f616f473e82170c1a18442f2859d0b3e00fc15d80a0810f14ac00140818006002431780f103f2097455a407f8ac6000a039d261000501b645c800280bf000c170845d08c2229c03b805e80d3000c25e84b50e0a019699189ee80bf00d4098826f1d55016e34483d2809f4c3c27b40439eca15ac75340398416051c78a40359ac6356c69090c31a6900be0178d7f1b2208446c4402f805e082c0a38f60805f3da40988f7280571594001402981fe3d240a18f46804b0974001401b8c92000a009c7ab0c8d0046386870f21aa4872007c64d00074a5c009800f000609dc04480030026163c08b8011062a002400786e5038e00a40d781f90072065c01281c10036098442487a10f6a211438689b3240e1a3415785970412066c0c685b88053071c014827d0026000c2c78117038500a600180130b1e045c0e18011062a071c1ee88490102006e3e68011062a003c37280870071004600180130b1e045c007856106322e42007d313001e0c5409580130ac2000c2c78117055e004409084091a16031c51c8675021e04b408f81fd06ae238c059845b03d20ea401c818906161eec3da88651fd625bc1144011801e000c009858f022e002409581c700ca497401483f50036043c00881c3025600e413e8189072500a618a822b0d51006e0098561000649740618065038e163c08b812b02e600e40c4802a801f003c3388002801f079c00980030036194403281c70b1e158409580090186298405c811700720624094802b030607bc014800f0436079401883f90d760c5c34282508057070c00985610406419c2848234805307bc014400f83b2003a014c183044d004e01c8089006a00a4181802f00d200ac00181e705d20d74009929708ba066402181290e1e0c541c893830fa21f4c3dc886504e60c2c1e681d0808700ac386802900860c0c94b845d03ce064c0178069002a07140158597009e08ec0b2894d0ade0e44192832710660f3c0228d2d0f721c140e581c90b7609cc0588e22809f073c2b3404583ce0c6a021d29900520d740178303000600ac0e2806901de02d43da87bd009a1f34411801723aa068a01ac06300531c74009d297262600bc0cd81910006474c94b8009017a004c1c3804502ca0b142f98fbe8027064400480bd005e0504015819b23a600940098315005247540d3803502ca0b141b44035839e1c32014c013062a474c0018197032200bc0cd80090056050401a81c7004a02f4174881b104a1f3441380290f7e4e0c02693b10722005c0f38711034e061c2cb850501a5004e00191d3032e0644017819b001200ac0a08035038e009405e8043103600a400985668087002401781410006474c8ea81a71fee004a01ac025017a070434687b50f7a3fac3e6877b1046021c8ea89c5062a004c0d3402f82ce4a5a014c7cd0a0e059403f8268804700340fd869b0a8a0ca4309401d806a00ba006cfcd0fea003200bc1cf002e0752009c1cf02e9000e001871d0025005e1cd87108027013c00983150052005c8e985050182002405e82e9252e066c0df873723aa07f440d882303ce) (ReplayFast.packedGroup 6 0x158c06d811d00e6006c38e8b7924d200340918b768037000c002856300e6159406d811d0a0a079c0048a85159a2e1493482e70dba2e042de81231309002e338827e8003000c0048565003e00a4000801b0046245c135864f0216254c9a0800b095e01d2011c03500050006001801f000200b46b540018006006c799802300020ab4014801f0ac6159448b864d042610ec8f28f43097e3d3c02080a1036a3b12014c003005200d600f802d849614aa014c003003600b4011801f0ac615940048d6b04ae1be4326864f0876006408580f712a64b649a0848d15be09ec086829f095e383200dc003003e158c2b28247049235ac7a8802902663d0c7fe83e100364b62016c005000612fc06a80d7003e15940048f33005a3cf41dc86df0a5649a4326824b1b1600640858953282603dc086836d08f500b60118001055a0184016809b01161cec15c8e6502b2055c6b591111c8500b60d98ec48047000c00f823f0a55007e001801f1e9a3bb401181e30dbe14ac3268d8b1e8e00b40ac815b049a39947218ec51e6606c402480eb055a03e2016c0030dbe14ac3268d8b1dda008c0f18d6b007e35ac7a390b30e7640d47188f52803f000c776802303c6158c2b28fa70a5649a40168d6b00321e241f18ec51c1a1ab400f8e42805b000c2b18fa71e8e05641268e651d8a3ccc0d880a31ea5008e001800100460914295402380063bb42b28d6b00ba008c37c82430c9a193c79990550e761cf43f18749005a3d1c00c83850822254c2468f891c1a021402a8789006e01ac7a683d707ce1324234809d0ca608c40be8279148100b600185631f4e03cc09d8f531e9a08c40f98335056245bc73281bd1e79008e0018d6b0ac6245c014825d01e5007e001803d0c9e42cc20880470e79007600189ab03f63b0200bc0050012036c54c834d15c9001e0918026800b000c00280090dbe4c4c011845d03ce023c9308517000e005c27b87ab1172007400f84ff24520e340a780e301be12ec01a817f005a07bc08a403594863274098897c803f000c36f86aa803b000c015931308ba079c047801711721b7c28b92610a5600244a980cb28261a140bb40178006001c36f851700564c4c0f380170046001400e8385019601541e3807702f5007600180070dbe11740f380050ac60074399803505c202940ae801f015d00d6001800508ba1ccc93081e70dbe00d4052802100a60b6201ac003000a11743998563000e1b7c28b926103ce0024545815d10be00c41fc805a803b0074989845d03ce023c01a82e1272100760018007002e008c989800500860f1c03b801d02fe078444d4043800649840f3845d000a456c96580ad13e2008402d401d80061b7c28b9261262611740f3808f0012001403b817b008a00c41fc83ab0d0a14b2003c0030dbe001c28b926100564c4c22e81e7011e002400b80050776253c0ab815b1506158c21c801d00ae016c9c28685081e01b417092f1006a010c02780d9114e017c46d81c91eb23c5c75390791e51013e00180d52646473c20f8511096e04c457b8374806b000c03484b50e0e019200ec00900560072003c00324c2000c295864f0006158c001852b0c5e008c01a8007000a02040159313001205e43dd884f00c6013c0284063810200ac0898c0d23ae02aa027c02b08ba0014004815b009e0fe492a4051800626ac0028081004600d401593130012001c0bc87bd104614ac7208e3b045a092c117852e800f000c295801708ba00d401193130dbe01442b1800700f2056c08c8e4307520324355886e800f008c01a845d00a207f4027800680a30204004802b0226055410180aa809f000c4d5802b002e0014004894f150609ac27b871b1172497402d801d804200c409c4007800600ac4d58017006a008c98980811c8608bc68782831c8213dc256822d091a001c112829f04062ce200bc0030a56193c00184e1003a06dc021820d009e005c01580350ac601cc11689ab26262ca422e8a4f0a5618bc04080ab04061564774824b0519005e01a80812626005c92e81cc802f000c0408023022600d4989852b03a60c2409187b50f7a1f344118ff723aa013432780030dbe020459c80171841013e001856300061b7c01a851724c20204015931303ce073422e80230a5618bc0278a4f16522b945fc8c0d01560a9436e8203181e419c23b86710a06142413f809d009a1c3c96c83470202093a027c08103ce07340278a33165a0ddc59c404f800602040899261009e294c07e838b1841013e0018081022649840f387370a0a4754410881b1046216c3e68827009e299c4e38afd18a608040ff86dd0efe07ec2a285c3027e0ca4192813d013e184c15b90f6809f080c535945b145d010e001845d006a008c01593130dbe02045258bdf164a0ba428b856317e20ddc5f14023800614ac3178005004600d4021864f143d010e0158a090a0a14e4040812325da3f3404c88211036213c4ba89e522fe04bc4f4945b1445008e0018563003a0014011403ba4d2000a01ac71d0039008e38e8a0e803b000c040802b2626018c1748005002a14ac36f92610a2e00740f3803b022611740118123187e2bcc36d856301ea14140fd85291036209c0c785408047000c040802b002a00240f3862f0a5e0ccc410881b10b6209c5168035188630fc36d856301ea141401140358102)) (q (ReplayFast.packedGroup 5 0x7c0108001000e00641c28024800f021c0178007001201cc030800d0091001e004807300c2021c01780070e420052003c00900e60184015802d000d002e043802f000601cc00f802b00420024007805b0036002c0a9833d27fe000400c8061003a01240238017002207ec36c8e7d0b663b2a007c0870006003c0108023004b454442f80548017021c029800300e600ac02d801b2816054c19e8105070a01c47ed800b243a015a007c003001e0cdc42f82c90062041c11c8163010d003e013800f004a009e0438003004e454402a402780a600c43424023801200bc1fc824e80430564001401f887210ec01980d502a5000e01d8002802f013c02080270045000e01a8003002e1c7c2b08058802f007c0048003006e00d403f80170002010c0ae810f0e3e017c5758a9d1fc22fe200bc017136d007e028801f00021eac062805d003e000427b804d0086031403980510012019c086803f02ba011401481510272495401082d8803f000c01a801f0e3e01fc60e401f800600dc01a807f002f06dc102800d010e18bc004834b15d62fe46108be305ce16f403d812314a6074c0258a0e801b002403f805f040a0052001c037006a002429c86d903f6000c006800100560054102801700ae165c01c4015801200ac049801f069a005201cce7d02462ac41a68afc803b00240158083069a005400f81b715b500360018539010e00d400484e100560032001c0730a72000c01b81fb00a200d4004802b003a00e427b804302ba011438d806d0079010e3158056807300dc0fd80730a72000c043801d006a00e4126803d87923cc201cc02b00a200240ae8045003100de01a80730e4203a201ac03500fe012201ac073000e01cc01a804f0e3a00da01ac02b005b011c01380410e3a010a014c4f7009a19c40f78038804f141400485bd0246009c7e6803d233e206a003c035005a00ac0238007005100fe072803e80c30184031834d15ea08145804063806e08140274015840a0054573800715e5018604982051569007e57c834d003d017e0248aeb069a2a7202cc0ed0091011602c83850272104403380ca8023011c091816f00890016002801080bb00145c9405b800a2d42001c9ab0005015e44d800280ab468400140538df2000a028c6df0005013e0028b788093001408e4047800a036a022c00516a5010e0028b80808300145bb403f800a0b8a01ec005150900de0028b84806b0014565402d800a2b22014c0051599008e0028ac6803f00145be401b800a2cfa000c00300360024000852b0aca158c006c7210006079c04980150c9a49a41a68af515f22bcc57381230019006e00180050aca) (ReplayFast.packedGroup 1 0x3ce01fc0438053000601cc010802b02ae479c017800b00021eac009940b020a0e140388fdb1f7a001401440018006021c017802b00e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29984 : (runProg 6 (evenMask 217) (s29984,get4 s29984 0) p29984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h8 h64 h76 h80 h84 h92 h100 h108 h112 h119 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s29984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z881,(R Z5000 u100 100),Z881,Z881⟩,⟨Z1735,(R Z5769 u112 112),Z1735,Z1735⟩,⟨Z2620,Z6977,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5345 u112 112),Z1082,Z1082⟩,⟨Z1914,Z6022,Z1914,Z1914⟩,⟨Z2829,(R Z7299 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z422 65),Z4387,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1282,(R Z5500 u120 120),Z1282,Z1282⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6725,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3206 126),(R Z7578 u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z650,(R Z4580 u120 120),Z650,Z650⟩,⟨(R u126 Z1535 126),(R Z5640 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u125 125),Z6861,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨Z1770,(R Z5804 u120 120),Z1770,Z1770⟩,⟨Z2659,Z7029,Z2659,Z2659⟩⟩,⟨⟨Z291,Z4084,Z291,Z291⟩,⟨Z1125,Z5393,Z1125,Z1125⟩,⟨Z1954,(R Z6322 u80 80),Z1954,Z1954⟩,⟨Z2897,(R Z7357 u92 92),Z2897,Z2897⟩⟩,⟨⟨Z472,(R Z4442 u112 112),Z472,Z472⟩,⟨Z1344,(R (R Z5529 u100 100) u120 120),Z1344,Z1344⟩,⟨(R u121 Z2128 121),Z6759,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7625,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4640 u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1576 u63 63),(R (R Z5665 u100 100) u112 112),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2423,Z6889,Z2423,Z2423⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),(R Z5244 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1821,(R Z5839 u112 112),Z1821,Z1821⟩,⟨Z2680,(R Z7130 u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z5431 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R Z6446 u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R (R Z7446 u80 80) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4486 u100 100) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,(R Z5588 u100 100),Z1387,Z1387⟩,⟨(R Z2210 u44 44),(R Z6786 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3355,(R Z7742 u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R Z4667 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R (R Z5688 u100 100) u112 112),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6912,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z5294 u112 112),Z1032,Z1032⟩,⟨Z1876,(R Z5866 u120 120),Z1876,Z1876⟩,⟨Z2755,Z7235,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z366 71),Z4332,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1225 84),(R Z5466 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2030,Z6646,Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z7494,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z602,Z4534,Z602,Z602⟩,⟨Z1461,Z5613,Z1461,Z1461⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6823,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3415,Z7800,Z3415,Z3415⟩⟩,⟨⟨Z811,(R Z4724 u120 120),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6937 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3674,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R Z5018 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1755,(R Z5776 u120 120),Z1755,Z1755⟩,⟨Z2630,(R Z6994 u92 92),Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5352 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1922,Z6082,Z1922,Z1922⟩,⟨(R Z2846 u63 63),Z7314,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4399,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5506 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z6730 u119 119),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7590 u92 92),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z654,(R Z4594 u112 112),Z654,Z654⟩,⟨(R u126 Z1542 126),Z5648,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2380 126),Z6866,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5205 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z5811 u120 120),Z1788,Z1788⟩,⟨Z2663,Z7059,Z2663,Z2663⟩⟩,⟨⟨Z296,(R Z4111 u120 120),Z296,Z296⟩,⟨Z1129,(R Z5398 u112 112),Z1129,Z1129⟩,⟨Z1961,Z6358,Z1961,Z1961⟩,⟨(R u57 Z2941 57),Z7375,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4450,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1349,(R Z5548 u120 120),Z1349,Z1349⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6764 u80 80),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z7662,Z3319,Z3319⟩⟩,⟨⟨Z703,(R Z4651 u112 112),Z703,Z703⟩,⟨(R u127 Z1586 127),(R (R Z5669 u100 100) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2441 127),Z6893,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1009 84),(R (R Z5255 u100 100) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1828,(R (R Z5844 u112 112) u120 120),Z1828,Z1828⟩,⟨Z2694,(R Z7178 u92 92),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z324 71),Z4275,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5437,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z6506,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7452 u80 80) u92 92) u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4492 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1391 u92 92),(R Z5592 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2216 108),Z6793,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3373,(R Z7752 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z4683 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u64 Z1626 64),(R Z5693 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3809,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R (R Z2769 u119 119) u125 125),Z7266,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z387,(R Z4343 u112 112),Z387,Z387⟩,⟨(R u57 Z1242 57),Z5476,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R Z6686 u119 119),Z2042,Z2042⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7524 u92 92),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z620,Z4548,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5618 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R Z6841 u92 92),Z2295,Z2295⟩,⟨Z3427,Z7809,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R Z4963 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5732 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6951,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),Z5027,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1759 u100 100),(R Z5786 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2637,Z7003,Z2637,Z2637⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1108,(R (R Z5360 u100 100) u120 120),Z1108,Z1108⟩,⟨Z1928,Z6162,Z1928,Z1928⟩,⟨(R Z2850 u63 63),Z7332,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z457,Z4414,Z457,Z457⟩,⟨Z1320,(R Z5518 u120 120),Z1320,Z1320⟩,⟨(R u121 Z2112 121),Z6748,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7595 u92 92),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4602,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5656 u100 100) u112 112),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6875,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z5220,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1805,(R (R Z5820 u112 112) u120 120),Z1805,Z1805⟩,⟨Z2667,(R (R Z7072 u80 80) u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z309 7),Z4203,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5405 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1969,Z6394,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7406 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z483,(R Z4460 u120 120),Z483,Z483⟩,⟨Z1364,(R Z5566 u112 112),Z1364,Z1364⟩,⟨(R u108 Z2164 108),Z6772,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3326,(R Z7690 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R Z4656 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),(R (R Z5677 u100 100) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2449 u112 112),Z6898,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5275,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1837,(R (R Z5850 u112 112) u120 120),Z1837,Z1837⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7194 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4291,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5443 u100 100),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u7 Z1996 7),(R Z6538 u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z7469 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4503 u100 100) u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1401,Z5600,Z1401,Z1401⟩,⟨(R u108 Z2223 108),Z6801,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3382,(R Z7761 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z761,Z4694,Z761,Z761⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5698 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2544 121),Z6924,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3824,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1070,Z5316,Z1070,Z1070⟩,⟨Z1899,Z5982,Z1899,Z1899⟩,⟨(R u126 Z2806 126),Z7276,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4350,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z5486,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2053 u8 8),Z6714,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3071,(R Z7529 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z631,(R Z4562 u112 112),Z631,Z631⟩,⟨Z1487,Z5628,Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6847 u92 92) u119 119),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,Z7818,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),Z4977,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5740 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z6961 u92 92),Z2605,Z2605⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),(R Z5037 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,(R Z5797 u112 112),Z1763,Z1763⟩,⟨Z2647,Z7016,Z2647,Z2647⟩⟩,⟨⟨(R Z271 u8 8),Z3966,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1119,(R Z5379 u120 120),Z1119,Z1119⟩,⟨(R (R Z1948 u46 46) u54 54),Z6214,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,Z7338,Z2885,Z2885⟩⟩,⟨⟨(R Z462 u12 12),Z4427,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1338 u92 92),(R (R Z5525 u100 100) u112 112),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u121 Z2121 121),Z6752,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7610,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z686,(R Z4623 u112 112),Z686,Z686⟩,⟨Z1564,(R (R Z5660 u100 100) u120 120),Z1564,Z1564⟩,⟨Z2402,Z6885,Z2402,Z2402⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z969,Z5237,Z969,Z969⟩,⟨(R Z1815 u100 100),(R Z5829 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2672,(R Z7077 u80 80),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z315 7),(R Z4228 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5415 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,Z6418,Z1974,Z1974⟩,⟨(R u121 Z2953 121),(R Z7417 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z491,(R Z4474 u100 100),Z491,Z491⟩,⟨Z1381,(R Z5574 u120 120),Z1381,Z1381⟩,⟨Z2189,(R Z6779 u80 80),Z2189,Z2189⟩,⟨Z3341,Z7707,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4663 u112 112) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5682 u100 100),Z1600,Z1600⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z6907 u92 92),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5289 u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1844 u44 44),Z5858,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7210,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4319,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1209 84),(R Z5452 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2012 71),Z6610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z7480 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4523,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1419 u12 12) u20 20),Z5606,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2230,Z6811,Z2230,Z2230⟩,⟨Z3388,Z7771,Z3388,Z3388⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4715,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u1 Z1663 1),(R Z5703 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6931 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3835,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1075,(R Z5337 u120 120),Z1075,Z1075⟩,⟨Z1905,Z6002,Z1905,Z1905⟩,⟨(R u126 Z2818 126),(R Z7286 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z410,Z4364,Z410,Z410⟩,⟨(R u121 Z1276 121),(R (R Z5491 u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6718,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u108 Z3105 108),Z7550,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z641,Z4574,Z641,Z641⟩,⟨(R Z1497 u125 125),(R Z5633 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,Z6856,Z2334,Z2334⟩,Z3455⟩,⟨⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R Z5758 u120 120),Z1724,Z1724⟩,⟨Z2611,Z6973,Z2611,Z2611⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R Z5005 u112 112),Z882,Z882⟩,⟨Z1743,(R Z5770 u112 112),Z1743,Z1743⟩,⟨Z2623,(R Z6981 u119 119),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z5348,Z1088,Z1088⟩,⟨Z1919,(R Z6026 u119 119),Z1919,Z1919⟩,⟨Z2832,(R Z7300 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5501,Z1288,Z1288⟩,⟨Z2083,Z6726,Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z7585,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z651,Z4583,Z651,Z651⟩,⟨(R u126 Z1536 126),Z5641,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2345 u125 125),(R Z6862 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5048 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,Z5805,Z1771,Z1771⟩,⟨(R Z2660 u119 119),Z7037,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z293,Z4091,Z293,Z293⟩,⟨Z1126,(R Z5394 u120 120),Z1126,Z1126⟩,⟨Z1957,(R Z6330 u80 80),Z1957,Z1957⟩,⟨(R u64 Z2898 64),(R Z7359 u92 92),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z476,(R Z4443 u112 112),Z476,Z476⟩,⟨Z1346,(R Z5530 u100 100),Z1346,Z1346⟩,⟨Z2131,Z6761,Z2131,Z2131⟩,⟨(R u64 (R Z3289 u63 63) 64),(R Z7626 u119 119),(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨(R Z700 u80 80),Z4643,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1578 u63 63),(R Z5666 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2425 u63 63),Z6890,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1003 84),Z5245,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1822,(R (R Z5840 u112 112) u120 120),Z1822,Z1822⟩,⟨Z2683,(R Z7132 u92 92),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z320 71),Z4263,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5432,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z6466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R (R Z7447 u80 80) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4487 u100 100) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1388 u92 92),(R Z5589 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2212 u44 44),(R Z6788 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3357,(R Z7743 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z728,(R Z4668 u112 112),Z728,Z728⟩,⟨Z1623,(R (R Z5689 u100 100) u112 112),Z1623,Z1623⟩,⟨(R u57 Z2521 57),Z6914,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5295 u112 112) u120 120),Z1044,Z1044⟩,⟨Z1877,(R Z5869 u120 120),Z1877,Z1877⟩,⟨Z2764,Z7245,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z367 71),Z4334,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),Z5467,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2035,(R Z6650 u119 119),Z2035,Z2035⟩,⟨(R u121 Z3048 121),Z7496,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z605,(R Z4543 u120 120),Z605,Z605⟩,⟨Z1464,(R Z5614 u120 120),Z1464,Z1464⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6824,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3422,Z7801,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R Z4930 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5722 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6938 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z894 84),Z5019,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨Z2632,(R Z6995 u92 92),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5353 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1923,Z6094,Z1923,Z1923⟩,⟨(R Z2847 u63 63),Z7320,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5509 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2099 57),Z6732,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3256 127),(R Z7591 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z657,(R Z4595 u112 112),Z657,Z657⟩,⟨(R u126 Z1544 126),(R Z5650 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2382 126),Z6867,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z5209,Z943,Z943⟩,⟨Z1790,(R Z5814 u120 120),Z1790,Z1790⟩,⟨(R Z2664 u119 119),Z7060,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z297,Z4115,Z297,Z297⟩,⟨(R u7 Z1132 7),(R Z5399 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,Z6374,Z1962,Z1962⟩,⟨(R u57 Z2945 57),Z7378,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4455,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1351,(R Z5552 u112 112),Z1351,Z1351⟩,⟨(R (R Z2160 u44 44) u58 58),Z6767,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3321,Z7665,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u80 80),(R Z4652 u112 112),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u127 Z1588 127),(R Z5670 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2443 127),Z6894,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1012 84),(R Z5265 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1830,(R Z5845 u112 112),Z1830,Z1830⟩,⟨(R u84 Z2696 84),Z7181,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z325 71),Z4279,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5438,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7461 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4494 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1392 u92 92),(R Z5593 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2217 108),(R Z6796 u92 92),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3375,(R (R Z7753 u92 92) u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R Z4684 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,(R Z5694 u100 100),Z1634,Z1634⟩,⟨(R u121 Z2538 121),Z6921,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3586⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R Z5304 u120 120),Z1054,Z1054⟩,⟨Z1895,(R Z5970 u80 80),Z1895,Z1895⟩,⟨(R Z2770 u125 125),Z7267,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4344 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5478 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,Z6702,Z2044,Z2044⟩,⟨(R u121 Z3058 121),(R Z7525 u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,Z4555,Z621,Z621⟩,⟨Z1475,(R Z5622 u120 120),Z1475,Z1475⟩,⟨Z2310,(R Z6843 u92 92),Z2310,Z2310⟩,⟨Z3428,Z7810,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z843 65),Z4964,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5734 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2589,Z6952,Z2589,Z2589⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R Z5033 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1760 u100 100),(R Z5789 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2638,Z7010,Z2638,Z2638⟩⟩,⟨⟨(R Z268 u8 8),Z3881,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1112,(R Z5370 u120 120),Z1112,Z1112⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R Z2851 u63 63),Z7334,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z459,Z4415,Z459,Z459⟩,⟨Z1322,Z5519,Z1322,Z1322⟩,⟨(R u121 Z2115 121),(R Z6749 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R Z7596 u92 92) u119 119),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4610 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,(R Z5657 u100 100),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6876,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R Z5232 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1808,(R Z5821 u112 112),Z1808,Z1808⟩,⟨Z2668,(R Z7073 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z310 7),Z4216,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),Z5406,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1971,Z6406,Z1971,Z1971⟩,⟨(R u121 Z2949 121),(R (R Z7413 u80 80) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,Z4463,Z484,Z484⟩,⟨Z1367,(R Z5567 u112 112),Z1367,Z1367⟩,⟨(R u108 Z2173 108),Z6773,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3328,(R Z7692 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),(R Z4659 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),(R Z5678 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2463,Z6899,Z2463,Z2463⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R Z5282 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1839 u44 44),(R Z5854 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2719,(R Z7195 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),(R Z4303 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5444 u100 100),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u7 Z1997 7),(R Z6542 u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z7472 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z545,(R (R Z4504 u100 100) u120 120),Z545,Z545⟩,⟨Z1407,Z5602,Z1407,Z1407⟩,⟨(R u108 Z2224 108),Z6804,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3384,(R (R Z7762 u92 92) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z762,(R Z4699 u120 120),Z762,Z762⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R Z5699 u100 100) u120 120),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3825,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1072,Z5319,Z1072,Z1072⟩,⟨Z1900,Z5986,Z1900,Z1900⟩,⟨(R u126 Z2807 126),Z7278,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4352,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5488 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u8 8),Z6715,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u64 Z3076 64),(R (R Z7530 u92 92) u119 119),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z635,(R Z4564 u112 112),Z635,Z635⟩,⟨Z1490,(R Z5629 u120 120),Z1490,Z1490⟩,⟨Z2323,Z6848,Z2323,Z2323⟩,⟨Z3446,Z7824,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R Z4979 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5741,Z1706,Z1706⟩,⟨Z2607,Z6965,Z2607,Z2607⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z5039 u112 112) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1764 u100 100),(R Z5798 u112 112),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2648,Z7017,Z2648,Z2648⟩⟩,⟨⟨Z287,Z4056,Z287,Z287⟩,⟨Z1121,(R Z5383 u112 112),Z1121,Z1121⟩,⟨(R (R Z1949 u46 46) u54 54),Z6226,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),(R Z7342 u119 119),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4431,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1339,(R Z5526 u100 100),Z1339,Z1339⟩,⟨(R u121 Z2123 121),Z6756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7613,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z687,(R Z4624 u112 112),Z687,Z687⟩,⟨Z1565,(R Z5661 u100 100),Z1565,Z1565⟩,⟨Z2405,(R Z6886 u80 80),Z2405,Z2405⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z5240 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1816 u100 100),Z5833,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2674,(R Z7085 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),(R Z4243 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5424 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,Z6422,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z7418 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,(R Z4476 u100 100),Z493,Z493⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨Z2204,(R Z6780 u80 80),Z2204,Z2204⟩,⟨Z3351,Z7713,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4664 u112 112) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5684 u100 100) u120 120),Z1606,Z1606⟩,⟨Z2507,Z6909,Z2507,Z2507⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5290,Z1023,Z1023⟩,⟨Z1871,(R Z5860 u120 120),Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),Z7212,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4322 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),(R Z5461 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2016 71),Z6622,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z7481 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4527 u112 112),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5608,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2232,Z6813,Z2232,Z2232⟩,⟨Z3390,Z7774,Z3390,Z3390⟩⟩,⟨⟨(R Z782 u8 8),Z4716,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u1 Z1666 1),(R (R Z5705 u100 100) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R Z6933 u80 80),Z2556,Z2556⟩,Z3609⟩⟩,⟨⟨⟨Z194,Z3837,Z194,Z194⟩,⟨Z1076,(R Z5340 u100 100),Z1076,Z1076⟩,⟨Z1908,Z6006,Z1908,Z1908⟩,⟨(R Z2821 u120 120),(R Z7295 u80 80),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4371,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z5492 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6721 u92 92),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7559,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z646,Z4576,Z646,Z646⟩,⟨(R Z1498 u125 125),(R Z5634 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z6857,Z2336,Z2336⟩,Z3456⟩,⟨⟨Z859,(R Z4992 u100 100),Z859,Z859⟩,⟨Z1726,Z5759,Z1726,Z1726⟩,⟨Z2612,Z6974,Z2612,Z2612⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z5009 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,(R (R Z5771 u112 112) u120 120),Z1744,Z1744⟩,⟨Z2625,(R Z6992 u92 92),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5349 u120 120),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1920,Z6030,Z1920,Z1920⟩,⟨Z2837,(R Z7301 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z427 65),(R Z4396 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R Z5503 u120 120),Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6728,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3208 126),(R Z7588 u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z652,Z4584,Z652,Z652⟩,⟨(R u126 Z1539 126),(R Z5644 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2346 u125 125),Z6863,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5049,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,(R Z5808 u120 120),Z1773,Z1773⟩,⟨(R Z2661 u119 119),Z7056,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z294,(R Z4095 u112 112),Z294,Z294⟩,⟨Z1127,Z5395,Z1127,Z1127⟩,⟨Z1959,(R Z6342 u80 80),Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z7370,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4444 u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1347,(R Z5539 u120 120),Z1347,Z1347⟩,⟨Z2136,Z6762,Z2136,Z2136⟩,⟨Z3317,(R Z7647 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z701 u80 80),Z4644,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1580,(R Z5667 u100 100),Z1580,Z1580⟩,⟨(R Z2427 u63 63),(R Z6891 u92 92),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1006 84),(R Z5248 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1824,(R Z5841 u112 112),Z1824,Z1824⟩,⟨(R Z2689 u20 20),Z7150,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z321 71),Z4264,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5435,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6474,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R (R Z7448 u80 80) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4488 u100 100) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1389 u92 92),(R Z5590 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2213 u44 44),(R Z6791 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3359,(R Z7745 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),Z4674,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1624 64),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 Z2522 57),Z6918,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5296 u112 112),Z1046,Z1046⟩,⟨Z1879,Z5954,Z1879,Z1879⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z7252 u92 92),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4336,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z5470 u120 120),Z1235,Z1235⟩,⟨Z2038,Z6654,Z2038,Z2038⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7498,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z609,(R Z4544 u120 120),Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),Z5615,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6834,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3424,Z7803,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),(R Z4934 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5723,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),(R Z6939 u80 80),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R Z5022 u112 112),Z897,Z897⟩,⟨Z1757,(R Z5780 u120 120),Z1757,Z1757⟩,⟨Z2634,(R Z6996 u92 92),Z2634,Z2634⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1103,(R Z5354 u100 100),Z1103,Z1103⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨Z2848,(R Z7322 u92 92),Z2848,Z2848⟩⟩,⟨⟨Z436,(R Z4411 u120 120),Z436,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),Z5511,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),(R Z6733 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7592 u92 92),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z663,(R Z4596 u112 112),Z663,Z663⟩,⟨(R u126 Z1545 126),(R Z5653 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2384 126),(R Z6868 u119 119),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z945 84),(R Z5215 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z5817 u112 112),Z1791,Z1791⟩,⟨(R Z2665 u119 119),Z7061,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z298,Z4116,Z298,Z298⟩,⟨(R u7 Z1135 7),(R (R Z5400 u112 112) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R (R Z7401 u80 80) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4457 u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,(R Z5556 u120 120),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),Z6770,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z7668,Z3322,Z3322⟩⟩,⟨⟨Z705,(R Z4654 u112 112),Z705,Z705⟩,⟨(R u127 Z1589 127),(R Z5672 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2444 127),Z6895,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1015 84),(R Z5270 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1831,(R (R Z5847 u112 112) u120 120),Z1831,Z1831⟩,⟨(R u84 Z2701 84),Z7185,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z326 71),Z4283,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,(R Z5440 u120 120),Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z6526,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7463 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4498 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1395,(R (R Z5595 u100 100) u120 120),Z1395,Z1395⟩,⟨(R u108 Z2220 108),Z6798,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3376,(R Z7754 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),Z4685,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5695 u100 100) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6922 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,⟨Z1056,(R Z5310 u120 120),Z1056,Z1056⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨(R (R Z2771 u119 119) u125 125),Z7269,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4346,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5479,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2047,(R Z6710 u119 119),Z2047,Z2047⟩,⟨(R u121 Z3059 121),(R Z7526 u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,Z4559,Z625,Z625⟩,⟨Z1484,Z5623,Z1484,Z1484⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6845 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,Z7815,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),(R Z4972 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R (R Z5735 u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,Z6954,Z2596,Z2596⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),Z5034,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1761 u100 100),(R Z5793 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2642,Z7011,Z2642,Z2642⟩⟩,⟨⟨(R Z269 u8 8),Z3887,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1114,Z5371,Z1114,Z1114⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R u64 Z2883 64),Z7336,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z460,Z4416,Z460,Z460⟩,⟨(R Z1336 u92 92),(R Z5522 u100 100),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2117 121),Z6750,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7605,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z683,(R Z4612 u120 120),Z683,Z683⟩,⟨Z1556,(R Z5658 u100 100),Z1556,Z1556⟩,⟨(R Z2396 u112 112),(R Z6877 u119 119),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3738,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),Z5233,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1813 u100 100),(R Z5825 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2669,(R Z7074 u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z312 7),Z4224,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z5409 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1972,(R Z6410 u92 92),Z1972,Z1972⟩,⟨(R u121 Z2951 121),(R Z7415 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,Z4464,Z485,Z485⟩,⟨Z1378,(R (R Z5569 u112 112) u120 120),Z1378,Z1378⟩,⟨(R u108 Z2177 108),Z6774,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3331,(R Z7694 u92 92),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z714 7),(R Z4660 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),(R (R Z5680 u100 100) u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u64 Z2464 64),(R Z6900 u119 119),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5283,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1840 u44 44),Z5855,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2735,(R Z7197 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4307,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u8 8),(R (R Z5447 u100 100) u112 112),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u71 Z2007 71),(R Z6550 u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R (R Z7473 u80 80) u119 119),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4514,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5604,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R u108 Z2225 108),(R Z6808 u92 92),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3385,(R (R Z7768 u92 92) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z774,(R Z4700 u120 120),Z774,Z774⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),(R Z5700 u100 100),(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3595⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3830,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1073,(R Z5320 u112 112),Z1073,Z1073⟩,⟨Z1902,(R Z5990 u92 92),Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z7284,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4359 u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),(R Z5489 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u8 8),(R Z6716 u80 80),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z3089 64),Z7539,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z637,Z4566,Z637,Z637⟩,⟨(R Z1495 u125 125),Z5630,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,Z6849,Z2325,Z2325⟩,⟨Z3451,Z7825,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z853 65),(R Z4984 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5750 u120 120),Z1712,Z1712⟩,⟨Z2608,Z6968,Z2608,Z2608⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R Z5040 u112 112),Z910,Z910⟩,⟨Z1765,(R (R Z5799 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2649,(R Z7026 u119 119),Z2649,Z2649⟩⟩,⟨⟨Z288,Z4059,Z288,Z288⟩,⟨Z1123,(R Z5387 u120 120),Z1123,Z1123⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6294 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z7347,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z469 76),Z4435,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1340 u92 92),(R Z5527 u100 100),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2125 121),Z6757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7616,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z695,Z4627,Z695,Z695⟩,⟨Z1574,(R Z5663 u100 100),Z1574,Z1574⟩,⟨Z2406,Z6887,Z2406,Z2406⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5242,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1817,(R Z5835 u120 120),Z1817,Z1817⟩,⟨Z2677,(R Z7097 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4244 u120 120),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1149 7),(R Z5428 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,Z6430,Z1976,Z1976⟩,⟨(R u121 Z2956 121),(R (R Z7444 u80 80) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z509,(R Z4477 u100 100),Z509,Z509⟩,⟨Z1385,(R Z5584 u120 120),Z1385,Z1385⟩,⟨Z2207,(R (R Z6783 u80 80) u92 92),Z2207,Z2207⟩,⟨Z3352,(R Z7736 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4665 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1611,(R Z5685 u100 100),Z1611,Z1611⟩,⟨(R u57 Z2509 57),Z6910,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R Z5292 u112 112),Z1025,Z1025⟩,⟨Z1873,(R Z5863 u120 120),Z1873,Z1873⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7217 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4328,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5462,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2018 71),(R Z6626 u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R (R Z7482 u80 80) u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4528 u112 112),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1447,(R Z5610 u112 112),Z1447,Z1447⟩,⟨Z2233,Z6816,Z2233,Z2233⟩,⟨Z3408,Z7777,Z3408,Z3408⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4722 u120 120),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u1 Z1669 1),(R Z5710 u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2560,(R Z6934 u80 80),Z2560,Z2560⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z5341,Z1077,Z1077⟩,⟨Z1909,Z6010,Z1909,Z1909⟩,⟨Z2826,(R (R Z7297 u80 80) u92 92),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R Z4375 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5496 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6723,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u126 Z3204 126),(R Z7568 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z647,(R Z4578 u120 120),Z647,Z647⟩,⟨(R u126 Z1530 126),(R (R Z5635 u112 112) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z6858,Z2339,Z2339⟩,Z3458⟩,⟨⟨Z864,(R (R Z4995 u100 100) u112 112),Z864,Z864⟩,⟨Z1729,(R Z5765 u120 120),Z1729,Z1729⟩,⟨Z2613,Z6975,Z2613,Z2613⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R Z5014 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R Z5772 u112 112),Z1746,Z1746⟩,⟨Z2626,(R Z6993 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5350,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1921,Z6050,Z1921,Z1921⟩,⟨Z2838,(R Z7302 u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),Z4398,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5504,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6729,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3209 126),(R Z7589 u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z653,Z4591,Z653,Z653⟩,⟨(R u126 Z1541 126),(R Z5647 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2347 u125 125),Z6864,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5054 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨(R Z2662 u119 119),(R Z7058 u92 92),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z295,(R Z4096 u112 112),Z295,Z295⟩,⟨Z1128,(R Z5397 u112 112),Z1128,Z1128⟩,⟨Z1960,Z6350,Z1960,Z1960⟩,⟨(R u57 Z2940 57),Z7372,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z478 76),Z4447,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1348,Z5540,Z1348,Z1348⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6763 u119 119),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3318,(R Z7649 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z702 u80 80),(R Z4650 u112 112),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u127 Z1583 127),(R Z5668 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2439 127),Z6892,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R (R Z5251 u100 100) u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R Z5843 u112 112),Z1825,Z1825⟩,⟨(R Z2691 u20 20),Z7158,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4267 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z5436 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6502,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7450 u80 80) u92 92),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z519,(R Z4490 u100 100),Z519,Z519⟩,⟨(R Z1390 u92 92),(R (R Z5591 u100 100) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2214 u44 44),(R (R Z6792 u80 80) u119 119),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3372,(R Z7749 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z4681 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1625 64),(R (R Z5691 u100 100) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 Z2525 57),Z6919,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3808,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5300 u120 120),Z1049,Z1049⟩,⟨Z1893,Z5958,Z1893,Z1893⟩,⟨(R (R Z2767 u119 119) u125 125),Z7265,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R Z386 u80 80),Z4339,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1239 57),(R Z5474 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z6682,Z2041,Z2041⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7502 u92 92),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z615,Z4547,Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),Z5617,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6840 u92 92),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3425,Z7806,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z823 1),(R Z4959 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5730,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6941 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3679,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R Z5026 u120 120),Z899,Z899⟩,⟨Z1758,(R Z5783 u120 120),Z1758,Z1758⟩,⟨Z2635,(R Z6998 u92 92),Z2635,Z2635⟩⟩,⟨⟨Z266,Z3868,Z266,Z266⟩,⟨Z1105,(R (R Z5356 u100 100) u112 112),Z1105,Z1105⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨(R Z2849 u63 63),Z7329,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z440,(R Z4412 u120 120),Z440,Z440⟩,⟨Z1319,(R Z5514 u112 112),Z1319,Z1319⟩,⟨(R u57 Z2102 57),(R Z6738 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R Z7594 u92 92),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4598,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5655 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2391 126),Z6869,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z947 84),(R Z5219 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1803,(R Z5818 u112 112),Z1803,Z1803⟩,⟨Z2666,Z7063,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z308 7),Z4201,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5401 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,Z6390,Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R Z7404 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4459 u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1363,Z5557,Z1363,Z1363⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6771,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3323,Z7676,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R Z4655 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),(R (R Z5673 u100 100) u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2446 127),Z6896,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5274 u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1834,(R Z5848 u112 112),Z1834,Z1834⟩,⟨(R u84 Z2707 84),(R (R Z7192 u80 80) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4287 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,Z5441,Z1191,Z1191⟩,⟨(R u7 Z1995 7),(R Z6530 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7466 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4502 u100 100) u120 120),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1398,(R Z5596 u100 100),Z1398,Z1398⟩,⟨(R u108 Z2222 108),Z6799,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3380,(R Z7760 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),Z4687,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z5696 u100 100),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u121 Z2542 121),Z6923,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3823,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1058,Z5314,Z1058,Z1058⟩,⟨Z1898,Z5978,Z1898,Z1898⟩,⟨(R u126 Z2803 126),Z7273,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4348,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1265 121),(R Z5485 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u8 8),Z6713,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z3060 121),(R Z7528 u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z628,Z4560,Z628,Z628⟩,⟨Z1485,(R Z5625 u112 112),Z1485,Z1485⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6846 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7817 u119 119),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z847 65),(R Z4976 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5736 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,Z6959,Z2602,Z2602⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),(R Z5036 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1762 u100 100),(R Z5796 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2643,Z7014,Z2643,Z2643⟩⟩,⟨⟨(R Z270 u8 8),(R Z3946 u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1118,(R Z5375 u112 112),Z1118,Z1118⟩,⟨(R (R Z1945 u46 46) u54 54),Z6198,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,Z7337,Z2884,Z2884⟩⟩,⟨⟨(R Z461 u12 12),(R Z4422 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1337 u92 92),(R Z5524 u100 100),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2119 121),Z6751,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7607,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z685,Z4615,Z685,Z685⟩,⟨Z1558,(R Z5659 u100 100),Z1558,Z1558⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5235 u100 100),Z958,Z958⟩,⟨(R Z1814 u100 100),Z5826,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,(R Z7075 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z314 7),(R Z4227 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5412 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1973,Z6414,Z1973,Z1973⟩,⟨(R u121 Z2952 121),(R Z7416 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z486,(R Z4470 u100 100),Z486,Z486⟩,⟨Z1379,(R Z5570 u112 112),Z1379,Z1379⟩,⟨Z2187,(R Z6778 u119 119),Z2187,Z2187⟩,⟨Z3337,Z7705,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4662 u112 112) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1598 127),(R Z5681 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u64 Z2474 64),Z6905,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5285 u112 112),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1842 u44 44),(R Z5857 u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7208,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4308,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u8 8) u20 20),(R (R Z5451 u100 100) u120 120),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u71 Z2010 71),(R Z6562 u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z7474 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4516,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5605 u120 120),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2226,Z6810,Z2226,Z2226⟩,⟨Z3386,Z7769,Z3386,Z3386⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z4711 u120 120),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1659,(R (R Z5702 u100 100) u120 120),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6927,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3833,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1074,(R Z5324 u120 120),Z1074,Z1074⟩,⟨Z1903,Z5998,Z1903,Z1903⟩,⟨(R u126 Z2816 126),Z7285,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4360 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1274 121),(R Z5490 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6717,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7541,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z638,Z4568,Z638,Z638⟩,⟨(R Z1496 u125 125),(R Z5632 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z6851,Z2332,Z2332⟩,⟨Z3454,(R Z7826 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z854 65),(R Z4988 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5754 u112 112),Z1723,Z1723⟩,⟨Z2610,(R Z6972 u92 92),Z2610,Z2610⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,(R Z5044 u120 120),Z915,Z915⟩,⟨Z1767,(R Z5800 u112 112),Z1767,Z1767⟩,⟨Z2655,Z7028,Z2655,Z2655⟩⟩,⟨⟨Z290,Z4071,Z290,Z290⟩,⟨Z1124,Z5388,Z1124,Z1124⟩,⟨Z1951,(R Z6318 u80 80),Z1951,Z1951⟩,⟨Z2888,(R Z7353 u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z470 76),Z4439,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1341,(R Z5528 u100 100),Z1341,Z1341⟩,⟨(R u121 Z2126 121),Z6758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7624,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z696,(R Z4639 u120 120),Z696,Z696⟩,⟨(R Z1575 u63 63),(R Z5664 u100 100),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2408,Z6888,Z2408,Z2408⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),Z5243,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1819,(R Z5838 u112 112),Z1819,Z1819⟩,⟨Z2678,(R Z7129 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z318 71),Z4247,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5429,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z7445 u80 80) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z512,(R Z4483 u100 100),Z512,Z512⟩,⟨Z1386,(R Z5587 u100 100),Z1386,Z1386⟩,⟨Z2209,(R Z6785 u80 80),Z2209,Z2209⟩,⟨Z3353,(R Z7741 u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4666 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1612,(R (R Z5687 u100 100) u112 112),Z1612,Z1612⟩,⟨(R u57 Z2512 57),Z6911,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,(R Z5293 u112 112),Z1028,Z1028⟩,⟨Z1874,Z5864,Z1874,Z1874⟩,⟨Z2752,Z7222,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z364 71),Z4330,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),Z5464,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),Z6634,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7491 u92 92),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z599,Z4530,Z599,Z599⟩,⟨Z1459,Z5612,Z1459,Z1459⟩,⟨(R u108 Z2271 108),Z6822,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3413,Z7798,Z3413,Z3413⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z4723 u120 120),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u1 Z1672 1),(R Z5714 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,(R (R Z6936 u80 80) u92 92),Z2576,Z2576⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5344,Z1079,Z1079⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨Z2828,(R Z7298 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z421 65),Z4383,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6724,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u126 Z3205 126),Z7575,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z649,(R Z4579 u120 120),Z649,Z649⟩,⟨(R u126 Z1533 126),(R Z5636 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2342 u125 125),Z6860,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3467⟩,⟨⟨Z869,(R (R Z4999 u100 100) u120 120),Z869,Z869⟩,⟨Z1734,(R Z5768 u112 112),Z1734,Z1734⟩,⟨Z2619,Z6976,Z2619,Z2619⟩,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29984 ok29984)
