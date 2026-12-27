import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s15549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 134703462531104) (lf 90117) (lf 90117)) (lf 1351106279510409228) (lf 1603338648727339044) (lf 136347898544139)) (node (node (lf 253969) (lf 882780298318970888) (lf 253969) (lf 253969)) (lf 31339772813353) (lf 974931) (lf 136347898544168)) (node (node (lf 12349259924) (lf 8560145016600784257046) (lf 12349259924) (lf 12349259924)) (lf 15369543813) (lf 8523800671) (lf 1053944574903140410)) (node (lf 1351717) (lf 1098999269653364884) (lf 3440955) (lf 1130494775062216712))) (node (node (node (lf 1597603) (lf 1103483074916057126) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 61029808136231) (lf 8486484144393913319452)) (node (node (lf 1543675923) (lf 8560181037701221892104) (lf 1543675923) (lf 1543675923)) (lf 9224227824150620029082) (lf 2056371) (lf 837768495193604148)) (node (node (lf 837756402579759250) (lf 7305793448880598712356) (lf 837756402579759250) (lf 837756402579759250)) (lf 1908935) (lf 3326217) (lf 9150566961834990714964)) (node (lf 1026919682631049348) (lf 66526426882133) (lf 3490125) (lf 137998104789004))) (node (node (node (lf 13221601413) (lf 1130507972423172152) (lf 13221601413) (lf 13221601413)) (lf 12148170899) (lf 66528037642343) (lf 1035926877187244072)) (node (node (lf 10182981046450943836164) (lf 8191020978444014092300) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819325111) (lf 7986798679) (lf 8486340043499488362550)) (node (node (lf 990895282651824268) (lf 8560145035292481929272) (lf 990895282651824268) (lf 990895282651824268)) (lf 128657491845314) (lf 3227927) (lf 1053962167089184858)) (node (lf 22542605918217) (lf 14832853149) (lf 3342687) (lf 1130494776001740822))) (node (node (node (lf 1188972292462395396) (lf 1103509465343000646) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 9002857885867424645268) (lf 15906726061) (lf 116556688949288)) (node (node (lf 10256777031044682629126) (lf 7305793435686459179020) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14161584323) (lf 136905708437688) (lf 9150639002936354357302)) (node (lf 14966579351) (lf 14698586323) (lf 3408169) (lf 1117019159479058534)) (node (lf 57727649128457) (lf 6913040483) (lf 3424627) (lf 1130500273828397082)))) (node (node (node (node (lf 286731) (lf 138004682096672) (lf 286731) (lf 286731)) (lf 11611185293) (lf 130307766132901) (lf 1116978477548240924)) (node (node (lf 647199) (lf 8560027915313891016712) (lf 647199) (lf 647199)) (lf 12416639157) (lf 679987) (lf 94566456328236)) (node (node (lf 1269787) (lf 6789149501329412243482) (lf 1269787) (lf 1269787)) (lf 12027664488512300269574) (lf 1040497) (lf 102263038017594)) (node (lf 55528894341157) (lf 1761367) (lf 3350935) (lf 1130511267736879112))) (node (node (node (lf 1409359877) (lf 1130514568285077542) (lf 1409359877) (lf 1409359877)) (lf 26941189365801) (lf 131407277777063) (lf 8634112140179386712092)) (node (node (lf 10403094675) (lf 5534689831825006821388) (lf 10403094675) (lf 10403094675)) (lf 12685107357) (lf 9224480056518695862450) (lf 963869284760207412)) (node (node (lf 981886983952621714) (lf 8560081975002093977638) (lf 981886983952621714) (lf 981886983952621714)) (lf 1613961) (lf 3260685) (lf 1117009263874408532)) (node (lf 88858040197222780681601030) (lf 52232909840411) (lf 3490133) (lf 1130514566540247052))) (node (node (node (lf 73735) (lf 1130525564609478712) (lf 73735) (lf 73735)) (lf 12550824099) (lf 62129454227497) (lf 1026920777309929512)) (node (node (lf 117110136283283) (lf 828739301008474124) (lf 117110136283283) (lf 117110136283283)) (lf 105015844192414) (lf 16712130775) (lf 1116992771199696950)) (node (node (lf 4228128799) (lf 8560289150480558047288) (lf 4228128799) (lf 4228128799)) (lf 182524098199564) (lf 3162395) (lf 119855224062042)) (node (lf 57727649128487) (lf 1826911) (lf 3457381) (lf 1130512368188047382))) (node (node (node (lf 221195) (lf 1130534361910591562) (lf 221195) (lf 221195)) (lf 31339772698647) (lf 62129856929895) (lf 1117012562409111592)) (node (node (lf 14429642899) (lf 6494001592850987663380) (lf 14429642899) (lf 14429642899)) (lf 14161633475) (lf 2056411) (lf 1116992771602710582)) (node (lf 158331889238044) (lf 14430134467) (lf 3522861) (lf 128651317084266)) (node (lf 15772000419) (lf 15504023779) (lf 3449251) (lf 1130514567479771162)))) (node (node (node (node (lf 548899) (lf 1130504672546062372) (lf 548899) (lf 548899)) (lf 130304007577765) (lf 9003074085041039229092) (lf 8043600157037493141532)) (node (node (lf 1294470) (lf 8560036922513145774088) (lf 1294470) (lf 1294470)) (lf 1515701) (lf 2007267) (lf 1026915281496997932)) (node (node (lf 85232590831888008332066826) (lf 1044931877552914464) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 98531217821735768159698950) (lf 3227907) (lf 125352782102604)) (node (lf 99517413499013) (lf 52232641372183) (lf 3211591) (lf 134699301928968))) (node (node (node (lf 2483134469) (lf 1103509463195516966) (lf 2483134469) (lf 2483134469)) (lf 91882494582086001678942224) (lf 8781695141208057757862) (lf 9150638988642703196188)) (node (node (lf 12013723795) (lf 6124985642184786214924) (lf 12013723795) (lf 12013723795)) (lf 12685058221) (lf 2007221) (lf 1035926877858742324)) (node (node (lf 15944730714125) (lf 828753596807315494) (lf 15944730714125) (lf 15944730714125)) (lf 1663051) (lf 3244303) (lf 9150639020528540401750)) (node (lf 88859811120685952352403462) (lf 122610245066907) (lf 3342681) (lf 1130488178797658132))) (node (node (node (lf 1122439) (lf 1130514569895690302) (lf 1122439) (lf 1122439)) (lf 1387139475112869924) (lf 15638257893) (lf 102262098051112)) (node (node (lf 12147925125) (lf 7305649320498383061004) (lf 12147925125) (lf 12147925125)) (lf 12752191664) (lf 16577650871) (lf 8634058111277509328950)) (node (node (lf 6375596059) (lf 8781695125257353756746) (lf 6375596059) (lf 6375596059)) (lf 7449731147) (lf 3211553) (lf 1035953267077333092)) (node (lf 31339370061861) (lf 105785658223678075989245982) (lf 3424615) (lf 1103509462121775126))) (node (node (node (lf 80999653353768227677749252) (lf 1103512766159634536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 105015642742935) (lf 62129856897103) (lf 125352782102568)) (node (node (lf 118209782145171) (lf 8560172037099036901396) (lf 118209782145171) (lf 118209782145171)) (lf 55531042086981) (lf 2056381) (lf 102263037722682)) (node (lf 2617548835) (lf 1744981) (lf 3375413) (lf 1103464381204840456)) (node (lf 15704883362) (lf 15772475619) (lf 3416479) (lf 137999715434528)))) (node (node (node (node (lf 1597573) (lf 1130525563267301412) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 1892455) (lf 8633913981795782049820)) (node (node (lf 2214731785) (lf 8560117987306438590472) (lf 2214731785) (lf 2214731785)) (lf 1414164371814629402) (lf 2023635) (lf 8412535051706494795828)) (node (node (lf 102814874558611) (lf 8560036937906308562980) (lf 102814874558611) (lf 102814874558611)) (lf 127008023044291) (lf 3211529) (lf 136347495825484)) (node (lf 810742502000967812) (lf 1108007568553951382) (lf 3342663) (lf 1130531058946473992))) (node (node (node (lf 10000343173) (lf 1130514568956166192) (lf 10000343173) (lf 10000343173)) (lf 3959873587) (lf 1908841) (lf 1116978477951549468)) (node (node (lf 7748434236364146507923) (lf 7231790286609372577804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638576148527) (lf 8121147447) (lf 1053941277307781172)) (node (node (lf 846763051944411276) (lf 1044926379995103270) (lf 846763051944411276) (lf 846763051944411276)) (lf 129207314768067) (lf 3178773) (lf 9150612001129799385178)) (node (lf 1035927981061849222) (lf 9224371956933029675162) (lf 3473755) (lf 134700240994326))) (node (node (node (lf 1122313) (lf 1130531062570352702) (lf 1122313) (lf 1122313)) (lf 1387139475112755220) (lf 15906726091) (lf 8456339496)) (node (node (lf 117110136283269) (lf 6789149493632830849036) (lf 117110136283269) (lf 117110136283269)) (lf 5033730115) (lf 8121032761) (lf 8634112154473037873206)) (node (lf 10671579287) (lf 5839167571) (lf 3227943) (lf 125352782200932)) (node (lf 57728185999397) (lf 122610245099679) (lf 3539307) (lf 137999044313114))) (node (node (node (lf 10470137988) (lf 6493920521460625080328) (lf 10470137988) (lf 10470137988)) (lf 9076626847213796245654) (lf 1958122) (lf 1117021358502264872)) (node (node (lf 12416376969) (lf 6789149499130388987926) (lf 12416376969) (lf 12416376969)) (lf 15369543875) (lf 1941725) (lf 9150611983537613340730)) (node (lf 15235063971) (lf 1531270608053633044) (lf 3506485) (lf 137997836353544)) (node (lf 1417261) (lf 15772442787) (lf 136347495825419) (lf 134702522892320))))) (node (node (node (node (node (lf 155653) (lf 16442392608) (lf 155653) (lf 155653)) (lf 11879686309) (lf 1603336999258325028) (lf 85767007567900)) (node (node (lf 385041) (lf 1044909887320227848) (lf 385041) (lf 385041)) (lf 66524279136309) (lf 974899) (lf 9150395803058917769260)) (node (node (lf 101165137297544) (lf 8560172038198548529174) (lf 101165137297544) (lf 101165137297544)) (lf 125908377182341) (lf 8523735135) (lf 9150639005135377612858)) (node (lf 29140078370853) (lf 1098995421161226388) (lf 3506491) (lf 1130504670667014152))) (node (node (node (lf 873787397950718084) (lf 1130504672680280102) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 108203214782563847118798886) (lf 981870489130188828)) (node (node (lf 1812111379) (lf 8781541966586139164680) (lf 1812111379) (lf 1812111379)) (lf 1548475) (lf 1859795) (lf 1116991671688069172)) (node (node (lf 981871590655615122) (lf 7453367401470543560740) (lf 981871590655615122) (lf 981871590655615122)) (lf 1630345) (lf 3178765) (lf 9150611997831264501844)) (node (lf 30239321546787) (lf 189121973370964) (lf 3375445) (lf 1130493675819008012))) (node (node (node (lf 11074183301) (lf 1103490772705525816) (lf 11074183301) (lf 11074183301)) (lf 12550856883) (lf 62129454243881) (lf 98963563118632)) (node (node (lf 10537312403) (lf 8559955859918876213260) (lf 10537312403) (lf 10537312403)) (lf 12819325087) (lf 7986798647) (lf 8633913996089433210934)) (node (node (lf 1302559) (lf 8560172056890246201400) (lf 1302559) (lf 1302559)) (lf 128657491845314) (lf 3277079) (lf 9150639022727563657306)) (node (lf 57727112241189) (lf 1810645) (lf 3514795) (lf 1130500273559961622))) (node (node (node (lf 1188972292932182022) (lf 1130531063107223622) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 1499191) (lf 15906676909) (lf 117655261069352)) (node (node (lf 10256777044239291965446) (lf 7453367388276404027404) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 15235326147) (lf 1121531563521933496) (lf 1053942376819408950)) (node (lf 14966841503) (lf 14295916739) (lf 3522857) (lf 126452293828710)) (node (lf 57728185999369) (lf 7181475939) (lf 3539315) (lf 1130504671874973722)))) (node (node (node (node (lf 548875) (lf 1103473179177041956) (lf 548875) (lf 548875)) (lf 15906218149) (lf 128108474179749) (lf 85770363011100)) (node (node (lf 647215) (lf 6494001586253917896712) (lf 647215) (lf 647215)) (lf 12416639157) (lf 1666396739890462770) (lf 954857687458938924)) (node (node (lf 50029725442067) (lf 8560036932408750424090) (lf 50029725442067) (lf 50029725442067)) (lf 12027736546106338197510) (lf 991345) (lf 1116994970625966138)) (node (lf 99517413499043) (lf 52232775721031) (lf 3547567) (lf 1103490769484300296))) (node (node (node (lf 2483101701) (lf 134701315194918) (lf 2483101701) (lf 2483101701)) (lf 26941055115281) (lf 128108608413863) (lf 1035913683719208988)) (node (node (lf 12013707411) (lf 5682263784414951669772) (lf 12013707411) (lf 12013707411)) (lf 1548469) (lf 2040053) (lf 1026919678603984948)) (node (node (lf 1286173) (lf 7231952430489609371686) (lf 1286173) (lf 1286173)) (lf 15637979273) (lf 3293453) (lf 116556689178708)) (node (lf 88859811084653856798556166) (lf 1558297154224275530) (lf 3539285) (lf 1103509461450686476))) (node (node (node (lf 188423) (lf 1103509464403476536) (lf 188423) (lf 188423)) (lf 12550824083) (lf 66527500738601) (lf 100063074762792)) (node (node (lf 10537312389) (lf 882782497342226444) (lf 10537312389) (lf 10537312389)) (lf 12819308721) (lf 16712130743) (lf 100064014467126)) (node (node (lf 6375612447) (lf 8781695115361749106744) (lf 6375612447) (lf 6375612447)) (lf 182524098150412) (lf 3195163) (lf 1117012562812010586)) (node (lf 31338833174537) (lf 69825364451415) (lf 3506533) (lf 1130514567211335702))) (node (node (node (lf 614411) (lf 134705744511064) (lf 614411) (lf 614411)) (lf 34638307581975) (lf 69826572574827) (lf 1035953265466703912)) (node (node (lf 12282224791) (lf 6789149498030877360148) (lf 12282224791) (lf 12282224791)) (lf 15235375299) (lf 2056379) (lf 1035930175722324026)) (node (lf 158331889238032) (lf 14430134419) (lf 3178801) (lf 1117021358905032810)) (node (lf 15772115117) (lf 15772459235) (lf 3539321) (lf 1130525562596212762)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1103486373316771876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304007577741) (lf 9003056068993060733092) (lf 8486322014807327686684)) (node (node (lf 1140957193) (lf 8781397851398063046664) (lf 1140957193) (lf 1140957193)) (lf 2039993) (lf 2007251) (lf 1116987273641852972)) (node (node (lf 85232590957989897410068490) (lf 1044942872669356064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14430036163) (lf 3252619) (lf 126451354222668)) (node (lf 125906229502117) (lf 122609976533143) (lf 3227975) (lf 137997836812296))) (node (node (node (lf 4630618117) (lf 1130531060959739942) (lf 4630618117) (lf 4630618117)) (lf 1450156) (lf 9076843046387410583718) (lf 1053928083168247836)) (node (node (lf 14161207443) (lf 6493920523659648335884) (lf 14161207443) (lf 14161207443)) (lf 12685058205) (lf 8523817079) (lf 1035926878798266420)) (node (node (lf 18143888187405) (lf 8191183122324250886182) (lf 18143888187405) (lf 18143888187405)) (lf 58829040083011) (lf 3260687) (lf 1117010363386036310)) (node (lf 127005875298467) (lf 122610245001371) (lf 3359067) (lf 1130494775867523092))) (node (node (node (lf 1237127) (lf 134702925807678) (lf 1237127) (lf 1237127)) (lf 1387139475112869908) (lf 136355080093924) (lf 1116994970222805032)) (node (node (lf 14295408773) (lf 738667310608580620) (lf 14295408773) (lf 14295408773)) (lf 12617973936) (lf 1117028512710705334) (lf 981884781841825846)) (node (lf 4228112407) (lf 6375989319) (lf 3244321) (lf 1053967664647323748)) (node (lf 26940786647049) (lf 14967070935) (lf 3391851) (lf 1130531059885998102))) (node (node (node (lf 81000833945388945089052676) (lf 1130534363923857512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 7010591510958326464662) (lf 69826438324327) (lf 126451354222632)) (node (node (lf 7896026205551422750854) (lf 8781559987581718446100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 55530505150469) (lf 2007277) (lf 8634031091878768312378)) (node (lf 11208532131) (lf 48933972254741) (lf 3391797) (lf 1130485978969063432)) (node (lf 15704998060) (lf 15504007363) (lf 3383707) (lf 134701314785312)))) (node (node (node (node (lf 1335431) (lf 1103509463061299236) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 61029942616135) (lf 837755301054070812)) (node (node (lf 3288473609) (lf 7305793433487435923464) (lf 3288473609) (lf 3288473609)) (lf 172627285393434) (lf 2023603) (lf 9150404814656219037748)) (node (node (lf 120409073885339) (lf 6789194542823244169252) (lf 120409073885339) (lf 120409073885339)) (lf 1035945575395639430) (lf 3227913) (lf 8456634444)) (node (lf 1026919682631049378) (lf 1108003719927611542) (lf 3162443) (lf 1130534357481406472))) (node (node (node (lf 11074084997) (lf 1130525564072607792) (lf 11074084997) (lf 11074084997)) (lf 12282405043) (lf 62129454243941) (lf 1116987273641295912)) (node (node (lf 1220629) (lf 7305577262904345001996) (lf 1220629) (lf 1220629)) (lf 69823216705591) (lf 8523800679) (lf 1116991671688364084)) (node (node (lf 990878240020267148) (lf 8560289140584953397286) (lf 990878240020267148) (lf 990878240020267148)) (lf 14631395522) (lf 3195157) (lf 8634112174264247173210)) (node (lf 1035927981061849222) (lf 9224362949183415074970) (lf 3490139) (lf 137998775877654))) (node (node (node (lf 9740061023700435124228) (lf 1130534361105285182) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716973625493) (lf 16040943819) (lf 1035944469373550632)) (node (node (lf 7822230220957683957892) (lf 8560081960708442816524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5033746499) (lf 66527500640313) (lf 1035927977370370102)) (node (lf 12819095707) (lf 6107603027) (lf 3260711) (lf 1117018060370149476)) (node (lf 57727112224777) (lf 122610177982622) (lf 3285391) (lf 1103472078994309146))) (node (node (node (lf 11543879812) (lf 8559955857719852957704) (lf 11543879812) (lf 11543879812)) (lf 9076653869361651826838) (lf 1958118) (lf 128651317035048)) (node (node (lf 12416360585) (lf 8560036930209727168534) (lf 12416360585) (lf 12416360585)) (lf 125908377182403) (lf 1941693) (lf 8634112156672061128762)) (node (lf 1368227) (lf 1531272257522401300) (lf 3522869) (lf 1103472077786349576)) (node (lf 26941055082509) (lf 1876069) (lf 9060728944) (lf 138001057775648))))) (node (node (node (node (node (lf 286725) (lf 138003608223776) (lf 286725) (lf 286725)) (lf 11879686285) (lf 1603338648727093284) (lf 981870486713860124)) (node (node (lf 647185) (lf 6125057697579801018376) (lf 647185) (lf 647185)) (lf 66524279136297) (lf 811091) (lf 810742499382820908)) (node (node (lf 12349259912) (lf 828746997589868570) (lf 12349259912) (lf 12349259912)) (lf 1026937276495052932) (lf 69826438225983) (lf 1053944575842664506)) (node (lf 55528357437477) (lf 9003002017000365523092) (lf 3244351) (lf 1103486371437723656))) (node (node (node (lf 1089541) (lf 1130507971215212582) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 108203214755541699262988326) (lf 9150611967044938924060)) (node (node (lf 1812127763) (lf 8560199052099731406856) (lf 1812127763) (lf 1812127763)) (lf 12685107381) (lf 1859763) (lf 98964502839348)) (node (node (lf 981886983952629915) (lf 8560172045895129923620) (lf 981886983952629915) (lf 981886983952629915)) (lf 15637995657) (lf 3195149) (lf 1035944470044786772)) (node (lf 30239724216359) (lf 189124053770326) (lf 3391829) (lf 1130494775330652172))) (node (node (node (lf 13221666949) (lf 134702523154488) (lf 13221666949) (lf 13221666949)) (lf 12282388643) (lf 66527500754985) (lf 1116991671687872552)) (node (node (lf 12147925139) (lf 8781316788803793485836) (lf 12147925139) (lf 12147925139)) (lf 12819292319) (lf 7986667575) (lf 9150422830154240180278)) (node (node (lf 2214846491) (lf 8560181064089500958776) (lf 2214846491) (lf 2214846491)) (lf 42336231399437) (lf 3293463) (lf 1053962168028708954)) (node (lf 31339370061863) (lf 1810589) (lf 3375461) (lf 1103483073842315286))) (node (node (node (lf 1122437) (lf 1130534361642156102) (lf 1122437) (lf 1122437)) (lf 34638441930791) (lf 130307833233580) (lf 117656200593448)) (node (node (lf 84023517546408279781031942) (lf 8560172032700990390284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 13624729795) (lf 136905574121656) (lf 1116992771199991862)) (node (lf 1297054836638056464) (lf 14295916691) (lf 3457325) (lf 1117019159881777254)) (node (lf 89464347826477860678582308) (lf 6778806307) (lf 3252619) (lf 1130507970409906202)))) (node (node (node (node (lf 286739) (lf 1130494776941264932) (lf 286739) (lf 286739)) (lf 15906218125) (lf 130307497435301) (lf 774704906270769180)) (node (node (lf 81605370723245044590002182) (lf 6789149491433807593480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1515703) (lf 2023669) (lf 9150548925446248644652)) (node (node (lf 50031738724379) (lf 8560081968405024210970) (lf 50031738724379) (lf 50031738724379)) (lf 12027736550504384708614) (lf 3195139) (lf 116556688949324)) (node (lf 125905692565667) (lf 52232775720983) (lf 3195205) (lf 1130512367248523272))) (node (node (node (lf 4630585349) (lf 137999850078246) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 9076870068535266394310) (lf 1035913684658733084)) (node (node (lf 14161191059) (lf 666609712812425228) (lf 14161191059) (lf 14161191059)) (lf 1548461) (lf 2007269) (lf 9150611980239078457396)) (node (node (lf 18143888236565) (lf 7305739406784581795878) (lf 18143888236565) (lf 18143888236565)) (lf 1908873) (lf 3162383) (lf 1117009264277127252)) (node (lf 88859811120682653817520134) (lf 1558297154224275482) (lf 3178841) (lf 1130534357749841932))) (node (node (node (lf 319495) (lf 1103512762938409016) (lf 319495) (lf 319495)) (lf 6863008549520194945170) (lf 66528037642281) (lf 1116992771199516712)) (node (node (lf 12147990677) (lf 1044912086343483404) (lf 12147990677) (lf 12147990677)) (lf 12752224440) (lf 16577781975) (lf 8634040096878999814198)) (node (node (lf 2080595991) (lf 8560181070686570725444) (lf 2080595991) (lf 2080595991)) (lf 5302214727) (lf 3490077) (lf 1035953266137808996)) (node (lf 57728185999399) (lf 12913148743045081579550) (lf 3539301) (lf 134700241453078))) (node (node (node (lf 1155085) (lf 1103509466953613406) (lf 1155085) (lf 1155085)) (lf 93696104730989123407855654) (lf 62129856929871) (lf 125351842578472)) (node (node (lf 14429708439) (lf 8560036929110215540756) (lf 14429708439) (lf 14429708439)) (lf 8338874188302428700867) (lf 2056429) (lf 1053944574500241466)) (node (lf 158331889221648) (lf 14698569923) (lf 3244337) (lf 136347898544240)) (node (lf 15772115107) (lf 15369789635) (lf 3187075) (lf 1130534358689366042)))) (node (node (node (node (lf 1204357) (lf 1130507971080994852) (lf 1204357) (lf 1204357)) (lf 103915460010125) (lf 9003074083391570215076) (lf 8633895967397272535068)) (node (node (lf 2214731789) (lf 6789194527430081380360) (lf 2214731789) (lf 2214731789)) (lf 1531963) (lf 2056439) (lf 94566456623148)) (node (node (lf 102815008792731) (lf 6494001601647080685604) (lf 102815008792731) (lf 102815008792731)) (lf 15503777987) (lf 3318163) (lf 1117019159478976588)) (node (lf 125905692565637) (lf 1108007568553951430) (lf 3260743) (lf 1130525561388253192))) (node (node (node (lf 4630683653) (lf 1130534359494672422) (lf 4630683653) (lf 4630683653)) (lf 3691421747) (lf 9076870068535266164902) (lf 1116978477548830748)) (node (node (lf 12013756563) (lf 6789068428839538032652) (lf 12013756563) (lf 12013756563)) (lf 12684992669) (lf 8121147495) (lf 1053941276368257076)) (node (node (lf 1279038238836817932) (lf 8560118003799113007142) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 58829979623499) (lf 3293455) (lf 117656200806486)) (node (lf 100066766635142) (lf 120410684874907) (lf 3391835) (lf 1130507970007253012))) (node (node (node (lf 1368199) (lf 1130525565012131902) (lf 1368199) (lf 1368199)) (lf 11363446580124630417428) (lf 1630363545429098570) (lf 7516815400)) (node (node (lf 14295670933) (lf 8560027917512914272268) (lf 14295670933) (lf 14295670933)) (lf 1597507) (lf 2039929) (lf 981884782781349942)) (node (lf 6375596055) (lf 7449731143) (lf 3277089) (lf 1053967665586847844)) (node (lf 57727649128485) (lf 14967070879) (lf 3441003) (lf 1130534358420930582))) (node (node (node (lf 81000834017446539126980612) (lf 5460866824533992112136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 9076653869361651925158) (lf 69826438291535) (lf 1117019159478976552)) (node (node (lf 10134659209) (lf 8781695095570539806740) (lf 10134659209) (lf 10134659209)) (lf 11953940561512599404548) (lf 2007261) (lf 954865384040333370)) (node (lf 1351843) (lf 1531272257522516036) (lf 3424565) (lf 1103466580228128776)) (node (lf 128655344107682) (lf 15504007331) (lf 1053944576446644282) (lf 137999849668640)))) (node (node (node (node (lf 1335443) (lf 1130534359360454692) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 61029942616103) (lf 1116978477548535836)) (node (node (lf 3288604689) (lf 7453367386077380771848) (lf 3288604689) (lf 3288604689)) (lf 105015911276699) (lf 2056419) (lf 819754096684089396)) (node (node (lf 102815008776339) (lf 8560081973902582349860) (lf 102815008776339) (lf 102815008776339)) (lf 1630405) (lf 3260681) (lf 136347898544204)) (node (lf 1026915284114751620) (lf 1108007568553853078) (lf 3195211) (lf 1130485979237498892))) (node (node (node (lf 10000375941) (lf 1130531061630828592) (lf 10000375941) (lf 10000375941)) (lf 12550840499) (lf 66527500755045) (lf 94566456066088)) (node (node (lf 46732801187861) (lf 7453151215494289850380) (lf 46732801187861) (lf 46732801187861)) (lf 11732412989545260630046) (lf 8523800663) (lf 98964503134260)) (node (node (lf 990895282651873428) (lf 8560118009296671146032) (lf 990895282651873428) (lf 990895282651873428)) (lf 15705137346) (lf 3227925) (lf 1035947768579670106)) (node (lf 26940786663461) (lf 1810651) (lf 3277151) (lf 1103472078725873686))) (node (node (node (lf 1188959098322862084) (lf 1130531062973005892) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 9002857885867424759972) (lf 9224444023324234498250) (lf 116555749425192)) (node (node (lf 1237015) (lf 8781442889593360089100) (lf 1237015) (lf 1237015)) (lf 13356277955) (lf 13872496543862660726840) (lf 1035927978309894198)) (node (lf 14966579355) (lf 6107619411) (lf 3309863) (lf 1053968764158951526)) (node (lf 31339370061833) (lf 1827037) (lf 3482023) (lf 1130493676758532122))) (node (node (node (lf 11544002701) (lf 7231799291609604079624) (lf 11544002701) (lf 11544002701)) (lf 9076653868811560468630) (lf 16040935654) (lf 136347495825448)) (node (node (lf 101165137297544) (lf 8560081966206000955414) (lf 101165137297544) (lf 101165137297544)) (lf 15369674949) (lf 1810621) (lf 1035930176393625658)) (node (lf 12013854883) (lf 121510330671253) (lf 3424567) (lf 1130493675550572552)) (node (lf 164929965760548) (lf 57731139018789) (lf 8456634379) (lf 134702925594656))))) (node (node (node (node (node (lf 548869) (lf 134705744511008) (lf 548869) (lf 548869)) (lf 15906250925) (lf 128108474425509) (lf 85769423487004)) (node (node (lf 385035) (lf 6789140484234552836104) (lf 385035) (lf 385035)) (lf 66524279119913) (lf 811059) (lf 1116987273641558060)) (node (node (lf 12349243528) (lf 7231862351899992031258) (lf 12349243528) (lf 12349243528)) (lf 1630279) (lf 1040505) (lf 1116994970223247418)) (node (lf 55528894308389) (lf 1098999269653250196) (lf 3309887) (lf 1130507969201946632))) (node (node (node (lf 872488965) (lf 1130512369261789222) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 128108608643239) (lf 1026906485403975708)) (node (node (lf 10134659219) (lf 8781695088973470040072) (lf 10134659219) (lf 10134659219)) (lf 12685107373) (lf 1728691) (lf 954862085505450036)) (node (node (lf 981886983818403986) (lf 6789194543922755797030) (lf 981886983818403986) (lf 981886983818403986)) (lf 1908933) (lf 3244301) (lf 9150639019429028773972)) (node (lf 56628540153895) (lf 1794139) (lf 3473749) (lf 1130507969470382092))) (node (node (node (lf 13221798021) (lf 138001058037816) (lf 13221798021) (lf 13221798021)) (lf 12282388627) (lf 66528037642341) (lf 98964502642728)) (node (node (lf 14295408787) (lf 6789095450437302304780) (lf 14295408787) (lf 14295408787)) (lf 105015911309471) (lf 16712130791) (lf 1035927976699068470)) (node (node (lf 2214846487) (lf 1044936275599753272) (lf 2214846487) (lf 2214846487)) (lf 182524098199620) (lf 3326231) (lf 1117012562409291866)) (node (lf 26940786663433) (lf 14832803997) (lf 3391845) (lf 1130507970141470742))) (node (node (node (lf 106507) (lf 1130525565817438282) (lf 106507) (lf 106507)) (lf 34638441930775) (lf 1957999) (lf 119854284357672)) (node (node (lf 12282159251) (lf 8781559983183671934988) (lf 12282159251) (lf 12282159251)) (lf 14161600707) (lf 2056427) (lf 100064014762038)) (node (lf 1297054836638056464) (lf 14698602707) (lf 3506477) (lf 1117021358502314090)) (node (lf 89464347826474012186542088) (lf 7181492323) (lf 3408249) (lf 1130511268944838682)))) (node (node (node (node (lf 548883) (lf 1130500274499485732) (lf 548883) (lf 548883)) (lf 97318390243469) (lf 9003074085041039229124) (lf 810733703289798684)) (node (node (lf 1302663) (lf 7305658325498614562824) (lf 1302663) (lf 1302663)) (lf 16711622839) (lf 2056437) (lf 9150611975841031946284)) (node (node (lf 85231410240267290920763402) (lf 828753594659684384) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12027736550504854511622) (lf 3219847) (lf 117656200593484)) (node (lf 125906229436579) (lf 48934106488855) (lf 3162439) (lf 1130514566271811592))) (node (node (node (lf 1409392645) (lf 1130525563401519142) (lf 1409392645) (lf 1409392645)) (lf 11215841098488869093392) (lf 9076870068535266394278) (lf 1053928082228723740)) (node (node (lf 10403111059) (lf 6051198665889813790732) (lf 10403111059) (lf 10403111059)) (lf 1548445) (lf 2007253) (lf 1026919679543509044)) (node (node (lf 18143888236557) (lf 7453313359374526644262) (lf 18143888236557) (lf 18143888236557)) (lf 127556637982856) (lf 3211535) (lf 9150566962934502342742)) (node (lf 88859811120685952419553286) (lf 1558295504352788506) (lf 3277145) (lf 1130485979774369812))) (node (node (node (lf 581639) (lf 1130512370872401982) (lf 581639) (lf 581639)) (lf 1482805) (lf 136904835916005) (lf 100064014286888)) (node (node (lf 14295474325) (lf 6789140486433576091660) (lf 14295474325) (lf 14295474325)) (lf 12752224432) (lf 16577781943) (lf 8486484158687564480566)) (node (node (lf 4228112411) (lf 1044942872669519940) (lf 4228112411) (lf 4228112411)) (lf 6375989323) (lf 3178785) (lf 9150621013826612281444)) (node (lf 57727112241161) (lf 12913288357382309134366) (lf 3359079) (lf 1130525562327777302))) (node (node (node (lf 42334217805837) (lf 1130534363252768862) (lf 42334217805837) (lf 42334217805837)) (lf 105015777091735) (lf 69826572574823) (lf 1117018059967332392)) (node (node (lf 14429905047) (lf 8560081965106489327636) (lf 14429905047) (lf 14429905047)) (lf 1613893) (lf 2056413) (lf 1116994970222952506)) (node (lf 1335331) (lf 14698569875) (lf 3260721) (lf 1130480481410842632)) (node (lf 12483657890) (lf 15369789603) (lf 3219847) (lf 134701180551200)))) (node (node (node (node (lf 1335429) (lf 134701180977188) (lf 1335429) (lf 1335429)) (lf 130303739076749) (lf 9003074085041038983332) (lf 819740902544556060)) (node (node (lf 3288473613) (lf 8560081958509419560968) (lf 3288473613) (lf 3288473613)) (lf 172627486793778) (lf 2023651) (lf 1116987274044571692)) (node (node (lf 120407194837147) (lf 6789149506826970382372) (lf 120407194837147) (lf 120407194837147)) (lf 15503909063) (lf 3178761) (lf 128651317035084)) (node (lf 125906229436549) (lf 999917328870719638) (lf 3293511) (lf 1103509461182251016))) (node (node (node (lf 9463472261) (lf 1130507971886301232) (lf 9463472261) (lf 9463472261)) (lf 3959857203) (lf 9076870067985174806694) (lf 85770363600924)) (node (node (lf 14161240211) (lf 7010429357724455305228) (lf 14161240211) (lf 14161240211)) (lf 1564735) (lf 8121147479) (lf 9150639001836842729524)) (node (node (lf 86322065875085) (lf 8560145025396877279270) (lf 86322065875085) (lf 86322065875085)) (lf 99739700883462732043010058) (lf 3326223) (lf 1117010363788755030)) (node (lf 126455045701766) (lf 9224371956933029675210) (lf 3440987) (lf 1130488178931875862))) (node (node (node (lf 1630343) (lf 1103509464806129726) (lf 1630343) (lf 1630343)) (lf 1387137825643986964) (lf 199018987479138) (lf 136347495530536)) (node (node (lf 117110136348821) (lf 8781388846397831544844) (lf 117110136348821) (lf 117110136348821)) (lf 4765294659) (lf 8121032793) (lf 1026920779055136822)) (node (lf 6375858207) (lf 7449862223) (lf 3162407) (lf 1117018059967430756)) (node (lf 31338833158153) (lf 14967038111) (lf 3457387) (lf 134700509429786))) (node (node (node (lf 94568470126724) (lf 6124985639985762959368) (lf 94568470126724) (lf 94568470126724)) (lf 9076653869361651925142) (lf 16040935654) (lf 128650377510952)) (node (node (lf 12416376981) (lf 8560027923010472411158) (lf 12416376981) (lf 12416376981)) (lf 14295802051) (lf 2007229) (lf 9150548933142830039098)) (node (lf 12013838499) (lf 1531272257522515988) (lf 3473717) (lf 1130488177992351752)) (node (lf 15704998050) (lf 15772442819) (lf 136348502524016) (lf 138000520839200)))) (node (node (node (node (lf 1597587) (lf 1130500274633703462) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 57731273252903) (lf 85770363306012)) (node (node (lf 1204243) (lf 8560172030501967134728) (lf 1204243) (lf 1204243)) (lf 12819325083) (lf 2056403) (lf 8633913994989921583156)) (node (node (lf 120409073901723) (lf 8560118002699601379364) (lf 120409073901723) (lf 120409073901723)) (lf 13356277897) (lf 3293449) (lf 9150548947436481200212)) (node (lf 1026919682161262724) (lf 9076798001593970114710) (lf 3457357) (lf 1130488178260787212))) (node (node (node (lf 11074117765) (lf 1130534360165761072) (lf 11074117765) (lf 11074117765)) (lf 12148170915) (lf 57731273498665) (lf 1026919677798285352)) (node (node (lf 10182836931262867980292) (lf 666609716570521612) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11732696719070564040734) (lf 8523800631) (lf 1116991672091082804)) (node (node (lf 990895282651873420) (lf 8560145030894435418160) (lf 990895282651873420) (lf 990895282651873420)) (lf 15705260235) (lf 3162391) (lf 1035947769519194202)) (node (lf 31338833174565) (lf 14832853205) (lf 3318163) (lf 1130493676490096662))) (node (node (node (lf 9740061023700435124228) (lf 1130514570432561222) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 9002857885867424759956) (lf 15906726117) (lf 1117009263874179112)) (node (node (lf 10256632915856606773254) (lf 7231952416195958210572) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 13624713411) (lf 1121531563521933496) (lf 1053942375879884854)) (node (lf 12819095703) (lf 14430150867) (lf 3326247) (lf 9150639029324633423974)) (node (lf 57728186064937) (lf 1818844) (lf 3359091) (lf 1130494776270176282))) (node (node (node (lf 94568470126724) (lf 7231817306008113594376) (lf 94568470126724) (lf 94568470126724)) (lf 1515577) (lf 62129856913457) (lf 8456634408)) (node (node (lf 10067542152) (lf 8560117995003019984918) (lf 10067542152) (lf 10067542152)) (lf 14295801989) (lf 1126034063100707004) (lf 1035930177333149754)) (node (lf 15235080355) (lf 1098999269653364932) (lf 3359035) (lf 1103473177297993736)) (node (lf 164929965760524) (lf 1603338648727339076) (lf 136348502573176) (lf 138001460477984))))))
set_option maxRecDepth 524288 in
private def p15549 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ec2136c125051a272c3f1826d050e09ba247c20f00ed09be05d84f109de123c24a84e7093e0e042708727017a04f4318426d81761284278848f04be139c4e486b70a0e1ae2092c12504de15fc13645f1841e08ca2bfc2bb09e20adc16684e7052626b2136c4f1024a0adc16684e704d915f627880fb0599137e27880f7059909be27384eb12b6049415b85f109e20b32092c4e709d60494361826f09be15f430c88408afb139c09284eb04de1a7c36184df0bea272c2be89a10afd186627384eb12b617c614987028aff139c27584f109de123c24f87b1027a186405e83810de515f628987e305961f842be87dd037a20fc3ef457d8a260b2c3f089750fbe071c07d877684df139c27581250d8613c424784a10522097412f826f0afe1f92137c4eb09d215f2092c5f109d6049437089a109d2139c36886e3092a13ac24f826f0592058c3f583cb07321b32370c4e7024a1cc44e486e08e63139c28386e28be313c416684e7024a09b6371850705261b82092c26d09e20494166857f92f626440ad815f0fc61edc13489750fbd04962758125059204943a1815b02be058c2bf87ea824b0a441368743139a1f9406e85b5106e04940ae88550aff0a4c2838730824b13a42758129024a13c4277801d002a02a42bf81988b6b13c411382ce8b030f241ef457f841e0502136c4f1091e1284136829104b915f606280cd024d09b613684df9396123c24a84e704fe0a1414084e10d6d113e2f885b484db1d0c25f82391396139c28389cf053215fc2c085f30bd215c42be825104da061c0e181bd034e113c2848766889f123c24a84e70a12113c26f8859059620f2227c75d089e1d4a4e7c74309ce142435a474389ce1d0c4d6c9ad0ed51d0e24784950e8609fc270474389d60a4c42089a10fc51cc6273876b09d21d0c24a849f07920f2c1cc8730939b1f940d087c69397139c33d89cd0526272a2d2c5f10b492736273867b1392272e28386789393123c24a84e0938708dc12949c189ce13ac4dec9af035126b62858768934708dc12849a182b60b220d0c159034104de27484eb026d264e27484eb004e00a43d387b5026f02a409b8126931b08e415d829892af139c23c483392ae1dda416c353069e2702289c0a9131911fe27584e703e607e44d0426f89d6057c13782c88463154c10fc5e50a3502763d6821f107e270c04e847f0462057c0d087df0fea051407c80f70f021ecc024812d132508c641f847f013a1f0411881470fe911fe27584e700d21f7c0ad89ac813b02743fa4231846220fc3e0804b0f5a270c10f808d0a62144c2a089bd009613ac27381f702ea20340e981d50f0220cc192882d104e0e3c0704231907e1f0402587ad1386087c27584e703e607dc0fc801d02ea1fd44c6880d013a051c3ef8069134608c43c0847f138f0cb441949c5825605924e1c4e909ce0d441aa89c190521c5441349bd813e02944de49bf8be615fa431c41d0842218a4dec98d0fbd26ee27484e7067d217e04e809b0ef11b7e27386e30dbe11bc36c456b9052108442f42318ad608c2381c5070e0501de01f807693730514097808d00e626de29685ed0a451bee27584e70dfe11ac37d49b586a20d5442f49b38a6202322c9c5e50b2526c6026804f104d26be0b781f686230b6c1c88310935b05fc00e81f6843308640cd49ab80b6000c06f49a98096037a4d3c5e50a8126962f6853e9347012c01580991313016c4c0c08d1302145a4c3c4f105a520fe27584e7107d1eb627584e70f5a20fe0bd81f68f5b262440e88350f5a07040e1879b065a21ca3d6c7ad130e20223d6c7ad0336268c102883e934720d40cd81f909d6139c0fb801d131a1fb403489a31342027440449a389d6139c0fb801b12fa02440b1886e9343086c026898293131eb4104819a8aaf26242ab499f8bda155a4cec28d05a5266e2f7854a8f5b066c10c84eb09ce080c0fb801d131a20740cd81f90f5a00c44048095130e019c3f6812f00e21494287c50f133315440b2421989e213b427584e70432265e0ba81f68b1f17b42c749958bde14ba4c9c165011a26042a7499189d60b224c7c4a1092a014c02a827912f526360ad817e8ab7150c2ed855a9317037c02d853f131317b428b453b8bde14ea28ac5150ab9174e2f885d2930b157404685150a69068627584e91309066e27584e703e5005e0cd80170341261e0a184eb09d205140a387ed0faa26160578128930708bc2b5c08d0ad626062f6852c92ff00f403b497d89d2139c1a9834f10ca1c54434497b89d6023c16449798c76141c31e497780aa25d60b981b492e701540b981b692e30064010819892df1a5c284869282ff13ac274812882fb05f40bf84a88ae703bc13c44cb8be215ca147c4cb09560a3c270417782ee008a2f0c35b06ed16ee2f0848a8b0716ec2e185828b6717cc2d9496d89f60b3a4b5c4eb054209240f845758bd215d24b4c2af09fd259e1ac837492cb05d40f8496385ca0cea38ac2e506851c4e389843b088e1c52389c719087a1c4a4b0c2ad09fd257e2ed854292bb0a9411e825c82ef05dc0bc84a889cb12ac272495b89ce13ac382439d818a062c0114397873a12641cb495987ba13fa4abc78f07521e524aac2df0675254e0cb818f0045171e2f885c6875f0cd41d740b7816e048a1b2c36306ca008a0ddc17b0375) (q (ReplayFast.packedGroup 6 0x11f43e187d508421f2438a87cb06a2023429685ed0a46027206fc16309e20b3c02e855d0b7e14ac04ec08702c21edc03487bb0132139c27581f30d9a07e428f879c80bb017404e80df044209ac0d1810f010e1f620d1c1c1038e1c0c3fb40df80ba1ffc02e8165100a027427381a3034a088c06f41a5810e1f64034814309ce043c13487fb05961fdc04d80df0fee0d5c23f41a38396071c3fd82cb0fed05960b187fe821f01240a189c10aba16fc2a28512813b1fd402ec08709e213bc27484e709d601740b1810f0fbe20bc04e82cb104607dc366863100421e9409f880d068604bc0eb88290752181204ec05d021e207c4c389570139043e0b18099010e050c02484e909ce043c0b281ad0aa615542f285db0a22146c299821d00b6071c0d281a30fc220ec03480a5011a004c1a782d50dc1087604c81430092000410d81c7034a20ec046834f137620e210dc099041f012403141ad828602640b54165821e09a40b18099010e050c02482cb0fc621240528631102204dc28b85ed0a7e03841c68846821f021c0a1821b021e06b410e410f8286086c04c8049014a144c26f853f025604bc2f68517026e161c165810e826f01240e0802b00b5043e08786310f45043e24781370396204202ec099010e050c024810f02ca086c10787e5106e029428984df0a7e04ac09785ed0f4e145c02e848f00562052107c1650286043c04c82210666070410d80dd0942125413e8087041e08763f086310fb9083e0a1809904420ccc0e0804909e213a42738069014a144c26f85430a82176c2f285330b0a0b3c04682bd08f2043429286d108da1b4a0b2c10f010e02643ef8825014a143c26f81650f49043e0438099041e1f7c412850f0f4a043c0b2c12b025a1ecc4bf81f900921b34104881f101a08740e9802b045e016c10f856c821f143c3d280870fbe02640a184e709d6059408785550572176c2b781f703e61b340ba81f9103e20340e9822e8a1f021c3ef80690132050c27384eb025e05942aa85db0a5207cc0fc802700e1043e05280690a1e043a107c0870132050c02484f109de09ac29a812b027a04fc0b2803d059e154c2f2851b00ba00ac40a820f00f514d61358535004a009c03c87a68a6b021c3f280990286012402e851b0bca154c29a81668a97139c27589ae8a6b04b409787b50f4e14c601e80788a1f143c2a5451f804e14c20d6c099010e050c02484e7038205c4199851f044616fc3f6855d0359086e04c81c704360cca0d6c1ad083211f2298c12f00e11496318881c826f02640a180490666016c10d802b0d9a161a04fc04900b9021e043815d013e20fc417409f810e056c0a1804909d2139c275883f0d3e20943fa809f026e066c0fb81f9003a00840ba812706862034095882900d626642f7852500e21e94366881f043a074c4c14137804e00a43d281370f65027e27484e71059021e0ae815b0342050c0248087013e1eec3e387cf0132088439385350e86023429885e50ab227040e0875d8c621efa29ac15b01fb13c4167409f80b203f404f809910be1fda04fc0fd013e071c0e08586813f021c0a1809f04420cce024851f0b7e15740d4800d000a262a07ec0870286012427384eb01fa027c11083330a3e16fc2ae89bc8a3f012428f854513550cce04c8093057f1b343d040df88f2202204fc08702b6050c02484e909d6264c3ff809900b6145c28d85ed0bca14fc2a980df013e1d7207ec1c10666021c0ae81430092139c27580fd044218c440c86cd03ee1e8c0b7847900ce14d440e8505057d1c0e31887f08667026404987f10be21e8207ec15b0665021e0ad80fd04d6021c0e381c1106e0cce318881481fb056c27882cf03421c0c3ce802702ba1f3c393815b0f8e08843dd8099028601243a1808d0a5e17bc286852d0bda153c28b8523021203f427484eb00b6068c199875d938a049a199c1a10f7613a4273801f013e02a41a180130f5e1f2c199813300e51c0e0d0815d0f9e1c9c0ad87c704421eec04c814300921d0c046852d0bda153c28b81370f5e00a402d81c10f7e1c0c247474380ce1cc6366879c8e4f13a4273834f06a61f2c38a87c8810f056c02484e909ce13ac13589930ffe026402d85170a3217b42f7852d0a7e14943938087043620dc0cd86cd03ee07e43d3801d00e204ac093472782b61ffc04c815d10aa050c02484e909ce1c9c3da80a101c20e44427871510a201ac1a7808c8e4f056c3ff809902ba21540a18049026e1e9c033808d069e26ec4284703825606840a181650f751bce27589a08dc7004c04689950a19161e27384eb132e203a29ac4e70b0a161c2f285bf0ab214d40d8808d08320d5c23e897c8c6305d431846e1868620e22ccc5890b311b3627384eb040a07ca361c9b701191ade0ba81988d3f02643fa463189ce13ac10181f48c33141c3ac45f58092024c038805d0b03087c2934513814a037a07ec12504da016414681a10942125407e851304ed137e0248099028e059406f826f934e154a136c26f04da1ec4278858109be1dda2c0c9cb024a09bc3f081dd051a1f8a26fc0fb05a509be13687b1024a128424a849f04de03ec07a8277058a137c3f5857f06460e6a2bfc4e907b5137e277858084df04944e5877704de0b2c3f181cb0fbe09c4082426f824a128424a826f051a09da137c26d09be) (ReplayFast.packedGroup 6 0x105215cc4af070d09f6257838284db12bc1bf4261895e0e1212fc4e708b90976258825e845f12c41304215896209720ddc4ab09c506b625584e080370cc400d41a3896225720d0c0550375066e02e879282ff01743c7416580ba1e220a7c05d0f0504ee02e87988273085427f412587ee008a087c57701fb17742b2409d827613f409c4057829e013413585128063015c18d401b8026128424a801b034214ca00dc01300d613c427784e709d60274164814302be058c31886cd033604fc0fc84790f5a00c4092801b01fa09b200dc013013a13ac16484e7033611e4035814302be058c31886cd03f200c409287ad09d2043c00d403180ba00c43b9410f802613ac04e82c909ce11e43d684f109de1b3409f863102c6057c165805d10660cd4092846d0a6e043c3ef87b704d21f8a087c10d021d049624e8495085e0c9421b410f87520cd44178849103206fc30140fd89d2139c07e810f09ce043431982bd0c5d043e27384eb08f903f63a2852908de1cea00dc52908d6006a04ec013092a128404e827902be137a04ec2cb002500c602e87770ef220cc3be876f014a00c4097809500e2044429180758bda1522009c4f1059e20fc009807500ba02743c3407580260684250849504fa01d404ec4f109de13a427384eb0d9a07dc00e81270afa0502047c6c90a0e1b2a03ac109024a068402e84e909ce13ac3c0878f0ef21dcc026822100d6052413589570f360d440cd86310d9a07dc0fc877d0ede007404a803100ea05fc19a815d0daa14143ca4013907e004a046c3170735006e234873e802703f427384eb0036050c00987e50fd21f7c035804d0442255c3f686310d9a07cc1a887dd0f3e07e4018808d00ea02543ec408d80ba1ddc1a283290fcd004e046805d0f0e0c8c009408d8026017404683230f1d02364ab808f002613c427784a1092a023413e86310d9a04fc191806900ba13a427387810ee61e6c3bc877d0ede01341358351006204bc04a861513720cd4308408d92ae004c00d81610646017427884ef0f361e543bc86cd027e068c3b7401380d2006c0a189b112ae043c04781ad10a2209415c884f0a960b6c210809d0f8e029428d8631102a00c4009850d0bde14bc2c8808d062202540b2409d904a255c15c884f0842125424e843709e213bc27480dd013a1ffc1d4851b0d9a04bc09f8620835b125400d8957093a10dc25084e7035a20a4434856b0a7e255c434856b092a127421b84f109de13a40b088670a0a08bc39f810d0c5a1b3409f41ad8036255c0478495093a10dc08789b100d2050c27884ef0942139c275852b04fa150431886cd03e607dc09f81f902de150c2a788270f821fd428f880d05b602940978031012a004c0d680708a9f017413587730f921eec3df879d065a108404a87d30386037a2a1c05d0a9e150c41387810836271a2a1c54f0a860cb4431454f89d213ac36086cf021a184a2a1c05d0f1a1dbc3bc8421025e184a2a0c495093a10dc02e84f109de13a4275879b106a1f54432832d04d621cc20f86c10d9e0434366813f0c2514ae00d895709e2058429580f9059914fe13e87cb04d61b6436e846b0db514de29b86df08e611a4373453789d2139c36786d9066a1b1a29ac50b0e9114ae24a849d086e017427487810f361e34419852b0f2906b60d6852680eb1b0c03a45338de60b2c13c452d8b1e145a295c50508421cfa294c4e909ce1d243a084730e791496137816a80c7012428b8062834704bc0d1405f8b2217bc2ce40058092023429685ed0a2e017c00280de87a314141e8451f8d9a1e9228dc6cd0f4d14462a7816a84e309c4164450f89d2139c1a144df931e024223fc6730cee11cc33f447d88fa1c14237870088fb13ac37d86fc88db139c27586ed0de211cc375433380ae024215fc26b06650af6273846b08de1bec086862885731eb442d405d80ba006a117c869093a125427584370ad61bfa00dc4e709d607dc00d8090843b14dc04641ad8bca14420d2c04901c1068e27485050752188a0b2c1651009017641f805c821f26d4432834d10d1027642a81610f8d021e296808c80bb139c23c805d02be021c047c08f04460894412408f906a088442d4087811e027404381430092139c275810f106a1fb4437897d00d2023429685ed0a2e07dc0ba81371039043e047809d021e20bc04387eb00d2050c02484e909ce13ac0fb802102ea0d0c40c8867038200ac1a88988821f01740af84f1059e0d5c0478087021e1f7c043814300921b34318879f0fba019c01381c11311043e1ab808f02860124034808d0a5a17b428b810f0fea04dc381410f86ae023c0a1804900d202344dd852d0bda145c291805d02be021c27384eb021e069428281a3075207cc36681f90a3e1ea20d2c06909ce13ac0f986cd03f2147c3d341a3811e021c27884ef09d21b34318813f0c4604bc09b87a2821f13c427784e9104a20a428283a90d9a04fc3d2812f0c45023e04c809b01260afc3fb405d813a017404381430092139c27587b70f821f3c034854b0e4e07dc01081750f7e07044ab87d50446023c06f809b01261cc43e1408f811e125424f841908421f241cc831a81bf26140d5409d80ba05843e0809d038e07043ae87c2813b01740b087c10a96021c3db806902c61f1c11087bb0132050c02484e909ce037c0d584190b6a))) (q (q (ReplayFast.packedGroup 6 0x1ed61f48310885b0c5c21647b3862e10ca3d8c28d05820aa416647af86b60eba2d4c4ad07d216a23d4c22d03f91ac622684450d611e9e15082498492092c0114137844204da3d2c2df06790d1e19a8346878f0f1c06782b88f47060c128477d86ba1df23d0c1090f1d17b62f6859c87eb133c1fa84a88c930a0c14386488f3f1e4c2dd479d8bde0962397c3590e5d1e6e140825086eb0bc41ba479984fe139231ec1870c791a8e35285070d451e5611a82508f2717b412c4629899e09e21cac4cd062e0e52281c50308a90ba617486288f1f0a8c12182c105411e262e585cd09e2137c3c482568f1b00fc03c478989120de23c3c2f112cd10b6266842c8f070b9419e478185060a1c325477d87960eaa3bcc7770a12141c39447778e56142c39647738032067a3b7c36900451d7626683948e8b0de43a1c4df0b950bae1a182eb05be0c923a0c36b00451cfe251849707291cf60ac80af0245094e2f384cb0b4a094c24483768e770b1c13b473186d612a22d5c5ab06f11c9e24684fe817f02fc08245ff832a0af22fdc9ad0a12141c3b345f78bfe17ec28385f68e2b141c28586bc8e0b1afc28486ba8e071bec380c5090a161afa1bdc5ab06f51bfe31a86fd8a0e18da21bc321086e114a37dc6bd0a0e1aea379c48904a5170602685c08bbb02640b3430f895e17720abc157061d1b3e0ae86ce8b2f0acc2cb427182be09c22c6c2ab0b191b4621d859c8aab117c2aa4427884e1b422f1c293035902de0ae80b6853f0a7c16745cf830e178a2b0c43f0b9d079e0f3859d0b8e158200ac01d002a067a378c3eb08be0e0a376c4a704f10c3616b830c817f02fc08346eb8086036a371c2f10b751b861e183808dbf133c1f4842c835305c411081a88dbb05d40ce46d987ea008a36ac45b067907c60bd81f08adb0ac42b646d382e606e2368c49709221274251817d82fa06da2ffc50b0a1217fa367c3b30245081610282328d9b014c08146cb82aa1b261c880e082a7024c0a984348b5716ac27882588d8f09640bfc5ed080904de0e081368037006c0bf46c387d20e0a360c4a3092e0e6a21ac221057d10c621a849708610cde16d83368d57118c27f42e385c6094234fc2a3059d18ce1e084fe8c6323bc43c81cf11d115b623181930ada0852317c3e9086518b60be81b480970534052804a8c530bac25446238606010c15e45b988da16e2310c4eb054613fa2eec35f09a212a2197c031065d120e1f183fe8903120424185dc8c2b139c23b87ac8c230fa430846138916172a2e2c46907ce11522b7c2f90602008a020c04100fd10561f184010ade1732033c5c50986069c20a842280b7019c02d461188a20c92302c2ab0429180e0c284048beb0b6c37145f385e2237a2f7c4010bdb105c2bb45e9846a094a046c4cd011915661e185588bcb0f8c20045e3889210022efc335075517761bb85db84a6175e27885aa8ba3105c1ff45cf830a16722e4c4fd05a506b626481ac8b8705ec0db45c18442055c4d945bf807a081403d41dd83ba225c0e5892883bb077c0e281dd112116f6283850b0ec516ee1f18402818300d406045b586e60e8a2d8c0a1014a22aa2d7c047004516a626784a88b43056405780f28b3f167c2d0864508921ab22d0c44d088e18fa2cfc6bb0c86112c355457d878615f22cec3e10801166e20a85c48b2f033412e458d81aa0a4412e458b878609b22c4c36706fd161e25183248b0b0d841364581852606b22bec3df0a1a0b322bdc487080515be27882508adb129415e456b877e0d841c043758b4a171c1ff848506e909861b082608ad30a44117456585fa158e1af827c8abb0bf415c455986be0e022abc2ab04b915561f5825e8a9f0fbc1f680228a9b08dc14d454b853e26822a4c04d0b2e164c28a89b3001206aa2a1c0150331150602080788a7f096c021819e8a7b0f140a043b1806e01e205bc3b1016d035e023819d002e008406b83048a6f0d9c1de83d3066104961fc812480cf155c0d54027804e019a09bc171026e155c0d4453384760852297c15f059114ae029815f012101ce04f858100e514a6013809e8a4f0fac1924113874e044a291c2c30121147e16b83088a1b058c04840bf814e03ca038c071017e143429343d182c60f6a060c37301810b8e1c2857085c3154c10f809e84f7257c28e809e842f0b8c17084a88273085c09c427384e6126c13d40df809a037a1cec0d107390c3e1ab83d080cf019c2fa41a5828e069202dc04900b501860248060835301340d4411180d20442089c06902250c36027830c8617013c185407180ce01c2184c04f061106c6027830e835f01340d841ab809a06aa072c04d035d012e02580e481c3012c07040e38096038a19bc06b066d01ce03380728a3717a42dd45138bd21742286c5e50a79021e2f680868a0b17b42cd44f18b1615ea271c58b0ad113862c5856289bf170c2d4448b8b86168223ec5c30a9911b62ee85d688bb17742cf44178bba17221c2c5f3070910562f985ce882716242e044118b1216c2207c5db0b790eee2ed85ae8773176c2aa43b78bde16321c3c5e309150e162ef848a870712b420841b580aa06d20dcc055037106de02a81b6854313ac1504381895e0e021bfc4e907710d4627483ba866313a41db40f380a603ca192c4ad081d0c6e2568416862312b420942bd895a) (ReplayFast.packedGroup 6 0x73c0a180011176107c0058221116e06bc3644001800222f4035817b1162073c07288c1001a22fc1078517043e26942e088b702be056c45488ab071a16c4408400182f622c4006814300021b544624001839e088c000400d82f622c40e7808b118a021407288c106a622ec006806281cb05ec458814302c2058c4548435116d022e042808b02f622c40a18357118205840b182bf116d004613588b6801b267c03a89a5011605ec4588011083206ac072816f001a044c454826b116e058c45688c10b5e0692089c14302b2058445588c1069e22f4172845b03ee0d0c14a811280232694042817b1162050c00888b70fce23040b08435115100460af815b02c622b445485b1118206941a78389002222f23f3c34f117a1b5617286d48d93050c0af815b02c622a42d886c9118106be4af851d041d05ee0bd81ae8363151c2cc81b0835f06d407581ae879f0e2c40c83cf081e16522d7c38d117d156e4598411840608ca10bc323117503ce0af80f2835f0a34080404b84d606bc2ad804a80b7085c2d7400988220e92002c32d10e9000620e80050002002402d42bf857e22a208bc3c1022d1f7e1ae83aa83c7051c1c780e283b7011c18241d9808a036a002c223039e0012007c00f0611070e0e1891f126a070444c41c383b2073c0e1888683b3245c0ed888c83af075c48c81e31109075e0eb81d9112118c60ee87df0fcd072631881c910f6071c47641e1816a04820e4c1e1039221da3e5c31d06490b8e25c82e286ef0d641d083768b0f0bf42c3858a8cd70bf4335455d878615721d5c3350f960eaa0f0c1cf03c223a2437c06f069521a60e781e103b624522fac34d0be9043e3fa810f03f917fe20f88a2898b04bc0b3424d8042007c12642a786ba0cd426285d508a90a7e153829e8607118c18185fe90ab068c11e804310a9120e17884828d7b141c35e46138696184c202485b81da216a128c48704a108c604f823102d9219e04c809e90cb163c2d6452d8a5a2052431c4f502c60f7a42fc16110b7014c048485988921ca242ac1eb03da0672428c93511fe09ac4a0484f81521b3a424c187050208d420a4847847e0852420c46303261b0a41fc4630705074e0e981c7038224720e9c91903a624a241ec4f909f604fa41dc35f09a203bc1cd474f877a0f14091474d806e01ea15dc50f05be004a14bc2bb04720a5a0efc35d0bbd04b60ef812d0262241233ac03d00f519ae1af826c83ab09940ea41df826604b20eac22101c904661c7811883a307440ea866b127a06f449a41d583be07540e1892683bf246c0e4891683a307440ef81d9039a24520e8c66b037e0744494466b923a24640e2891e825b232409688c68c8b058419f833d07a6007c079443b8cd61d3c337867d087619d231dc66f0c8a062431d46ad83060614356466b8e9a20ec33684410cd520ee21e84470ce51d36222844b089a1d323a7c83b0eae110c3a7483b887e11243b048398056027a41bc5070a1618da070c0a501c120d6316843290670294088482f874e048a2acc38f07450b6e16d834d06150e062ac83c3020e0f7c07f8381051a058405980f2853308e414c481d82ba0482292c1470a4a26a22a4c4630649037e0bd81b480230b94018400b8a920c2c005801101bd109e2138973057917a605e85e8899303bc08241bb899206ea12ec7ed0046031412e468981d20e6a343c6890d0d15ce145823b0ae62072416c0d504f91a2628386889053129c24d8398904f0b14168481f8556207a412c36b0735207e1448532903b0a2c39745838b060eb21d4c3a91211203e01480a3025a0264088880f013d02860aa838d014120661a9851e902b0d3416d830880e70d1403945dd82961772057c0af0d9d20460a680e08b3708dc1c244258b361092404c2fd04911f9611d828b04b9162615987e48b0b0ef42c442a588c6202211ec2a5047909261df85848233051c05040c3817a270a05cc2490046030c08c836b0171203e4cd85188a7b0abc29e480d899e10ca404c3ef031a0e0a402c49d064902e607480b88ae705cc2b9458987a616223eec4eb05521f722f5c4f10bd61372398c4cd0e6107d60ba81f4847b08f412e47ff82b604a22a1c01d0a850fb61a083ed05be0af2050c0a101c11fee32385070c89143e287801285db129c25282ec8e5f06dc2b947218db21cbc3904117822e0dfa3fbc4cf0fd212a23fac18313451fc61c184a504291fb611f824100451fa612287e88fd7058408247e9848e008a3f3c899127a071c49a457389a215ca3f2c0cd045d07760ee81e303be073444547e3815602b425447e188c2139c27f47df8fbe249c0e788948fbf07240f0888c8fbb0f1427f47d988c2139c1e2896082ff05fc12844b78a161b9a259c4b3096e1cd23eac189030e18ea176c2ed04911f4e2f384dc8e3f0d6c3a446bb8d26062435d46d986b60d7438f45b98b720eba28dc4cd09520fce1f986d8897f08d425f851a85c708d414182e28baf175c1bc47bf8f7e15c231ec1890c791b8e3a186e28efb0cd43be44c5846a131428d463d8c7a1a123e7c10f04b11f2e2dc84548f930de43a184828f8f06243ca47c3847a165a3e0c36906260bb22cbc2910b2d14ee29d85908f7f16cc1d647af8b661eba3cdc23503061e6a3ddc56f0649171619a85c48f6f0c04188442d87d210b23d9c4cd0f65)) (q (ReplayFast.packedGroup 6 0xb1c0cf80c50dd9011e186844d088a1d7c0cc87410872011c361419b8cb6110432e419989f613e41468103859a14341ef4047851a1d0430882f9008e1ad41f484cf095a10e40cc82a50ba2040c26d819a8333184402384cf087206641c1831d0c5d0c36285830c8c83190422086428f0f11143b1476f80421dba28dc3110636128c28d476f803e00644b88463058d044e14581128ed70d942a7c0c70dc10b1e21c856f0a9e0c9213cc2fd078d09ce07582c704e5067e18f86ab0c5d040e07384cf04f21aac081814f033d066e07382790d56066c388c7e302050eae1f383aa8c4f0ef427f419d804200640ce412186c20efc09080a906a10866313869100de1c4200dc01b0431036613a852b04f1032606c80c88ebf141c3b147418e5e1cee225844706190e7e1cf89c281930324011409b8582026a399c3bd07be0f54048472f8a16186237ac28d010d1bb607381028dab0b14048451b89f209b21b4c3690a3500f601e807a8d9b0f4c1ef4087810e1512364c9c306ba0e7e08687be80e3057c1cf405180a201c21fcc05107f105de0288176818f0144063456980a215a22e8c0510ba1021e028808683ab01440ea41e380a2078a1f9c05107e5146e028851a8d8301443fb454f80a2153a12ec05104b902e602880b885db0144176452380a2148a35cc0510fd91ad602887e88bef01443d3456f80a215ba2bec0510af91436028850c873b01441ce45db80a2254a048c0510121008e028802286cb01441b245af89be0dda1bac3750fa5163611985ae80ff04340378134808301fc020803f00ad04962548051024905b60c984630fe105a614882ab059902060b6808102d11446037820080a7176c1bb40518bee0a4c0298051020909861df826088d70e9c19d435585e21442133c26704ca23ea13ec46b126d0356252849b0942129c41a401181aa0a44008858d094e0a4415586b504fa097417b83548d6b08fc2c6438387de05cc1c140e3871e038a355c05112ee10442d780908d430dcc111463d8a0e186e285871a86ab0d944164071811a0da43a0402f805e01c20d8c7350a0e1cca071c3550362038a0cfc0ad018a16a40cf405580aa004a2fac6eb03b20af214ec4a30e7e1e0c19841e1871a03820adc15b053a07821fcc3f707f2031a235c2691201116e2b9864706d706140c38684826318e4284863481571ccc284873680e3028c0988070813b02740a083c10ffd017e235845a80730cdc02f8814803b03bc0808039003a0dac055808d0e5d17b622886c289930ca426445dd803e006406d403981de0404264803901b50b7616e883a8ba30a943dd45c186421f2a2c1c321072d0a66086835b0531151e2e085528533160c14c40098012151a2e7c6a10c3602f437a45c1934e0382262c35f0b1505f6252817c81d303a4360412182420d42063c0c701a6008a0a2c145098916e60a2880e801b00b400641d390d2074a19bc34d066d14a604985288b630e2c40c45af851a209a293c45f0a4d16061e182b88ae7093c31e43f5848a0fd22b4c2a30f4d05de0218176898b025426240e1829a03822afc4990dd914461f0843d074214444b3455b81fa080213ec0d305fe09f2043c50d010d15161e283de898f131c2c045338d6a142435c451587860f7a288c5d10b4d11ae235876108e61d9a235c46b08de1d7a22dc7650eda11a43b5425f88f6097a22ac5430dd510d611b8256883f1e4c36843ff830e1e4c2e7439b830e10fc2f6825882fb05f413c437b866a16e422a405788be015a1abc573103d0d0e0c485c7099609461288400838f05d40cf41c38386071a18cc67d061b141c33f43098a160afe284868082ff08dc0bf41218242049c0ae8330852b02f41bd427b8522181211ec2910479088e1a9838b061221941d1400d801a177201ec13f007a04f210bc06b0be9083e17887c883c702b43b741d58a9e064c04241cf8152048a0e5c18708961e720e1c1c3039a075a0e3c1c303ae072c0df8888835f03ac121873a83570bc41ff41a9855615a20d2c3e908a21eda0bdc2ab103e010c3f2416f86d20c641cd4113870613ec29940e5862e18ba04dc2a30599022e25686aa810f0abc166405589ce11e43d6400b80aa002a042c463057901a61d0878680c7129424b827480b70aac3f2400b82e6016a000c00b00a60002005c8a900160144000405787d60af2008c0510d9900362a9821f10cd002e06e80fe800b0ecc19d4001812205ec458800110ea22b400288c3001a073445a80f9117e0c8c00588a9117616544af8010801b000443a88ad117e015c2a3800d1152085c008c17b1162078c3648010801b000443a80f900c60014461800110ea05ec45888b500d222a40af88b7001a0752034c0dd0201018e2af80578b32002e00288c3000221d40bd88b106460ca445f88bb1172107c186838b071e002c460400d883e085a002c0010009002e0b088a880030004461800b116e057c0ad8163115a22a42d888c101320c9c19088b9117600b413d86ca80170004461817b1162050c110800b115205640b088ab118222b403480990a2205ec458804d0286021c1a983211175002e0bd88b104d6050c005805701c622ac0ae85af1181002e0bd88b10a8a145400681c1038e002a006c17b116209ac0a184350352026c005c55b115d0006000809911590006006817b1162) (ReplayFast.packedGroup 6 0x1d241ed840104020d2446881350216050c1f2822b0452013a126c4050c26173412684f10f8d07661b3850700c6076421383ed0c06063c178863c87db173427883ec884f142c34a43ed89aa142c38187c707050e061788404849b183c03786a48383141c03181d8819f033c04381c107010766285875883831d3407d853c82fb206c41881c10f2d02de12682e880c702dc37a80628243128c24e817c80c7178405b806305820b140ec82fd078619ac14e858b06c60d0409041d9816e0764319801d0337142c0cd406380c60bf42c584a3010a08cc1f640638c66018c05b41d983b20bf42c584a3010a08cc0ec82fd0b16128c15e84fb133a02da0ecc6330be20b4415a4063851a0b3427d85ed00c60ca40ec810687db04ec05b401d851a00721bbc7e30be90ad628384d505690b4626a8703050e0c32031c2cd09f60af418d842700c50ad628587030ef2094c31b41218a2a04841ed42b187da004a09dc28d05a102de31986530cd20c3405b82790562118c05b84ad0276021424e811282770ac423180b70be212b40898329064e04ea10bc2b5042d0ac624080b7056219b4216879b0ae216cc2a285070a160f241bb44818cda17c421685690a0e0e1e285872b0742175a1bbc71b0e561da42ef8748856302dc145c45f09ce12b408940b785620a2c15880b70c6615aa158c0b7050a18cc141864284a702f4240825309b902de2858383016e063c319850b0d7a178428585070ed2178428586fd0a0e12e42f484f1017a15e426f8377046a0ac42eb87630e920f9c1ad83868baf0ef43668734856317ac17785d70e3e0ac439a41d9857207622ebc0bd0bae17a2336c6330e2919a628384b68bd711443da455b8ab615da2b4c4b90bd61e6a05bc2fd0aba015c2c584a3010a0d8c28a80d3016e14342b481f28ca7194c32dc2850ad70a1c2b546538c860a0c14546438a0e191a30bc0bd0c2d1906177886e8c6b057404846338c4e0d9a2f8c4390de2014a1b3c29105560d9a1bac50b0e560dd431e444b8a161c22223c44b088e19fa092c4e70249165e22486348987195c2248718856719e4224876684831d1c2248668819b197c42c8722813b0acc2cb80cd052206a412082d3059a17c404e43558cda0d5432a44258986069c21f84250ac118be329870708921be2315c451108106e60dc86d3108d0d5632e866306aa19ca313c291042917fe17e80568bc31bc419380568adb15b438c458985de162a1ccc35b0355078e01181e3014e0e620d5c2f10e8a06aa05fc7eb017d1616172825e8aff13a431340718936129c0b180708adb0bc439445378522162226cc42d12dd0da627383f106d1135e29181f686d31cc41b480228917207c0d182c8888b141c338441d8786258220dc41d111e106c4494431861a0afe15f867c883b10742ff442d8a16141c34a43cf852a0b321e3c5090e390e5628486e886cf08cc169421789d2085a158c3d30a6e0d9c158434b817a096217bc48506f1039622880e485631e0c3ae421788c612b4319421583260ac42b6821505f20c0435c40938ade0212039c09300e5013e027821683970a1c0e54073806601ca0efc353079d0326064858a83371354283877907421cd2064c2ff05ee03241b286e0828305041e340538a16014c0ef406d891614f4036834a8283033c032c3290701014e21c80530c86066c1ca4053808e01940a0864300a6033c216405380ca050428384d9008e135438a82350ef21cd421680bb00a510b615783c507be14f409e85a102ba03fc2bf808b0e99019621684d50522021c032843a885b10e4148816d85560b4c0b68232873b058c16443958a0e1e1c186429d8492048417b833c80cb011c0a0829102d20194082885b0529019614882ab05a610e403280d50aae09ec355829d062a0e74119429d88f210c214ac105057203ca06ac4b10872035418a86b883eb1cd41ae874883bf011c1c1419786ce0f4c1ca41418a16065c0a084d50e060bf426282fd008e135421c855d0492146c3c080bb030209642b885b30a0e17ec38d87350e9214541e481de833711e421641418a16050402384d50a0e136426b87030ef21a5437386370e3617a405e806f0af211f426f813506ee178408487350b0a1d220cbc50b032e12bc0a084d500fa119428384d70e061a543ac86370e360f0c310818900de07d446941978282135428384d909ae1c0c3bc86950eb218dc38d82f103120a520a0c50b0e8210e42318587008e066c14e862f032e1e043208141088a17a405e85790a0e135c26f85e10e91111630384450c55190602386410c95066e02384d50a0e136438187790e6a1b9c31b80bd033617a2321c507061a112c3ac4641888a1b6a14ec53707a60ef43d2829d064918be15280e5836a039215cc107014e0412021c2ff00860ae20b6c2b102d9177e1ad85de81db03b404645d182c6057c1cb45af890a100a2b5c5070d39136e283861681cb133407244418a0e1d42090c1210ad50e0e28386e685cf01bc05e80008517141c327419b8b5e15e20a0c19b088a1c9201fc03f008605020ccc4f10de5065e3588640831f13543bc4113878a25a2062c46312c1011e023830d089a11143af40478e820fa4023823b08720a2c089818f032e031427684fb08be16a412e82e708f21b7a062c0470e8210e41f48113032e063c14584cf064a)))) (q (q (q (ReplayFast.packedGroup 6 0x1144958821104600c4253849b094a05dc48b81c3062201c41fe866e8063003c49680870a62236428e83b900e623e44878145121202a41c983030062133c06c40a980e623e405381590e9e0f7a039c0dd020a22340078039864624b2019c02d10cd003e0228931010e00cc1b883c304da02b401c88f9071e15642d6858f134a003c40a80e112660dac497403980660114124892b010e1cf4487890901ea22340168099013e14741dc8145070d00ce49880451256021c29888d9015e24bc1a2803311f203d444680730a520e0c28b838b0a0a24cc19b890f02c204ba019c0af125e0d34043853111b20114495834500660b5c498838f0a3e00e42c88595074e0edc4af83bb05ea03841d28909024602a40e78273024d02be043853111b20c1c49880af11f20e3c06d82f3121e0554427890882ab151c0a240af92620114495808701ea223429485170b1e16c449980af0741036e043853111b224c4022892b071e147c2ca859912be0eec207852101c20e94294890900e2223405486cf065a1bac499893502aa0f3402983a70a4e215409340459262021c18e892d0a822364022892f065222341c1838b071e24cc42f88f8808b0ca444682df0f4a021c2a088d9063a24b402289310a52145c28e89a507720eec1c88371060a0c9c37880db014e02a447c8909071e038206dc5db01b50e4649880870ab20e8c47c838b014e24cc367839112110f5e2a088d885c30264170816687a30ca444643c7865224aa1d0c9090a5214741dc8391828a243a030c88d00c214a431881c3091e2362082c05902090e1e29888d8870714b429443758b722422097c12f074e073c484436b8d9e24220bfc201032205fa1b2c479085d030e06183578ae226fc2a64355845a1e6c0c1855a86a704344c642f78806137c17b4349866a239a15ec7650a121d82118c099046109f625682bd09da12a2036c5cb017601b2133c85104ce09f2195c63b06561ab43ea8682865719bc356868e821f08b40c1810e862706540c68022861b1424372430387261682007c9a50b1e0e441a9800f0d95012e1c7804a85d30ba419e4131906e04c2179c92d06a624ca12ec2fb05e6162a100c20104b90bee23183ef031a0af2179c4a306060d92063c83b0626031a141c3c30ed60d9417d826c84bb1634048425385fa162a00ec087003909362848756847f0f1c38c40c988de1d52028c17b00a20d5a00ec0c9003908ae2b6850901d508a62cb860884331c2c284870681df1b8c0cf40eb8e3a0bc4396408d81d60412028c0ef011a01440d9855e8423084403842078daa05a2100c27f055a077e36a82cc83b709ac29241d98196008a0e5c123013a06463298190838f0c542c2419d892a1c9a0c8c3fb009e048c15783c5007e071a0c5c0210ee504ee00b804e82470fec091412d88fa04d2091c63d0e7619a409182850619048e09180110275048e283850b0cd212e409d82ab09aa01c40c0819d0316064431b877906ea0a440b480d105e20e841c3825d091e101439a8749003e0c4c2e5835b0ba2137c0cf812302590676283850b09aa04ec0388077033a076c31b8779085a01bc14885f2827718f43a085070276141c38a80710396005c03e850b09aa0c3437388490bf5072e038818103b107061e587de833f0bc41bc40c989921312038c04f00e2207c1684071809e09fc06480710ca612c43028169094e128424d84a5052a18b4191832d086501c6027827f0192067c30281a302d20c5c03882c882ff19240bf40c980c6013c13f819f0c0a129c11f80c902d2122c0b1815f1052142c1aa82850705067e329804e82ff18fc14286988277196c32382830c9d02763e1809c82170f84212401389d2139c19f83d1002503561e2813c80d30cac0cf404f80c61d0402781410a0e01a4285867e80d301a40e0850701aa18f40bf844a80d3013c0e0810b0a0e04ec32c86610cf6120c2e584df00d219942a2819987ae024209dc1c10216141c06a84d50a1617ec424809b0dcd013e18680d50a0e013c08581c1033204ec26a8187089608dc20a85fa82770c341e184af0c42135428585fb10921b9c1608207027506660e0810b0a0e03540e586590c16198433d80bd0906083c0cc85cc8397072c0c381d989aa07643bc41cb8c3e1c3438b80bd07c6072a0ecc24f05e210142e684f10f2a093430b82588217070428380d5009e01f4085844b0c7a0c340bfc4d5030e05fc1788778821707ac02740d58e2a141c031810b052205a4245814302be058c0828323065a0ca44a28943128e077c4a4407d895e01f2068c29105a5033e0d4827b01a2035203ec4e708c21072027c63d0a0e0804027881f0432033c02782010a0e08a42b9842d0a1601f431b806f03b108a6027881f0e29086637a8219008e08a4386861f04a60e8400e870e8453011c2b98229049a15dc20b840504560bc4330424d934609642e7809b851a026a115c60305e2063a114c68b0c1a0bc405e86c68433011c32386a70d0a1a9417886030b96137c03486a90dea0072100c04f0dea018c027850704321a4440f86af0ce2060c03e81d9851a233a027c0630e82013a085c4470ce211343ac404f861a0d9c28381c106d6076428a80cf00fa10b431e84d50e0612dc2858637049a1f1c03782ef05e615dc2bc88d5098a1604124841701fa117423e83210176) (ReplayFast.packedGroup 6 0x146283803680170a34005401d851a0074028850b008e0804259836709ba16340cd851507b6202409d4051855a0a342858047040215f400e84b30336137200ec051003901a62568376806704a410e400b87d2114400583250daa13ec166400b8402133c0518069029e0be418086b50b520fa42568033001618a42958274814711441f484ad099e17ac2f681a50de20be427686c101460c7c019856f03660d92051c3e908a21bc441f81f1101900ce059871080630bc40c38009022e121c24484030e86067a004c0cf0556033c004820104fe25dc42381b4801300cc0aa8009050a00c201dc07b08a5002601d800904fe01ec229821506cd00ee01d8201014602c418b85d1059102c601d8009040209fc19682948147148c01dc169019d00be23184e7056100260198009039a0714132802f007608cc49f403b84fe00240e68033005e028c13481c50246077447e80f50076150c0588556807700240e681c5006609a409188fd04fe00bc05181dd0076069c142820101e606ec07482bc824700bc11940a384660742017c033001209a40df81cd050a055413f802f038623dc07a82ad045e00c603d8704805f07e4019800904d209940e281cd02aa0804101820903ba24fc47e88db01ea00c4477802f0a962432004c00904fe01643188233001209fc02c86310406075a004c0a3112200cc142820104fe033c09181a904f6068c29b80f504ce23ec49c815b073a242c49d838d00120782091c0cf04fe0aac20882d281d31ecc18b80e907e5033e03d80ce81471e6405180cf82aa1c0a051c79904fe028c0b6843a814708040678411014500ce0ae809d00f600cc091820109b5048e0ae820100f600cc09581230c661b5c03d815882bb0554100815d00f61a6a0aec71502ab0a1c0aa41598a0e00ca0aac07b05020804372828104020e52083c183020d0546284814d8a6a01ec3a5414b9122228421088a6828b082c36e411582fe1932039c0730df500e61578115007204f42df813e80e701cc18c413583061ea2099c463100a00b2094c1290a0e142c2fe412f8306025a094c07b0c0214242fc41258402072a078c3c303320f7a063c0f1024a0c3c1f780c6824b13bc33540c7818e1592078c245048607dc0788245048e04a4092802305ca20ea092c125055a12bc097837d0fc104be07884a50252091412387c1004504a60698125824a0bfc2b1412581e20914123802305ba158a078c12909a20d7c257856301e20bfc092412989ce0fe418740f181e2134418e8824824f148c150407b852601ea090c43f03cd045e0c382f104aa15dc2bc841705ed0416119803880f706b408283dd00f5041e1168510820b13940d6828f07be13f419683ce820314bc08040e18a1a0b3a06ec50b0df5036e0cd80db01b2066c28a816301ba0414070823312d9041615680c104220b3a070c19b0a2a036c0b180dd018207ca06ec49f0576162a06dc19b0a2a0f0c25782a30c42036c01c815d058608444b540db8336004428a83db095e0f0c310824900e21034105801681b3050428a829d07b5034600983de800b069c00240c58a66014c2f2400583720012061c2fd04b9028624b80a0818312bc20e40af8ede062a030c4b500c102a60a6883281470aac06840a18922048204fc3f7038d025e18c80790c0e0c642f18293051e131c27286630c9619cc33f80970cba0d6403d84fd077a172416686550cce0adc1e58299046619440f5867708fe0eaa03dc4e5051e01ec1ef40978a2a01ee19680be80f30a4c0434075821a0d5c4e1407384020a04372406b855a1f82030c4bb09821cda024c10d018500e6161869e806f116c338869103061aba01ac06f0a2204d423e85668067080418686e88063025404b8910805b12b4062401d851a0072014c2010321003e1148624801b1ca4221865e800b243c4988005125e01ac014892b01520d3c0a5802d001a223400788eb06e60b641918223125900b60548031005a22341918034805b02a40168032806b24b41c589308067003c4758931014223e40488005125e05641d480728063020c018888d001e23ac014892b006a027c28e83bb0b6a24c2018c005125e00a449582d90152003c4758323125a1a84498402d92be1474041800f11d600a44958035013d00a601680a90296003c47583d100520b82016c00f11d604ac09983d6801b012404c898100650016030802d000a0c7c4954005801a04ac01682e5000a2424018893302a2003c47580a31262030429c807508d60442006c039001a2362016c03911b2018401b8079006224cc498892d00c2003c47580051212028c095802d078d001601c88d9000a04ac006c3b100c1001603d83b50072236400289330122045c1d88541121e2234006892a80f700e446c8005126624c400788eb12aa258c19d892b125a0b54350400587660574002833f003e006409481eb00f500e64878039015324cc018c85f006100e6030800f11d624c404a814b0266059c19485531256164c2d8803880e7003c475815906ea243a030c00f020d01161d389548063003c080402d8b6214ec060400f801e24b4022892b010e00c41918321111a00b403040318a320edc007892d008a24ac043832306422234298893509ca00b446c803105aa0b9418a892f068a1c4c17a4031801e24b4190893509ca0c8c03988f9014e)) (q (ReplayFast.packedGroup 6 0x1c6204ac0070c39022600386808103001c3494079800e1a5a038c0070ed901b6003871c80c7001c385405d800e1cda02ac0070dd1014e00386ee809f001c383404b800e1b12024c0070d7d011e00386e48087001c31c403f800e195a01dc0070d1900ce0038682804f001c3264013800e02aa005c361002d001e285800b000e1862005c0130516002a009c00b004e00cc01d84610026135406181eb0a16141c3bc87090c6e0ab40768049002d00ce0198714807700cc28586bd004e018c01d83c30086012a01dc063085a142c01984550a0e01dc31b872b05ce1c6a019c633004d007614680e70141002e013800b077a13a4016803a8017009c031818109aa005c01d8633031a002c019801d01ba141c01384d50a1617ec3bc86e706b60b8c07283e70b79007603180330026014c06d80030c660ad2005c0270c66005c03181810a0e135400e85e70ba600fc005861b008e1bec29985c50d65011e00b801d0bce113c26580131346142c3b481f50e121e841d7403f804e018c01d8181004e031c00e85e7099618cc283801309aa000c28587030ef20d2c31b403b804e2594031400f89a6003a013c0070e5d004e168863300121114003c125004e0044013801300fa072c023801d0bce171c03881810996001a015c261002d009e0e5818f003a179c2e380470c7a0e040c08070804b065c00b4013802610b200ac331002d004e0e58047040200742f383430b4a171c26a85070a161bec40f805b030202ec38d801100521caa003c2510189000e03c80f3078a1bd42a280030872014c0038463005a085c17582a500260154072805e800f01e41e2809d0282000c0798053000e167c06680ff0566130c15f8187006201b42dd400788720bbc09980cd01fe0bc42b684490cad000e2a283c501e60abc00182ef000e118c0168217033a127c24e84a100260cfc13e85c10f821a2418940078006021c13f83c5013a1bd40a0807901e60abc00381cb002a013c0c5803f067a008c0bc8173004a015424a8479019210dc2178440804b0abc1e2803f028a0292003c22b01fd000e04e85450dea0f140a080f303f204ac08b80810aa615442c9821f133602a402c805d004e08c410d80a5005a00940038003005600ec19383050042062c0da88d50426074a01dc11300760c8420c808912420254470408985b60c2c04480b11246025447140b1867e0cf41d383b30316044448340a98256045c04085511336154c2c98545010e1bd41e280f30162040c07c8113005a00ec190841911360b6c44e833f0c8a0e9c1d9887d015221fa058c3290f4a0c9c18e88a1114a0b6c20c81a108ee02c208bc0870256045c08c8329064e220a08cc0f91101045e1e281f90256017401380a5022e08344654117825607e40138327041a2332089c1f91226227c013823111ca00ac04a892481f303ec07c8323065a23c4481894d1226253c08c826f0101040e0b2832d10b900161318009000a0af207fc24d0eb502de0c48258801f003c05b40f5801e0ba2079c00f0fb103b6007857e81c7003c1b440e1801e044a06fc00f0fb902fe00783f4814b003c4b04099801e188204ac00f0271023600789588107003c27f406b801e12a2026c00f00d5012e0ba8282802f054400b4033832a0634141402985e216bc0cf401780f61d1c283814c801f13d41ef800f09ee0382007c02904020a343fc801709ee0b3404d82710f8a051c0078263095a00ec20c84290856213442180e3108900a606f8017802e00cc0074017801e0cb4014808d001e106427a84ad0922123425582cb07be08cc00b8091065a0c8421b863502c211e40a180ff03d214fc04a804b0f2220ac42987cd04d60132025c0830efe1e2c3c287710eea08840254083814a020c04c87f310021ff43dc87d7009705c402540a5907214741dc83bb02d60e94400838f0f7102563ed877b0f7a202c3f78813014a02640ed408d89ea0f7c05f808d0121003e04a8491001e12b424684ab087610cc07980de812b005c00780ed10c21244246809501be10ca04ac4ab057a068423d8831084221c200bc4b1095a05fc00b804e801f025401484f509ee12ac257823306660c8c1ef81030e66218c0f583c90c6a058413f828d01fe081400b80df017604fc0388721001e1e5c42b87d10f5605f40a98830801f12b425584b10b3e18bc007839f04821ce2079c4f7051a077a076c201051a212a04ac029012a036c029886a812b13d4248848d09ee025423c8103085e0a3406f400f895a12ac0074095895a12ac21d80f4809b200c4158853102e026409b40298052124c0768090805300a4019c4ab095a114a014c4ad095610ec079884b100e0b2c42b8149095600a415e849109e6024407a847b04be21c42e1820510621eac0268421012a2184172803308e211d43b64033844a0e24019841306760e9c1ec815710d903d6255847700be21c2079c4ab006f00242184029805216f200bc4ad0962080c00b4029895a1cbc21e802908f621c2014c0290bce00740e54029887a00a4101881b0a1612ac25886fb030e025a014c5c7087a00a425584b1006e1bec1a184d8806f12b4258846f006e1b42014c4b100510326064847308d21d62064c0c90ea50146028832a81d30be40ea40cf80121fd42b889bf052d02ce0378354802b005402740b18836052a051c3e706f5) (ReplayFast.packedGroup 6 0x4d2000c02900020d9c315800c800300a403287790df60004006846300e6003e02c835b0bda18440c082ef0b5500060078487090a020437d802900ca1de421880eb0ae215e44df84df06f20bbc00d800100ae17ac01785fa803701c400d86f5017a013a000c0770001003e04086fb025e1bec032800f046e08d402780470f6208043c786ff021204b2007c09d0ef2020437d802900ca01c412b85710af216cc23e80310362003c01c804f06b601fc2cd81310a020a2c09e403186b212f41c2402980ca1de404e80db015600c402086fb016200a43c4857a80830d9c018c00501b60194038809d0ef210c401886fb008a067c2d385a308da16cc02580410bf60f8c19a85030bbd0106002809d00ca036c3bc843100621bec03880030dfe01140cf85a30b66012c02681b1137e010402381eb06a6013a026c77d079617ec1d6810d03d6013a025c0db00ca0014022819f0b4601c401280590362118425e85fb01de0f8c0c08385103e005c0238239009d01161ac835b004a06c2020c17b047607a4071403f81f21c0a00ec6410b02162c05680d306c6007200fc03f099e0a3c0fc801f002e0b043c78243051a06bc13b80e7105d00fe147800c802f024408f8103094e0454093801680530bc412b87890af2137c014403d861201bc1aa4039822a0492013c25904ae002411a8026805f0f9c06640218d0e027401f86a301f2014a00dc7c3003609e4154800301be13e4010803d1079008600d80df08be01942fd801f0212046c0648703086200240c182590ef21ebc2b8401b8042006c00283c507be021c05a80cb01ee03b40f680b88037008400d83c50072008e09c83de803b07b4011401b878a0aa408d801d003607b422c812b0242076406a402180060f1415484eb08ca020a00fc00309b1007627582a90232020a00dc123025204aa000c4550001006600280190bc1000601a800080330014145800d00820fac22f825f00ca0064155854312e211ac01a800101ba1baa00cc3eb08be097c041811508d600840f7800f820a0242006c005055a118c02c800d09ce023404881eb001d0036002802f0326118c02c80cd00ca17ec00d80450b0e0034057835b003a006424b854905de0de42d3845d068e032200ec05b0a1d006600d8045000a118c017818d032a0b1c0018193003e01640668587001a0d6c05785fb026e1c0c0c082ad00ca023423d805f003203341f3806903c6007403080a100960e142b88434803f092c026401b800a118c02c8137000600bc3c6819508160c8419680e50036007c176804d8206080c14f401f800a118c156808d01820cb4017840703260164001801f0dd601a415c80a7051a160c269402f800a118c02c802f01860f742f085fb00be013418d82fb010a0c84252873f015207dc06681030212028c064404d8bc20ab4180832705f20a940fb856f09ae024408e85f6805f0ab4045804d005e016e02f861480b3044c08a80a480a301cc080401f80ca11ec048800f0bf6017c09b801980a223ca007c005055a118c23d84e707d615540f4846b003e006404f809301d2104416782c502be0e5c0074045800a016423d804d022a149c022855480b30014231800300ca017c23b8873014a030408a80590c4e1c0a02cc8f50bf6093c2ee813312a2014619a80c8800b032406d8431019a0014008800900ca0e6c381400581b6114c21d80050862002403280510e06016408a804d00be11dc148894a80b303341f0806507321de2028c0310ef1001621880db019a001402c8185010211bc03c40058012014421d845301b6033402d806701760aac148800480cf0f84040804700ce158202dc28908f6252a02cc0cd0876036c2ce85cd09c6138402882ab08a6019402d8207019e011c2108005021e03cc02c82270342072412d891880b7002406d846f00f201b411680f30a22069c02180550022207c02d8289018e035c4a1405180ca036c06683e1087601442ce85cd09e202dc004810b0e020f8420f810a816f014406d89790ff602dc12b82350221042e04080b70df5033e04080470216025a059c70309b2033c218404980e201e41b38049011202cc036403580de04c2019c12d0d461fec01986fb045a00d2096c2590af201bc09640b7831217bc05b41018dfe013c36481b0817b142414b804680df136403780c88177142402a406580ca01ec3bc80bb020202f403d8702820304ec03d8130817702ec02d823d02d20a44080413d8bbe17ea092c12507bd04ee2a280bb0169045e0c18430816b0f1415786350279019605d80650b01005600a812b016a207200ac117002904e61d383da826f0e9c19f4133874e0d0200bc37f002d04ae1a88016823f047c00b41298672005a093c3d5002d04961e980168237046c00b412386da005a090c36f002d04661e08016822f0efc00b4115877a005a089c4e9002d04461008114821f002409041038546049a07fc00907fd034627780d081f3002408740f380120792076c4cd02dd00be274802e81d700243d140e585f606da06ec809002d012e11b823500950286029804b054e0282003c08900da01240188776800b001c00240db800e03fa039c00700e50036003800c819b001c15e40c9800e08fa063c00701d5031600382188163001c35d40ab800e15b202fc00700bd02a600386d88143001c37b409d800e))) (q (q (ReplayFast.packedGroup 4 0x407880710362011c1ae84be800b0034002800101e20bf400384390aba094c2c3836309f60cbc07d857c800f000400282fd0022001c233805f08be0fac2ff855512e200aa003c00708ee139c00c40078002001400386750ab9001e0128029000200140088407081200bc2fd83c304a6001c04c80e10932129c0058021006a03d41a4402f92e2000417e855500571adc311846b005500a60008005019a03c42ff85fb07ce00a403c803b0d0e070406e4029819a000400285ff0bf60f9c07880610022115c2ea85d90a26138c2118029005e1c0c08b81fc805f000400285ff0bf603341f384570baa15d400881fb0e0610c4032800904b100a62fd84570bb2138c46b802911ba06f42184029844e07fa012c001000a0bf429389650a3500460088000800f03c40684001800200941b34001800e1c04000402588620004284800d0eee01b400387030c56036c000844900ca000c0218025033e06ac10785a3090e17ec4df81eb08c2018c02c810d053500961ad8359004a0172003c0010a12001c036401b81fe0222003c0010a12001c00d813100520804024805480530004284800709b2006c09880650112003e0c187cf020d001e000850900ca093c00680070ef20c2406d800908c6003a00dc00300020c2426c80650012060c12c857701fa) (ReplayFast.packedGroup 3 0x241e5850900a10026003800f00060044381806500860224031800900e9001e000800f00fa17ec00180110e0600341e1806509d6007c01680db07c6001c00d8070800f0d7428486ff013a001c2db804c801f003c26c4019800209fc2be400f8026003c04d8201001a0d740328019022e10c409880c504b20e7c2bb83cb01fa04d4038401980221c0a007c00f00221a8c04a809d007a023a007c00f00270504000400f806e0044381801100ca006421881310002004c00680650306003c01380710aee15c422e85b30efa00742fd40198e06045c0628131021a00ca009c001078603c42c68022801b00040788012800f)) (q (ReplayFast.packedGroup 2 0x2fc0358013002a04a42a74007801200440038071009e02cc02340098022001c004400d81e2145409380d880131364218803f0189001e00080030016044c1e1806500220ab4381807d005a17ec06d801907c6001c07f8430800f036c0008097030e16243cf400380ca004400080f1001a003c3818003000e) (ReplayFast.packedGroup 0 0x3d8003002e0004001800d000a0fc400080030016044c1e18007099e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15549 : (runProg 6 (evenMask 217) (s15549,get4 s15549 0) p15549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h84 h85 h87 h96 h100 h104 h112 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u80 := (R u112 (R u96 (R u76 Z803 76) 96) 112)
  have u21 := (R u85 Z1023 85)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u102 := (R u112 (R u104 (R u100 Z2067 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u108 := (R u112 (R u100 (R u76 Z2286 76) 100) 112)
  have u48 := (R u112 Z2454 112)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s15549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6322 u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1102 u30 30) u54 54),(R (R Z2582 u54 54) u58 58),(R Z4731 u127 127)⟩,⟨⟨(R u7 Z304 7),(R Z6785 u80 80),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1396,(R u57 Z2940 57),(R (R Z5192 u84 84) u127 127)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z7263,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,(R u100 Z1754 100),(R u64 Z3217 64),(R Z5581 u120 120)⟩,⟨Z864,(R Z2185 u108 108),Z3593,Z5980⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6410,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),Z2632,Z5031⟩,⟨⟨(R u1 Z389 1),Z6867,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1496,(R u121 Z2960 121),(R Z5339 u127 127)⟩,⟨⟨(R Z646 u69 69),Z7539,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u104 (R u100 Z1850 100) 104),Z3359,Z5766⟩,⟨(R Z916 u84 84),Z2245,Z3677,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6536,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1271 121),Z2671,(R Z5083 u84 84)⟩,⟨⟨(R Z462 u12 12),Z6898,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u96 Z1580 96),(R u57 Z3032 57),Z5426⟩,⟨⟨(R Z704 u80 80),Z7739,(R Z704 u80 80),(R Z704 u80 80)⟩,(R (R Z1922 u69 69) u102 102),Z3425,(R Z5832 u120 120)⟩,⟨Z973,(R u126 Z2384 126),Z3757,Z6184⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z6646,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1340,(R u126 Z2807 126),(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R Z515 u12 12),Z7009,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u65 Z1694 65),(R (R Z3120 u108 108) u128 128),Z5504⟩,⟨(R u71 Z749 71),(R u121 Z2115 121),Z3509,(R Z5866 u120 120)⟩,⟨Z989,(R u57 Z2509 57),Z3837,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6348 u80 80),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u85 Z1108 85),Z2599,(R Z4919 u84 84)⟩,⟨⟨(R u7 Z315 7),Z6804,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u96 Z1421 96),(R u57 Z2947 57),(R (R Z5267 u102 102) u127 127)⟩,⟨⟨Z599,Z7322,Z599,Z599⟩,(R Z1787 u36 36),(R u64 (R u62 Z3266 62) 64),(R (R Z5585 u120 120) u127 127)⟩,⟨Z882,Z2189,Z3613,Z6000⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6428,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1183,Z2646,Z5047⟩,⟨⟨(R u65 Z418 65),Z6884,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u126 Z1536 126),(R u121 Z2964 121),(R Z5389 u127 127)⟩,⟨⟨(R Z651 u69 69),Z7586,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u104 (R u100 Z1857 100) 104),Z3376,(R Z5786 u120 120)⟩,⟨Z938,Z2310,Z3713,Z6080⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6560,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1279 121),Z2679,(R Z5096 u84 84)⟩,⟨⟨Z476,(R Z6936 u80 80),Z476,Z476⟩,(R (R Z1605 u87 87) u127 127),(R u121 Z3047 121),(R Z5462 u102 102)⟩,⟨⟨(R u7 Z713 7),Z7766,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3441,(R (R Z5836 u120 120) u127 127)⟩,⟨Z977,Z2401,Z3780,Z6208⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6672,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1349,Z2826,(R Z5170 u84 84)⟩,⟨⟨(R u76 Z523 76),Z7096,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u65 Z1703 65),(R u126 (R u121 Z3156 121) 126),(R Z5508 u127 127)⟩,⟨(R (R (R Z781 u12 12) u32 32) u48 48),(R u121 Z2123 121),Z3534,(R (R Z5870 u120 120) u127 127)⟩,⟨(R u85 Z1056 85),(R u121 Z2535 121),Z3861,Z6272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6364,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1115,Z2608,Z4958⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87) u103 103),Z6816,(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87) u103 103),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87) u103 103)⟩,(R u96 (R u76 Z1432 76) 96),(R u121 Z2951 121),(R Z5302 u127 127)⟩,⟨⟨Z621,(R Z7442 u80 80),Z621,Z621⟩,Z1791,Z3321,(R (R Z5742 u102 102) u127 127)⟩,⟨Z907,Z2207,Z3644,(R Z6014 u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6442,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1205,Z2662,Z5052⟩,⟨⟨(R u65 Z427 65),Z6888,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u126 Z1544 126),(R u126 (R u121 Z2998 121) 126),(R Z5409 u120 120)⟩,⟨⟨Z657,(R Z7593 u108 108),Z657,Z657⟩,Z1871,Z3385,Z5812⟩,⟨Z943,Z2334,Z3732,Z6108⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6580,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1310 u30 30) u58 58),(R u100 Z2695 100),(R (R Z5112 u84 84) u120 120)⟩,⟨⟨(R u76 Z480 76),Z6952,(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u121 Z3060 121),Z5484⟩,⟨⟨(R u7 Z720 7),Z7842,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1993 7),Z3470,(R Z5856 u127 127)⟩,⟨Z981,Z2427,Z3787,Z6226⟩⟩,⟨⟨⟨Z268,Z6710,Z268,Z268⟩,Z1384,Z2831,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z535,Z7150,Z535,Z535⟩,Z1729,(R u126 Z3199 126),(R (R Z5541 u102 102) u127 127)⟩,⟨(R u1 Z814 1),Z2136,Z3563,Z5962⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u87 87),(R u121 Z2544 121),Z3875,(R Z6296 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6392,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,Z2613,Z4975⟩,⟨⟨(R u7 Z339 7),Z6846,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1470 u30 30) u61 61),(R u121 Z2956 121),Z5321⟩,⟨⟨Z631,Z7499,Z631,Z631⟩,Z1805,Z3352,(R (R Z5750 u102 102) u120 120)⟩,⟨(R Z911 u84 84),(R Z2238 u108 108),Z3651,Z6024⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6512,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1248 57),Z2666,(R Z5056 u127 127)⟩,⟨⟨Z436,Z6893,Z436,Z436⟩,Z1564,(R u57 Z3022 57),(R Z5414 u127 127)⟩,⟨⟨(R Z699 u80 80),(R Z7628 u108 108),(R Z699 u80 80),(R Z699 u80 80)⟩,Z1914,Z3412,Z5826⟩,⟨(R Z967 u84 84),Z2344,Z3738,(R Z6174 u80 80)⟩⟩,⟨⟨⟨Z141,Z6596,Z141,Z141⟩,(R (R Z1314 u30 30) u58 58),(R u85 Z2755 85),(R (R (R Z5147 u84 84) u102 102) u127 127)⟩,⟨⟨Z486,Z6961,Z486,Z486⟩,(R u1 Z1666 1),(R u64 Z3089 64),Z5499⟩,⟨(R u71 Z742 71),(R u57 Z2086 57),Z3501,(R (R Z5861 u120 120) u127 127)⟩,⟨Z985,Z2440,Z3809,(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6737,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1391,(R (R (R (R Z2875 u87 87) u103 103) u120 120) u127 127),(R Z5188 u84 84)⟩,⟨⟨(R u76 Z580 76),Z7217,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u100 Z1741 100),(R u126 Z3207 126),Z5575⟩,⟨(R u65 Z847 65),(R (R Z2161 u46 46) u58 58),Z3569,(R Z5972 u80 80)⟩,⟨Z1076,(R u121 Z2551 121),(R Z4723 u120 120),(R Z6310 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6334 u80 80) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1103 85),(R (R Z2585 u54 54) u58 58),(R (R Z4910 u84 84) u102 102)⟩,⟨⟨(R u7 Z305 7),(R Z6791 u80 80),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1398,(R u57 Z2941 57),Z5206⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z7270,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1758,(R u64 Z3219 64),Z5582⟩,⟨Z875,(R Z2186 u108 108),Z3595,Z5992⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z6412,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),Z2635,(R Z5035 u127 127)⟩,⟨⟨(R u1 Z392 1),Z6868,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u126 (R u96 Z1530 96) 126),(R u121 Z2961 121),(R Z5371 u102 102)⟩,⟨⟨(R Z647 u69 69),Z7540,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u104 (R u100 Z1851 100) 104),Z3372,Z5777⟩,⟨Z919,(R (R (R Z2264 u12 12) u36 36) u48 48),Z3707,Z6048⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6542,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1274 121),Z2673,(R (R Z5085 u84 84) u120 120)⟩,⟨⟨(R u76 Z467 76),Z6899,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u96 Z1582 96),(R u57 Z3033 57),Z5427⟩,⟨⟨Z705,Z7746,Z705,Z705⟩,(R (R Z1923 u69 69) u103 103),Z3427,Z5833⟩,⟨Z974,(R u126 (R u112 Z2386 112) 126),Z3763,Z6192⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z6648,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,Z1341,(R u126 Z2816 126),(R (R Z5162 u84 84) u120 120)⟩,⟨⟨(R Z518 u12 12),Z7010,(R Z518 u12 12),(R Z518 u12 12)⟩,(R u65 Z1695 65),(R Z3121 u108 108),(R Z5505 u127 127)⟩,⟨(R u71 Z751 71),(R u121 Z2117 121),Z3515,(R (R Z5867 u120 120) u127 127)⟩,⟨Z990,(R u57 Z2512 57),Z3841,Z6256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6350,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u85 Z1109 85),Z2602,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u7 Z316 7),Z6807,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u76 Z1423 76),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5276 u127 127)⟩,⟨⟨Z606,Z7330,Z606,Z606⟩,(R Z1788 u36 36),(R u64 (R u62 Z3275 62) 64),(R Z5586 u127 127)⟩,⟨Z895,Z2194,Z3620,Z6002⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6434 u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1194,Z2649,(R Z5048 u120 120)⟩,⟨⟨(R u65 Z421 65),Z6885,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u126 (R u96 Z1539 96) 126),(R u126 (R u121 Z2992 121) 126),(R Z5405 u120 120)⟩,⟨⟨Z652,Z7589,Z652,Z652⟩,(R u100 Z1860 100),Z3378,(R (R Z5787 u120 120) u127 127)⟩,⟨Z940,(R (R Z2316 u46 46) u61 61),Z3715,Z6094⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6562,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1280 121),Z2681,(R (R Z5099 u84 84) u120 120)⟩,⟨⟨(R u76 Z477 76),(R Z6938 u80 80),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u96 Z1637 96),(R u121 Z3048 121),(R (R Z5463 u102 102) u127 127)⟩,⟨⟨(R u7 Z714 7),Z7768,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3443,(R Z5837 u127 127)⟩,⟨Z978,Z2413,Z3782,Z6212⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6694 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1358,Z2827,(R Z5178 u84 84)⟩,⟨⟨(R u76 Z525 76),Z7097,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u65 Z1704 65),(R u126 (R u121 Z3157 121) 126),(R Z5537 u102 102)⟩,⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R u121 Z2125 121),Z3545,(R Z5871 u127 127)⟩,⟨(R u85 Z1058 85),(R u121 Z2538 121),Z3864,Z6284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6366,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1118,Z2610,Z4961⟩,⟨⟨(R u7 Z335 7),Z6817,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u96 (R u76 Z1439 76) 96),(R u121 Z2952 121),(R Z5310 u120 120)⟩,⟨⟨Z625,(R Z7466 u80 80),Z625,Z625⟩,(R u100 Z1793 100),Z3322,(R (R Z5744 u102 102) u120 120)⟩,⟨Z908,Z2233,Z3645,(R Z6016 u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6444,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z2663,(R Z5053 u127 127)⟩,⟨⟨(R u65 Z428 65),Z6890,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u126 Z1545 126),(R u57 Z3019 57),(R Z5411 u127 127)⟩,⟨⟨Z663,Z7594,Z663,Z663⟩,Z1877,Z3386,(R Z5814 u120 120)⟩,⟨Z958,Z2336,Z3733,Z6120⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6586 u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1311 u30 30) u58 58),(R (R Z2714 u84 84) u120 120),(R Z5113 u84 84)⟩,⟨⟨(R u76 Z481 76),(R Z6955 u108 108),(R u76 Z481 76),(R u76 Z481 76)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z3069 u127 127),(R Z5485 u120 120)⟩,⟨(R u7 Z722 7),(R u7 Z1995 7),Z3471,(R Z5857 u120 120)⟩,⟨Z982,(R u112 Z2428 112),Z3803,Z6228⟩⟩,⟨⟨⟨Z269,Z6712,Z269,Z269⟩,Z1388,Z2836,(R (R Z5184 u84 84) u120 120)⟩,⟨⟨Z545,Z7162,Z545,Z545⟩,Z1731,(R u126 Z3204 126),Z5547⟩,⟨(R u65 Z840 65),Z2151,Z3564,Z5964⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u87 87),(R u121 Z2547 121),Z3881,(R Z6298 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6394,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),Z2619,(R Z4978 u127 127)⟩,⟨⟨(R u7 Z340 7),Z6856,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1472 u21 21) u30 30) u61 61),(R u121 Z2957 121),Z5325⟩,⟨⟨Z635,Z7512,Z635,Z635⟩,(R Z1817 u103 103),Z3353,(R (R (R Z5751 u102 102) u120 120) u127 127)⟩,⟨(R Z912 u84 84),(R Z2239 u108 108),Z3661,Z6028⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6524,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1265 121),Z2667,(R Z5071 u84 84)⟩,⟨⟨Z440,Z6894,Z440,Z440⟩,Z1566,(R u57 Z3029 57),(R Z5415 u120 120)⟩,⟨⟨(R Z700 u80 80),Z7630,(R Z700 u80 80),(R Z700 u80 80)⟩,(R (R (R Z1919 u69 69) u102 102) u103 103),Z3413,Z5828⟩,⟨(R Z969 u87 87),Z2346,Z3739,(R Z6176 u80 80)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6600,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1328,(R u85 Z2761 85),(R Z5152 u84 84)⟩,⟨⟨Z491,Z6990,Z491,Z491⟩,(R u1 Z1672 1),Z3091,(R Z5500 u120 120)⟩,⟨(R u71 Z745 71),(R u57 Z2089 57),Z3503,(R Z5862 u127 127)⟩,⟨Z986,(R (R Z2453 u103 103) u127 127),Z3823,Z6238⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6746,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1392,(R (R (R (R Z2876 u87 87) u103 103) u120 120) u127 127),(R (R Z5189 u84 84) u127 127)⟩,⟨⟨(R u76 Z586 76),Z7225,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1746,(R u126 Z3208 126),Z5577⟩,⟨(R u85 (R u65 Z849 65) 85),(R (R Z2162 u46 46) u58 58),Z3570,Z5974⟩,⟨Z1088,Z2560,(R (R Z4726 u120 120) u127 127),(R Z6312 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6340 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1105 85),(R (R Z2586 u54 54) u58 58),(R Z4913 u84 84)⟩,⟨⟨(R u7 Z306 7),Z6793,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1403,(R u57 Z2945 57),(R Z5207 u127 127)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z7297 u80 80),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,(R Z1763 u102 102),Z3231,(R Z5583 u127 127)⟩,⟨Z877,Z2187,Z3609,Z5994⟩⟩,⟨⟨⟨Z35,Z6416,Z35,Z35⟩,(R u7 Z1149 7),Z2637,Z5045⟩,⟨⟨(R u1 Z398 1),Z6872,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u126 Z1533 126),(R u121 Z2962 121),(R (R Z5372 u102 102) u127 127)⟩,⟨⟨(R Z649 u69 69),Z7544,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u100 Z1854 100),Z3373,(R Z5780 u120 120)⟩,⟨Z922,(R (R (R Z2267 u12 12) u36 36) u48 48),Z3708,Z6052⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6554 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1276 121),Z2675,(R Z5086 u84 84)⟩,⟨⟨(R u76 Z469 76),Z6900,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u96 Z1585 96),(R u57 Z3034 57),Z5429⟩,⟨⟨(R u7 Z707 7),Z7752,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1931,Z3428,(R Z5834 u127 127)⟩,⟨Z975,(R u126 (R u112 Z2390 112) 126),Z3775,Z6194⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z6652,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1346,(R (R Z2821 u102 102) u120 120),(R (R Z5164 u84 84) u127 127)⟩,⟨⟨Z519,Z7014,Z519,Z519⟩,(R u65 Z1698 65),(R (R Z3123 u108 108) u128 128),(R Z5506 u120 120)⟩,⟨(R (R Z779 u12 12) u32 32),(R u121 Z2119 121),Z3531,(R Z5868 u127 127)⟩,⟨Z992,(R u57 Z2516 57),Z3854,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6352,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1112 85),Z2605,(R Z4936 u127 127)⟩,⟨⟨(R u7 Z317 7),Z6808,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u96 (R u76 Z1426 76) 96),(R u121 Z2949 121),Z5283⟩,⟨⟨Z609,Z7351,Z609,Z609⟩,(R Z1789 u36 36),Z3319,(R (R Z5716 u102 102) u127 127)⟩,⟨Z897,Z2196,Z3633,Z6004⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6436 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,Z2660,(R Z5050 u127 127)⟩,⟨⟨(R u65 Z422 65),(R Z6886 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u126 (R u96 Z1541 96) 126),(R u126 (R u121 Z2996 121) 126),Z5406⟩,⟨⟨Z653,Z7590,Z653,Z653⟩,(R u104 (R u100 Z1863 100) 104),Z3382,(R Z5788 u127 127)⟩,⟨Z941,(R (R Z2318 u46 46) u61 61),Z3725,Z6100⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1282,Z2684,(R Z5100 u84 84)⟩,⟨⟨(R u76 Z478 76),(R Z6944 u80 80),(R u76 Z478 76),(R u76 Z478 76)⟩,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u121 Z3058 121),Z5477⟩,⟨⟨(R u7 Z716 7),Z7801,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1990 7),Z3456,(R Z5854 u120 120)⟩,⟨Z979,(R Z2423 u48 48),Z3783,(R Z6218 u108 108)⟩⟩,⟨⟨⟨Z247,Z6702,Z247,Z247⟩,Z1363,Z2828,(R (R Z5180 u84 84) u120 120)⟩,⟨⟨(R u76 Z526 76),Z7105,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1706,(R u126 Z3197 126),(R Z5538 u102 102)⟩,⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R u121 Z2126 121),Z3547,(R (R Z5872 u120 120) u127 127)⟩,⟨(R u85 Z1067 85),(R u121 Z2541 121),Z3866,Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6368,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1119,Z2611,Z4962⟩,⟨⟨(R u7 Z336 7),Z6829,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1447,(R u121 Z2954 121),(R (R Z5311 u120 120) u127 127)⟩,⟨⟨Z628,Z7490,Z628,Z628⟩,(R u100 Z1794 100),Z3326,(R Z5745 u102 102)⟩,⟨Z909,(R Z2236 u108 108),Z3647,Z6020⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6448,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1239 57),Z2664,(R Z5054 u120 120)⟩,⟨⟨(R u65 Z430 65),Z6891,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u126 Z1546 126),(R u57 Z3020 57),(R Z5412 u120 120)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7595,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1879,Z3388,(R (R Z5815 u120 120) u127 127)⟩,⟨(R (R Z964 u84 84) u87 87),Z2339,Z3735,Z6136⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6592,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1312 u58 58),(R (R Z2740 u54 54) u61 61),(R (R (R Z5145 u84 84) u102 102) u120 120)⟩,⟨⟨(R u76 Z482 76),Z6957,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1659,Z3071,(R Z5487 u127 127)⟩,⟨(R u7 Z723 7),(R u7 Z1996 7),Z3472,(R Z5859 u127 127)⟩,⟨Z983,(R u112 Z2431 112),Z3805,Z6232⟩⟩,⟨⟨⟨Z270,Z6713,Z270,Z270⟩,Z1389,Z2842,(R Z5185 u84 84)⟩,⟨⟨(R u76 Z574 76),Z7172,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1735 u36 36),(R u126 Z3205 126),(R Z5550 u127 127)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z2157 u46 46) u58 58),Z3566,Z5966⟩,⟨(R u85 (R Z1074 u69 69) 85),(R u121 Z2548 121),Z4406,(R Z6300 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6400,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),Z2620,(R Z5010 u102 102)⟩,⟨⟨(R u7 Z342 7),Z6857,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1485,(R u121 Z2958 121),(R Z5326 u127 127)⟩,⟨⟨Z637,Z7520,Z637,Z637⟩,(R u104 (R u100 Z1845 100) 104),Z3355,(R (R Z5752 u102 102) u127 127)⟩,⟨(R Z913 u84 84),(R Z2240 u108 108),Z3663,Z6036⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6528,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1268 121),Z2668,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z459,Z6895,Z459,Z459⟩,(R Z1574 u32 32),(R u57 Z3030 57),(R (R Z5416 u120 120) u127 127)⟩,⟨⟨(R Z701 u80 80),Z7695,(R Z701 u80 80),(R Z701 u80 80)⟩,(R (R (R Z1920 u69 69) u102 102) u103 103),Z3415,(R Z5829 u120 120)⟩,⟨Z971,(R u126 (R u112 Z2377 112) 126),Z3754,Z6178⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6624,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1336,Z2766,(R (R Z5154 u84 84) u120 120)⟩,⟨⟨Z493,Z6991,Z493,Z493⟩,(R u65 Z1689 65),(R Z3095 u58 58),(R Z5502 u127 127)⟩,⟨(R u71 Z746 71),(R u57 Z2095 57),Z3505,(R Z5863 u120 120)⟩,⟨Z987,(R u112 (R u104 Z2482 104) 112),Z3830,Z6240⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6756,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1393,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z5190 u84 84) u120 120)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z7246,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R u100 Z1752 100),(R u126 Z3209 126),(R Z5578 u120 120)⟩,⟨(R u65 Z851 65),Z2180,Z3575,Z5976⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z2576,(R (R Z4727 u120 120) u127 127),(R Z6314 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6342 u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1106 85),Z2590,(R (R Z4918 u84 84) u120 120)⟩,⟨⟨(R u7 Z309 7),Z6796,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1409,(R u57 Z2946 57),(R Z5266 u102 102)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z7312,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,Z1765,(R u64 (R u62 Z3265 62) 64),(R Z5584 u120 120)⟩,⟨Z879,(R Z2188 u108 108),Z3611,Z5996⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6424,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1182,Z2643,(R Z5046 u127 127)⟩,⟨⟨(R u65 Z415 65),Z6883,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u126 Z1535 126),(R u121 Z2963 121),(R Z5381 u127 127)⟩,⟨⟨(R Z650 u69 69),Z7578,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u104 (R u100 Z1856 100) 104),Z3375,Z5784⟩,⟨Z926,Z2295,Z3712,Z6068⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6556 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1277 121),Z2677,(R (R Z5087 u84 84) u127 127)⟩,⟨⟨(R u76 Z470 76),Z6922,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1591,(R u121 Z3046 121),(R Z5459 u102 102)⟩,⟨⟨(R u7 Z710 7),(R Z7764 u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3430,(R Z5835 u120 120)⟩,⟨Z976,(R u126 Z2393 126),Z3776,Z6200⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6664,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1347,Z2825,(R (R Z5169 u84 84) u120 120)⟩,⟨⟨(R u76 Z522 76),Z7026,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u65 Z1700 65),(R u126 (R u121 Z3155 121) 126),(R (R Z5507 u120 120) u127 127)⟩,⟨(R (R Z780 u12 12) u48 48),(R u121 Z2121 121),Z3533,(R Z5869 u120 120)⟩,⟨Z994,(R u57 Z2518 57),Z3859,Z6264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6360,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1114,Z2607,(R Z4951 u127 127)⟩,⟨⟨(R u71 Z327 71),Z6811,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u96 Z1427 96),(R u121 Z2950 121),Z5301⟩,⟨⟨Z620,(R Z7413 u80 80),Z620,Z620⟩,(R Z1790 u36 36),Z3320,(R (R Z5724 u102 102) u127 127)⟩,⟨Z899,Z2198,Z3642,Z6008⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6440,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1203 u32 32),Z2661,(R Z5051 u120 120)⟩,⟨⟨(R u65 Z424 65),Z6887,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u126 (R u96 Z1542 96) 126),(R u126 (R u121 Z2997 121) 126),(R Z5407 u127 127)⟩,⟨⟨Z654,Z7591,Z654,Z654⟩,(R (R u100 Z1868 100) u108 108),Z3384,Z5794⟩,⟨Z942,(R (R Z2320 u46 46) u61 61),Z3729,Z6104⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6576,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1288,Z2694,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨(R u76 Z479 76),Z6949,(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u121 Z3059 121),Z5483⟩,⟨⟨(R u7 Z719 7),(R Z7813 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1992 7),Z3469,Z5855⟩,⟨Z980,(R Z2426 u48 48),Z3784,Z6224⟩⟩,⟨⟨⟨Z267,Z6708,Z267,Z267⟩,Z1373,Z2830,(R Z5181 u84 84)⟩,⟨⟨(R u76 Z529 76),Z7126,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1712,(R u126 Z3198 126),(R Z5540 u102 102)⟩,⟨Z811,(R u121 Z2128 121),Z3548,Z5956⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u87 87),(R u121 Z2542 121),Z3868,(R Z6294 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6386 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1121,Z2612,(R Z4965 u127 127)⟩,⟨⟨(R u7 Z337 7),Z6837,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1469 u21 21) u30 30) u61 61),(R u121 Z2955 121),(R Z5312 u127 127)⟩,⟨⟨Z629,Z7491,Z629,Z629⟩,(R u100 Z1799 100),Z3351,(R (R Z5749 u102 102) u127 127)⟩,⟨Z910,(R Z2237 u108 108),Z3649,Z6022⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6500,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1242 57),Z2665,(R (R Z5055 u120 120) u127 127)⟩,⟨⟨(R u65 Z431 65),Z6892,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1553,(R u57 Z3021 57),Z5413⟩,⟨⟨Z683,Z7603,Z683,Z683⟩,Z1893,Z3390,(R Z5816 u127 127)⟩,⟨(R (R Z966 u84 84) u87 87),Z2342,Z3737,Z6172⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6594,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1313 u30 30) u58 58),(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R Z5146 u84 84) u102 102)⟩,⟨⟨Z485,Z6958,Z485,Z485⟩,(R u1 Z1663 1),(R u64 Z3088 64),(R Z5498 u127 127)⟩,⟨(R u7 Z725 7),(R u7 Z1997 7),Z3498,(R Z5860 u120 120)⟩,⟨Z984,(R u112 Z2434 112),Z3806,(R Z6234 u80 80)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6735,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1390,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R Z5187 u84 84) u120 120)⟩,⟨⟨(R u76 Z575 76),Z7213,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u100 Z1740 100),(R u126 Z3206 126),Z5557⟩,⟨(R u65 Z845 65),(R (R Z2159 u46 46) u58 58),Z3568,Z5968⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u87 87),(R u121 Z2550 121),(R Z4722 u120 120),(R Z6308 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6408,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),Z2623,(R (R Z5011 u102 102) u127 127)⟩,⟨⟨Z387,Z6861,Z387,Z387⟩,(R u85 Z1487 85),(R u121 Z2959 121),Z5336⟩,⟨⟨Z641,Z7529,Z641,Z641⟩,(R u100 Z1848 100),Z3357,Z5759⟩,⟨(R Z914 u84 84),Z2241,Z3675,Z6040⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6532,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1270 121),Z2670,(R Z5082 u84 84)⟩,⟨⟨(R Z461 u12 12),(R Z6897 u108 108),(R Z461 u12 12),(R Z461 u12 12)⟩,(R Z1578 u32 32),(R u57 Z3031 57),(R Z5417 u127 127)⟩,⟨⟨(R Z702 u80 80),Z7703,(R Z702 u80 80),(R Z702 u80 80)⟩,(R (R (R Z1921 u69 69) u102 102) u103 103),Z3422,(R Z5831 u127 127)⟩,⟨Z972,(R u126 Z2380 126),Z3756,Z6180⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6632,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1337,(R u126 Z2803 126),(R Z5155 u84 84)⟩,⟨⟨(R Z514 u12 12),Z6993,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u65 Z1692 65),(R Z3119 u128 128),(R Z5503 u120 120)⟩,⟨(R u71 Z748 71),(R u121 Z2112 121),Z3506,Z5864⟩,⟨Z988,(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),Z3833,Z6244⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6771,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1394,Z2885,(R (R (R Z5191 u84 84) u120 120) u127 127)⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),Z7255,(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,(R u100 Z1753 100),(R (R u126 Z3210 126) u128 128),(R Z5580 u127 127)⟩,⟨(R u65 Z853 65),(R Z2183 u108 108),Z3589,Z5978⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R Z2581 u54 54) u58 58),(R Z4730 u127 127),(R Z6316 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15549 ok15549)
