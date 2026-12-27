import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s15147 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855464078357723643962) (lf 155653) (lf 155653)) (lf 135804250415255) (lf 3391851) (lf 8265060165114212745244)) (node (node (lf 10738704532) (lf 8486466160781729382484) (lf 10738704532) (lf 10738704532)) (lf 7181492323) (lf 14362673238) (lf 1080989266169692260)) (node (node (lf 1107986125593821334) (lf 936831191234035724) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 62129856929895) (lf 123159530176596) (lf 116560447832148)) (node (node (lf 48933703852101) (lf 8781695121958818873412) (lf 48933703852101) (lf 48933703852101)) (lf 2089201) (lf 1008922874964869204) (lf 131953610063944))) (node (node (node (lf 42334217805837) (lf 1008922871206674504) (lf 42334217805837) (lf 42334217805837)) (lf 123709622509781) (lf 3506553) (lf 8634085118581622439964)) (node (node (lf 15369412777) (lf 8634112170965712289876) (lf 15369412777) (lf 15369412777)) (lf 65428391780423) (lf 12483723322) (lf 100067101442092)) (node (node (lf 499741) (lf 720657307058569236) (lf 499741) (lf 499741)) (lf 13577312605488510992432) (lf 128658162139236) (lf 123157382692936)) (node (lf 12175328513094859710530) (lf 3260687) (lf 139653681447018) (lf 981902378725490774))) (node (node (node (lf 116558702772373) (lf 1026943867054456904) (lf 116558702772373) (lf 116558702772373)) (lf 1794258) (lf 1491096) (lf 17047126184)) (node (node (lf 58827831894059) (lf 8855464095949909688410) (lf 58827831894059) (lf 58827831894059)) (lf 7047258185) (lf 14631223386) (lf 1144016571476688940)) (node (node (lf 1613893) (lf 999887084514967578) (lf 1613893) (lf 1613893)) (lf 2023651) (lf 94568201125932) (lf 1008922876843917396)) (node (lf 53331750395977) (lf 3178821) (lf 837768497206870044) (lf 1080989267109216356))) (node (node (node (lf 972865490711117960) (lf 8634031101774372962380) (lf 972865490711117960) (lf 972865490711117960)) (lf 123710025195735) (lf 112160655638556) (lf 112161460944968)) (node (node (lf 7583703057) (lf 7305793433487435923464) (lf 7583703057) (lf 7583703057)) (lf 15973834978) (lf 15033172040) (lf 8412679162496524402732)) (node (node (lf 98531217785703672605851654) (lf 1044953867785797674) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577650871) (lf 128655075508330) (lf 139653413240934)) (node (lf 14698586323) (lf 3473755) (lf 1026920781068402716) (lf 1080966172667084858)))) (node (node (node (node (lf 872488965) (lf 8855491099955487916090) (lf 872488965) (lf 872488965)) (lf 9076770979996205891734) (lf 3309935) (lf 1144026466007744540)) (node (node (lf 4228112407) (lf 8265123246295321624660) (lf 4228112407) (lf 4228112407)) (lf 15772459235) (lf 15704850538) (lf 139654084231280)) (node (node (lf 94905178124558541550665770) (lf 118753161592844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 13503516619794991923246) (lf 125358687682646) (lf 125356540854372)) (node (node (lf 48933166948361) (lf 1044953867785797706) (lf 48933166948361) (lf 48933166948361)) (lf 3162371) (lf 139652205051988) (lf 981896881167351884))) (node (node (node (lf 1140957193) (lf 1080980466318344264) (lf 1140957193) (lf 1140957193)) (lf 123159866687700) (lf 3391869) (lf 8855464061865049227292)) (node (node (lf 15302295720) (lf 8412724221582542372950) (lf 15302295720) (lf 15302295720)) (lf 8781695141208057757862) (lf 14362771542) (lf 981884785868357676)) (node (node (lf 4228341791) (lf 855766396733440022) (lf 4228341791) (lf 4228341791)) (lf 16174948529) (lf 17047535718) (lf 131953475846216)) (node (lf 59928551710789) (lf 3293467) (lf 837761900137103388) (lf 1053959972763549782))) (node (node (node (lf 118209782161559) (lf 139653009899592) (lf 118209782161559) (lf 118209782161559)) (lf 6241869901) (lf 14362542166) (lf 116560447733844)) (node (node (lf 1417261) (lf 8855464099248444571744) (lf 1417261) (lf 1417261)) (lf 132506789404841) (lf 2080950) (lf 1008900880974020652)) (node (node (lf 55530505183301) (lf 999917870841004058) (lf 55530505183301) (lf 55530505183301)) (lf 1859763) (lf 139649520697388) (lf 1008923976355545174)) (node (lf 62128917192777) (lf 3457353) (lf 981883685282988060) (lf 139653413257318))) (node (node (node (lf 10404224882845128286226) (lf 8265123241897275113548) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1144037465621479638) (lf 125354795368476) (lf 125355600674888)) (node (node (lf 16107577512) (lf 7674737322161552801800) (lf 16107577512) (lf 16107577512)) (lf 15973834978) (lf 15704342600) (lf 8855419034664868462636)) (node (node (lf 15436792007) (lf 8781695110963702595632) (lf 15436792007) (lf 15436792007)) (lf 1007707) (lf 1053944577587494970) (lf 981886985562701882)) (node (lf 12544200349672429731860) (lf 3408225) (lf 8043618171436002656284) (lf 7896161328929044070458)))) (node (node (node (node (lf 319495) (lf 981896874993221704) (lf 319495) (lf 319495)) (lf 48934106603593) (lf 3359091) (lf 8486457122796149047324)) (node (node (lf 6509830173) (lf 8412724220483030745172) (lf 6509830173) (lf 6509830173)) (lf 13134568226422340206660) (lf 11543314476) (lf 963869287847215148)) (node (node (lf 12752216242) (lf 96760244813836) (lf 12752216242) (lf 12752216242)) (lf 140203773485287) (lf 126458467762266) (lf 17047142580)) (node (lf 57729796874249) (lf 3514795) (lf 139652607705178) (lf 1053954475205410892))) (node (node (node (lf 1812127763) (lf 1053959967663112264) (lf 1812127763) (lf 1812127763)) (lf 52232909840411) (lf 3506557) (lf 100067102228524)) (node (node (lf 15436415143) (lf 8486529212276024311894) (lf 15436415143) (lf 15436415143)) (lf 1908841) (lf 15436513382) (lf 1080963977670688812)) (node (node (lf 17047216310) (lf 882787995303313430) (lf 17047216310) (lf 17047216310)) (lf 974931) (lf 100066028355612) (lf 981896881033134156)) (node (lf 13960323268) (lf 3457325) (lf 1026913084487008284) (lf 1026940574022533210))) (node (node (node (lf 88520954929301) (lf 139653278367816) (lf 88520954929301) (lf 88520954929301)) (lf 6510321693) (lf 15704719466) (lf 125356540756068)) (node (node (lf 11068532865973856059404) (lf 8855473108646722584676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 131957033582760) (lf 128655343566906) (lf 8412634126500250615852)) (node (node (lf 55531042021381) (lf 8560262115688654241824) (lf 55531042021381) (lf 55531042021381)) (lf 974951) (lf 102266796441658) (lf 1008926175378800730)) (node (lf 16107839692) (lf 3457357) (lf 139650057601052) (lf 918836583665827898))) (node (node (node (lf 15944730714125) (lf 1144037464345411660) (lf 15944730714125) (lf 15944730714125)) (lf 12986944728738600517712) (lf 17046929436) (lf 963886879764824148)) (node (node (lf 3959840787) (lf 8560226073697495678984) (lf 3959840787) (lf 3959840787)) (lf 7315742765) (lf 119860458373196) (lf 8634103141776224976940)) (node (node (lf 57729259987013) (lf 7674737355146901635140) (lf 57729259987013) (lf 57729259987013)) (lf 1007677) (lf 119856968712264) (lf 112162400469064)) (node (lf 118761551708308) (lf 3375461) (lf 1144016570402947100) (lf 8412679170193105797178)))) (node (node (node (node (lf 1245321) (lf 1053954470104891464) (lf 1245321) (lf 1245321)) (lf 53332287332425) (lf 3408249) (lf 8265123215508996046876)) (node (node (lf 123156108116120) (lf 1144037464882282580) (lf 123156108116120) (lf 123156108116120)) (lf 15638241507) (lf 128654404042796) (lf 1053941280394788908)) (node (node (lf 499771) (lf 720657306387431444) (lf 499771) (lf 499771)) (lf 139654017663206) (lf 125359358771296) (lf 112162266251336)) (node (lf 50033081294923) (lf 3260685) (lf 1080989265095950436) (lf 1035944474742407252))) (node (node (node (lf 117108525703317) (lf 1026940568519524424) (lf 117108525703317) (lf 117108525703317)) (lf 104576584816600607743361050) (lf 10470227996) (lf 12080971848)) (node (node (lf 15637815465) (lf 1144040763551432790) (lf 15637815465) (lf 15637815465)) (lf 7584161895) (lf 12483739706) (lf 8412553061706957799468)) (node (node (lf 1441185969645944864) (lf 87963749056538) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 811091) (lf 12215189656) (lf 1080976072835465292)) (node (lf 13960323268) (lf 3522875) (lf 8633850931400998748188) (lf 1053965470321688672))) (node (node (node (lf 88520954912905) (lf 8043735291414593568844) (lf 88520954912905) (lf 88520954912905)) (lf 1826911) (lf 12080873500) (lf 17047142568)) (node (node (lf 3154468903) (lf 972865488697360416) (lf 3154468903) (lf 3154468903)) (lf 61030076604459) (lf 13690830920) (lf 8634031084182186917932)) (node (node (lf 14228750533) (lf 96761989693482) (lf 14228750533) (lf 14228750533)) (lf 17114783959) (lf 117659959230550) (lf 1053965470187470944)) (node (lf 5839167571) (lf 3490133) (lf 954863187030343708) (lf 1008908577555415098))) (node (node (node (lf 10738704532) (lf 8634112166567665778764) (lf 10738704532) (lf 10738704532)) (lf 1013431976446263456) (lf 12483625018) (lf 1026938374059753558)) (node (node (lf 12148162708) (lf 81368826675212) (lf 12148162708) (lf 12148162708)) (lf 7315693645) (lf 131955086458956) (lf 8855491092258906521644)) (node (node (lf 44535120453641) (lf 7969930296323065118788) (lf 44535120453641) (lf 44535120453641)) (lf 17114718431) (lf 131951596798024) (lf 123157516910664)) (node (lf 103367511405016791359471638) (lf 3506533) (lf 1008892084880998428) (lf 8634058113476532584506))))) (node (node (node (node (node (lf 286725) (lf 1144039662160740410) (lf 286725) (lf 286725)) (lf 118211661586583) (lf 3441003) (lf 8412634117704157593628)) (node (node (lf 2080595991) (lf 8634040113371674230868) (lf 2080595991) (lf 2080595991)) (lf 6913024067) (lf 14631108698) (lf 1080990365681320038)) (node (node (lf 1107989974220062870) (lf 87963077918732) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 62129856929871) (lf 125358553464916) (lf 117659959459926)) (node (node (lf 57729796874309) (lf 7969930297422576746566) (lf 57729796874309) (lf 57729796874309)) (lf 2089185) (lf 1026937273474383956) (lf 17047142472))) (node (node (node (lf 9887652997286160605188) (lf 1026937269984591944) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 119311441764505) (lf 3187075) (lf 8855446047466539712540)) (node (node (lf 15369412781) (lf 1144040763417215060) (lf 15369412781) (lf 15369412781)) (lf 108203214782563847118798918) (lf 1474632) (lf 918834391085056044)) (node (node (lf 4094009373) (lf 720657309206052884) (lf 4094009373) (lf 4094009373)) (lf 13577312604388730732592) (lf 131956697071716) (lf 125356405981256)) (node (lf 1679437) (lf 3162391) (lf 139654084100208) (lf 1008923976489762902))) (node (node (node (lf 116560313385109) (lf 1035951066443415624) (lf 116560313385109) (lf 116560313385109)) (lf 14899962066) (lf 12483493946) (lf 102266796572730)) (node (node (lf 58827831861283) (lf 1144039664308224090) (lf 58827831861283) (lf 58827831861283)) (lf 7584161865) (lf 15033876576) (lf 918828887084433452)) (node (node (lf 55530505150531) (lf 96760244813850) (lf 55530505150531) (lf 55530505150531)) (lf 2023635) (lf 954857689203769388) (lf 1035944474608189524)) (node (lf 62127843418185) (lf 3227973) (lf 98966516072476) (lf 139653279039588))) (node (node (node (lf 50031738724379) (lf 8855392030659290234956) (lf 50031738724379) (lf 50031738724379)) (lf 140202833862875) (lf 116558702215196) (lf 116559507521608)) (node (node (lf 132503030833321) (lf 7674728314962298044424) (lf 132503030833321) (lf 132503030833321)) (lf 15973834978) (lf 125351037042695) (lf 8634040091381441675308)) (node (node (lf 1753287) (lf 7969849220534656024624) (lf 1753287) (lf 1753287)) (lf 7986815065) (lf 131953610391664) (lf 1080992565509881962)) (node (lf 14698602707) (lf 3490139) (lf 1053942378832674844) (lf 139650459566138)))) (node (node (node (node (lf 4630683653) (lf 1144042960695672890) (lf 4630683653) (lf 4630683653)) (lf 9076798002144061472918) (lf 3408241) (lf 8043735265026314502172)) (node (node (lf 6375596055) (lf 8412697198885266473044) (lf 6375596055) (lf 6375596055)) (lf 15772475619) (lf 16107503728) (lf 100067639132204)) (node (node (lf 94905178124558541550665754) (lf 87963749056524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132507192090855) (lf 126458199326806) (lf 126456052482150)) (node (node (lf 57729259970569) (lf 8560262142076933308496) (lf 57729259970569) (lf 57729259970569)) (lf 3195139) (lf 1008923974476496982) (lf 1008918478931624012))) (node (node (node (lf 3288473613) (lf 139652204494920) (lf 3288473613) (lf 3288473613)) (lf 123159866687640) (lf 3416479) (lf 1144039660147474460)) (node (node (lf 15302295724) (lf 8486511197877514797142) (lf 15302295724) (lf 15302295724)) (lf 9076843046387410583718) (lf 14631207002) (lf 1008906383632629804)) (node (node (lf 140200551866551) (lf 999881586956779542) (lf 140200551866551) (lf 140200551866551)) (lf 1085498367650955440) (lf 131957099724906) (lf 17047126088)) (node (lf 42336231399437) (lf 3490077) (lf 954855490448949276) (lf 1080981570527821910))) (node (node (node (lf 12215058583) (lf 1035953265466703944) (lf 12215058583) (lf 12215058583)) (lf 6241869853) (lf 14630977626) (lf 117659959361622)) (node (node (lf 33538393350187) (lf 1144039664710877280) (lf 33538393350187) (lf 33538393350187)) (lf 132506789388457) (lf 12482838586) (lf 1026915279751938092)) (node (node (lf 55531042054213) (lf 1044953867785797658) (lf 55531042054213) (lf 55531042054213)) (lf 1728691) (lf 12215287960) (lf 1035945574119817302)) (node (lf 132506252353741) (lf 3490121) (lf 1008905283047260188) (lf 1080992565644099690))) (node (node (node (lf 1286173) (lf 8412697194487219961932) (lf 1286173) (lf 1286173)) (lf 139653010940122) (lf 126454307012636) (lf 126455112319048)) (node (node (lf 131953275011240) (lf 7969885227341442498568) (lf 131953275011240) (lf 131953275011240)) (lf 7584194667) (lf 16107044936) (lf 8412724198492798189612)) (node (node (lf 15436792007) (lf 8560172060188781084734) (lf 15436792007) (lf 15436792007)) (lf 1007675) (lf 112160387203144) (lf 1026922981836488762)) (node (lf 12544200349672429617172) (lf 3440993) (lf 8264979100320919928860) (lf 8265096210403906191418)))) (node (node (node (node (lf 581639) (lf 1008918473160097864) (lf 581639) (lf 581639)) (lf 5973401685) (lf 3391859) (lf 8634031075386093895708)) (node (node (lf 123705863938201) (lf 8486511196778003169364) (lf 123705863938201) (lf 123705863938201)) (lf 1603340847951945826) (lf 112161729380396) (lf 981883686356729900)) (node (node (lf 1556667) (lf 4966400012) (lf 1556667) (lf 1556667)) (lf 131957436268774) (lf 128657491050586) (lf 102266661568570)) (node (lf 57730333745161) (lf 3178761) (lf 1026943870544150624) (lf 963886880704348244))) (node (node (node (lf 1220629) (lf 1080981565829988424) (lf 1220629) (lf 1220629)) (lf 104576584825608357357961290) (lf 3539325) (lf 918828893258481708)) (node (node (lf 11879653543) (lf 8634103164865969160278) (lf 11879653543) (lf 11879653543)) (lf 62129454243941) (lf 15704948842) (lf 139650191949868)) (node (node (lf 516145) (lf 7674728322658879438870) (lf 516145) (lf 516145)) (lf 974899) (lf 85772108103708) (lf 1008918478797406284)) (node (lf 13960323268) (lf 3522861) (lf 810742501396021276) (lf 1080983769551077466))) (node (node (node (lf 119307280507029) (lf 1053968763756265544) (lf 119307280507029) (lf 119307280507029)) (lf 6241820749) (lf 16107372656) (lf 126456052383846)) (node (node (lf 1441965) (lf 8855491123045232099428) (lf 1441965) (lf 1441965)) (lf 131957033566376) (lf 131953878499386) (lf 8633995055385167888428)) (node (node (lf 97926681079912863791333380) (lf 8781695102167609573408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 974935) (lf 12215058504) (lf 1053962171652587610)) (node (lf 131956429430988) (lf 3391829) (lf 837769596718497820) (lf 954865381221662778))) (node (node (node (lf 18143888187405) (lf 8634103159368411021388) (lf 18143888187405) (lf 18143888187405)) (lf 12986944728738600517664) (lf 11544100908) (lf 981901278274338900)) (node (node (lf 12282405043) (lf 8191327221019652587528) (lf 12282405043) (lf 12282405043)) (lf 7584194661) (lf 123158993305676) (lf 8855464070661142249516)) (node (node (lf 40136939708425) (lf 7969885260326791331908) (lf 40136939708425) (lf 40136939708425)) (lf 893021) (lf 123155503644744) (lf 116560447045704)) (node (lf 117112082825364) (lf 3391845) (lf 954848888547246108) (lf 8855401027962940342330)))) (node (node (node (node (lf 1376393) (lf 1080976068271767624) (lf 1376393) (lf 1376393)) (lf 6510288981) (lf 3424633) (lf 8412697168098940895260)) (node (node (lf 2886000675) (lf 8634103163766457532500) (lf 2886000675) (lf 2886000675)) (lf 15369789637) (lf 131952938975276) (lf 1080962878159061036)) (node (node (lf 4094124077) (lf 81366679240724) (lf 4094124077) (lf 4094124077)) (lf 62129856913489) (lf 126458870415456) (lf 116560312827976)) (node (lf 58829174317131) (lf 3293453) (lf 139653278793828) (lf 1053958873251922004))) (node (node (node (lf 117110136316053) (lf 1035947767908483144) (lf 117110136316053) (lf 117110136316053)) (lf 14899962066) (lf 1376408) (lf 116560313516116)) (node (node (lf 15637749897) (lf 8855491115348650704982) (lf 15637749897) (lf 15637749897)) (lf 62129454243913) (lf 1491016) (lf 8486340038001930223660)) (node (node (lf 4765294659) (lf 855771894291628058) (lf 4765294659) (lf 4765294659)) (lf 811059) (lf 11275534408) (lf 139651668410444)) (node (lf 5302214727) (lf 3408193) (lf 8855211860285916020764) (lf 1080987068085960800))) (node (node (node (lf 119307817394325) (lf 8265096220299510841420) (lf 119307817394325) (lf 119307817394325)) (lf 53332690034775) (lf 12215091228) (lf 102265856262202)) (node (node (lf 7449468971) (lf 972885279906660420) (lf 7449468971) (lf 7449468971)) (lf 109412288176133265261609034) (lf 116553870278663) (lf 8855392013067104190508)) (node (node (lf 15302492357) (lf 1044942872669356074) (lf 15302492357) (lf 15302492357)) (lf 17114783927) (lf 123157517369440) (lf 1080987067951743072)) (node (lf 6107603027) (lf 3359063) (lf 963870386285101084) (lf 1026922976333332538))) (node (node (node (lf 10738704532) (lf 1144040762880344140) (lf 10738704532) (lf 10738704532)) (lf 1859683) (lf 1376328) (lf 1008926174573494362)) (node (node (lf 855784546461073558) (lf 972858889278226444) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315693613) (lf 17047322700) (lf 1144042959756148780)) (node (node (lf 57730333745223) (lf 8560226106682844512324) (lf 57730333745223) (lf 57730333745223)) (lf 17114718399) (lf 17046896712) (lf 125356540198984)) (node (lf 119311441748119) (lf 3539301) (lf 1026906483658915868) (lf 8412724206189379584058))))) (node (node (node (node (node (lf 286739) (lf 8634112156672061128762) (lf 286739) (lf 286739)) (lf 8191327264458147414166) (lf 3457387) (lf 8486421093999130017820)) (node (node (lf 4228112411) (lf 8855401042256591503444) (lf 4228112411) (lf 4228112411)) (lf 6913024035) (lf 15302197348) (lf 139653413142630)) (node (node (lf 34638576050203) (lf 2818785292) (lf 34638576050203) (lf 34638576050203)) (lf 62129856929839) (lf 126458065109076) (lf 119858982715482)) (node (node (lf 44535120437257) (lf 8560226107782356140102) (lf 44535120437257) (lf 44535120437257)) (lf 1974497) (lf 1035944472729141332) (lf 954875283403079756))) (node (node (node (lf 9887797121270329483268) (lf 1035944469373550664) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 123709622509721) (lf 3219847) (lf 1144037461124186140)) (node (node (lf 12081004712) (lf 1144046260975435860) (lf 12081004712) (lf 12081004712)) (lf 9076870068535266394310) (lf 13691682892) (lf 954863188104085548)) (node (node (lf 1564735) (lf 7969714097152671875092) (lf 1564735) (lf 1564735)) (lf 132507192074417) (lf 17047519332) (lf 126455917625416)) (node (lf 44535388921925) (lf 3277079) (lf 98967322066972) (lf 1026938374999277654))) (node (node (node (lf 1237015) (lf 1053965465221333064) (lf 1237015) (lf 1237015)) (lf 6510321755) (lf 1245256) (lf 12215189576)) (node (node (lf 10994520702001000833058) (lf 8634112174264247173210) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 132506789404901) (lf 15302312036) (lf 954857684640268332)) (node (node (lf 55531042021443) (lf 999903577189629978) (lf 55531042021443) (lf 55531042021443)) (lf 2023603) (lf 1026915283241828396) (lf 1080980470881976404)) (node (lf 62128917192781) (lf 3293509) (lf 918833290499686428) (lf 1053968768856572006))) (node (node (node (lf 50031738740763) (lf 1144030867275546700) (lf 50031738740763) (lf 50031738740763)) (lf 140202833862871) (lf 119857237147676) (lf 117659019165768)) (node (node (lf 11879678120) (lf 7969876220142187741192) (lf 11879678120) (lf 11879678120)) (lf 1949931) (lf 15301640264) (lf 8855401020266358947884)) (node (node (lf 1884359) (lf 8191327243009885143088) (lf 1884359) (lf 1884359)) (lf 206716105719896) (lf 17047142552) (lf 139653681676394)) (node (lf 119861130461395) (lf 3277151) (lf 139650191818780) (lf 7822338323837052616762)))) (node (node (node (node (lf 73735) (lf 954875276826345544) (lf 73735) (lf 73735)) (lf 9076798001593970114710) (lf 3457393) (lf 8265096193911231774748)) (node (node (lf 6375858207) (lf 8486484175180238897236) (lf 6375858207) (lf 6375858207)) (lf 128658297356515) (lf 2080936) (lf 837768498280611884)) (node (node (lf 94905178124558541550600218) (lf 87965896540172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140203907735787) (lf 123159932829786) (lf 128655075737706)) (node (node (lf 57730333810761) (lf 8781695132953935151192) (lf 57730333810761) (lf 57730333810761)) (lf 3260675) (lf 1035945572240769110) (lf 1026932877441138764))) (node (node (node (lf 5436219409) (lf 1008923970718318664) (lf 5436219409) (lf 5436219409)) (lf 123159866671256) (lf 3441021) (lf 8855473069064303984668)) (node (node (lf 1324083581831888902) (lf 8634085150467459645526) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 9076870068535266164902) (lf 15033860192) (lf 1026920782142144556)) (node (node (lf 12819316918) (lf 792716001010860054) (lf 12819316918) (lf 12819316918)) (lf 1007735) (lf 17047568490) (lf 954875283268862028)) (node (lf 44535388872717) (lf 3260711) (lf 981877088213221404) (lf 139652339515478))) (node (node (node (lf 14362542231) (lf 1053967664244621384) (lf 14362542231) (lf 14362542231)) (lf 6510321749) (lf 15033630816) (lf 119858982617178)) (node (node (lf 26941055131661) (lf 1144040764222521440) (lf 26941055131661) (lf 26941055131661)) (lf 131957033582820) (lf 119859250413626) (lf 1053936877918814252)) (node (node (lf 55531042086981) (lf 7969786161343779700768) (lf 55531042086981) (lf 55531042086981)) (lf 135255098540210) (lf 12080840776) (lf 1080981570393604182)) (node (lf 131956429430988) (lf 3244363) (lf 1035926880811532316) (lf 139653681692778))) (node (node (node (lf 18143888236565) (lf 8486484170782192386124) (lf 18143888236565) (lf 18143888236565)) (lf 139653010940118) (lf 128653330300956) (lf 128654135607368)) (node (node (lf 1466419) (lf 8560181037701221892104) (lf 1466419) (lf 1466419)) (lf 7315742821) (lf 2080840) (lf 8855446056262632734764)) (node (node (lf 44535120453701) (lf 8191327250706466537534) (lf 44535120453701) (lf 44535120453701)) (lf 1007725) (lf 116558433779784) (lf 1053944579600760890)) (node (lf 119311307415701) (lf 3490145) (lf 8412553052910864777244) (lf 8634031091878768312378)))) (node (node (node (node (lf 1188959098322862084) (lf 1026932871938015304) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 6510288983) (lf 3252619) (lf 8855392004271011168284)) (node (node (lf 15033704604) (lf 8634085149367948017748) (lf 15033704604) (lf 15033704604)) (lf 1603340847750594628) (lf 119858310889516) (lf 1008905284121002028)) (node (node (lf 1532082) (lf 999917870841004044) (lf 1532082) (lf 1532082)) (lf 139654084813034) (lf 131956025983066) (lf 1035930180957028410)) (node (lf 99135754527527676485877828) (lf 3227913) (lf 139653010358368) (lf 1008922876978135124))) (node (node (node (lf 46731190509573) (lf 139652338729032) (lf 46731190509573) (lf 46731190509573)) (lf 104576584825608357357961242) (lf 3383707) (lf 139649520828460)) (node (node (lf 11342766217) (lf 8855464093750886432854) (lf 11342766217) (lf 11342766217)) (lf 7047274597) (lf 16107602032) (lf 7527109346167288709164)) (node (node (lf 516129) (lf 936831191234461718) (lf 516129) (lf 516129)) (lf 1007715) (lf 954848893110747164) (lf 1035940076561678412)) (node (lf 1704141) (lf 3359035) (lf 819749700650762268) (lf 1026943872557416544))) (node (node (node (lf 119307817394327) (lf 1080990361923141704) (lf 119307817394327) (lf 119307817394327)) (lf 6241820701) (lf 11275567132) (lf 128655075639402)) (node (node (lf 3288719403) (lf 1144042963514245220) (lf 3288719403) (lf 3288719403)) (lf 1925227) (lf 17047175226) (lf 8855355984270085161004)) (node (node (lf 125908377247941) (lf 8560172046994641551398) (lf 125908377247941) (lf 125908377247941)) (lf 7986798679) (lf 112162401091660) (lf 1080983769416859738)) (node (lf 16107962577) (lf 3424597) (lf 100066027700252) (lf 963872580610621498))) (node (node (node (lf 85837127663781805736280076) (lf 8855464088253328293964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12986944727638820388896) (lf 1474728) (lf 1008922876038611028)) (node (node (lf 12550840499) (lf 8560262102494514708488) (lf 12550840499) (lf 12550840499)) (lf 7584194637) (lf 125358016593996) (lf 1144039661221216300)) (node (node (lf 48933703852103) (lf 8560181070686570725444) (lf 48933703852103) (lf 48933703852103)) (lf 761917) (lf 125354526933064) (lf 117659958689864)) (node (lf 118761551593620) (lf 3424613) (lf 963856087936204828) (lf 8265123232001670463546)))) (node (node (node (node (lf 11275534473) (lf 963886874261880904) (lf 11275534473) (lf 11275534473)) (lf 5973385289) (lf 3449251) (lf 8412724189696705167388)) (node (node (lf 12148121769) (lf 8855464092651374805076) (lf 12148121769) (lf 12148121769)) (lf 15638241477) (lf 17047060524) (lf 139650057732140)) (node (node (lf 4094124061) (lf 81368826724372) (lf 4094124061) (lf 4094124061)) (lf 62129856716849) (lf 17047486560) (lf 117659824472136)) (node (lf 58829979623499) (lf 3162383) (lf 1053968766843306086) (lf 1080980471016194132))) (node (node (node (lf 117110136348821) (lf 1053962166686400584) (lf 117110136348821) (lf 117110136348821)) (lf 14899962066) (lf 11543969836) (lf 117659825143894)) (node (node (lf 1044931881915957384) (lf 1144046261109653590) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 7047274569) (lf 13691699276) (lf 8633913990591875072044)) (node (node (lf 5033730115) (lf 87965896540186) (lf 5033730115) (lf 5033730115)) (lf 679987) (lf 17047027864) (lf 963886880570130516)) (node (lf 6375989323) (lf 3522881) (lf 1144008873821437980) (lf 1035953270835429476))) (node (node (node (lf 720660063086346376) (lf 8412670172889455689804) (lf 720660063086346376) (lf 720660063086346376)) (lf 53332690034767) (lf 102265050841116) (lf 1053944578661236794)) (node (node (lf 1450033) (lf 1044953869060997208) (lf 1450033) (lf 1450033)) (lf 109412288176133265261609002) (lf 14227767368) (lf 1144030865128063020)) (node (node (lf 15302557893) (lf 972886377069330474) (lf 15302557893) (lf 15302557893)) (lf 16577781975) (lf 125356540624996) (lf 139653279023204)) (node (lf 6107619411) (lf 3359067) (lf 981884784794615836) (lf 1035930175722291258))) (node (node (node (lf 1310877) (lf 8855491109851092566092) (lf 1310877) (lf 1310877)) (lf 6913040483) (lf 13691584588) (lf 1026943871617892448)) (node (node (lf 1107989974220161190) (lf 882787994900283404) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7315497005) (lf 117661971955796) (lf 12215287880)) (node (node (lf 48933166964745) (lf 8560262135479863541828) (lf 48933166964745) (lf 48933166964745)) (lf 140203773386943) (lf 963886878691082324) (lf 126456051843144)) (node (lf 122610110881943) (lf 3457383) (lf 1080949679992668188) (lf 8486529196882861523002))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8855473085556978401338) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 9076798002144061571222) (lf 3285391) (lf 8633995046589074866204)) (node (node (lf 6375596059) (lf 1144031967324061780) (lf 6375596059) (lf 6375596059)) (lf 15504023779) (lf 15436415078) (lf 139653681578090)) (node (node (lf 32439015923739) (lf 4966268940) (lf 32439015923739) (lf 32439015923739)) (lf 62129856897103) (lf 131955623329876) (lf 123157517598816)) (node (node (lf 57730333745221) (lf 8560262136579375169606) (lf 57730333745221) (lf 57730333745221)) (lf 17047617760) (lf 1053958871238656084) (lf 963882482657837132))) (node (node (node (lf 9961593105864873607174) (lf 1053958868151468104) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 123709622493337) (lf 3375485) (lf 8486529180390187106332)) (node (node (lf 15302230184) (lf 8265123247394833252438) (lf 15302230184) (lf 15302230184)) (lf 9076870068535266394278) (lf 14228553812) (lf 963870387358842924)) (node (node (lf 4228341807) (lf 8560262109091584475156) (lf 4228341807) (lf 4228341807)) (lf 16175194321) (lf 131956831289446) (lf 128654940913736)) (node (lf 44535388921869) (lf 3277083) (lf 100066833694748) (lf 1035945574254035030))) (node (node (node (lf 1252017190627065862) (lf 1080987063388209224) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 6241869909) (lf 13691453516) (lf 112162401222732)) (node (node (lf 10994736874783114616866) (lf 8486529217773582450784) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128108608659625) (lf 16107618416) (lf 981879282807144492)) (node (node (lf 46734412161093) (lf 1044942872669356058) (lf 46734412161093) (lf 46734412161093)) (lf 1859795) (lf 1080958478770372652) (lf 139652205281364)) (node (lf 62127843418129) (lf 3293511) (lf 954862087518715932) (lf 1080990366620844134))) (node (node (node (lf 50031738707987) (lf 8412679180088710447180) (lf 50031738707987) (lf 50031738707987)) (lf 140202699612375) (lf 123155772080156) (lf 119858042454088)) (node (node (lf 16107577516) (lf 8560172030501967134728) (lf 16107577516) (lf 16107577516)) (lf 1925346) (lf 15435874376) (lf 8412697176895033917484)) (node (node (lf 15436792007) (lf 8560262124484747264048) (lf 15436792007) (lf 15436792007)) (lf 1007723) (lf 102264782520378) (lf 102266795786298)) (node (lf 12544200349672429731908) (lf 3318163) (lf 837755297430192156) (lf 8633995063081749282874)))) (node (node (node (node (lf 188423) (lf 963882476215304264) (lf 188423) (lf 188423)) (lf 1777753) (lf 3482023) (lf 8412670146501176623132)) (node (node (lf 1318945) (lf 1144034166347350100) (lf 1318945) (lf 1318945)) (lf 1876069) (lf 12081004588) (lf 918833291573428268)) (node (node (lf 94905178115550791936065562) (lf 972865486348091404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 140203907735783) (lf 125358956118106) (lf 131953610621040)) (node (lf 48933703852041) (lf 3482023) (lf 139652339269718) (lf 1035940076695896140))) (node (node (node (lf 1812111379) (lf 1026938369496236104) (lf 1812111379) (lf 1812111379)) (lf 1794139) (lf 3473789) (lf 1144040759659118620)) (node (node (lf 127005875314855) (lf 8855446079352376918102) (lf 127005875314855) (lf 127005875314855)) (lf 9076870067985174806694) (lf 15302295652) (lf 1053942379906416684)) (node (node (lf 17047216314) (lf 8191210135125922136086) (lf 17047216314) (lf 17047216314)) (lf 974947) (lf 774704908015599644) (lf 963882482523619404)) (node (lf 100344827939109294114947140) (lf 3309867) (lf 1008898685977493532) (lf 1008926175513018458))) (node (node (node (lf 14362787991) (lf 1080989262411497544) (lf 14362787991) (lf 14362787991)) (lf 6510321741) (lf 15302066276) (lf 123157517500512)) (node (node (lf 11068532865974057410602) (lf 8634112179761805312100) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 1080992019110461608) (lf 125356808634426) (lf 1080958476085690412)) (node (node (lf 55530505150469) (lf 7969849211738563002400) (lf 55530505150469) (lf 55530505150469)) (lf 2023543) (lf 17047126168) (lf 139652339499094)) (node (lf 15034097868) (lf 3440973) (lf 1080962877085319196) (lf 139654084345968))) (node (node (node (lf 18143888236557) (lf 1144034165810479180) (lf 18143888236557) (lf 18143888236557)) (lf 53332689952801) (lf 131951865233436) (lf 131952670539848)) (node (node (lf 3959840803) (lf 7969930263337716285448) (lf 3959840803) (lf 3959840803)) (lf 7315742797) (lf 116561923440716) (lf 8486529189186280128556)) (node (node (lf 48933166964805) (lf 8560262132181328658494) (lf 48933166964805) (lf 48933166964805)) (lf 1007709) (lf 117657945423944) (lf 139650460467258)) (node (lf 118761551708356) (lf 3514795) (lf 8633913981795782049820) (lf 8265105217603160948794)))) (node (node (node (node (lf 11275534473) (lf 1035940071326974024) (lf 11275534473) (lf 11275534473)) (lf 5973401673) (lf 3375481) (lf 1144030864054321180)) (node (node (lf 15033704600) (lf 8855446078252865290324) (lf 15033704600) (lf 15033704600)) (lf 1603340847951945796) (lf 125355869110316) (lf 1035926881885274156)) (node (node (lf 12752216242) (lf 1044953867785797644) (lf 12752216242) (lf 12752216242)) (lf 139654084813030) (lf 17047437402) (lf 1080966177230815290)) (node (lf 99135754527527676485861384) (lf 3244301) (lf 1035953268822163556) (lf 1026937275487649876))) (node (node (node (lf 99516339658901) (lf 1008926169741606984) (lf 99516339658901) (lf 99516339658901)) (lf 104576584825608357357895706) (lf 1490951) (lf 12215287976)) (node (node (lf 15637749927) (lf 8634112172065223917654) (lf 15637749927) (lf 15637749927)) (lf 57731273498697) (lf 2080948) (lf 7822257251347178405932)) (node (node (lf 401441) (lf 8191327228716233981974) (lf 401441) (lf 401441)) (lf 1007699) (lf 1053928084913078300) (lf 1053954475071193164)) (node (lf 1679556) (lf 3391803) (lf 8412490002516081475612) (lf 1035951071812173920))) (node (node (node (lf 119307280507017) (lf 1080992560946430024) (lf 119307280507017) (lf 119307280507017)) (lf 6241755165) (lf 94568469331996) (lf 131953610522736)) (node (node (lf 4228259887) (lf 127551604064268) (lf 4228259887) (lf 4228259887)) (lf 61030211084331) (lf 112155286896647) (lf 8412670155297269645356)) (node (node (lf 125358554316997) (lf 855780690384781354) (lf 125358554316997) (lf 125358554316997)) (lf 17114783975) (lf 116560447602772) (lf 139652607934554)) (node (lf 1728595) (lf 3473749) (lf 918834390011314204) (lf 981886979388538938))) (node (node (node (lf 85837127663780156267462668) (lf 1144039663368699980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 15101206689) (lf 1491112) (lf 1008923975550238806)) (node (node (lf 12550856883) (lf 81366679191564) (lf 12550856883) (lf 12550856883)) (lf 7584194605) (lf 128656551526476) (lf 8855473077860397006892)) (node (node (lf 57729796874311) (lf 1044942872669405252) (lf 57729796874311) (lf 57729796874311)) (lf 1711434935858593852) (lf 128653061865544) (lf 119858981978184)) (node (lf 103367511432038939215151126) (lf 3457381) (lf 981870486714122268) (lf 8412697184591615311930)))) (node (node (node (node (lf 42334217707533) (lf 981901273039798344) (lf 42334217707533) (lf 42334217707533)) (lf 6510288969) (lf 3473785) (lf 8486511165991677591580)) (node (node (lf 15369347241) (lf 1144039663905570900) (lf 15369347241) (lf 15369347241)) (lf 127558718603460) (lf 1491124) (lf 837769597792239660)) (node (node (lf 499757) (lf 972858889278275604) (lf 499757) (lf 499757)) (lf 13577312605488510992464) (lf 126459138850916) (lf 119858847760456)) (node (lf 58829979639883) (lf 3211535) (lf 139653413011558) (lf 139652205297748))) (node (node (node (lf 98966516727957) (lf 1080983764853276744) (lf 98966516727957) (lf 98966516727957)) (lf 1818843) (lf 1474712) (lf 126455918166118)) (node (node (lf 58827831877675) (lf 8486511200076538052698) (lf 58827831877675) (lf 58827831877675)) (lf 7584161893) (lf 14228570196) (lf 8855274919476792344620)) (node (node (lf 5033746499) (lf 972865486348091418) (lf 5033746499) (lf 5033746499)) (lf 13651140118577370775602) (lf 100067102097452) (lf 981901279079645268)) (node (lf 1712209) (lf 3547567) (lf 100067639001116) (lf 1053967669344944228))) (node (node (node (lf 972865490711134344) (lf 8486457149184428113996) (lf 972865490711134344) (lf 972865490711134344)) (lf 12913153249393488019486) (lf 10469572636) (lf 139650460352570)) (node (node (lf 7583703085) (lf 720650709317664776) (lf 7583703085) (lf 7583703085)) (lf 109412288167125515646877738) (lf 14630469704) (lf 8265105209906579554348)) (node (node (lf 56630687899719) (lf 999917870841004074) (lf 56630687899719) (lf 56630687899719)) (lf 16577781943) (lf 126456052252774) (lf 1053968768722354278)) (node (lf 14430150867) (lf 3391835) (lf 1008906382558887964) (lf 1053944574500208698))) (node (node (node (lf 1286292) (lf 8265105231896812109908) (lf 1286292) (lf 1286292)) (lf 7181475939) (lf 14228455508) (lf 1035953269895905380)) (node (node (lf 1107989974220161174) (lf 82468338319372) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1957999) (lf 119860995244116) (lf 112162401321036)) (node (node (lf 57729259986953) (lf 8560289157077627813956) (lf 57729259986953) (lf 57729259986953)) (lf 1148553160883421374) (lf 981901277200597076) (lf 128655075131464)) (node (lf 119311441649815) (lf 3359083) (lf 7822338307344378200092) (lf 8634103149472806371386))))))
set_option maxRecDepth 524288 in
private def p15147 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5fc4c542ad86c2271a154c247097108d611a818f0322261a11ac983032626120cbc17111c5035613f82ed052503360cb83cb0841031613e829080d30ab41a082a880470bcc48c40059366079a001c3970799000608280cd000601a400080050189000e1d483a7075e0e6411a80030045031606a80c493a30e34202823687c310141f049c588320fcc148494186a20d9249dc1df06c20d32490c2f9124124e60a5893384fe0a42490c14905820a42480c301050208da47ec22712450b761b384d5061a13420fbc3db03ed06ae17782dc834f069c48081a511f9069e0d381ab1265147628b825b0a39246e12c823e9233267c13949038786237a47bc3d903cd015e17e805691bf05740db449985f20bbc24b83c3093113de12b824b09e113d6110842e890f121415a84868397072c0da44c384fe0a4a260c0bf072512fe131823e87270e4c25f806f00e2248225fc39311ee01b4485405785e20bec02b44b983b607a216ec27f017e067416e445b83c20902006c009001910de1c6838f063d1036206838c88230e341fb82908727241449c80731235090e20282da837b0dac08d89c482530bac17a82f300af13dc1e184f480ab078c1338242809f123c17884b28097012c29582f70931012e17582f1093500d64e884b90096013c208822500aa1304096803508b6130c0318091127500d6260804b0822015402b8053009e088c11281fd13a212e4261845b086e12fc0318091024e04a448c8903127a250446f8035037a00a41c944c1809e03642604411809e0364260804f082210bc4e884b9093e025422d89d500c6247c49f8073121127661ec81e893af07540da44118822130c24fc383099110460258411009e03644e884b9093e00ec22d84bf0982018c10d8091127d275625f821b0985274e049807c93a301f4208807e939f0e440f449bb93760e22495c92b03cd27361b2841913970fcc1df83350525243e038890e939302cc05849c78092077c0b28208938b0bc405f8413076a04224dbc2c1057e21524d3c2f31289269615c82bd056a213a4d1c2210737077c4db429584fe0a52062c0cd00460e6c062499f87da106a4c7c35f0699251613e8292877300dc07c410d86ee0ee4086440387de100a497c38d071e0c8a495c3d9083524a61228272924707840f8490d81ea045247cc3d307e60a4419c81e6886b07840f9420d86c20832219c0f307d110c61c6840505b910be0ef81f087d30d8402480fe85130a24170427187d209c2216c3610092088c103442b82820a420dcc21b03d2079c0198141010206e404781bf04e910a60f0823a8117091c045440188020d92213c0f5022110961f8840280eb024403a408d84fe0b72045c1db047102261ac837e810f0224041808681130224494808b128902260448085011a24aa043c087010a24ba211c1e3047510760f18261047510560ef81ee861b0c34172440f81ee0452204c317062a0ef614582e6875b041c1d043a5877a0dda1bdc37b025d004600883a507590e8e00683a30759101e20d83ed04e1040e026836101f903ee07d834502050b7e15889a6802b063c4d2400d801a005216ec36705bd0b6e1b382dc846f0d9c16d423386d208da0b0c3690465004e009816082130dac084423986d208e2087c36b021d04361b5810c82170dac08543f5823e263a1f7c41d07e90efe21584148137108c04d43bd877e0ef21dcc3bf07710ece1df83b287db0fbc1f643e387de0f8a1ecc3ef07b10f2e1f783ca87570fbc1d54405881e10121fec40f07f90f4620783d08793103c1e443f7881e0fda1ffc43507fd0f9e1f3840887cb101c1f2437788660dda20dc43106ed105621483768827109c1bb438d885e0dda1c4c42d06ed001e1c6800681370e2400340118022026a1d6c031001e0eb20eec36903b91046028804a8763103c1d843c385120b9a1cfc39f00de01b447c439f921a01c4491438b84d609b406cc1e30481026e06c809a804b0024012433f8856104c19f4027800e009c1cf838a875f0f9c1d74397882a0f0a1cac395072d08d608280c483bb09140ee825b04690ede21583b687370ebc1f3839a88030ddc20c842b08510e461c883d887bf10ac1ef43f1883a106a1e9c42b07a50e5620a8394876b10d41da43a1867e0ddc4cf8410873b0cfc20083f0808f009c1d089a3008d0e4e00a8027073a0e4a1d3c407074d0eb60418046873f10941cf43a5874a101c1d643a38746108c1c94401886a1042056c42b0801026e04d80ac873b108c1ce440d86420e3e1c7840c836306fc0d84391872210824e1c049020127061a882bd06c926fe01b89bd81e603e24ddc3d503d126e601b89b4936f00f40f849b581ea03e24d9c27107a610ac1f449b183be088c01c81f0935f03d401d80f887ab10741ea43dd886a0f721edc43507b526b61b282711357106c20e83ea842308444d4c1d903cd269e4d388ef02ee23aa4d3c9a511e205ec47449a5831a05d4476405980b200624d1c4070749268614b820b86ee0fd420e842c840b082c1a18204933f10d4213499d88320fce21583f293370d2c1a180af020126661b48249033a08e2457c999112e084c4574999842a086c442499785ee037c1914995848a0da412d81dd0465264e4c98775043e1e8a4c9c215042e1de24c8c64f042a192a4c7c0df05ee033a0cac15f0329) (q (ReplayFast.packedGroup 6 0x296e4868a5990fa1c0252bc365133a130a528c2470f5d29061f984c2946303d41dc887d0aad285e0a6814b103527960a6814b10250ea6024899b142d0c860e283a8819709fc19080cb13ca0b6a378c6f105d60bc417686f2945f05040d842db84fe0b6a510c3fb0985082e1b3820b12650fee1d983fa84870e3413f824294230f8411b4219843228c2439ca1110e5284e0a68a2e90b3093420d83d908020cc442c41c1921a0702444c3d910b121a61ea885990b207a2206c0df0819216e01989bc90b300cc07c473781be0c8234ac08f00f907060e08391822a0d2c120421186a60e441084691828e08421ebc1e305550f0643e87068137026c1e0815284e321a442c41c18d2209c420783d70d261a543828a570d321bfc37e81db028e0704515819d14b51a56138840f0e010f5e34c86930e66290439087410d2a1d420e0c1470382079c0d783d107ad1a6650987370d311a560a386951455216642d824f048a216242dc85b049222224e3c3311255263e143898e90ff203412788208eb3086c10e85728e4f0d443cc46d39132087c41546938d26086c51046938e4208743a04691822608d61c089d68227103c08941318262086c11a4131826221fc10b88208263084c10e882c80d3058c03441138262044a1e7c3510f9109c653089c70d26055422d8a5d0702050436983cf132a09c4369887d14c61c9c34843cf8ea21d24399875914821d6c3908a59033a0d4c10b81c3079e06ba393c7270586294252ec40f0e21271e4d88a52932b087c3b1c2150e3909c652b874d0e721d543b18729033a0704138469394c2297443e89c71362152a348ca570ea60d94200841914b60f7c3488693132a067408f868e8d27047c3494691823e1a42532c28106020b6a3a9c36906ce1d4a531c3530e05298607a8a5f807a03e2528ca570e321c74528871e94bb271c0ef89b103e600f42a74a5b823e1a62393c76305861c9a52cc72105861d6a4e3ca590456271c0f74a598072271c0f9473785fa1cda52bc24f048a1cc252ac215043e15ba529c09700f9162e2b982170b1529460e2819d04e1293e12782450f1129361a987a29497104c1ee899884e3096c13889948da71b4c17782f105d61b52524c2f105d61ac2523c35f015e0a1c16382a68557058c1554a458f5e09243c54a2b86d228aa43ec0f70df304ac08846d38da621f417e86f88da70bd417b86d291a7234c15f82c31099234e46982c110ad1bc652282f705e61bc2522c8d305f61be2521c20f1245290639982490ea128fe01c854e947b264c2004695823e1a5251dc7b5048a1ec251cc99d06c90e6601c839882f706340c3817b12e101d60108074946f0a1c162829e86bb0d741a64625946e21c412b8624946f093c1288608946b28d439982570b9528d612782510b89223e446824910bd1836447824910c9182e305824504961832305c88904a2182a08bc0f7022d28ce17d83be9463052c517c8f7126524e60a5893911ef23dc1fc45b38242047c2d9461984aa18621f3c24704a621aa1e3c3e7078d28b60a6814b10311866123824d0c3121be123825310dd28ae0ed892a9453053447c49b3815e26ca434c24704a609344344a2784361ed20f5c1eb07f1289612685de9447107c1fe82a29443087c38d4a1f81ee28761af8100943709343834a1983c6285e1b08049040d2856160893894230bb45084a1385e20bbc34749b386be26ca439c87305f60be436948738de20bf44394a1185e20bbc36846018e8209442e345ff8c0228442ff824f0c192846128825710b51806129824d04aa1802507ca0f0b8e095c3964a0f84a609542e24a0d81ee1c02505c2b5128107ae1ec81ea9063084c10e883094130d9c13f82ed13a3082c149490186ce09fc17689d0884b240421289f8940f0afc16087288a6f024429b49ab84e626ac1b24a0582321c4a456c21f042e22b2138c3df04e1280e10e872a811b0bb40464a01825628020dcc41908420f4c1f681b894030d6c1bf49ff87b20fe24fec35f01f9173609085cc9093086c10e884893f7086c10e884493f30ae44a049f78436087442349f585860d924f9c141053d207607b870c88230afc19042b384fa0acc1798410863f02b4205831e846b085410f881c802b08d400a49f1829623e420c43a5874a04e24f7c15f054527b61b283530e9d277617589dc93d7052c10845cf8242173a4f4c1210b7d174609085d088630d9c21849e781220ea24f2c4030525278e09085c293c310641b249df8242171a4eec1c9125d276e1b382ed04fe10c22e0c1210232170206bc3670ec9000606b8000855b088c156429585da0a521cbc1bf072d065e0bf819692730bb449c49b7856a26da480c2eb1201269e15989a6804b00a4012449985fa126216ec36b05b9271e1a58114879f0d941f883ce936703dc07e493f85e60a42487c2bf05721ff214ac14d052915fe2bf890f05ea0bcc439490f8afe234c17c887c8aff0bac17782ed10e901b6036890f127d14d62bf824b0a690e5e0bc83a685bf0d7c14382a4846b08d416f4015846a23c400a88f4846b0e5c11a499f858619a2484c9a5109512e6126821b13990f3617c82908797091c0ed81e68753267c13a406d80e601b448443a7874e06140c58984874f25c40c8897487330a7c1a381f2832f05dc0cb439187220d921cbc17d02f2) (ReplayFast.packedGroup 6 0x13cc12284f081c70924127850c8153038c054461980ae126430c49ad812e0e144d649b3889e0afc22949ad88a60b0c22244ff921a110a1d2c11907490a7e14f84ff049213ba273c2c1056a139a4cec48b058611ea4ccc0d912db013407f496588b6258e03e804081c7038c05543a7833a0bbc5088160800b09340da81b7037e0504002417f856205fc1d340e981d2034a26ac4d5017e14b2289c4cd017e144a4afc25113cd134e24d852b017e134a3fac2c106a6199651c80468bd70b0448f45e984a20934307441188221fd412885e88823092c12285ea872b0bcc2084025872a00921cec39d0521082e176820a8b2b0874332405b80b616524a7c28b12670c4417143fb817e03541fd83f4924b040449d804c91f304ac4d940cf8236033a3afc8f913c11c560aa81ee8b370d5c18882a685770aec2cd46978d2e1c5405f875e8413077c0d0c3610092082209ec35304b626b2001c13d0342000c0a9442d83be10b248fca15043a28e2437c28b10dd1d761a1875c91f705241e6468384aa0efa33fc2bf041506ee47d891f00de249209fc13f0d020ae433f413f856a0afc3414013827e06ec009492985ee0bcc365487186a61dd234ac04900bd1a3e12d8928861f0c3c15246198c321a3a319c2511231186631980a10c31040e07981028d230afc179866b939a0cbc19689d08c331b4416086c28c1700f44de4589857e052c10e8297133a27d22a7c28b054d147608e83be863f0c7c11b43a38cd619b4180866e801300a400483a283bb018c0ee439982e625ea194c945133a2502089c14102250b6e4e7836484e70bb434a426b85da0b6a0f8c6190c15011e1768932801f003c023415984920e22089c3f3052d02f61298690810f089c0f8405985721622021c09104a209ca015c87101420e142a7815910e20b2c0158155073100ae0ac811310e20b2c0da826d04d604bc035804300fe01f4194805100b202f4043869304d604bc015851d0e2202bc10284a882b321c404f838502b1253614381cf86be02bc15541599112073c0ac8a368b1f163c4b18137129d073e1c281ce853f091c12984f0839f21c416583c3053e073a015c91512be25944a4896d000300ac000429f8786008c43882cb02b20a7c38848bd848e28aa45cc44d043e111214fc29f01660caa44cc349068203fa43fc87f049a094c409488980fe00e4529432b86920d0430641cf839e0caa441c0f703d5161e1a9858690e3190432c89bf0a79033e05f80ce8d1b0464346480b86d60d9c405486f86160b8a3d9c7b31132094c438426d81b209b411f43d786860f5a424c0bf02111b0608c86c0840308043ec821d0fd5080610d820090630d2c07c481d809a0402081c0b103d503ee08180fa8b1729542c54201843e1f4a0fdc20103f60d32195c31906551eee2b6821b0ae51ece126824f10c91b4e42486d2840b01240b282048ecb012407d475d869603f213cc09304f116461e783648b1f04cc09a894c80b7164412d858e808701fc021807d00b601fa306c12f01f9162617a84008b0f0d4445c457b90de18321c8c40f0722298401182630a950e462bd81150722280c38045438a8608742a0457b81ea04541c883b90af515de2c3821d0aed15ee2c4821d0af515f610e857c8df320c4413821711051bd60a5820a822b008c1c281148d5309fc490469d86a622f2131c039012601ea08ac69d0de2098c08a83910eca281c13f8a3f085e07d44f6814113891a76011811504c6089c34e887d0a9d1a7608a8023044e098c2a5469584fe08da131ca61022908f616082bf0cdd045608a80f501ee1c3401183850d52045407b80f5047a0e4434e8263048e1c1211ec1150696008c07b823d0d29098e17682630e1d1aa608a80f51419098e08f82bf0416052c395423d84c608f22cdc30113dd0f860a683e0884f0fdc4d343e1829620421c8c383004507061f089988047109c011839103821d744df859a8d170bc437a442783820e443e18023804607041c880f701ea1c22011c6f9072207043848a5f00450e4608a80f5072203dc38343918722045407a881c87230e4408a86a9136203dc07a854a8723045407b80f50d160e4408a80f701ea1c144ca84268d53008c089469581ea1c42261c3670492292a25cc749042e1c82213c71114c60bb4122836914d107de0fb841687830bb452b41eb86c2270a08bc14d03d60a52011c1c10046243443e87088047008c1e08023022e21f435541179462296c0118117084d022617d8088822f04ac02a87b90256045c1c087ba822f047c15f8a511411022615f8a2107e9008e52d8a310972008c04481170d150226095868a804728c452d84b9098601543a981170436093408f870d07021c3c15f86950196008c17f8088898728c452d84b900aa04ac382821b05f6093408f8a2b02961bf2044c259011112e621384b9098604ac1c086b0898704ac02a82f3057e1abc10d80f5049a1aa40ed84c311120fe225cc12b09721ecc42cc3810f951ece25c82fb0256086c07a824d00aa0d9c08f83890f66076c43447b387021eca25cc2fb043603d415f811f10b20cb425c40cb85f6032c5044a3194622962065c0cb1482102a52dc87d121a1c1c0e08a5d121a296c43e821b049a1c3443e83670d1621f45318a69823e100415f8a6787021c3a52ec3810de11b6617d82ed0db1))) (q (q (ReplayFast.packedGroup 6 0x10ee21d84d10312060447444d192e2063c470443b887625ca24ec27d056a084c24e43a586d60e92267c24f029a086c3af41a5843606921cfc03b073d13161c4840107de0cbc49041a583b6106c45e83e3034a0582261c24d138e11620d5c24f035513060a081b6897f09f4142809a897b0d4425dc2b505f6100224ec49d135112de2008365066a27120fbc1f706c912d61298a288957059c4c3449d93fe0a4221dc43b1305125617382e5068e0de411d448f86b62072246c48d042e15f2246c56d042615ba11bc0b1020107060ce81c1046d122e092837e890f099c50c4483842a295a23fc1410fe911f650b88290292218a239c2ed0de911c61b389dc880f069c49841a986d614720d2c1a50352101a1c9c0bf072511be1c4833505210b0e10b815f1446270212fc25f05860b0415e88d088c30c2c1608a3888bb0bcc2c4445984361002121c2ed0485115e22b87af06a222fc1a988a70cf602bc3a884550899115e1c1851688ab03cc0f54441870620da1a5c343069603fa21dc173030a23aa218c3810055077e0ef8714873f088c217439385d629921aec213068307640a6825303cd0c2e1608296852b047c519426f86920d0407e425f936e24220bcc26f04bd05ce0b988e502f225e20b9c16d02e623ba11fc367047d09b63dd8759043e1602135c041137908fe1b4836b0ff108be090895e83370c2c2a74163849a09442d5412d824204642f3410d86d61f8a068c17902da239a03cc1831305003e12a825710bd0016002800f07021232035c2ef098500160078381000a028425b406983be0d7201ec12f0ec9007e117890704921182002c01f058211ec002801f006b0b04251400580d6243401a801f0582003c0028369056210ec248891d099621bc17d811b09d2104c05f83ff04d60bfc25d80f3015e0d7c4e18068806b007c160847b013a128a018c03d00fd007e2578485001e01ac002801f098a2434267809d092e046c1b480f3137e11a412580630a4a0c341ad852101fa0bc405f81250219007e26280af0875003e11f83c3001e14ac16184e8801f007c018849b023e13ac00785070786007c025800505620af410e8527117a0a1c4f94031800a003c1618079003e00d41e1804b06d2037c08f84f3071a00c41d880ce80f3091c26e40358586124200fc01f013e11ea00fc2c3013e122a007c4f302aa24340074005800a116c1c9800508b6058a002c079121a01ac002801f006a028c04e847d090e21bc073843101a2048408c808308b9039e04184ee81a3121c43782dd07120fbc242847f052a122201ac06b00f2020c1528034810700dc03f40358106034401a8465097e11c2068c495097e127201ac01f010613bc002861900f2243416e838d076200d407384bf09f6008426a80d081cf007c2778079121a0b741c683b1000a13c4010851301a1020e00f800500f2243404a8035070209b4278849508ca144c28680210122242a01ac3c30a51007e0028079121a08fc007c0a301ce0e7c0968035098e0b0c00f80310922037c00784bc80632434265401f878613a2007c0bf12b2250c496891112ae066c0418031003e049c007439f8146039c1cf80a109150e7e03589bf05860e7c22080df08aa02fc22b89110042117a22bc0a108f9115648680a108f1110605180a108e50e7e1e180a109110a9648680d98242117408d8456800b00141cf80d913ad001600282a507250366120834705ce0362152c00502c701e4050848281b309041a3834301b20ac425f8163062a0a9427682bd0586149a21dc4e709ca0af428f40a98152034a218c2f905de1482190c24f06410c3e1b5836709a108fe11f82c10586148a11fc4eb057e1392002c23f04b209040f181d708b60ac40e5826d02c604c41878431057a137400284e0861f0d1c1a1830e88631414002851a8727143c16084de8357071413a407989e60e0425b407783b2084c0f4406b935a06ac1e1806b00ee10c425584b312ca01e423a84590726027c05f848e873f145416184de80ef13fc21f406b887e13fc21f89ad00d606ac14780a3014201b603c845508e613041cf406b80da01ac21884b480d701ac4d682c300ee258a218c1ab00da02844ce4077894600f422f406b80660da40d583c300da01ac125811d00c600fc02080a30096055420d83ab00ee111c010843c835701b44d9407380f211bc269839280db26b403e843f135a01b44b289bd088101b64d6893d00da24140398529121a0b7421d809d0c3210c4090838d080a10f4223844f089611440d584428863119422e846908c211b422b811904fe067405f8430837702fc0dd4529861a21bc2944073920a01b44d6803f095e01cc15a886f0961241603689ad0786241401f8072920b0f0c03680a3089610e421e890d120a110c05f8450920b243422381bb8042244c482819d00c61342039c4ab08b21294259819d00e501b621f8445039622e44d682c1089e072c0aa8041045a01b4050845480db01b40dd493d939e241c03e84650492091449e49cf88b6259403c84ef939e095412b825109de072c28049cf88c6094c126893d88c2072c233491d8492091426c81cb09c1241e128824b09ee072c286439f89120f0c2424073873e247449e8073120d14a629482b50a4924761cf891c82ab05540db44f3896a0b0c25144cd86d20dac26640e381c6) (ReplayFast.packedGroup 6 0x46403282eb0ef60c04009884b06a620bc2ba87230cd202bc22a4065821a0464175840d0d9619a4017c09d0e4500b601387db0fae1f843ef8247057e28240168766804f001c013802f00ca20fc08c806b057e0bcc086838d00fe0fdc197829280ff043422c844080d709342204065800e009c03282f305f61b3c394809d0cdd0196003802700ca0ac40b8825f087602bc15f878080cb001c013802f00ca0464035824703b604341c1807f13ee26ec01989bd0e5101fe03d821b129e210a03dc2470d2101ae0868247005e0464033c38d07ee2512032c065129e1df2032c247021a04641a8845907061de2017c7d70fc2091c06d87670d2200b6502812d005326fc2b34027804e253c425402790721f6c08c884f048e076c27182d5034604344d28351004e0b6c1b284010066106417b83d307be00a41e583070016000c11c806300fe17ea014c3510232091c0ed82db06ca106420f83b707a60ff41e5800b00520cec142828302a612fc1e2802f075e042c0878127018d00a619f82a301e203bc09d809a800f0e040034027843613b2009c10d0a3d001e009857f00d620443e8881b1032203440a810d048e046420983b5057e001c013802d05b200a4199810e805b091c15f80cb0d86198404e8718804f001c0cf810d048e046420983b50cfe05440a282bf09ae0194033823100520ccc01382d9070604244f2821b026a2462013c38d071e0afc1218437072a030c060802d004d001e086824703b6046420983dd071a101433f8151028a0afc26b8273011a022c0b08303060a030c0328067020a00a40d7800706a603841f2892f02f20e92035c0130afe043403d881f0fa6209c41484db104609240ce8107104a0d5c15f819d0492046427f867f13b624041ee83b50286053c06180c105fe0c0c0cc81af00d608cc19e82590916042a0d7c06500ce009a0ccc1c701c224ba083c82906020464480407b802615fc086819900f6041c41f885704fe06740ed814d04a60464495820b00d6276c1b183ac820f004c0cc807b029a094c2bf8107038220f2083c013020e066403d857f03b60534129810d023213fc1c6892b07fe0fdc1e8821911a60674139831b035d0866107814d008e27ec37c857704ca1dfc1d4866c80f715fc426884f1072076c129810d023201ac1c4841b00c60f541f685fb0706210410d84e5035600cc03d419984a61f7c3ed87d70fc2076c15f80db0431041e2bf825f020e06640a6826710ae215428a838313ed099e0a68253021a108c42981c1823219fa0ccc25f10722134427884b03b60674180842505020e9c0e0831f041e086c12c8063037e21042ba82790bf5041e3ef87db0fae1f843ee819d029a0c0420140db87060802014c10d0a49004e4a7810d061a097c00988110fa2206c40686c3102a205c17b824703b6046c13e8351074212ec22c80ed0426204c3b8880f005215aa009c30d129e055c086842704920444086825f059a14841e3824905aa04340ed814d12b6099c4a3897703320de4082810712d60df4174898104f6036c1ce816512ea0a84184801286f305343ee8351073212743ec82650fa90c364a782e504be0c3408683790fae20e440f883f10760f84129842382320aca1bcc111059a097c0ab824908460de4293c71b013a198a1bcc14d06f2099a292c4590706204a213c7d71072207c41f883b0d8e0f84129811b05650f1e3e98829104a1b1408d842707190c261e383088a43097c088810d0fb6208c365884b02360d4428fc45909db0e0c420430d90221f4440d880d102a205c12382f306a204341c1830d1025108e12f87db1046212c1a8810d07062104186c11908b1099e4bf89770462251a088c2f505f2213a086c10d09d9023e01989b480f7023c03d410d86ce099c08684b301ea1484088428986220a22133c3c30a4a0e0c28f830d04ce04c4293430d8706149428f830d084604c2293c3810a4a0e0c114894f0a4d0c3628f83830a4a0c3402a8229077a149e12f82cd11b9149622d851e8a430434095810d121a1bf228fc369021a21f43bb410d86d6159c1b58713021a1f4c1b8c03b137a1d9a086c36b021a1c4c1b7837107060e043ec87e10436196c05086910fb50aee14082ba8a3b0cb419b82da899f0c0425a415986d205621ccc2f9099d0d1e12a839885c30bb4520423b85c20d1c11d4399842626a2068c0d111e20e644c243978dbe085c36440d1872e03444764403808e100c139423d870219020b8c23d133e1a0205ac0b5003501e60b8807882db25f44c3816d1315120e486812e880f0d4c3d640ff86be03cc07f41ad86a6120a0d3c1a7080e23fc0d689348a37084c10d8676874f09241408301074d145e129821300b1145615a83510cc9144e0f182068a1b1d3c1098746868b193c10d8648854f0d141a482a689ff0bd420944fb856e09f447d44f385e606a2278c1c50645139e125883689cb086c15444c585820be42624071839208ba014c3e9070604ba000c07100010036014800c89c309342e544d585e61ce2269c7c105da1f2a25ac2f70e6d0f5e17c84b481a305dc06840cf85e2033a1c8c34707ad04561478390810b0a3c08a4001810a0002268c37d062910ee145859a8413088c104405986a2016210cc2ed142505f6126821880eb047c03a411784a6045a0b9c43b02e605f40ba816f11c5)) (q (ReplayFast.packedGroup 6 0x86c109874884cf1ed412885e084c3098430a8251112d098612682550c45090e44e8213116908de10987a28467047c08c86ba84630dac1b3865c83570f9c42e8249111504d609a8796821706ac085419786a2065a085c10b0c1d08be0078610844718bc34188a2843321dc129889e840308043c582530f29082e3dc824d0f350806127824d0f0907ce50d870083bb047c36041c7823e046434f41c1823e1a320cfc19f04a2095c3c541b18362185c12986088363095412b8864835f155c12a8530827b04f43ca82510bb106ae12a82530c0506960d286ad05da1aba0d2c2f105f61efa0cfc5d7049e177a0cec6d90dae0bc444d416382c61e1412b85d882c7095412985d681df17a407788908287050c0b1867483330dac1b38804832f0d4c3d3415382a600a2009c0130d960bc4426417f82fe065c470818311d105e612b824b0f1105c630d82490c050586125886a82a7028432241518232047c35f414f86d60d9c4044145866e079a0a1c255049a16ba09ec255144904ee08c811f0d7104e610e8582826b091c3d8412d86d60d9c35e4127850e0aaa082c1050c010426026823680b7146c084400980b62454479893700122522089c7e9042a1faa088c2530c09043e122824d111904362c9821b0b05042e12b885c81e30dac07841098ce2085433a406b843a01aa083c15b0829041612a84e081ef0e0c34e40f186ce1ffa077c5e904aa1872070c1210d05032e1108414818f0984289408f807623f2046c0070e5500a60038782804f2144003c381011e1ca4070808d011e032c01480070dfa03dc09583e90706009c06340e1811e1c8a046c08d00520384003408f8196023c01440cb81de00a6222800700521ca406187808053001c0468029088a03c40658383025a0bcc251803b12460dc4082825109cd041601d8923021a106c1f180c30ef21ddc0ee842f0ee903c62ea80c30b85036e01d81f502822682065c0cb0ae900a606d8029041e023400380e101de088c11389af0e52031e09082bf018d03be43e855281c3170c4d7853281b70384014c0070052088c1c1820f000e023409680db08be0014063c10d01de20cc42387290cde0d4c128809d018e1002077c2f30d220944125882d0e4220dc1a9803b03c20d940f981130831036e00380cb8ef61c8c061c03b137900a61c1808d025a083c11580c30a9a0d642bc857505e6043415f85670ae614ec0488251045e027431984f30a8209641dd80290819030e0468532818317541258776811f26bc003408d800e00c42514059848a04f2017c1c5011a0c82013c7630e41001e1c08007004e20a44118383104200bc2f9812104a21dcc095856d0e361dcc21981310d2100be2b6871b1372001a014c2ff063a0dfc0928138804f023c00380270e521e0409584330af1009e02c8027070600a40478007018200bc34840c1804e023c00381210b86175409584330a6501660708006805f09b434989d5025610ca013c08f00aa0e0c0138247049a20da013c38313ae0e0c0138007005e1a4c4dc826c805f001c017881b108e01ec3c0817111f2097a017c69101361c643b889bf0ad5009e047800700aa213c0138841102a04443348059005e008a02cc6691072001c08680c100b206944258259062228043bd40c1823e1c8c04e86ca811f001c1c18131011e00a406d80cb0182001c04780db070600a448680c281b70e0c04780290262001c086884f105e21042fd872303b2024409080f510d20fac1c4868f05d620e424a884c819720cc2fa81210d21023e1c189d7011d0306179887d0f01023e06d813110fe03040478833101e026c34840c185f20bcc40d408f90fe001c08680c101ea023c065838901de0ee42bc40ef86a60afc04d836510320b8420c408f800e21fc047881b108e01ec4a7825e811f0d4c0ec82bf011e0b6a06dc0db000d038643e877a81b71c8c07a83b90ae9032e0ec821310d1031e17d82f30d9d030e1a98213021a281c2e181210801030638c81d9021a0534495809b0e5101ae12382531021001e1c080068053095412685f8800f13ac1c1800701160e0c014806b0182208408c869104a217cc3b9871b137e15b2060c02900d60e0c08c80c10d2209341c182550bf21c844df857281831a44126877881370afc1ba814d005a0cbc19888f7127d023609b892e8117083c098826d090e2752035c723000e213c411802907062104013806b12520274334406b909e09343bd8119021a0e241bb83f1076627e4425808b056205c4057843b00d62132045c24d0232043422c835300aa20ba040c037010101fe09b81aa80530e04014407b84a605341cc832f066223dc1e6402d87ae2782014c7130fb61f843e9876707061f64100824d005204b434840078702001a013c21b1081004e17d82ed0d99001e003881f1052004c12283831041004e3e9811910460afc0098a09104d004e0868823057e0bcc08c838d0a4e1b1420682ff07ee0bcc149827b05c5001e0038027005a004c41c883f107a1ddc03d82550bee1c7c4df857080f70bcc15f8119021a0e34105871f071e050403d86c70362265a03dc09d0ccd004e0028027005a004c123811900f6282442b407b805a009c0098119048e01ec10d838314122112009c247021a213c42682eb02320e341d8801302e21c8c035c09d0d96019605f83f48027) (ReplayFast.packedGroup 6 0x38a08fc11f043a085c39e411f8e3a084c38d411585e21a6a07ac5c504921722065c2730e7a08543a0408585020af2034c09d07821942011c0230aa6087c2ad83830ac9008e0118538808f0a1c03440238ac2045400283670046047c17481351492011c2a58073010a02fc0e383f1025a06ba023c1350a9601cc08f8023022a00140f48367010a10641f980f5038e06bc0658141008e116c18d4135870a047a096c22103be116c0ac411f8a9602842a5807305d2008c1b38005034a021405f8419059a0efa07ac1210a6102164a0855e8047152c050831f05d204542a5802300e6001404283830b2102161b38a49010a106405683830f9e1dbc35983930f9102164d1800501ea021409a87c10d5a047c096431f870a008a0e3c40106a2157a011c54b01420ba401181c7063e152c03983670aae14fc2ae855b0abe093425e431f8062152a09ac085083a04d218ec8a110c213ec413430d942a00a2171c119023e1ad208ac1150ac1048e467815f109904562a580a1000a152c08a819706ca107c1fe841907e60fc4091836705c602740d280290aae2854356811f07120e1418342e3832e00a417185eb0aad0c263be86a1099e1e02182c00710550c0e17882ef0d4505660bc85d702b21772152c1210232174a091c54b0062048c0cb800506ca107c1fe84190aa60ba429881210ab215842af853f054a0d9c1788563077e0e1416642e9813a152a171c7c10f7a1efc15287a485b70e0c3e641c1838216ca03dc21b00f5016610a8058837309340dc42c38436130a15ec2bd05850aee10b87f482fb0bb40be407584a201d2152c355057509863c3824f0f4507a626982f305d61efa08ec6a7023a1eaa091c0730a9504760e189968237092c39840d581aa048c08d85ee81ab1af408e85b880e70354039809d121a03644df81c681ab01cc08a809d01aa083c48680d907360b6a06ac1e9013a01cc1ba800504c2008c15182a5029e0b8c05089bd027600cc06a83c107f20cc44ec42e380e602740f4826105c3008c0e342a58c16071a0f4c09d022a01cc0f482a513460b6a152c09d054a01ca16dc11f0a8507a604e811500e60dd4002890d01b20a8c4d1814f014204ec06a83c107f20cc41ec81e910b6071a0a7c11f02321ada08ac073013a04540e3835f01e6053a151c11f02321af208ac073013a02841308115023e1512130c09d00e6047c090852e829f02bc40e40bf823e04842da4073813a01ca044c38304d901ce050808900e603cc1af80af01fa0e042414089921a01cc1c2814f00e602241c081a505b6039c05f8028829f01cc0448381034a0b6c002839f080e28f422d8031120e11941228466824b1f0c17d86b281b7052c0a487e4811301cc1c0856480e70b8c151808905c2036c1c1807281ef085c23f4073937e01cc13040db81120a8c17182e111f2053c07980af03d61bc4002812501ee036c2008243000a001c37c8473042e2212092c2e111f2053c079835f015e03f409281eb000a104c1da8073115e100419983530dca1fcc42488ba80e70b8447c89bf0076025403942e38112131a06dc005135e089c0a780db0a450a8e044845281c322740708628825704ac41a821310550226151808905c32434079835f015e1832151c089099108b644a82510c2506b644f82550c5504ae10b821d110d037e44f824d119502fe00286d308020cc43e6879f12721f0a044c383035a037c0798357015e03f40958125000e1bc411689bf01120a8c0ae80bf0bfe07540d942a381be02bc0d680c3045902fe002869101e2100419983530fe21b840de88b28113085c10f88ad072e1fbc45480bf011108b60798357103906b61c180df01e602bc0f5835701fa04ac15181ad045a294c184422d81e602bc0f5845b089a091422541ad800e037c05780f303d60b84378800508020e2419883d5035a26f401981e90d22140a0d6c007015e03cc0f582e10c161a4428c807108d1037e486838301bd021e01d8831010d037e182822d000e1bc4002899301be0b8c1058307061a09340d6879285c7001c4c986f108b6001451d803106de0ba418183fb0821037e00282e3083227d41a98a4d0d4e037c3d442e387e6001417183bf00760cd4078823f085610d218dc5e104961ec2186ca4d123e1e52183c797049a1ed2116c90d07061bc4116839f000e2754171808302790b8e00282e3071210041f7832f05261ed43df86ad01bf037c23842e3800a0dac196836701e20d944f887ec845b1bc41718305070603d4136822d00460c1c184c05503e10c1e04c8005025a0d9c46c853708990c1617186f10706001c1368a53027a0a8c1c483ef0aba155c50a82e885c7243417143038b6a094435542e380620b8a180c78d049e1ed2171c0070de20e0c15182e105c60e0c16642e3870600141718a0905d31ee403885e285c71ed403885e085c3087c226412d88020cc409642db86d60d9c3b6412d81f200cc34889bb0f2d00861b58367025a235c2f780210fcd0b3629882510ab50a8e1b583670ad1070601181c08543201c15a8800850b0a142f681230d710a1608d811d0b6d0a0e08c871682e300ec27a416182e2095c0b04237850608dc3ca4283843608543c9422f856a1f1a088c111049a095430f411191260944308400f845e003c088427984f2184c129860684f3095412b886084e7)))) (q (q (q (ReplayFast.packedGroup 6 0x4940438157030604b406c8029031203041b580db11b5062610e879e830704942b2822702c615940928029044e083c09680d901820dac19680db08c104961c380a103120364011886f09de049202bc0570932124a092c3cf00521f0c09281830da62732060c2c1098a030443241898aca00ec07c834905ce008a0c3c9cd0a3a227a0c2c26d0b1d060e3e482b70f8505fe17b82f30a8904d61b4836b0fed035609a80d482f30c5c1724171913a0aa4460413581de0f040ef4133878225142ce412d825a0bdc17a82f30da104b609686f305fa21d2096c2f905f61b5208ec2f705f61662083c221020d046e0aa80a681ab035420040cf819e046c00a40d1931203444b0411b83da010207bc11b01ee064c0c3818d11c500064b3894b12c225bc4938001122d046e07b811b03120604478411b91ce063c4bd40f781ee046c0c1818511e9046e477818b1315035606a83c1050903de4be89790322239207ac4e909b2132c248845f0376137a076c1970801034616c898c819f05fc06840c7808203e2060c38d07ee052c1488339125502fe1b082250092031a035c213043a094c035841d101d024e22482170889007e00f84f708c9023e433821310b9021607a8257023501d603a85c9048e171a03ac25504961cfa034c5ad048e16aa02cc8c3048e227a01cc45b08d2092c287403786a60212017c353042a1002011c02f05b600bc047802f006e178c3dc809104a2048401180050f7e00e402c879b043601a40d2865500e61f144a081b9083101a60178093007101663dc8005073e01a43d483530efe0d9421087cd07da09d40e48858806f00bc16d802f011e00bc3dc802300b21ea44d8879b0436082c01b87cb0f7e00e404980750d21024e04e865480b300bc3dc8215000a0d4c1b280590f2200e401881590f35016601780370f961ee4011800500b21ea44d8879b00f61efc047c65501421c3202cc1c505ea093c0028353042a0d9420f8421071e0fb4191813704e900e6017870c806f00bc1c087cc805f00bc047803701820e0c0494037819e00bc01b8367000a00e40608383014602fc52483bf0816106402c80cf011e001407680730c8a087432440ed81da03dc10e830881ef1a94267879881db1e7410e878080b301642c840cf870a00ba047c037005e0d9c011800504c6033c01c81550146023c0b8830301da02841df840b01ee100432582170c8903de1a9840710e21e1c1c0811c81db05e42eb82490bb9024e076879e806f00bc01b80c10706024c076c2550bc9024e01c8023005e00dc049879e818300e401780810045024e113808f02e200ec0fa814113a60c6c06082bb0f42092c2ed4037805e00dc1c187c2806f001401b8a0880b301cc32c4037807200bc0118081006e02fa01cc135005f008c01780590072055409e808303e500e60118039012601a44ea4093807201640028093060e0f041a881e9049a079a049c03900b2008c002839f012600c41e0826680d30e7c4c9403980b2008c0f987070e12094412285bf0e0a26c401c86fd0e0603dc21a4059805e01a40aa89d5025a016403480a301da0d9c00281bd080204cc1a881e78c9e01cc3db41bd85e20284318413381460d9c2008331066626ec01989b5014218c43218659037a0e04099864508e2195a096c02f00b201a405180ed02aa0d9c00286a513aa0bc40f4840080d301641b38069025a069403a83bf071210641f78273061a0164002806906ce04b403a81a5077e10640f489d506c904b60118059000a0a9401bc121023200dc04e85a6806f00dc140406980b20d9c0118005073e024c4c9836500d210640d283bf00eb0b8405f4059805e08d4388402f805e038c100402f805e275402c802f00ea0d9c002812d04c20c0c20d840107b20cc411687950f160af40f3422d800a01d40178059025a0d9c130830308020d4411682bd0c8e01cc3c742bd814219240a3864484c3001403a802f00b2028c096422d800a100416181e98c9201cc393412d86ce1c1c37f870105de0b0c0a386fc80b301d402c80ed81da028c05f40ed81460b8202cc075025a0702017c075000a016401780a108ed024e1a9864b00e6065a017c3670e0e1bfc17780930e220e04017870e80b301d40118005019e26c4170843101460162067c0bf014627a203ac023000a01d4100819f136200e41308353019e248c21a820f0282199418040cf949e291203ac22d06ce07a40028023019e03b41c483f100ea0af4139c0050ca209cc03989410f790af611680050046033c0768a0880eb0d9c0f48005004608b406780ed07120fc420d83ab007626bc1528a090bc21ed43c686510d5a1dac03980750f7a018c4a08a430f610a9604e8a090ca103b607689af054903b609085df0bae178403d85d8819f08b40f483670046001401b82bd071a0ec41dc89b501da28243b58651013a1ab40de8133019d0af6011822d006e04641708281813a26d43214273944e1e5a116c36703d208b44f48272845b001411687070dfe1c2403d8700845b008c00289b1045a016638187070dfe1c3c22d81c500b21c12139c38d07ee1bfc38486a90df908b61c0871083d30bb4177878c83bf08b412682550c41071e0e28996837300144e541af88320fc41f9846e82b307640dc413587061c42096c09f0c6d024e10f86fc8103024c04040e388b6) (ReplayFast.packedGroup 6 0x3b600785ff018a0432007c0b304f2042c0c4800e811300e402c8029000a02244df848d0b0e202c439810701da04ea083c58710e6100410c80ed86ca10641e983f30782251445b887906822282044c0390256016401c858701b2001404440b388020cbc1a889d10b2d0226405887303621002043c265044a081202cc05900060b9419381b480b3243401c80890052182c02c800500060364043810701320b7402b893d1172010a044c02900b2000c135838514a5016601480c3007200a4001805905ce120c137405980be26fc0598385137a0b9c2418131012a2264029858e801309a400440398702000a014c17f000700a4079803900b200a407980390112000c045c28d1275000e0018178810f120c173804d1131000e0438003070622e2044c0870126000a043c029018600e6001802901e600e41af80af143a01cc07e828b069a021c40e8203055e0c442414087815e03cc0f5808b025500e60028003010e022401c86f101c2167c4a283f30b4215242d1840b099d038609c857480cf15ec03340c594122744047c27d0b39019e033859e811300a4043805f000604ac043c0870112000a043c0290006083c1ad89bf01e600e4043828d069a079422a8383012a02d434a408b870604c2043c0290006083c1c18487026100e6486803880bf120c219403980721024172403980060224001820f005226fc01c8455009202d402f809504ca081201cc029000600e44df80d906b6001407984cd0262021c0f28163069a04b414f827b13a2090c04785030a2e1422043c5050426142a01cc3830115000e01480f3000600e402cc35f015e01cc14580c3124900e64868003007204b408e808713ad00e606280590052000c305800501da00e4194846b04961442013c0270525031601480c30005016622d8002804f0fdc20f802706c9002e0138400800700a4079800306be02bc03980fd051624cc2414003921a000c37889030259000e0708029000626f401989bf000a002c08780c5120603bc02c410f8006038401489bf021e0d0c120410f81e6120c4cc406386ca10641f981328017018c09d800a81c3038400140ef81de0d440878457048e1612077c365078210641f98945118a091c45040c581da031419481aa81db018c09d813508020d442cb406380c60cbc196835104662742031c365139a10641f9806281c30e0c08b40c5911e091c129886c80cb0cbc4e8406382a204ec4d38232808710041a8859e804f0d4c1a8858c8007000c135802880072434001400b826e05bc19683311375000e01480f30006002c057848313f9002e00180d9005200140c3858706ca10641f980ef00160dbc01380e1114a095431680c5029617f2013c1ad0b0e0d9420f838f0832010c12a836f07e6036411181b1004e1b72021c58706ca107c1c7841901b20dbc1f98223036216f4013c0c5145e265a005c00506ca10641df836b139a200a001c003129e01ca001c065070603640148005004e044c00189410016234417b86ee80170bcc17d86f6800704b40d186f105aa07c420c842107a60f7c1f6811101da000c42d817080070bdc36b86e70b6e076c1e582a900c602440218239001609d412e81c90005044621083ed08320f4c0f8817705e60bec0a786db0dd209d451783ca804f07c40028111083225041b2832f065a0e241f78293118e23443138071004d04461f983bf066a0a4c09a406587060194077c0ef092e0bdc29140ef85e60bec24d4065800a05ec03280ef0222077c0c4c3510781019606c800501e210644a0836503320cbc1c4837707de0ecc14987fd11a21bbc03288ce81e300141f983bf066a0a4c078417b800a01540bd85ff01de0444505841907e61304062417b81b200140bd894106ca0cbc1968353071222c41f7829282f703640028419083e10841df838f07da0dac19689cd0312200435c825902f612d20c3c12f086500a60408383022e00a40408183929e008a014c90d0052020401889d50303060c06c81808307061c0c681828303060409e840106a21f1c34887bc830306043e082b90f79060615f822e806303641b6836b065a0dbc0c7819100aa00c44e6876a8227044c17982fb0d7d044e35c82f7100100c6089821304361fba014c031004602044a7802881db232417b86ea805303b448680d908b6063c0c9839f036e00a412f8197132605041b2818b083211841b981808327063c06c8563059a06341df84190052157c2ad821f13f10636179818681db008c040894f121a06341cf812d01b2116c0c7819f1326097c0764191921e0a820c7c36906d61da20c6c90d025a158c2988005059a15440d4840b0ab614fc0e385548317061c133840083131fec02185ec830f1ab417b87c083070bec358418185e60a54358417f870202020a7c14f012205da0bdc2ff047505de17d82f30dd9047608e817f0a8d05d619684b6829f0bcc17d85ba81830d241734081829e03040408564829f030408bc08314a502ee0a782a3022e0b8a03cc173017601e2060c90d018105be4528691113d04de0c38400824b254409b896680f301e40bd812512f605d44ba416d92a604dc4b4407982da01e44bc817712e504960c0816f1309030604e8125070a159409280c10046058e0438902818302843e18565024a021c0b180c081b70e2450489a107de28b418e40c18aca)) (q (ReplayFast.packedGroup 6 0x106443f805b07ae1d1a036c003023e0014507805b00e201b2035c105023e01ac02d807193be026c2e7406d823e016c17c866a804f02bc0018005051e01b40388227081e056c097802680e31744035406d8006001447c85c1070601ae02c8a35003a19aa031c66b128a1732030c12f0695014e3ad874d02b21d12016c031000a032c1b2842107da107c1c7841907a60fcc0308053005a251439a405380a61cb403f806280bb000c50780050ba2017439d406986d21d5a017c685005e197a031c05309e21cb2030c7490e820d74399403580c621ea011c0230582054c01a8023851e019c004849f0e0e018403380090046253c385894108320fcc4d38a6680cf1964001871080271d54009874480cb048408c85f080c7233403d88a28027052c009405b8e5a1c6402d872e809b0be4349804c80bb0be43a3850d00b9018610f800680bf0be4262814902e901760a6801a809b013400d81af060a0d9419684c480b7052c025404d851e0132029c0530e71016617c84d480a71d6c03d874480a31cd40a68742809b05340a4830480970874108404384a608740a3801a80831d4c200887d0b8100fe2e880d7080100e651a85c1003a202c01884010d32027c3204037825213e2012c2ad0049006e00d841906ca0cb44e3401b87a6006a019c9df043a278a018c35306a21d2a017c3930d0d009e3ae81ee804b00fc27a40218cc6085c338401d932a12e2006c0250019006e0a283be802b0024001853c802708741e5400f8706275a004c00f001226fc0094009921a0e04004400b86a607da004c00301d2000c053800f01e6002400e800b08aa253c06c80490706030c4c781d703c602d411f81f10096025434a805d041e00cc4dd84630a0e140403884dc8017000c0748003014e002c05a800f0012007400a845b01b20e0c079898f0512075c002804b061e025400d8033005e275c2ff401b84520182005c0030042002400d843b002a116c1c186f101b2050c118805b000a0354032800a8043003c0798009003600541c8898e8037000c16982b1001e0074004801508b603641c180f30006263c0eb894f0452012c18789d7012a006c2ff8061006600ba00ac02700120074007801500760794079898f004100be09889bb08020d4c27e4009801e007400181030012000c0584009803a000c00a8009059e04fc074800f06b603cc080805100a600ec00180eb0706016c0924009801e0d6c079801d0202005402880530076000c05180eb0706002402d8005024900a60368478803b243400e4027800603a200ec381000603a4007801d004e09ac00780f3008e008200ec00301620e0400180e9004e003c079800301d60074063893b0706046c010809907860a6414d8005002e074c18980f7074605b200ec015004e003c1ad80f3000604040fe81ff03f6031c214802105320e0c08d83c301ea00740ea80ce804f003c43e8381002a010400180e90042003c0798155004e263c0f083c3088e10f42288439089606ec2214027801e0d6c0798003021100564de800f921a003a009c38314a5003e00780830029003e1c081830006195c1c18013001e000c0138055014614e41cf81f10ca20bcc321836b07120fc40144027823204842d440138046000c32b800f00aa000c0178027002500be00180d9070618c417b864306d60e241f880270053194c1a289f8804f0e0c007839f0786064a007c183001d002e33e85b1001619e2007c381004e0e0c11b81970006003c0138383014604fc014813d06ca10642d3865109e6195a014c0030c85009e22d80270706000c32781970c9a169c3258653048a024410a825b056a26aa013c00f0146000c32840218006029a007c0230182003a00ac0030a71003e1c08383002a003c00cc3c30045005607c83830076000c115801d05a2154c0ea81690029004e034824b04aa19ca007c003006226440c0400b84a200ba004c2d100070274050800300120b24039838101020d7c057819a8013243402c802901e6002404588df001500260018029001e00241c280208013000c1c28003001e004c115838108b600640268008802700a4061800f8006003c1c28130801f000c1c2801300b200a400280390b0e0d9420c83d3137a00cc0138373033a003c03b88d505e21b82013c0050b0e0d9420c80270276037c07840278b0e018a009c003070a016400282290086004c0ce80270832105c1e983db00be00dc34588d4806f0164009805f0052059c03382f10dc21bbc01b815f05ae2572033c0f306b6059c00288cf11660d4409181d903f2261c02280b70201017e1b982ed05f627ac3714043805226fc02c800500060e04405858701a9009e1b2894106620d4c45b88ab110205f4458400f85da0bec37d400b80b200a40018873001e182c06c800b01860e1445c80c31016182c002862500850086061858a801700a4007805901e6022c02f8093005203cc02c805f091e003c30580d9000a02dc22d802110e6002c0b0802704fe023a02fc0290186003e01c81dd0052016401c8089001e26fc4de803300be202c439806b083a03844df800500cd01ae02f880b10e6001408687b30189017e4058873000a017c05980bb0275017e00288730f66107407781aa801f00a404480590072202c439800501b2017c076841d000a03b4007806b01b60382035c06b0a69) (ReplayFast.packedGroup 5 0x1002019c0e3005a001400e8031111200fa013c007095d005e21f8037004e028c00180e50066002424180f306be02040238287131e243403081fb006a01f41018017078600ac18a82df053a09dc0b9847a806f009c21f8033001203cc1af8081008e09aa01ac097030900ce0798003016203ec017c009090500b6094803705de14aa013c007089d00461b28419015a000c008402189660bac010402582be1a5a010c115096500561af82c5014a02bc0934013858e2532008c635005e1a22007c2250092059404380610341001e003828f014e0a3c00380030155003601082130b29001e0038015000e00244de803b137e000c00280d3121a120c07484ef00ca282424483bd05ce27241374007887e11d414780a9000e02bc03d8005051e0034024807f0eca220c0f582a7077a075409784d1085a05740d984a500ee069c4aa895b0022251a006c00d13a6001c00980af00f6003c0e7840f0655004e013806c801b275c006801d00f6001414781cd111208a40ab898b12fa01cc23e807700b6070c038400d93ae001c002802700d5001e0168385005a274c0168007017e00140128075070601a402980510ec20d4400689c108320fcc1e9804d00250036019821d05661d12003c02d070a00b4003800504c6047c1c18034800f00c4016807b000a001c31e8639042e0d9420c83d30c7e057c2d2800d0c76052c1a3400d844e12aa003c031005a01ec0648005051e001c0d188df036e06d41138141037e12a40468217122e0d9400680cc806b27b420c83f307a600d2028c14b0e8d0136332893f04f60b9c2594035806200d43a3845d02961d34185837313d500d639489a70e49001e016828f000e089c0ad816b03a201e4046400780b200c4147805d023e001c03b8460805b0a3c054802d009a0a3c01a89b111bd00d6016804d136201ec0028693081e129401a89b10d2607341478157000a0154003807704e2017c4bd81c3050500d601a805906ca10641f9805080ef0a3c03b8006809b00b4002828f081e02a42e0816503aa0824082815d009a018e0d984a480a70a3c046402d800a0a3c0188063111202a4065802d06ca06d4069841f00a606fc06e838f05e60c8a031c063051e02a2031c031000a00741b2841907e6275c0314051852e2514028402d80b200b2031ca3500b2018a040c0f3090625b203dc081002a01ea040c07b137a00ec4df800901020014073890d01a601941928a0905ca14b203dc07b047a020603d828f05a501fe0578361044a01243b288831336081c132812e806b0d4401a407b8172034a039c07300ef052c0a4872c80e71c64129871a80e30014001801d13da))) (q (q (ReplayFast.packedGroup 4 0x1202009c00f0012003c00b89bf000e000c24280a301ca120c04a8013026208a42c7401380061214051890d007600a2007c0170026005423a807f081e003a00ac4750092005400d80af0702287c01e401b855a001c25783c308ea027c0e08005095a1a4c25184a7049a013c021801b0982129200ac007095e11d40248015015e291c50f837b0ec9005623a82ad000e12bc1e181d5002a21f418784ad0946129c2508119003a027c010401d800a0b0c021814100c500560b28049081e01841c5820c802700541c28475000e12bc0098017002a0074002811f0062128c25484a706ca106420f83d3079202f425281b5036e06fc0a081950961007600384af0786001422d815513a600b400e8031094612a404282170081007600384af078600b40028031094612a40428217007d005600e8475000e12bc04f8015000e12bc1e1809f0596009c015887d026205ac0028229130e25842518025095100ae0138007095e0f0c165831902620f0c0028229005603444a58917012a11b40378950804f001c25781550702001c25783c3000a00ac2078038803b007407480a4803b007400281d5095a128c25484a7049a012c0a0814700c50076003801d06be02bc2578287058e0aaa00ec45b000a009c1e18155005a038c019887d099a22242e0801d0062) (ReplayFast.packedGroup 2 0x1140eb81e51236002a008c001001e000c4868017137e001c0098485014603641e1830f0706120c0798005016203f43ae834f048200440e5801f00ae0034200401180062434002800d002100060078003000e005c0098485014603941e18383090626fc486800508b600ec0aa822701ea07d414e8001042e)) (q (ReplayFast.packedGroup 1 0x400c40078002008a002c00100cd000e3848001802e003c000802f08650006007800300260e0c2418007090a120407980050002004400680ff131e) (ReplayFast.packedGroup 0 0x1400380090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15147 : (runProg 6 (evenMask 217) (s15147,get4 s15147 0) p15147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h69 h82 h94 h96 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s15147 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5574,(R u1 Z5 1),(R u1 Z5 1)⟩,Z2225,Z3803,Z5005⟩,⟨⟨(R (R (R Z704 u70 70) u94 94) u110 110),Z5756,(R (R (R Z704 u70 70) u94 94) u110 110),(R (R (R Z704 u70 70) u94 94) u110 110)⟩,(R u57 Z2518 57),(R u69 (R Z4156 u20 20) 69),(R Z5180 u20 20)⟩,⟨⟨(R Z1391 u92 92),(R Z6912 u70 70),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2826,(R u69 Z4564 69),(R (R Z5317 u26 26) u27 27)⟩,⟨⟨Z1829,Z7817,Z1829,Z1829⟩,(R u128 (R u126 Z3292 126) 128),(R Z4861 u12 12),(R (R Z5451 u27 27) u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5665 u100 100),Z267,Z267⟩,Z2269,Z3863,Z5038⟩,⟨⟨(R u82 Z905 82),Z5779,(R u82 Z905 82),(R u82 Z905 82)⟩,Z2630,(R u69 (R Z4260 u26 26) 69),(R (R Z5210 u27 27) u100 100)⟩,⟨⟨(R u62 (R u32 Z1516 32) 62),(R Z7070 u85 85),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R Z2900 u64 64),(R u69 Z4680 69),(R (R Z5356 u26 26) u100 100)⟩,⟨(R Z1894 u5 5),Z3386,(R (R Z4900 u12 12) u63 63),(R Z5473 u27 27)⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),(R Z5687 u100 100),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R u69 (R (R Z3992 u12 12) u27 27) 69),(R (R (R Z5087 u20 20) u26 26) u63 63)⟩,⟨⟨Z1038,Z5825,Z1038,Z1038⟩,(R u60 Z2680 60),(R u69 (R Z4340 u27 27) 69),(R Z5234 u63 63)⟩,⟨⟨Z1712,(R Z7304 u77 77),Z1712,Z1712⟩,(R u121 Z2955 121),(R (R Z4772 u12 12) u100 100),(R Z5375 u26 26)⟩,⟨Z2041,Z3632,(R Z4938 u26 26),(R Z5496 u27 27)⟩⟩,⟨⟨⟨(R Z598 u92 92),Z5713,(R Z598 u92 92),(R Z598 u92 92)⟩,Z2428,(R u69 Z4080 69),(R (R Z5127 u20 20) u100 100)⟩,⟨⟨(R u32 Z1202 32),Z6856,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R (R Z2766 u101 101) u118 118) u125 125),(R (R u69 Z4488 69) u100 100),Z5279⟩,⟨⟨Z1788,(R Z7683 u85 85),Z1788,Z1788⟩,(R u121 Z3060 121),(R (R Z4809 u12 12) u27 27),(R (R Z5411 u26 26) u63 63)⟩,⟨(R u121 Z2115 121),Z3738,(R Z4960 u27 27),(R Z5529 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5581,(R u1 Z36 1),(R u1 Z36 1)⟩,Z2239,Z3824,(R Z5011 u63 63)⟩,⟨⟨(R u7 Z722 7),Z5761,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2538 121),(R u69 (R Z4176 u20 20) 69),(R (R Z5191 u20 20) u63 63)⟩,⟨⟨Z1469,(R (R Z6928 u70 70) u77 77),Z1469,Z1469⟩,(R Z2851 u63 63),(R u69 Z4600 69),(R (R Z5321 u26 26) u27 27)⟩,⟨⟨Z1833,(R Z7838 u101 101),Z1833,Z1833⟩,Z3317,(R (R Z4867 u12 12) u63 63),(R Z5456 u27 27)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5669 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z2289 u100 100) u124 124),Z3874,Z5044⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),Z5796,(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,Z2662,(R u69 (R Z4280 u26 26) 69),(R Z5214 u27 27)⟩,⟨⟨(R u32 Z1556 32),(R Z7179 u77 77),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u128 Z2924 128),(R u69 (R Z4708 u63 63) 69),(R (R Z5360 u26 26) u100 100)⟩,⟨Z1930,Z3447,(R Z4907 u20 20),(R Z5477 u27 27)⟩⟩,⟨⟨⟨Z529,(R (R Z5692 u63 63) u100 100),Z529,Z529⟩,(R u62 Z2356 62),(R u69 (R Z4016 u12 12) 69),(R (R Z5092 u20 20) u27 27)⟩,⟨⟨Z1076,Z5840,Z1076,Z1076⟩,Z2699,(R u69 (R (R Z4368 u27 27) u63 63) 69),(R Z5251 u100 100)⟩,⟨⟨Z1724,(R Z7392 u77 77),Z1724,Z1724⟩,(R u121 Z2962 121),(R (R Z4783 u12 12) u63 63),(R Z5383 u26 26)⟩,⟨Z2047,Z3656,(R Z4944 u26 26),(R (R Z5502 u27 27) u63 63)⟩⟩,⟨⟨⟨(R Z620 u5 5),Z5725,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z2450 u79 79),(R u69 Z4100 69),(R (R Z5132 u20 20) u100 100)⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z6864,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R u69 Z4500 69) u100 100),Z5289⟩,⟨⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7732,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4822 u12 12),(R Z5423 u27 27)⟩,⟨(R Z2159 u58 58),Z3759,Z4971,Z5542⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5655 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z2244,Z3833,Z5016⟩,⟨⟨(R u32 Z774 32),Z5768,(R u32 Z774 32),(R u32 Z774 32)⟩,(R Z2581 u58 58),(R (R u69 Z4208 69) u100 100),(R Z5199 u26 26)⟩,⟨⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R Z6971 u70 70) u85 85),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,Z2862,(R u69 Z4632 69),(R (R (R Z5326 u26 26) u27 27) u63 63)⟩,⟨Z1837,Z3337,(R (R Z4882 u12 12) u63 63),(R Z5460 u27 27)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5676 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2310,Z3878,(R (R Z5058 u20 20) u27 27)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z5802,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,Z2666,(R u69 (R Z4296 u26 26) 69),(R Z5219 u27 27)⟩,⟨⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z7266 u101 101),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u57 Z2940 57),(R (R Z4736 u12 12) u27 27),(R Z5365 u26 26)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),Z3531,(R Z4915 u20 20),(R Z5482 u27 27)⟩⟩,⟨⟨⟨Z573,(R (R Z5697 u63 63) u100 100),Z573,Z573⟩,(R u62 Z2364 62),(R u69 (R Z4036 u12 12) 69),(R (R Z5096 u20 20) u27 27)⟩,⟨⟨(R Z1101 u18 18),Z5854,(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R (R Z2717 u100 100) u124 124),(R u69 Z4408 69),Z5262⟩,⟨⟨Z1732,Z7484,Z1732,Z1732⟩,(R u60 (R u57 Z3020 57) 60),(R (R Z4799 u12 12) u27 27),(R Z5390 u26 26)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z3675,(R (R Z4951 u26 26) u63 63),(R Z5521 u100 100)⟩⟩,⟨⟨⟨Z657,(R Z5737 u63 63),Z657,Z657⟩,(R Z2475 u64 64),(R u69 (R Z4120 u63 63) 69),(R Z5148 u20 20)⟩,⟨⟨(R u57 Z1254 57),Z6876,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u62 Z2781 62),(R u69 Z4524 69),Z5299⟩,⟨⟨Z1821,Z7798,Z1821,Z1821⟩,(R u62 Z3183 62),(R (R Z4841 u12 12) u100 100),(R (R Z5443 u27 27) u100 100)⟩,⟨(R (R Z2185 u110 110) u122 122),Z3775,(R Z4978 u63 63),Z5553⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z5659 u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z2253,Z3859,Z5029⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5773 u63 63),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,(R u82 Z2590 82),(R u69 Z4240 69),(R Z5204 u26 26)⟩,⟨⟨(R u62 (R u32 Z1504 32) 62),(R Z7053 u77 77),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R (R Z2877 u87 87) u103 103),(R u69 Z4652 69),(R (R Z5352 u26 26) u100 100)⟩,⟨Z1873,Z3376,(R Z4891 u12 12),(R Z5468 u27 27)⟩⟩,⟨⟨⟨Z479,(R Z5681 u100 100),Z479,Z479⟩,Z2320,(R u69 (R Z3976 u12 12) 69),(R (R (R Z5076 u20 20) u26 26) u100 100)⟩,⟨⟨(R u82 Z1009 82),(R Z5810 u63 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u60 Z2671 60),(R u69 (R Z4316 u27 27) 69),Z5229⟩,⟨⟨(R (R u32 Z1630 32) u64 64),(R (R Z7295 u77 77) u85 85),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u57 Z2945 57),(R (R (R Z4753 u12 12) u20 20) u27 27),(R Z5370 u26 26)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),Z3596,Z4933,(R Z5490 u27 27)⟩⟩,⟨⟨⟨Z583,Z5709,Z583,Z583⟩,Z2401,(R u69 (R Z4060 u26 26) 69),(R (R (R Z5101 u20 20) u27 27) u63 63)⟩,⟨⟨(R u7 Z1141 7),Z6335,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2735,(R (R u69 Z4472 69) u100 100),Z5273⟩,⟨⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R Z7637 u85 85) u101 101),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R u121 Z3056 121),(R (R Z4804 u12 12) u27 27),(R Z5399 u26 26)⟩,⟨(R u57 Z2086 57),Z3713,(R Z4956 u27 27),(R Z5525 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5743,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,(R Z2502 u110 110),(R u69 (R Z4136 u20 20) 69),(R Z5159 u20 20)⟩,⟨⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z6895 u70 70) u101 101),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u62 Z2789 62),(R u69 Z4544 69),Z5307⟩,⟨⟨Z1825,Z7808,Z1825,Z1825⟩,(R u128 Z3245 128),(R (R Z4846 u12 12) u100 100),(R (R Z5447 u27 27) u100 100)⟩,⟨Z2213,Z3782,(R Z4995 u100 100),Z5562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5576 u63 63),(R u1 Z6 1),(R u1 Z6 1)⟩,Z2230,Z3805,Z5006⟩,⟨⟨(R u7 Z716 7),Z5757,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u57 Z2521 57),(R u69 (R Z4160 u20 20) 69),(R Z5184 u20 20)⟩,⟨⟨(R Z1392 u92 92),(R (R Z6917 u70 70) u77 77),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2828,(R u69 Z4568 69),(R (R Z5318 u26 26) u27 27)⟩,⟨⟨Z1830,Z7823,Z1830,Z1830⟩,(R u128 (R u126 Z3293 126) 128),(R Z4862 u12 12),(R (R (R Z5453 u27 27) u63 63) u100 100)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5666 u100 100),(R Z268 u5 5),(R Z268 u5 5)⟩,Z2272,Z3866,Z5039⟩,⟨⟨(R u82 Z908 82),(R Z5782 u63 63),(R u82 Z908 82),(R u82 Z908 82)⟩,Z2634,(R (R u69 (R Z4268 u26 26) 69) u100 100),(R Z5211 u27 27)⟩,⟨⟨(R u62 Z1520 62),(R Z7076 u101 101),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2904 u64 64),(R u69 Z4684 69),(R (R Z5357 u26 26) u100 100)⟩,⟨Z1924,Z3422,(R (R Z4902 u12 12) u63 63),(R Z5474 u27 27)⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),(R Z5688 u100 100),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z2347 u77 77) u101 101) u125 125),(R u69 (R Z3996 u12 12) 69),(R (R Z5088 u20 20) u27 27)⟩,⟨⟨Z1041,(R Z5827 u63 63),Z1041,Z1041⟩,(R u60 Z2683 60),(R u69 (R Z4344 u27 27) 69),(R Z5247 u100 100)⟩,⟨⟨Z1718,(R (R Z7332 u77 77) u85 85),Z1718,Z1718⟩,(R u121 Z2956 121),(R Z4774 u12 12),(R Z5377 u26 26)⟩,⟨Z2042,Z3635,(R (R Z4940 u26 26) u100 100),(R (R Z5498 u27 27) u63 63)⟩⟩,⟨⟨⟨Z609,Z5714,Z609,Z609⟩,Z2430,(R u69 Z4084 69),(R (R Z5128 u20 20) u100 100)⟩,⟨⟨Z1221,Z6858,Z1221,Z1221⟩,(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z4489 u100 100),Z5281⟩,⟨⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z7701,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,(R u60 Z3079 60),(R (R Z4810 u12 12) u27 27),(R Z5412 u26 26)⟩,⟨(R u121 Z2121 121),Z3739,(R Z4962 u27 27),(R (R Z5531 u63 63) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5583 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z2240,Z3827,Z5013⟩,⟨⟨(R u7 Z723 7),Z5762,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2544 121),(R u69 (R Z4180 u20 20) 69),(R (R Z5193 u26 26) u27 27)⟩,⟨⟨Z1470,(R (R Z6934 u70 70) u85 85),Z1470,Z1470⟩,Z2852,(R u69 Z4604 69),(R (R Z5322 u26 26) u27 27)⟩,⟨⟨Z1834,Z7844,Z1834,Z1834⟩,Z3319,(R Z4869 u12 12),(R Z5457 u27 27)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5671 u63 63) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z2293 u100 100) u124 124),Z3875,(R Z5046 u63 63)⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),Z5797,(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,Z2663,(R u69 (R Z4284 u26 26) 69),(R Z5215 u27 27)⟩,⟨⟨Z1592,(R Z7185 u77 77),Z1592,Z1592⟩,(R Z2927 u118 118),(R u69 Z4712 69),(R (R (R Z5362 u26 26) u63 63) u100 100)⟩,⟨Z1931,Z3456,(R Z4911 u20 20),(R Z5478 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R Z5693 u100 100),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,(R u62 Z2358 62),(R u69 (R Z4020 u12 12) 69),(R (R Z5093 u20 20) u27 27)⟩,⟨⟨Z1078,(R Z5842 u63 63),Z1078,Z1078⟩,Z2705,(R (R u69 Z4376 69) u100 100),(R Z5252 u100 100)⟩,⟨⟨Z1726,(R Z7393 u77 77),Z1726,Z1726⟩,(R u121 Z2963 121),(R (R (R Z4784 u12 12) u26 26) u27 27),(R Z5385 u26 26)⟩,⟨Z2070,Z3658,(R Z4945 u26 26),(R Z5503 u27 27)⟩⟩,⟨⟨⟨Z652,Z5726,Z652,Z652⟩,(R (R Z2451 u79 79) u103 103),(R u69 Z4104 69),(R (R Z5133 u20 20) u100 100)⟩,⟨⟨(R (R Z1234 u72 72) u96 96),Z6865,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,(R u62 Z2774 62),(R (R u69 Z4504 69) u100 100),Z5292⟩,⟨⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z7774,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4838 u12 12) u100 100),(R Z5425 u27 27)⟩,⟨(R Z2162 u58 58),Z3760,Z4972,Z5544⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5656 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u60 Z2245 60),Z3835,Z5017⟩,⟨⟨Z797,Z5769,Z797,Z797⟩,(R (R Z2582 u18 18) u58 58),(R u69 Z4212 69),(R Z5200 u26 26)⟩,⟨⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R Z6976 u70 70) u85 85) u101 101),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,(R (R Z2874 u87 87) u103 103),(R u69 Z4636 69),(R (R Z5328 u26 26) u100 100)⟩,⟨Z1838,Z3351,(R Z4883 u12 12),(R Z5464 u27 27)⟩⟩,⟨⟨⟨Z440,(R Z5677 u100 100),Z440,Z440⟩,Z2316,Z3879,(R Z5062 u20 20)⟩,⟨⟨(R u82 Z997 82),Z5803,(R u82 Z997 82),(R u82 Z997 82)⟩,Z2667,(R u69 (R Z4300 u26 26) 69),(R (R Z5221 u27 27) u63 63)⟩,⟨⟨(R u32 (R u28 Z1611 28) 32),Z7267,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u57 Z2941 57),(R (R Z4739 u12 12) u100 100),(R Z5366 u26 26)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),Z3534,(R Z4921 u26 26),(R Z5485 u27 27)⟩⟩,⟨⟨⟨Z576,(R Z5698 u100 100),Z576,Z576⟩,(R u62 Z2365 62),(R u69 (R Z4040 u12 12) 69),(R (R Z5097 u20 20) u27 27)⟩,⟨⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),Z5857,(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,(R (R Z2718 u100 100) u124 124),(R u69 Z4412 69),Z5264⟩,⟨⟨Z1735,Z7488,Z1735,Z1735⟩,(R u60 (R u57 Z3021 57) 60),(R (R (R Z4801 u12 12) u27 27) u100 100),(R Z5393 u26 26)⟩,⟨(R (R Z2080 u72 72) u103 103),Z3708,(R Z4952 u27 27),(R Z5522 u100 100)⟩⟩,⟨⟨⟨Z663,Z5739,Z663,Z663⟩,(R Z2477 u64 64),(R u69 (R Z4124 u20 20) 69),(R Z5149 u20 20)⟩,⟨⟨(R u121 Z1265 121),Z6878,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 Z2783 62),(R u69 Z4528 69),Z5300⟩,⟨⟨Z1822,Z7799,Z1822,Z1822⟩,(R u62 Z3191 62),(R (R Z4842 u12 12) u100 100),(R (R Z5444 u27 27) u100 100)⟩,⟨(R (R Z2187 u110 110) u122 122),Z3776,(R Z4992 u100 100),Z5556⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z5660 u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u60 Z2254 60),Z3860,Z5030⟩,⟨⟨(R u1 Z823 1),Z5775,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u82 Z2596 82),(R u69 Z4244 69),(R Z5205 u26 26)⟩,⟨⟨(R u62 Z1509 62),(R (R Z7056 u77 77) u85 85),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2884,(R u69 Z4656 69),(R (R Z5353 u26 26) u100 100)⟩,⟨Z1874,Z3378,(R (R Z4893 u12 12) u63 63),(R Z5469 u27 27)⟩⟩,⟨⟨⟨Z482,(R Z5682 u100 100),Z482,Z482⟩,(R (R (R Z2342 u101 101) u110 110) u125 125),(R u69 (R (R Z3980 u12 12) u20 20) 69),(R (R Z5078 u20 20) u26 26)⟩,⟨⟨(R u82 Z1012 82),Z5811,(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2672,(R (R u69 (R Z4324 u27 27) 69) u100 100),Z5230⟩,⟨⟨(R u1 Z1663 1),(R Z7298 u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2946 57),(R (R (R Z4756 u12 12) u20 20) u100 100),(R (R Z5372 u26 26) u63 63)⟩,⟨(R u7 Z1990 7),Z3615,Z4934,(R Z5491 u27 27)⟩⟩,⟨⟨⟨Z585,Z5710,Z585,Z585⟩,Z2402,(R u69 (R Z4064 u27 27) 69),(R (R Z5103 u20 20) u100 100)⟩,⟨⟨(R u7 Z1145 7),Z6615,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2740,(R Z4473 u100 100),Z5274⟩,⟨⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z7665 u85 85),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R u121 Z3057 121),(R (R Z4806 u12 12) u27 27),(R Z5400 u26 26)⟩,⟨(R u57 Z2089 57),Z3716,(R Z4957 u27 27),(R Z5526 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z5746 u63 63),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,Z2507,(R (R u69 (R Z4144 u20 20) 69) u100 100),(R Z5165 u20 20)⟩,⟨⟨(R Z1388 u92 92),(R Z6897 u70 70),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u62 Z2790 62),(R u69 (R Z4552 u63 63) 69),(R Z5309 u63 63)⟩,⟨⟨Z1826,Z7810,Z1826,Z1826⟩,(R u128 Z3246 128),(R (R (R Z4848 u12 12) u63 63) u100 100),(R (R Z5448 u27 27) u100 100)⟩,⟨Z2219,Z3783,(R Z4996 u100 100),Z5566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5577,(R u1 Z15 1),(R u1 Z15 1)⟩,Z2237,Z3806,Z5007⟩,⟨⟨(R u7 Z719 7),Z5758,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2522 57),(R u69 (R Z4168 u20 20) 69),(R (R Z5186 u20 20) u63 63)⟩,⟨⟨Z1461,(R (R (R Z6920 u70 70) u77 77) u85 85),Z1461,Z1461⟩,Z2829,(R u69 Z4572 69),(R (R Z5319 u26 26) u27 27)⟩,⟨⟨Z1831,Z7825,Z1831,Z1831⟩,(R u128 (R u126 Z3304 126) 128),(R Z4863 u12 12),(R Z5454 u27 27)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5667 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,Z2275,Z3868,(R Z5041 u63 63)⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R Z5787 u63 63),(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,Z2660,(R u69 (R Z4272 u26 26) 69),(R Z5212 u27 27)⟩,⟨⟨Z1553,Z7078,Z1553,Z1553⟩,Z2911,(R u69 (R Z4692 u63 63) 69),(R (R Z5358 u26 26) u100 100)⟩,⟨Z1925,Z3427,(R (R Z4905 u20 20) u26 26),(R Z5475 u27 27)⟩⟩,⟨⟨⟨Z493,(R Z5689 u100 100),Z493,Z493⟩,(R u62 Z2351 62),(R (R u69 (R Z4004 u12 12) 69) u100 100),(R (R (R Z5090 u20 20) u27 27) u100 100)⟩,⟨⟨(R Z1044 u5 5),Z5828,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2693,(R u69 (R Z4348 u27 27) 69),(R Z5248 u100 100)⟩,⟨⟨Z1720,(R Z7367 u77 77),Z1720,Z1720⟩,(R u121 Z2957 121),(R Z4778 u12 12),(R Z5379 u26 26)⟩,⟨Z2044,Z3639,(R Z4941 u26 26),(R Z5499 u27 27)⟩⟩,⟨⟨⟨Z615,(R Z5716 u63 63),Z615,Z615⟩,Z2433,(R u69 Z4092 69),(R (R Z5129 u20 20) u100 100)⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z6859,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R u69 Z4492 69) u100 100),Z5282⟩,⟨⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z7727,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R (R Z4812 u12 12) u27 27) u63 63),(R (R Z5414 u26 26) u63 63)⟩,⟨(R (R Z2131 u73 73) u97 97),Z3754,(R (R Z4965 u27 27) u63 63),Z5532⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5653 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z2241,Z3829,Z5014⟩,⟨⟨(R u7 Z725 7),Z5763,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2556 u81 81) u97 97),(R u69 (R (R Z4188 u20 20) u63 63) 69),(R Z5194 u26 26)⟩,⟨⟨Z1471,(R (R Z6940 u70 70) u101 101),Z1471,Z1471⟩,Z2853,(R u69 Z4624 69),(R (R Z5323 u26 26) u27 27)⟩,⟨⟨Z1835,Z7851,Z1835,Z1835⟩,Z3323,(R Z4871 u12 12),(R Z5458 u27 27)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5673 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z2294 u100 100) u124 124),Z3876,Z5048⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5798,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z2664,(R u69 (R Z4288 u26 26) 69),(R Z5216 u27 27)⟩,⟨⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z7227 u85 85),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u57 Z2938 57),(R u69 (R Z4720 u63 63) 69),(R Z5363 u26 26)⟩,⟨Z1937,Z3503,(R Z4913 u20 20),(R (R Z5480 u27 27) u63 63)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z5694 u100 100),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,(R u62 Z2360 62),(R u69 (R Z4024 u12 12) 69),(R (R Z5094 u20 20) u27 27)⟩,⟨⟨Z1079,(R Z5846 u63 63),Z1079,Z1079⟩,(R (R Z2713 u100 100) u124 124),(R u69 Z4392 69),(R Z5254 u100 100)⟩,⟨⟨Z1729,Z7440,Z1729,Z1729⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4787 u12 12) u26 26) u100 100),(R Z5387 u26 26)⟩,⟨(R (R Z2077 u100 100) u103 103),Z3665,(R Z4947 u26 26),(R (R Z5505 u27 27) u63 63)⟩⟩,⟨⟨⟨Z653,Z5727,Z653,Z653⟩,(R (R Z2452 u79 79) u103 103),(R u69 Z4108 69),(R (R Z5134 u20 20) u100 100)⟩,⟨⟨Z1235,Z6867,Z1235,Z1235⟩,(R u62 Z2777 62),(R (R u69 (R Z4512 u63 63) 69) u100 100),Z5295⟩,⟨⟨Z1819,Z7791,Z1819,Z1819⟩,(R u62 Z3181 62),(R (R Z4839 u12 12) u100 100),(R Z5427 u27 27)⟩,⟨Z2177,Z3762,Z4973,Z5547⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5657 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u60 Z2248 60),Z3854,Z5018⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5770,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,(R (R Z2585 u18 18) u58 58),(R u69 Z4224 69),(R Z5201 u26 26)⟩,⟨⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R Z7031 u70 70),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,(R (R Z2875 u87 87) u103 103),(R u69 Z4640 69),(R Z5335 u26 26)⟩,⟨Z1839,Z3353,(R (R Z4888 u12 12) u63 63),(R Z5466 u27 27)⟩⟩,⟨⟨⟨Z458,(R (R Z5679 u63 63) u100 100),Z458,Z458⟩,Z2318,Z3881,(R (R Z5072 u20 20) u63 63)⟩,⟨⟨(R u82 Z999 82),Z5804,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u60 Z2668 60),(R u69 (R Z4304 u26 26) 69),Z5224⟩,⟨⟨(R u32 (R u28 Z1612 28) 32),(R Z7278 u101 101),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u57 Z2942 57),(R Z4741 u12 12),(R Z5368 u26 26)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),Z3589,(R Z4922 u27 27),(R Z5488 u27 27)⟩⟩,⟨⟨⟨Z579,(R Z5699 u100 100),Z579,Z579⟩,(R u62 Z2367 62),(R u69 (R Z4052 u20 20) 69),(R (R Z5098 u20 20) u27 27)⟩,⟨⟨(R u7 Z1132 7),(R Z5859 u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2719,(R u69 (R Z4420 u63 63) 69),Z5265⟩,⟨⟨Z1755,Z7610,Z1755,Z1755⟩,(R u57 Z3032 57),(R (R Z4802 u12 12) u27 27),(R Z5394 u26 26)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z3710,(R (R Z4954 u27 27) u100 100),(R Z5523 u100 100)⟩⟩,⟨⟨⟨Z676,Z5740,Z676,Z676⟩,(R Z2480 u64 64),(R u69 (R (R Z4128 u20 20) u26 26) 69),(R Z5150 u20 20)⟩,⟨⟨(R u121 Z1268 121),Z6879,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 Z2786 62),(R u69 Z4532 69),(R Z5302 u63 63)⟩,⟨⟨Z1823,Z7801,Z1823,Z1823⟩,(R u62 Z3193 62),(R (R Z4843 u12 12) u100 100),(R (R Z5445 u27 27) u100 100)⟩,⟨(R (R Z2188 u110 110) u122 122),Z3778,(R Z4993 u100 100),Z5559⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R Z5663 u100 100),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R u60 Z2256 60),Z3861,Z5036⟩,⟨⟨(R u82 Z901 82),Z5776,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u82 Z2602 82),(R u69 (R Z4252 u63 63) 69),(R (R Z5207 u26 26) u63 63)⟩,⟨⟨(R u62 Z1510 62),(R (R Z7062 u77 77) u101 101),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2888,(R u69 (R Z4672 u63 63) 69),(R (R Z5354 u26 26) u100 100)⟩,⟨Z1879,Z3382,(R Z4894 u12 12),(R Z5470 u27 27)⟩⟩,⟨⟨⟨Z485,(R Z5683 u100 100),Z485,Z485⟩,(R (R (R Z2344 u77 77) u110 110) u125 125),(R u69 (R Z3984 u12 12) 69),(R (R Z5079 u20 20) u26 26)⟩,⟨⟨(R Z1021 u92 92),(R Z5815 u63 63),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u60 Z2674 60),(R u69 (R Z4328 u27 27) 69),Z5231⟩,⟨⟨(R u1 Z1666 1),(R (R Z7301 u77 77) u101 101),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2947 57),(R (R (R Z4767 u12 12) u20 20) u63 63),(R Z5373 u26 26)⟩,⟨(R u7 Z1992 7),Z3619,(R Z4936 u63 63),(R Z5494 u27 27)⟩⟩,⟨⟨⟨(R Z593 u92 92),Z5711,(R Z593 u92 92),(R Z593 u92 92)⟩,Z2403,(R u69 Z4068 69),(R Z5111 u20 20)⟩,⟨⟨Z1182,Z6695,Z1182,Z1182⟩,Z2741,(R (R u69 Z4476 69) u100 100),(R Z5276 u63 63)⟩,⟨⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z7669 u85 85),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R u121 Z3058 121),(R (R Z4807 u12 12) u27 27),(R (R Z5407 u26 26) u63 63)⟩,⟨(R u57 Z2095 57),Z3733,(R Z4958 u27 27),(R Z5527 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),Z5747,(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,(R u57 Z2509 57),(R u69 (R Z4148 u20 20) 69),(R Z5172 u20 20)⟩,⟨⟨(R Z1389 u92 92),(R Z6909 u70 70),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u62 Z2792 62),(R u69 Z4556 69),(R (R (R Z5315 u26 26) u27 27) u100 100)⟩,⟨⟨Z1827,Z7813,Z1827,Z1827⟩,Z3257,(R Z4859 u12 12),(R (R Z5449 u27 27) u100 100)⟩,⟨Z2222,Z3789,(R Z4999 u100 100),Z5572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5578,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z2238,Z3823,Z5008⟩,⟨⟨(R u7 Z720 7),(R Z5760 u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2535 121),(R u69 (R Z4172 u20 20) 69),(R (R Z5189 u20 20) u63 63)⟩,⟨⟨Z1464,(R (R (R Z6926 u70 70) u77 77) u101 101),Z1464,Z1464⟩,Z2831,(R u69 Z4580 69),(R (R Z5320 u26 26) u27 27)⟩,⟨⟨Z1832,Z7828,Z1832,Z1832⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R Z4864 u12 12),(R Z5455 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z5668 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z2281,Z3873,Z5042⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z5789,(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,Z2661,(R u69 (R Z4276 u26 26) 69),(R Z5213 u27 27)⟩,⟨⟨(R u32 Z1555 32),Z7168,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u128 Z2912 128),(R u69 Z4700 69),(R (R Z5359 u26 26) u100 100)⟩,⟨Z1928,Z3446,(R (R Z4906 u20 20) u27 27),(R Z5476 u27 27)⟩⟩,⟨⟨⟨(R (R Z514 u12 12) u27 27),(R Z5690 u100 100),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R u62 Z2354 62),(R u69 (R Z4008 u12 12) 69),(R (R Z5091 u20 20) u27 27)⟩,⟨⟨(R Z1046 u5 5),Z5838,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2696,(R u69 (R Z4360 u27 27) 69),(R Z5250 u100 100)⟩,⟨⟨Z1723,(R Z7375 u77 77),Z1723,Z1723⟩,(R u121 Z2961 121),(R Z4781 u12 12),(R (R Z5381 u26 26) u63 63)⟩,⟨Z2046,Z3649,(R Z4942 u26 26),(R Z5500 u27 27)⟩⟩,⟨⟨⟨Z618,Z5719,Z618,Z618⟩,Z2439,(R u69 Z4096 69),(R (R Z5130 u20 20) u100 100)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z6861,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R u69 Z4496 69) u100 100),Z5286⟩,⟨⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z7728,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4814 u12 12) u100 100),(R (R Z5419 u27 27) u100 100)⟩,⟨(R Z2157 u58 58),Z3756,(R Z4967 u100 100),Z5538⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5654 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z2242,Z3830,Z5015⟩,⟨⟨Z758,(R Z5767 u63 63),Z758,Z758⟩,Z2560,(R u69 (R Z4192 u26 26) 69),(R Z5197 u26 26)⟩,⟨⟨Z1472,(R Z6942 u70 70),Z1472,Z1472⟩,Z2856,(R u69 Z4628 69),(R (R Z5324 u26 26) u27 27)⟩,⟨Z1836,Z3335,(R (R Z4875 u12 12) u63 63),(R Z5459 u27 27)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5674 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,Z2295,Z3877,(R Z5050 u63 63)⟩,⟨⟨Z952,Z5799,Z952,Z952⟩,Z2665,(R u69 (R Z4292 u26 26) 69),(R Z5218 u27 27)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z7262,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R u57 Z2939 57),(R Z4734 u12 12),(R Z5364 u26 26)⟩,⟨Z1945,Z3524,(R Z4914 u20 20),(R Z5481 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z5695 u100 100),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,(R u62 Z2362 62),(R u69 (R Z4028 u12 12) 69),(R (R Z5095 u20 20) u27 27)⟩,⟨⟨(R Z1098 u18 18),Z5853,(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R Z2714 u124 124),(R u69 Z4400 69),(R Z5255 u100 100)⟩,⟨⟨Z1731,Z7457,Z1731,Z1731⟩,Z3018,(R (R (R Z4798 u12 12) u26 26) u63 63),(R (R Z5389 u26 26) u63 63)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z3674,(R Z4949 u26 26),(R (R Z5507 u27 27) u63 63)⟩⟩,⟨⟨⟨Z654,(R Z5731 u63 63),Z654,Z654⟩,Z2463,(R u69 Z4112 69),(R (R Z5135 u20 20) u100 100)⟩,⟨⟨(R u57 Z1253 57),Z6874,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u62 Z2780 62),(R u69 Z4516 69),Z5298⟩,⟨⟨Z1820,Z7792,Z1820,Z1820⟩,(R u62 Z3182 62),(R (R Z4840 u12 12) u100 100),(R (R Z5430 u27 27) u63 63)⟩,⟨(R (R Z2183 u110 110) u122 122),Z3763,Z4975,Z5552⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z5658 u100 100),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u60 Z2250 60),Z3858,(R Z5020 u63 63)⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z5771,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,(R (R Z2586 u18 18) u58 58),(R u69 Z4232 69),(R Z5203 u26 26)⟩,⟨⟨(R (R (R Z1499 u77 77) u85 85) u125 125),(R Z7032 u70 70),(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,(R (R Z2876 u87 87) u103 103),(R u69 (R Z4648 u63 63) 69),(R Z5337 u26 26)⟩,⟨Z1844,Z3375,(R Z4889 u12 12),(R Z5467 u27 27)⟩⟩,⟨⟨⟨Z478,(R Z5680 u100 100),Z478,Z478⟩,Z2319,(R u69 (R Z3914 u27 27) 69),(R (R (R Z5073 u20 20) u26 26) u27 27)⟩,⟨⟨(R u82 Z1000 82),Z5807,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2669,(R u69 (R (R Z4312 u26 26) u63 63) 69),Z5225⟩,⟨⟨(R u32 (R u28 Z1623 28) 32),Z7287,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u57 Z2943 57),(R Z4747 u12 12),(R Z5369 u26 26)⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),Z3591,Z4931,(R Z5489 u27 27)⟩⟩,⟨⟨⟨Z581,(R Z5702 u100 100),Z581,Z581⟩,(R u62 Z2368 62),(R u69 Z4056 69),(R (R Z5099 u20 20) u27 27)⟩,⟨⟨(R u7 Z1137 7),(R Z6095 u70 70),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2723,(R Z4469 u100 100),Z5271⟩,⟨⟨(R (R Z1759 u97 97) u100 100),(R Z7634 u85 85),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u121 Z3055 121),(R (R Z4803 u12 12) u27 27),(R (R Z5396 u26 26) u63 63)⟩,⟨Z2083,Z3712,(R Z4955 u27 27),(R Z5524 u100 100)⟩⟩,⟨⟨⟨Z677,(R Z5742 u63 63),Z677,Z677⟩,(R u128 Z2500 128),(R u69 (R (R Z4132 u20 20) u27 27) 69),(R Z5158 u20 20)⟩,⟨⟨(R u121 Z1274 121),(R (R Z6889 u70 70) u85 85),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2787 62),(R u69 Z4540 69),Z5304⟩,⟨⟨Z1824,(R Z7806 u101 101),Z1824,Z1824⟩,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R Z4845 u12 12) u100 100),(R (R Z5446 u27 27) u100 100)⟩,⟨Z2212,Z3780,(R Z4994 u100 100),Z5560⟩⟩⟩,⟨⟨⟨⟨Z263,(R Z5664 u100 100),Z263,Z263⟩,(R u60 Z2259 60),Z3862,Z5037⟩,⟨⟨(R u82 Z903 82),(R Z5778 u63 63),(R u82 Z903 82),(R u82 Z903 82)⟩,(R (R Z2607 u118 118) u122 122),(R u69 (R (R Z4256 u26 26) u27 27) 69),(R Z5208 u27 27)⟩,⟨⟨(R u62 (R u32 Z1515 32) 62),(R Z7064 u77 77),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R Z2899 u64 64),(R u69 Z4676 69),(R (R Z5355 u26 26) u100 100)⟩,⟨Z1885,Z3384,(R (R Z4897 u12 12) u63 63),(R (R Z5472 u27 27) u63 63)⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R Z5684 u100 100),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R u69 (R (R Z3988 u12 12) u26 26) 69),(R (R Z5083 u20 20) u26 26)⟩,⟨⟨Z1032,Z5818,Z1032,Z1032⟩,(R u60 Z2677 60),(R u69 (R Z4332 u27 27) 69),Z5232⟩,⟨⟨(R u1 Z1672 1),(R Z7303 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4769 u12 12) u27 27),(R Z5374 u26 26)⟩,⟨Z2030,Z3620,(R (R Z4937 u26 26) u27 27),(R Z5495 u27 27)⟩⟩,⟨⟨⟨(R Z597 u92 92),Z5712,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z2426 u63 63),(R (R u69 Z4076 69) u100 100),(R (R Z5114 u20 20) u63 63)⟩,⟨⟨(R u32 Z1197 32),(R Z6764 u77 77),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2744,(R (R u69 Z4484 69) u100 100),Z5278⟩,⟨⟨Z1773,(R Z7682 u85 85),Z1773,Z1773⟩,(R u121 Z3059 121),(R (R Z4808 u12 12) u27 27),(R Z5408 u26 26)⟩,⟨(R u121 Z2112 121),Z3735,(R Z4959 u27 27),(R Z5528 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),Z5754,(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z703 u70 70) u77 77) u94 94) u110 110)⟩,(R u57 Z2512 57),(R u69 (R Z4152 u20 20) 69),(R Z5178 u20 20)⟩,⟨⟨(R Z1390 u92 92),(R (R Z6911 u70 70) u101 101),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2825,(R u69 Z4560 69),(R (R Z5316 u26 26) u27 27)⟩,⟨⟨Z1828,Z7815,Z1828,Z1828⟩,(R Z3263 u125 125),(R Z4860 u12 12),(R (R Z5450 u27 27) u100 100)⟩,⟨Z2224,Z3801,Z5002,Z5573⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15147 ok15147)
