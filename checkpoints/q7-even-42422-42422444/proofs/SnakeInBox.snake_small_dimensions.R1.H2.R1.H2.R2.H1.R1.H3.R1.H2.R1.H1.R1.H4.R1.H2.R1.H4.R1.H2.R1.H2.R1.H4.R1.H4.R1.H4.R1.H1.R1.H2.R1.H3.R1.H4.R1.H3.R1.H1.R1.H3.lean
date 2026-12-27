import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s37705 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 120409073885339) (lf 123154362990688) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325099) (lf 981883681659109428) (lf 12819325099) (lf 12819325099)) (node (lf 1008925627905638552) (lf 7231790286609372577804) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (node (lf 123705863938201) (lf 819738701910687768) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295867589) (lf 981884782378696758) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401457250336) (lf 8781623037976501747732) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9731940489) (lf 810731505138958360) (lf 9731940489) (lf 9731940489)) (node (lf 129204361732267) (lf 810733701679185948) (lf 129204361732267) (lf 129204361732267)) (node (lf 114362968260804) (lf 963886876543598676) (lf 114362968260804) (lf 114362968260804)) (node (lf 139654017663150) (lf 7969885240535582031904) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 47830836387863) (lf 1144013270727770164) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187619) (lf 963864885103083564) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 8053981284) (lf 48933972254741) (lf 48933972254741)) (lf 3162371))) (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 1279039888305586188) (lf 8053899275) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8523341879) (lf 1053941275965571124) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3359083) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12013838499) (lf 9371864807339775852568) (lf 12013838499) (lf 12013838499)) (node (lf 14564253893) (lf 1053942375879884854) (lf 14564253893) (lf 14564253893)) (node (lf 6913024067) (lf 7969849206241004863510) (lf 6913024067) (lf 6913024067))) (node (node (lf 1812127763) (lf 954848891969896476) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 8043735265026314502172) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1144030862041202772) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7969786166841337839658) (lf 974899) (lf 974899))) (node (node (lf 6715326495144419672198) (lf 100064618741814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187621) (lf 6863008549512073887796) (lf 3557187621) (lf 3557187621)) (node (lf 65427317923927) (lf 855771897982861344) (lf 65427317923927) (lf 65427317923927)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 6375596059) (lf 702645111464624152) (lf 6375596059) (lf 6375596059)) (node (lf 1144019320927797406) (lf 837769593765707830) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424664121374) (lf 7674701295563557027852) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 253963) (lf 3424627) (lf 253963) (lf 253963)) (node (lf 12148056227) (lf 963853891194765336) (lf 12148056227) (lf 12148056227)) (node (lf 1712265) (lf 1008908579166224442) (lf 1712265) (lf 1712265)) (node (lf 13208364209366475784230) (lf 7010510430214329516058) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 29139004465171) (lf 94567329103916) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 85769423994908) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540220432) (lf 117655261184086) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 8191246185913173721150) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 112159515148364) (lf 1677893641) (lf 1677893641)) (node (lf 34638307680295) (lf 837768493582991412) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976533143) (lf 7969660047360073564168) (lf 122609976533143) (lf 122609976533143)) (lf 3277079))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 18144022470681) (lf 7896017195049270280216) (lf 18144022470681) (lf 18144022470681)) (node (lf 13624729795) (lf 8634031089679745056822) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 7010510426915794632724) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1433735) (lf 3441021) (lf 1433735) (lf 1433735)) (node (lf 11879637157) (lf 83570937610264) (lf 11879637157) (lf 11879637157)) (node (lf 8043708269824413548682) (lf 1008918474770874444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 7969741125347505913888) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 99516339658901) (lf 1008905279020367883) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 819749696892747820) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 119854821326938) (lf 6107586627) (lf 6107586627)) (lf 1693419988264583256)) (node (node (lf 972861642219094152) (lf 117657073139798) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 450613) (lf 954862083760619572) (lf 450613) (lf 450613)) (node (lf 66526963769429) (lf 7231979435594699227144) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3424565) (lf 155659) (lf 155659)) (node (lf 8043492070650799079562) (lf 9329049700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855786745484361882) (lf 9371927873127721943092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275530) (lf 7969660049559096819724) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 221195) (lf 3440993) (lf 221195) (lf 221195)) (node (lf 8264866511433774596240) (lf 9371765728147973521432) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 954875284410613892) (lf 1008906379606097974) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025113761) (lf 7969687076654419230742) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10805715081) (lf 963853892201398296) (lf 10805715081) (lf 10805715081)) (node (lf 129204361715875) (lf 6863008536317934354460) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968211596) (lf 981901275053113428) (lf 114362968211596) (lf 114362968211596)) (node (lf 1144045712696787118) (lf 8781650066171335786528) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84023517546404981246148614) (lf 954863182198259723) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840803) (lf 981879284820557868) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486509076) (lf 8053981286) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3252619))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 10537361557) (lf 128652189565034) (lf 10537361557) (lf 10537361557)) (node (lf 96114251522628260181950494) (lf 1053941276368257076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034719) (lf 7969687071156861091852) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 15235080355) (lf 954846690597830680) (lf 15235080355) (lf 15235080355)) (node (lf 1712327) (lf 1144014369366933558) (lf 1712327) (lf 1712327)) (node (lf 128658095751330) (lf 7674728322658879438870) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 10403094675) (lf 85771235917852) (lf 10403094675) (lf 10403094675)) (node (lf 1351106279510409228) (lf 8634031075386093895708) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13893198023) (lf 116556286525524) (lf 13893198023) (lf 13893198023)) (node (lf 13651122103079349665842) (lf 7969903260431649685546) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7896026205551422750854) (lf 100064887242806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170917) (lf 8043600170231632674868) (lf 12148170917) (lf 12148170917)) (node (lf 52232641372183) (lf 1071978764957499486) (lf 52232641372183) (lf 52232641372183)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3375437) (lf 10000343173) (lf 10000343173)) (node (lf 10805829787) (lf 9371648634557661675544) (lf 10805829787) (lf 10805829787)) (node (lf 4228259873) (lf 8043699250522946633782) (lf 4228259873) (lf 4228259873)) (node (lf 123710025195727) (lf 8191327223218675843084) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 810742502000967812) (lf 981868289704280088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 102262635282490) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 7969786158045244817434) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46731190542357) (lf 819754097556504628) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 85769960947740) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 117655261200470) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 8191327250706466537534) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 1008922874092453972) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841239) (lf 7822338320538517733428) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 7969669054559328321544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244315))) (node (node (node (lf 1368199) (lf 3490135) (lf 1368199) (lf 1368199)) (node (lf 53328528777241) (lf 810731502655930392) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 8043744286519220420662) (lf 15235375299) (lf 15235375299)) (node (lf 8265145767599913156766) (lf 7969786154746709934100) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (node (lf 1450151) (lf 1143997876692516888) (lf 1450151) (lf 1450151)) (node (lf 1679437) (lf 112158239932492) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 7969759139746015428640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 98965107032116) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 7822257251347178405932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 119854821408858) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640414)) (node (node (lf 32437673631771) (lf 117655797940235) (lf 32437673631771) (lf 32437673631771)) (node (lf 434201) (lf 954862085102796852) (lf 434201) (lf 434201)) (node (lf 12691792317210438565912) (lf 7453367386077380771848) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227943)))) (node (node (node (node (lf 548883) (lf 3211577) (lf 548883) (lf 548883)) (node (lf 1286173) (lf 9329115236) (lf 1286173) (lf 1286173)) (node (lf 1482925) (lf 1008905280094470196) (lf 1482925) (lf 1482925)) (node (lf 122610245066955) (lf 6051207673089068548108) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1269899) (lf 3391845) (lf 1269899) (lf 1269899)) (node (lf 1008894837687255184) (lf 837753100420202520) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 12027736546106338197510) (lf 1053942375477182518) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709958062240) (lf 6272631657866327261206) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 14027071633) (lf 83572212760600) (lf 14027071633) (lf 14027071633)) (node (lf 8633859947400709554314) (lf 819740900799725596) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 1008922872817385556) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792661942320) (lf 7969849213937586257956) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 100615582834835) (lf 981884783653765174) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550840499) (lf 94566053871660) (lf 12550840499) (lf 12550840499)) (node (lf 118761551708356) (lf 1144042956669255786) (lf 118761551708356) (lf 118761551708356)) (lf 3326211))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 720662262378037388) (lf 139647037456504) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551866543) (lf 1144013269855240244) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701855) (lf 7674566187574735667212) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 6346382602072256233604) (lf 3309935) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351717) (lf 954846691940007960) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 954865382295502906) (lf 1630345) (lf 1630345)) (node (lf 13134604253569890156580) (lf 8781623039076013375510) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 12013723795) (lf 810742500255236140) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 963856090218020892) (lf 11611234469) (lf 11611234469)) (node (lf 16040714439) (lf 981902374564741206) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 7969849220534656024624) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 102261426962443) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517749035156) (lf 8633895980591412068404) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110881991) (lf 6493884492663606050824) (lf 122610110881991) (lf 122610110881991)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 10671579287) (lf 7895981166252251250712) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 8633995060882726027318) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862871) (lf 7969669061156398088212) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 10847144907794593103878) (lf 1008889886931681304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 102262635364410) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630361895557480490) (lf 8781505947684724785178) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46732801122309) (lf 954862086109429812) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449468967) (lf 7822230229749414133804) (lf 7449468967) (lf 7449468967)) (node (lf 15101206673) (lf 1053959968602800214) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 8781623067663315697738) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280507029) (lf 116556286296071) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322647) (lf 918833286875807796) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 7305604282303086018568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2214797329) (lf 9371756720948718764056) (lf 2214797329) (lf 2214797329)) (node (lf 55531042086981) (lf 8634040096878999814198) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371950412022486253726) (lf 8191210134026410508308) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 2214731789) (lf 3473791) (lf 2214731789) (lf 2214731789)) (node (lf 1450121) (lf 6715425576528734748700) (lf 1450121) (lf 1450121)) (node (lf 44535388872717) (lf 1144026463994773580) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 8781442900588476366880) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6641530511650192507012) (lf 1053941278180196404) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703057) (lf 918828890037256236) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 123153356210272) (lf 14430134467) (lf 14430134467)) (lf 140204310388959)) (node (node (lf 50031738740763) (lf 119856096378970) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405189058061565976) (lf 963869283015376948) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 119311441764505) (lf 5534689831825006821388) (lf 119311441764505) (lf 119311441764505)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 18143888187405) (lf 7517028363) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1053941275965554740) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 7231799293808627335180) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 42333143965709) (lf 3539301) (lf 42333143965709) (lf 42333143965709)) (node (lf 3422855203) (lf 9371783742546483036184) (lf 3422855203) (lf 3422855203)) (node (lf 14430036163) (lf 1053942375477198902) (lf 14430036163) (lf 14430036163)) (node (lf 1859683) (lf 6494019608349008805910) (lf 1859683) (lf 1859683))) (node (node (lf 1543675923) (lf 810733703893778460) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1144030862041186388) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 7969849215037097885734) (lf 958547) (lf 958547))) (node (node (lf 118209782161559) (lf 100062403674119) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 1053936878858616876) (lf 12282388643) (lf 12282388643)) (node (lf 118761551593620) (lf 765688910319009804) (lf 118761551593620) (lf 118761551593620)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 4228128799) (lf 6862891440528599253016) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 8264979114614571089974) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364451407) (lf 7453250294686092181516) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 7527046286980775231620) (lf 3457393) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55528357404677) (lf 963853889852588056) (lf 55528357404677) (lf 55528357404677)) (node (lf 1777861) (lf 8265105217603160948794) (lf 1777861) (lf 1777861)) (node (lf 61029808136231) (lf 7305631313796454940698) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7748434236364146507923) (lf 94567328956460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686285) (lf 1008892086491807772) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 1008923971792142422) (lf 62128917192781) (lf 62128917192781)) (node (lf 991349) (lf 8191327243009885143088) (lf 991349) (lf 991349))) (node (node (lf 48929945346057) (lf 102263910498362) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309031) (lf 7822257255745224917044) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 7674476113383164837896) (lf 122609976631495) (lf 122609976631495)) (lf 3195157))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 14966579351) (lf 6715425574329711493144) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8043735279319965663286) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 6493974571253223391252) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302667) (lf 3219847) (lf 1302667) (lf 1302667)) (node (lf 11745419427) (lf 83570400722968) (lf 11745419427) (lf 11745419427)) (node (lf 129207314784459) (lf 954875279242330188) (lf 129207314784459) (lf 129207314784459)) (node (lf 129207851638955) (lf 8191327230915257237530) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108257235091) (lf 981883683873701940) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 7527091331768779194412) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1008926170144309338) (lf 6107603027) (lf 6107603027)) (lf 17114783927)) (node (node (lf 88520954912905) (lf 1144030862913814612) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107989974220161174) (lf 9371864822732938641460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106603545) (lf 6272631650169745866760) (lf 48934106603545) (lf 48934106603545)) (lf 3522845))) (node (node (node (lf 10268778629) (lf 3539291) (lf 10268778629) (lf 10268778629)) (node (lf 88521357631641) (lf 7896026202248525037592) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953940561512599404548) (lf 8265123229802647207990) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332689952801) (lf 7674755343157132083220) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957257) (lf 9060679691) (lf 5435957257) (lf 5435957257)) (node (lf 58827831877675) (lf 7896017197248293535772) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 963886875201421396) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361574202983892762670) (lf 7969849211738563002400) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7822230220957683957892) (lf 98964099989515) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457409680) (lf 954857685848326188) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 1144037459111116896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204243271870)) (node (node (lf 85232590957989897410068490) (lf 119856096542810) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 963869284357554228) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272277) (lf 6124985642184786214924) (lf 15101272277) (lf 15101272277)) (lf 3457325))))) (node (node (node (node (node (lf 155653) (lf 3277107) (lf 155653) (lf 155653)) (node (lf 120409073901723) (lf 123154631426144) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 8634058110177997701172) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139))) (node (node (lf 1253513) (lf 3342687) (lf 1253513) (lf 1253513)) (node (lf 123705863938193) (lf 8633895965198249279512) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758931077) (lf 1008906378800791606) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401054597152) (lf 5903651740395191353366) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 10805715085) (lf 819738704125280280) (lf 10805715085) (lf 10805715085)) (node (lf 102815948431523) (lf 8633886960198017777692) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 9371909876321398472788) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407344681134) (lf 7969903254934091546656) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 47832447000599) (lf 837769595577647158) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 963864886311043116) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623812) (lf 139646433427556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3187075))) (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 88521223397525) (lf 9329115238) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523341871) (lf 98963563528244) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034775) (lf 6493947545257412608012) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235063971) (lf 7896161310237346398232) (lf 15235063971) (lf 15235063971)) (node (lf 1630405) (lf 1053942376416755766) (lf 1630405) (lf 1630405)) (node (lf 6913024035) (lf 8191210135125922136086) (lf 6913024035) (lf 6913024035))) (node (node (lf 5570224147) (lf 954848892238331932) (lf 5570224147) (lf 5570224147)) (node (lf 1351106279510458404) (lf 8265096193911231774748) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 1053958868554301524) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 7231979454286396899370) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 100063611633671) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187605) (lf 7527091336166825705524) (lf 3557187605) (lf 3557187605)) (node (lf 52232775720983) (lf 999887086058979360) (lf 52232775720983) (lf 52232775720983)) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 4228112407) (lf 702645111598841880) (lf 4228112407) (lf 4228112407)) (node (lf 9371806279240076607646) (lf 837769594302578742) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 105785658228184424395685918) (lf 7969849200743446724620) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 385035) (lf 3473779) (lf 385035) (lf 385035)) (node (lf 12148121765) (lf 9371909843336049639448) (lf 12148121765) (lf 12148121765)) (node (lf 1777801) (lf 9371954898024021098554) (lf 1777801) (lf 1777801)) (node (lf 13208400238163494748198) (lf 7969741122048971030554) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 46731190509587) (lf 819754091852234759) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 85769960865820) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078771728) (lf 117655798054998) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523817079) (lf 7969903271426765963326) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 963886877550231636) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 8633913994989921583156) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 5903633718300100444168) (lf 135804653068439) (lf 135804653068439)) (lf 3293463))) (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (node (lf 2214846493) (lf 8043591147639215128600) (lf 2214846493) (lf 2214846493)) (node (lf 14161600707) (lf 954863184077553718) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 7969741118750436147220) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1695879) (lf 3473789) (lf 1695879) (lf 1695879)) (node (lf 11208532105) (lf 1143997876692369432) (lf 11208532105) (lf 11208532105)) (node (lf 8634004080183119200394) (lf 112158239916108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 8191102054232423186464) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 1008905281906409524) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 819749697026965548) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1144034160576086106) (lf 6107586579) (lf 6107586579)) (lf 3113076)) (node (node (lf 972865490711134344) (lf 117657073221718) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120623157) (lf 954862083894837300) (lf 8120623157) (lf 8120623157)) (node (lf 53332287332377) (lf 7969849198544423469064) (lf 53332287332377) (lf 53332287332377)) (lf 3309861)))) (node (node (node (node (lf 286731) (lf 3473717) (lf 286731) (lf 286731)) (node (lf 8043618172539944263818) (lf 8053882887) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532085) (lf 1008905279289163828) (lf 1532085) (lf 1532085)) (node (lf 1558297154224275482) (lf 8191020978444014092300) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 352267) (lf 3490145) (lf 352267) (lf 352267)) (node (lf 1008894837821505688) (lf 7822257240352062128152) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630279) (lf 1008906380142968886) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 8191048005539336503318) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456905) (lf 1008889888475185176) (lf 11879456905) (lf 11879456905)) (node (lf 129205167055019) (lf 7527091322972686172188) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 1008922871475208276) (lf 1695823) (lf 1695823)) (node (lf 62129856716849) (lf 7969759141945038684196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517546408279848181766) (lf 954863185889493046) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959840787) (lf 1008900882584829996) (lf 3959840787) (lf 3959840787)) (node (lf 119311307530389) (lf 139646433427558) (lf 119311307530389) (lf 119311307530389)) (lf 3260675))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 10537361549) (lf 8053981191) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309487) (lf 1053941276905127988) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001999) (lf 6272613637970259607564) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 12013887651) (lf 954846690732048408) (lf 12013887651) (lf 12013887651)) (node (lf 14027382921) (lf 918836586618650682) (lf 14027382921) (lf 14027382921)) (node (lf 55531981545509) (lf 7674755344256643710998) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 12013707411) (lf 85768752300043) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292645) (lf 954848890963263516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1144030862041284692) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 8191327239711350259754) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1144014369970962486) (lf 1253401) (lf 1253401)) (node (lf 12148170901) (lf 8264961099116549947444) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151174) (lf 5460866824533992112136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 10805829783) (lf 6641602569237720039448) (lf 10805829783) (lf 10805829783)) (node (lf 401441) (lf 8265060179407863906358) (lf 401441) (lf 401441)) (node (lf 140202833862875) (lf 8781623033578455236620) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 647215) (lf 3375481) (lf 647215) (lf 647215)) (node (lf 1368103) (lf 9371927857734559154200) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1144016568390041658) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 7231979445490303877146) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801155093) (lf 837768495797583924) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 1144000075715706908) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 117655798071382) (lf 15101206733) (lf 15101206733)) (node (lf 8523800679) (lf 8781623061066245931070) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893705) (lf 116555078336523) (lf 5972893705) (lf 5972893705)) (node (lf 100617327796375) (lf 7896125296833490157620) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 5903651732698609958920) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3277145) (lf 1630343) (lf 1630343)) (node (lf 2214830097) (lf 8633886957998994522136) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 8265105215404137693238) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161194654) (lf 7305766418486741418004) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 7600842271574581133446) (lf 3383707) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1368201) (lf 7822194192156302082076) (lf 1368201) (lf 1368201)) (node (lf 44535388921925) (lf 1144026463994691660) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 7453277327278972731424) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 117108525670533) (lf 98962892029963) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 837764095402262572) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1144034160576168026) (lf 14295916739) (lf 14295916739)) (lf 1720444884563640382)) (node (node (lf 32437539397651) (lf 117657073287254) (lf 32437539397651) (lf 32437539397651)) (node (lf 991285) (lf 9371900851529957670964) (lf 991285) (lf 991285)) (node (lf 12691900407449987498008) (lf 7674728314962298044424) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260711)))) (node (node (node (node (lf 548899) (lf 3227961) (lf 548899) (lf 548899)) (node (lf 18143888236565) (lf 128649974824971) (lf 18143888236565) (lf 18143888236565)) (node (lf 1482909) (lf 1008905280631341108) (lf 1482909) (lf 1482909)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1400971) (lf 3424613) (lf 1400971) (lf 1400971)) (node (lf 1335331) (lf 8633913979596758794264) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 100063075139638) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709957996704) (lf 6493992586751244533782) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 14027202705) (lf 83570936971271) (lf 14027202705) (lf 14027202705)) (node (lf 8633913991695816810634) (lf 819740900933943324) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 9371954912317672259668) (lf 7449747535) (lf 7449747535)) (node (lf 202317723467824) (lf 8781505953182282924068) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 118207768879251) (lf 1008906381149601846) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 1053936877919060012) (lf 12148170915) (lf 12148170915)) (node (lf 118761551708308) (lf 139646433427568) (lf 118761551708308) (lf 118761551708308)) (lf 3449251))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 139647305891960) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 1144013269855305780) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938767) (lf 7969714092754625363980) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 55528357404707) (lf 9371900836136794882072) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335813) (lf 954865382429720634) (lf 14564335813) (lf 14564335813)) (node (lf 1603345245796859940) (lf 6493974574551758274586) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 14161207443) (lf 1008900883859898412) (lf 14161207443) (lf 14161207443)) (node (lf 11611234445) (lf 981870488727535644) (lf 11611234445) (lf 11611234445)) (node (lf 16040845519) (lf 9371927891819419615318) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 8191210149419573297200) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 1053944576715079738) (lf 2214797335) (lf 2214797335)) (node (lf 1499191) (lf 819754095744565300) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 7010393326728413020168) (lf 122610110881943) (lf 122610110881943)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 12819095707) (lf 8264916047727113371672) (lf 12819095707) (lf 12819095707)) (node (lf 5570601027) (lf 918834387595395126) (lf 5570601027) (lf 5570601027)) (node (lf 123710025162911) (lf 5903651739295679725588) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (node (lf 10847144912192639614982) (lf 1008889887468552216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509478091) (lf 1144016568390123578) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411962059) (lf 7969885237237047148570) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 83417800140907063963435012) (lf 954862086377865268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 7896017206044386557996) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322190992) (lf 117655798153302) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798647) (lf 8781650096957661364312) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929289) (lf 116557293224020) (lf 88520954929289) (lf 88520954929289)) (node (lf 135801968320663) (lf 8633995059783214399540) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 7969687068957837836296) (lf 1777753) (lf 1777753)) (lf 3440925))) (node (node (node (lf 1188959098322862084) (lf 3440987) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6509830169) (lf 6863008534118911098904) (lf 6509830169) (lf 6509830169)) (node (lf 55530505150469) (lf 963870383332311094) (lf 55530505150469) (lf 55530505150469)) (node (lf 1843297) (lf 8781505944386189901844) (lf 1843297) (lf 1843297))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 96768164659336) (lf 6862999529118679597084) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104516) (lf 1144026463994839116) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110620845065368920025317422) (lf 7231979448788838760480) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822122132367603810436) (lf 98965375549492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126800) (lf 7896161321232462676012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1144037459110969440) (lf 14430134419) (lf 14430134419)) (lf 140204310388927)) (node (node (lf 50031738707987) (lf 119853613269003) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 963869283149594676) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 5682263784414951669772) (lf 15101272279) (lf 15101272279)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 1279039888305635348) (lf 9329049702) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228341815) (lf 98963563511860) (lf 4228341815) (lf 4228341815)) (node (lf 122060489179290) (lf 7453160222693544607756) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 42333143932933) (lf 3359079) (lf 42333143932933) (lf 42333143932933)) (node (lf 2886000675) (lf 7822338305145354944536) (lf 2886000675) (lf 2886000675)) (node (lf 14430101703) (lf 100063075156022) (lf 14430101703) (lf 14430101703)) (node (lf 6913040483) (lf 7969759134248457289750) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812111379) (lf 810733704162213916) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131685) (lf 837755300651417628) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1053958868151615572) (lf 6375989319) (lf 6375989319)) (node (lf 958515) (lf 8191210143922015158310) (lf 958515) (lf 958515))) (node (node (lf 100615985488019) (lf 100064618659894) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 94566053969964) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 792710508083281932) (lf 1761367) (lf 1761367)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 6375612447) (lf 7822122132363240767512) (lf 6375612447) (lf 6375612447)) (node (lf 1144019321196298414) (lf 837769592960401462) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 105785658228184424664186958) (lf 7969759128750899150860) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 10773132750418740527108) (lf 963853889986805784) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564237449) (lf 963872582355566650) (lf 14564237449) (lf 14564237449)) (node (lf 65427854647335) (lf 7674566195271317061658) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1220629) (lf 1053936880133685292) (lf 1220629) (lf 1220629)) (node (lf 11611185293) (lf 9371954881531346681884) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418129) (lf 1008923972329013334) (lf 62127843418129) (lf 62127843418129)) (node (lf 958565) (lf 7969876249829001691198) (lf 958565) (lf 958565))) (node (node (lf 5972893719) (lf 112157031759883) (lf 5972893719) (lf 5972893719)) (node (lf 4228309015) (lf 8043618184630142189620) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631447) (lf 5534689829625983565832) (lf 122609976631447) (lf 122609976631447)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3391829) (lf 1105927) (lf 1105927)) (node (lf 14966841503) (lf 6862999526919656341528) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 8265096208204882935862) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 7010483405318030360596) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1433739) (lf 3375485) (lf 1433739) (lf 1433739)) (node (lf 12282290339) (lf 83570937593880) (lf 12282290339) (lf 12282290339)) (node (lf 120410416439491) (lf 8265105227498765598796) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857656139978) (lf 8781623041275036631066) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 117108525670547) (lf 981883684142137396) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 7822239236948668891180) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1008926171352268890) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 119307817394325) (lf 1008923973335646294) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107986125593821334) (lf 7896161325630509187124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 6493992579054663139336) (lf 66526963769431) (lf 66526963769431)) (lf 3211553))) (node (node (node (lf 1122437) (lf 3162463) (lf 1122437) (lf 1122437)) (node (lf 123705863954589) (lf 8043600154838469885976) (lf 123705863954589) (lf 123705863954589)) (node (lf 13758931139) (lf 981884781036519478) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 7969903248337021779988) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288604689) (lf 702645113813434392) (lf 3288604689) (lf 3288604689)) (node (lf 90067113590792198824411146) (lf 8043591149838238384156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 963886875335639124) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485263) (lf 8191210140623480274976) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230220957885309060) (lf 98965375615028) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466419) (lf 954857687056285740) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8053899364) (lf 1744981) (lf 1744981)) (lf 140204243140798)) (node (node (lf 120407194837147) (lf 123154631262304) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 9371909858729212428340) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622493337) (lf 6272559594774731063308) (lf 123709622493337) (lf 123709622493337)) (lf 3522861))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 286725) (lf 286725)) (node (lf 120409073868947) (lf 6845923339) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 981883682330198068) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 7453151215494289850380) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 123705863905425) (lf 819738702581776408) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295801989) (lf 1008906378935009334) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 6493947550754970746902) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11879456909) (lf 954846692946640920) (lf 11879456909) (lf 11879456909)) (node (lf 129204227498147) (lf 810733702887145500) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260748) (lf 981901273710936148) (lf 114362968260748) (lf 114362968260748)) (node (lf 1144045712696787118) (lf 8191327234213792120864) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84022336846697872777953286) (lf 954863182198259719) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 9371909854331165917228) (lf 3691405347) (lf 3691405347)) (node (lf 12544308436063486623764) (lf 128650377511014) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195139))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 10805813403) (lf 139646433280011) (lf 10805813403) (lf 10805813403)) (node (lf 8523341855) (lf 98964100399156) (lf 8523341855) (lf 8523341855)) (node (lf 53332690034767) (lf 7010456379322219577356) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 112709673787525) (lf 3441003) (lf 112709673787525) (lf 112709673787525)) (node (lf 11476983971) (lf 8043735262827291246616) (lf 11476983971) (lf 11476983971)) (node (lf 13356277897) (lf 9371999931821271629878) (lf 13356277897) (lf 13356277897)) (node (lf 15772442819) (lf 8781505945485701529622) (lf 15772442819) (lf 15772442819))) (node (node (lf 82814444134824463330082835) (lf 963856091493089308) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1351106279510458380) (lf 954848889621086236) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 1053958869091172436) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7969849217236121141290) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 100064618807350) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557072917) (lf 7822239241346715402292) (lf 3557072917) (lf 3557072917)) (node (lf 48934106488855) (lf 1071950177655177258) (lf 48934106488855) (lf 48934106488855)) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 6375596055) (lf 8633778871607937433624) (lf 6375596055) (lf 6375596055)) (node (lf 516145) (lf 7822338321638029361206) (lf 516145) (lf 516145)) (node (lf 105785658223678075989245982) (lf 8781505939988143390732) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 385031) (lf 3506547) (lf 385031) (lf 385031)) (node (lf 11611185285) (lf 8265123213309972791320) (lf 11611185285) (lf 11611185285)) (node (lf 972891882010476680) (lf 102262635266106) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13208400242012120989734) (lf 7010528444612839030810) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 46732801122323) (lf 819754097288069172) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 1144000075715624988) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 1144031961552814166) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 7969930293024530235454) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797321) (lf 963886877818667092) (lf 2214797321) (lf 2214797321)) (node (lf 65425170161703) (lf 837768494790950964) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 7010438362724686807048) (lf 135804116066455) (lf 135804116066455)) (lf 3326231))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (node (lf 6509830175) (lf 8264952076524132401176) (lf 6509830175) (lf 6509830175)) (node (lf 15235342531) (lf 954863184614424630) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579551) (lf 7969759133148945661972) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (node (lf 1368229) (lf 1053925883742339096) (lf 1368229) (lf 1368229)) (node (lf 8634058124478226456714) (lf 1053954470105104460) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856929895) (lf 6494019613846566944800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190661) (lf 98965107015732) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 8633895976193365557292) (lf 16040452263) (lf 16040452263)) (node (lf 102157552558725185994768402) (lf 1053962167089184858) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2089087)) (node (node (lf 972865490711117960) (lf 117655797940231) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 450585) (lf 8634031088580233429044) (lf 450585) (lf 450585)) (node (lf 66526426865689) (lf 8191210127429340741640) (lf 66526426865689) (lf 66526426865689)) (lf 3162407)))) (node (node (node (node (lf 548875) (lf 3522869) (lf 548875) (lf 548875)) (node (lf 8043618171440365453450) (lf 9060679780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532077) (lf 1008905279423381556) (lf 1532077) (lf 1532077)) (node (lf 1558297154224209946) (lf 8781316788803793485836) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 614411) (lf 3514795) (lf 614411) (lf 614411)) (node (lf 1008894837821505680) (lf 7896044216647034552344) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687883331) (lf 9371954895824997842998) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709958062288) (lf 7010483406417541988374) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 14026940553) (lf 83572212662296) (lf 14026940553) (lf 14026940553)) (node (lf 129205167022243) (lf 7822239228152575868956) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 1008922871609426004) (lf 5436465227) (lf 5436465227)) (node (lf 202317723713616) (lf 7969786163542802956324) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517546408279781031942) (lf 963870384875814966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 92484965266054652776169490) (lf 9371954890327439704108) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 117112149942421) (lf 128650914431082) (lf 117112149942421) (lf 117112149942421)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 88521223348365) (lf 9060679792) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 9371999930721760002100) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701911) (lf 6493974566855176880140) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 112711552835717) (lf 3260783) (lf 112711552835717) (lf 112711552835717)) (node (lf 15235113123) (lf 8634031073187070640152) (lf 15235113123) (lf 15235113123)) (node (lf 1777863) (lf 7896161328929044070458) (lf 1777863) (lf 1777863)) (node (lf 1603345245797105732) (lf 7969903249436533407766) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 14161191059) (lf 85770967646236) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 8265105201110486532124) (lf 11879686315) (lf 11879686315)) (node (lf 16040714443) (lf 1144030862041350228) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 8781623050071129653290) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768341) (lf 1144014370239397942) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 819754094939258932) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 6051162634893771505672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 12819112095) (lf 6715389545532692463640) (lf 12819112095) (lf 12819112095)) (node (lf 175926021586976) (lf 918834386253217846) (lf 175926021586976) (lf 175926021586976)) (node (lf 123710025195679) (lf 5903633724897170210836) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 56628540203047) (lf 1008889886126374936) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 1053944574903140410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 7969849208440028119066) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 46731190509573) (lf 837768496066019380) (lf 46731190509573) (lf 46731190509573)) (node (lf 7449468971) (lf 1144000075715772444) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 1144031961552830550) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 8191327255104513048646) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929301) (lf 116557561512020) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 8265060178308352278580) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 6493947543058389352456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326235))) (node (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (node (lf 53328528777233) (lf 810731503327019032) (lf 53328528777233) (lf 53328528777233)) (node (lf 55530505150531) (lf 963870382527004726) (lf 55530505150531) (lf 55530505150531)) (node (lf 9371954918371161129118) (lf 7674701299961603538964) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 1450149) (lf 774704904660156444) (lf 1450149) (lf 1450149)) (node (lf 44535388921869) (lf 1053954471044661324) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 7969786161343779700768) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136348821) (lf 98965375467572) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703087) (lf 837764096207568940) (lf 7583703087) (lf 7583703087)) (node (lf 14295916691) (lf 1144034160576233562) (lf 14295916691) (lf 14295916691)) (lf 1720444884563509310)) (node (node (lf 50029725442067) (lf 1144031961552699403) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120606745) (lf 8043744285419708792884) (lf 8120606745) (lf 8120606745)) (node (lf 123709622509781) (lf 8781532959386884407304) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18143888236557) (lf 128652189450342) (lf 18143888236557) (lf 18143888236557)) (node (lf 1417373) (lf 9371954894725486215220) (lf 1417373) (lf 1417373)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1663115) (lf 3457381) (lf 1663115) (lf 1663115)) (node (lf 2617548835) (lf 837753101091291160) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 100063612010550) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1013431976446263456) (lf 7969732112650693017622) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7674638256168252833928) (lf 83571944390680) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633913990596238000266) (lf 8633895967397272535068) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 116555749556308) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 7969903257133114802212) (lf 974965) (lf 974965))) (node (node (lf 100615985504407) (lf 1008906381418037302) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 94565517017132) (lf 12148170899) (lf 12148170899)) (node (lf 972894631594852500) (lf 666609718516678668) (lf 972894631594852500) (lf 972894631594852500)) (lf 3482023))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 2214846491) (lf 6641530511643681980440) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833775) (lf 7527109351664846848054) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 8191075021639542636556) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55528894275619) (lf 8043744270026546003992) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712325) (lf 954865383637680186) (lf 1712325) (lf 1712325)) (node (lf 56631493189671) (lf 7010483408616565243930) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013756563) (lf 94567328940076) (lf 12013756563) (lf 12013756563)) (node (lf 11879686309) (lf 1008892085149630492) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 1008923970986836054) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8781505959779352690736) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233367) (lf 102263910432826) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228309043) (lf 819754096281436212) (lf 4228309043) (lf 4228309043)) (node (lf 135804250415303) (lf 7231754255613330292744) (lf 135804250415303) (lf 135804250415303)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 14966579355) (lf 774702705502683160) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9371864823832450269238) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 7010456383720266088468) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1433745) (lf 3506553) (lf 1433745) (lf 1433745)) (node (lf 10847144912193109417990) (lf 9371954879332323426328) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 1144016568390189114) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 7969903251635556663322) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 86321931657363) (lf 963869285364187188) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 810742497637990444) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1144031961552912470) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 119307817394327) (lf 116556286296075) (lf 119307817394327) (lf 119307817394327)) (node (lf 855784546461073558) (lf 918833287546896436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 7010483398720960593928) (lf 53332287348821) (lf 53332287348821)) (lf 3473693))) (node (node (node (lf 1188963496369373188) (lf 3473755) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6509830161) (lf 7527091320773662916632) (lf 6509830161) (lf 6509830161)) (node (lf 55531042021381) (lf 963870383869182006) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 7969876226739257507860) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2214731785) (lf 3539327) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 8043744303011894837332) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361578709332567638062) (lf 7305766425083811184672) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230220957885309074) (lf 98964099989511) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 8043735273822407524396) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1053965466160939104) (lf 14698569923) (lf 14698569923)) (lf 140203773386943)) (node (node (lf 85231410240267290920763402) (lf 119856096395354) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8634040095779488186420) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622509721) (lf 5903624713299868942348) (lf 123709622509721) (lf 123709622509721)) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 1279039888305635340) (lf 8053899271) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228341791) (lf 98964100382772) (lf 4228341791) (lf 4228341791)) (node (lf 120410617757850) (lf 7674521151578461880332) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 42334217805837) (lf 3408231) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532131) (lf 8265060162915189489688) (lf 11208532131) (lf 11208532131)) (node (lf 963883583311200390) (lf 100063612026934) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181475939) (lf 7969786155846221561878) (lf 7181475939) (lf 7181475939))) (node (node (lf 3422724115) (lf 819740903148535836) (lf 3422724115) (lf 3422724115)) (node (lf 26941055131661) (lf 918820093944234012) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 116555749572692) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 8781505954281794551846) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 100062403674123) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 1144008871808729132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721043) (lf 855768599447978010) (lf 52232775721043) (lf 52232775721043)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 2080595991) (lf 7895909108658213191704) (lf 2080595991) (lf 2080595991)) (node (lf 1144019321196298398) (lf 837769593094619190) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 105784551419033653416149022) (lf 7969786150348663422988) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (node (lf 10773348923200854310916) (lf 8634040080386325397528) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613961) (lf 963872582892437562) (lf 1613961) (lf 1613961)) (node (lf 13208400242012121219142) (lf 7969714100451206758426) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 15944596496403) (lf 94567329038380) (lf 15944596496403) (lf 15944596496403)) (node (lf 792728653582860428) (lf 85768752889884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192721) (lf 9371954913417183887446) (lf 62128917192721) (lf 62128917192721)) (node (lf 958549) (lf 8781532989073698357310) (lf 958549) (lf 958549))) (node (node (lf 18143619751945) (lf 112159515000908) (lf 18143619751945) (lf 18143619751945)) (node (lf 7986470967) (lf 8264979113515059462196) (lf 7986470967) (lf 7986470967)) (node (lf 118211661586583) (lf 5903624711100845686792) (lf 118211661586583) (lf 118211661586583)) (lf 3211543))) (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 8191210140627843104918) (lf 7527082313574408159256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 954863183272247350) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 7969714097152671875092) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695883) (lf 3391869) (lf 1695883) (lf 1695883)) (node (lf 12282355879) (lf 1143997876692353048) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 963882478497087564) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 7010501426313609642016) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117110136283283) (lf 1008905279020367879) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 7896026213243641315372) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 119854821310554) (lf 5839151171) (lf 5839151171)) (lf 139654554370230)) (node (node (lf 720660063086346376) (lf 1008923973604081750) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 8043735278220454035508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348761) (lf 6494019600652427411464) (lf 53332287348761) (lf 53332287348761)) (lf 3244321))) (node (node (node (lf 10268844169) (lf 3244383) (lf 10268844169) (lf 10268844169)) (node (lf 123705863954585) (lf 8264961083723387158552) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295802051) (lf 981884781170737206) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315920) (lf 7969930269934786052116) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5436088337) (lf 702645114081869848) (lf 5436088337) (lf 5436088337)) (node (lf 90068884478223274941366282) (lf 8264952078723155656732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8634040113371674230868) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 8781505950983259668512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 1144013270459334708) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 9371900847131911159852) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 139646433280100) (lf 48933972369477) (lf 48933972369477)) (lf 140203706269886)) (node (node (lf 102814874558611) (lf 123152148201483) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 8265123228703135580212) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564368537) (lf 6493920523659648335884) (lf 14564368537) (lf 14564368537)) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 548869) (lf 548869)) (node (lf 6862900449933387776138) (lf 128652189450340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911211163) (lf 981883682867068980) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 7674512144379207122956) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 106507) (lf 3408225) (lf 106507) (lf 106507)) (node (lf 725166411895472272) (lf 819738703118647320) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 117111747289221) (lf 8634085132875273601078) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179297) (lf 7010456384819777716246) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14026940557) (lf 954846693215076376) (lf 14026940557) (lf 14026940557)) (node (lf 129205167038635) (lf 9371756723147742019612) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713499443340) (lf 981901273845153876) (lf 112713499443340) (lf 112713499443340)) (node (lf 139654017433774) (lf 8781623044573571514400) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 84023517438318590189256710) (lf 954863185621057590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 981879283612598316) (lf 3691405331) (lf 3691405331)) (node (lf 12544308434414017740820) (lf 128650914381926) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227907))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 86322065875085) (lf 139647305891942) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 1144013269855158324) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 7305604284502109274124) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112710479126669) (lf 3457387) (lf 112710479126669) (lf 112710479126669)) (node (lf 12013854883) (lf 8265096191712208519192) (lf 12013854883) (lf 12013854883)) (node (lf 14564335815) (lf 100063612108854) (lf 14564335815) (lf 14564335815)) (node (lf 15772442787) (lf 7453367393773962166294) (lf 15772442787) (lf 15772442787))) (node (node (lf 10134659219) (lf 1008892087766876188) (lf 10134659219) (lf 10134659219)) (node (lf 1351104630041640972) (lf 954848889755303964) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 9371999948313946046548) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 8781505956480817807402) (lf 679987) (lf 679987))) (node (node (lf 7896026205551489900678) (lf 100063611633675) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11363716796102272647188) (lf 7896026217641687826484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641470535) (lf 1071961172771455038) (lf 52232641470535) (lf 52232641470535)) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 6375858207) (lf 702645112806801432) (lf 6375858207) (lf 6375858207)) (node (lf 516129) (lf 7896125297933001785398) (lf 516129) (lf 516129)) (node (lf 123710025195735) (lf 8781532961585907662860) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 385055) (lf 3539315) (lf 385055) (lf 385055)) (node (lf 12148056197) (lf 8634058094784834912280) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 1144016568390025274) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7969759136447480545306) (lf 1925227) (lf 1925227))) (node (node (lf 29139004497941) (lf 819754091852234763) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 1053928082765594652) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1053959967663243350) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147479) (lf 8191291221909447508030) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233353) (lf 1008922873824018516) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841255) (lf 9371783757939645825076) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195163))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (node (lf 2214830105) (lf 810731502521712664) (lf 2214830105) (lf 2214830105)) (node (lf 14161633475) (lf 9371900852629469298742) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161194702) (lf 7010555462912068419604) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (node (lf 11879637129) (lf 83570937692184) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478159274122) (lf 112157703061580) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574827) (lf 7010528447911373914144) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108257235077) (lf 98965375451188) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 819749698234925100) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1053962167626055770) (lf 14430150867) (lf 14430150867)) (lf 69826438225983)) (node (node (lf 1269787) (lf 117656804851798) (lf 1269787) (lf 1269787)) (node (lf 991287) (lf 954862084565925940) (lf 991287) (lf 991287)) (node (lf 66526963769369) (lf 8781505937789120135176) (lf 66526963769369) (lf 66526963769369)) (lf 3211559)))) (node (node (node (node (lf 286739) (lf 3178809) (lf 286739) (lf 286739)) (node (lf 8043618172539877081226) (lf 8053882891) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532061) (lf 8634085131775761973300) (lf 1532061) (lf 1532061)) (node (lf 1558295504352788506) (lf 5682272791614206427148) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1155211) (lf 3375461) (lf 1155211) (lf 1155211)) (node (lf 1008894837821472912) (lf 8264979098121896673304) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027664488512300269574) (lf 100062404050998) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1013431976446263456) (lf 7969714098252183502870) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879587985) (lf 83569729011723) (lf 11879587985) (lf 11879587985)) (node (lf 6862972516324592599178) (lf 8264961085922410414108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 1008922872280514644) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713584) (lf 7231979450987862016036) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 87421443301523) (lf 963870385144250422) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282405043) (lf 94564845912108) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 1144042956669190250) (lf 119311307415701) (lf 119311307415701)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 10805813389) (lf 9329115248) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866551) (lf 98964100481076) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690001951) (lf 7010483400919983849484) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 8338730055520019054755) (lf 954846691403137048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564253833) (lf 8265096210403906191418) (lf 14564253833) (lf 14564253833)) (node (lf 1603345245797105700) (lf 8191327228716233981974) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 10403111059) (lf 85771236081692) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 8634040082585348653084) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 981902373356781654) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 8781650071668893925418) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 102263910334522) (lf 1677910037) (lf 1677910037)) (node (lf 12148056213) (lf 819754095073476660) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748167) (lf 6272523563778688778248) (lf 119311441748167) (lf 119311441748167)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3490125) (lf 11074117765) (lf 11074117765)) (node (lf 14966595743) (lf 7822194189957278826520) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 918834386387435574) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 7010438369321756573716) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1187979) (lf 3424633) (lf 1187979) (lf 1187979)) (node (lf 10846928735012479320070) (lf 1008889886260592664) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 1053944575440011322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545428901930) (lf 8191210137324945391642) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 46732801187861) (lf 918833289358835764) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 6715425585324827770924) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1053959968065929302) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 8191327257303536304202) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 116557561593940) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 918833286741590068) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 7010456377123196321800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375389))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6509830173) (lf 810731503863889944) (lf 6509830173) (lf 6509830173)) (node (lf 55531042021443) (lf 963870382661222454) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371954918370892693662) (lf 7969849205141493235732) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (node (lf 1351817) (lf 774704905868115996) (lf 1351817) (lf 1351817)) (node (lf 42336231399437) (lf 112158240014412) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 8191147090228696973344) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283269) (lf 1053941277911760948) (lf 117110136283269) (lf 117110136283269)) (node (lf 7583703085) (lf 837764096744439852) (lf 7583703085) (lf 7583703085)) (node (lf 14698602707) (lf 123153356193888) (lf 14698602707) (lf 14698602707)) (lf 1720444884026638398)) (node (node (lf 50031738724379) (lf 1144031962425442390) (lf 50031738724379) (lf 50031738724379)) (node (lf 991257) (lf 8265105214304626065460) (lf 991257) (lf 991257)) (node (lf 14564384981) (lf 7674755336560062316552) (lf 14564384981) (lf 14564384981)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 15944730714125) (lf 9060614246) (lf 15944730714125) (lf 15944730714125)) (node (lf 102266662387868) (lf 98962892423220) (lf 102266662387868) (lf 102266662387868)) (node (lf 122060489244874) (lf 7010438364923710062604) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 1155085) (lf 3506533) (lf 1155085) (lf 1155085)) (node (lf 2885984291) (lf 837753101628162072) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1144014369366769718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709555343520) (lf 7010510428015306260502) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1204243) (lf 83572212826136) (lf 1204243) (lf 1204243)) (node (lf 8633913991695749628042) (lf 819740902141902876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 116556286427220) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 8191327236412815376420) (lf 958563) (lf 958563))) (node (node (lf 118208171548823) (lf 100064618643510) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 94566053888044) (lf 12550856883) (lf 12550856883)) (node (lf 117112082825364) (lf 720652914045222924) (lf 117112082825364) (lf 117112082825364)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 2214846487) (lf 6715317487938654404632) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833759) (lf 7822257256844736544822) (lf 140200551833759) (lf 140200551833759)) (node (lf 52232909938719) (lf 7969732107153134878732) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 7527046286980976582794) (lf 3441009) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 55528894341157) (lf 8265105198911463276568) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 9371900854828492554298) (lf 14027366537) (lf 14027366537)) (node (lf 65428391780423) (lf 7231844337501482516506) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 14161240211) (lf 94564845453323) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 1008892085283848220) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1008923971121053782) (lf 62128917192783) (lf 62128917192783)) (node (lf 135255098540210) (lf 7969903263730184568880) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1677910025) (lf 102263642062906) (lf 1677910025) (lf 1677910025)) (node (lf 3691405351) (lf 9371765743541136310324) (lf 3691405351) (lf 3691405351)) (node (lf 119311441649815) (lf 7453115184498247565320) (lf 119311441649815) (lf 119311441649815)) (lf 3522835))) (node (node (node (lf 13221798021) (lf 3342675) (lf 13221798021) (lf 13221798021)) (node (lf 12819095703) (lf 774702706844860440) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 7896161326730020814902) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862815) (lf 7969687075554907602964) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 88859811120685952352403462) (lf 83569729634328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 954875278034370636) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 7969930273233320935450) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516071190675) (lf 963869285632622644) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 810742498980167724) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1144031961552978006) (lf 5839167571) (lf 5839167571)) (lf 17114783959)) (node (node (lf 119307280507017) (lf 116557561659476) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161190) (lf 918833288083767348) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882133) (lf 7969714090555602108424) (lf 66526426882133) (lf 66526426882133)) (lf 3490077))) (node (node (node (lf 1188963496839159814) (lf 3490139) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 87046200935750735069642768) (lf 7822239225953552613400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953868503918561476612) (lf 9371909859828724056118) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018337) (lf 7969885233938512265236) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288473609) (lf 9060532235) (lf 3288473609) (lf 3288473609)) (node (lf 32438613270563) (lf 7822230220953321111580) (lf 32438613270563) (lf 32438613270563)) (node (lf 1495237412451287052) (lf 8265105231896812109908) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 7674701306558673305632) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230218758660702340) (lf 98965107179572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 8265096202707324796972) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 123153356292192) (lf 14698569875) (lf 14698569875)) (lf 140204243271902)) (node (node (lf 85232590831888008332066826) (lf 119855828107354) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 963869283820683316) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 6051198665889813790732) (lf 14564384921) (lf 14564384921)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 1279038238836817932) (lf 9060679782) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341883) (lf 1144013269855141940) (lf 8523341883) (lf 8523341883)) (node (lf 999919527894007962) (lf 7969669056758351577100) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 80999653353768227677749252) (lf 3424615) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11476967587) (lf 918817894920978456) (lf 11476967587) (lf 11476967587)) (node (lf 14027382981) (lf 1144014369366786102) (lf 14027382981) (lf 14027382981)) (node (lf 7181492323) (lf 7305766419586253045782) (lf 7181492323) (lf 7181492323))) (node (node (lf 5570207763) (lf 819740903416971292) (lf 5570207763) (lf 5570207763)) (node (lf 24741897609229) (lf 7896161312436369653788) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 116556286443604) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 8191327237512327004198) (lf 974931) (lf 974931))) (node (node (lf 118209782210711) (lf 1053942377691824182) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 1144008871808794668) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 792721503199559712) (lf 52232775721031) (lf 52232775721031)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 4228112411) (lf 8264843990133075312664) (lf 4228112411) (lf 4228112411)) (node (lf 1144019321196232862) (lf 8633913996089433210934) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 105785658228184424664186910) (lf 7231979437793722482700) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (node (lf 11611185315) (lf 963853890657894424) (lf 11611185315) (lf 11611185315)) (node (lf 1777873) (lf 981886981401952314) (lf 1777873) (lf 1777873)) (node (lf 13208400242012121219110) (lf 7969732114849716273178) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 46730922074131) (lf 94567060668460) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 85769960849436) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 117654590095446) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958517) (lf 7969885257028256448574) (lf 958517) (lf 958517))) (node (node (lf 2214797333) (lf 112159515082828) (lf 2214797333) (lf 2214797333)) (node (lf 3691307031) (lf 837768493448773684) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068487) (lf 7010429355525432049672) (lf 135804653068487) (lf 135804653068487)) (lf 3227927))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 1318945) (lf 7822230218754297856024) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 954863183406465078) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 7969732111551181389844) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (node (lf 819750800901554310) (lf 1053925882802782232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314768067) (lf 981896877006602316) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 7969732118148251156512) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 86321931657349) (lf 1008905281637974068) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 8264961094718503436332) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 119854284456026) (lf 5839151123) (lf 5839151123)) (lf 8121147481)) (node (node (lf 972865490711134356) (lf 117654589980683) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9076653868811560468630) (lf 8265096207105371308084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 7969786148149640167432) (lf 66526426882073) (lf 66526426882073)) (lf 3178789))) (node (node (node (lf 10268844169) (lf 3277151) (lf 10268844169) (lf 10268844169)) (node (lf 88521223381137) (lf 819738701776470040) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 8634058111277509328950) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457315872) (lf 8191327227616722354196) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 5436219409) (lf 810731504870522904) (lf 5436219409) (lf 5436219409)) (node (lf 90068884532267569981440010) (lf 810733701544968220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 963886876006727764) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663182) (lf 7969876233336327274528) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 30238650343447) (lf 1144013269854748683) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959857203) (lf 8265105209906579554348) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 128650914381924) (lf 46734814781461) (lf 46734814781461)) (lf 1148553160883421374)) (node (node (lf 120407060603027) (lf 123154631278688) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 981883681524891700) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101272217) (lf 7010429357724455305228) (lf 15101272217) (lf 15101272217)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p37705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc82d5049877e3fd2423c825108d1fb600a90490fd9426e08c81ad030942660168488a12f0dfc7b75095849603aa807c19102711fce3f982fe8c0f181c7b747b180c2403a066c7b10199424e2ff8696a123044c29180eaa11f044c846c52501d51e963d280a2a117017480350898e161502843c6870b9942160459030a107169c7b7508190661e6283fc5ff0d19419622a9064967b2cf40664fdd86923f7283ec11320f141ee41a884191b2210283cc09306aa03aa272c09509c9403e1dc82d68f57017406687ab11ae1e6403980051fc120de3b386448f5f0334807818680e303343d587af11ae23243cc883700e2001c24744e7812a139a83bc06906ae03aa838c23f011241c283ac6730a7d41ce1e18ff4a0e30484837c3c3206141b62a680eaa0d700d4051501d8a1a017480e4fe99fd20332834c05d000e01c23dac7b50199419e02e81b1030d419636484cea0c71e7442950618f56033203bc05d00ed417e06687ab11ae1e64039505d895a172a7f0cfe105a1416e0db8ff4917f237c45f872880df017401c806e9fb73f6c03b5059836203d41a18ff4a0af0174038505580ba00ec03850198cf2150a7fac05d203222043f682cf001e00147fa501980ba1e843e19018967b2cf416a4823915e208a7fdc015019a3fec3c247f791021fda829c25707ad414603382590b66068a418c8c9106120f6412883c8f4b1e9406647ad8f5a03323dcc03700ba03d410980710f72054a827c79d0f510bee1fa82faa09b156c311860aa097022c17d500d91da206646f8818866f023c082833720192916522814702962ca2522caad029e2912824c8810f19411e3b188cd11be2372822c5f30d2121c646f8870919f234446747b38f660332434c869111a23ca42dc8df10b5410e16e83d6a0831d34316876ca07f0e0c21383fa845b040c11648e991d623a444447b98f7223643cd503d971218d45c1503b84ae10fa81cc52701d540de299866c8fcb04043f247f3819a3fec3f947f191ae1fc281ac6850b9940ce14d86b905ad1fa646487e88fbb1f743cec8c90f3940c602f80cd201e063240bc8eb102d40be088868b051d1e9e46c87a68ffb1ff41b94f6f8e521d8c7b788bca05b40a43b6502b8e722224814c7631ede23a2813cf63111d407e3578fed8e523fb4447500d809e02c27ecc8d90fe52cf680687e895db018480f47a58f56235c3d247e5811e011c058478f95da2c0415b8b3c8f071f943f687830f1e1e6441d8fd8a04b1ebc0664fd99fb201ca811c8c9106d40863f688811075407e14d82d0a03b1154248501b88aa16a424b47bf836e401a3c4c05f01ee06dc06687ab0f5e1e0c3c487990f7e406603780030309405e126843ea02b0254809c52101d5402e80580cca02323243df500f8f7e403646487aea0171ec47cc818490031e3c4004fd9800e1242116c08f045a3f623ddc8d70f75402602f803901ea06c4803c06f1fb703347ed87988f9722bc3e5500584a610fa801c35f087d3fc67f887e4a00308f40c24fff91ae1f923e3c8d90f8d3f5e0698fd69067235c4194ffd819a1f1c7fdc8d90f593fe61ac843e9fd33fa43d9420b8122082a7fbc12703411f063e088af0fd53fd60c2806f1fe71eec7f8c8d70f313fbe46c87b89fdb23ac45e4fdf81263f7a7c7c0951f1d3fae1d2804305753fa61678fe78f1e1fb27f2c36307b53f8e47688a391be228a7f0c7ed019a1e3c3d94fdf86be0c4a7eec29b059d1ff606687fd1fb7235c3d54fd9809a02c245cc70f0f2b1e5445c4fd781aa10fa7eac7430ed63d967b287609fa714d4280420f8122083a21ec52f0ce110ee21e80e508753f4624085909f9f0a9c15487369f9b06641ed4fcb83de086a444c7430ed9201e46f880690cb22243c9c7931f951e5e432879711961d8252ac3ef14a93f2e46787609f93096c21f80e90cdd3f063b186811f8223727e3c3eb16a93f1615080309f871d3c3b64fc191be221a7dfc5670be23ef60b185929183230439447d38fa62176468885c90df21bc47587ce9f7721dc446881e9f7323ac437480991a220227dbc02b005a1aa27dac2ad06c20c427d9c35f061d3ec61ae83108ac715642b18faf88ee005441788d70f013eb626c85009f571da43868fa991d223ac4594fa78ec219f446788d111110cc614f8331061d3e962e085b902710eb61d6812b02e1173e23085ce9f470254294846109cd3e860e68f9f824e05c27cec7e511ae1ff2144c0d701ce0a227cdc8391f3322bc3e04f9781ba038c0184f958e763e4e3598f918ec6224c46888e085430a8415187369f1f14ac2734f8d8212092c0e982869f1714cc0754f89825a15e27c3c72b0e62172a7c2c5251f07093c3344f819706103465e487b91ae21ea148c0d101be0a32145c29101a60a2a7bfc0e505193df608783789ef70d6c38345cf812a14a427045c98b9e1cb42e44f77893e1722335c09508b63dda333c66b01ce199a7bcc24f0d1214943364f7789f614842704f7589923dce3048f718ec621bc7b7c8eb11b53db6152830e9123237c4484f6b8ec61fe445d88e29ed313243074f678a9215440754f6591963d8e47588e89ec304dc1044d399ec2343c2eb8d389ec3176c2f08cfe9ebf15ac2b680309ebb0dbc3894f5b8706106c1fc4f59854a0d7416f4f578c46156c3044f5586de0c8a3b0c7390ec1) (ReplayFast.packedGroup 6 0x234890860d0c1e272c31085550ab6277c3ab85ed0b8e1a3424fc49f0b2144ae40b87ce8fab450c4d88087011644ac206840b0faa24dc4b587f9064e0adc50251438112022c8a1871b0e7e0ffc4b5881f08261f5c897892aa287022404588c30ec6205c3ec83ff225e0dfc495841312d54506461837f102e0ffa89fd0470ec144f620789b0a2770224045840f07fa26c289cc9b112d644de1bf83fea26b02340459124a267233c45251318a7213d2897c089010e44a2896ca210eb20f9c4ce512b8112021c207892b225309bc10e51278112022c1ff51258d3a1b42891c52d0e0544862ac860ea23f018441d90231fce409400582d0a23b023c08180ea9d170144059442987ea10a241ace8b047a20d2745ce8b1d0e09147674e8b848608fc1238e8aa1bf044486f4835848208fc75147a78f4e20d288dc491210342040394f618a5e09242dc8f610c260a0c3345119849e04448464f9b80be16a44688f9b0319445e8409056808f011c059511586b6149c3815113825e4292888c6590ade185a887c251025e081a7b0c6131ec144361dd81848fb717fc34a4277813e1f6c13b510b84860f0c0c251098912441e25c8592a20b15bc3238616a20706840d485b303c9440609482490446081a051c0f3008213c405150ff840e082c09b86169fd30224030834f047e3fa2810d0211fb943f6125828ea14f1a9c85350098692402287dc35906f143e63ac8776a1ef194434650f5821e0a1a879c46508c61cda878c83d091d1fce045834b07ea1fca877c3c302323f743e08184a0130a6c1fa83b920120bfa7f8c29500de3fc416750678692419a876c52f093943ae033825701d543a63ab86510ef5439e3d188550a85439612c81a0a1c71bec3bb50e187723f7284ac0672129437e344828ca1bb0fd411f81f4a1b70d6412d908e9f17096c7c550d98bde159c7e850d78cf614fa86ac44f091d434e09381a8a153095c03390a88fb71e9c3ed50d18f3201ca867c0130921433629990c89f170d9c7c55021a0421252865d0630a7d1f763ee8276a1931dd485e50c7877e4002050c4f1014143167cc878aa187205c46150c1911a1ed43cc883d00e6001c24750bf8b52063285ec3670e0d42ee1d98438a15f42bc21c50b988b21272833c29b1ffe1fc4167906705fd42de2cd849ca16b0a8416450b39fce1e8403b5009a0121fd2858c43b08721d5c857c3670eed42b63ab8776a157049c0d0509b90561d8a848c04f02060cec117c22f016141c63ba8367088141ae7c886b0a0cf0ecc832c3f30871418622f845d0e6d416682b8ff3200140ce3ab86510eed406e463888b0cf9406642788c6a0131fa47ee4fe18362400259ecfe70f4201ca475c1ab00ed0f760d1875b07ad0f561ea872f07b9239e810849091cb1e7403947a5810e1e92471c0611fc1158e0308b3c8ac315842b1478380c61e0a470c23720110bee04582fa91bf03e429f48dd8a22406246dc08d20c920de28f883691b30d3c83848d780c640ca468c51720351ee608d87b8919308dc84d48c580d64242460c23720cd22ee11b90589163021c835407380ba01ca03ac05d00e91ac639d86b083eb02240fa42cf80c20b3a051c08701450bf604582fc83ef02240fb41f9811207e2249c063092512460318490813f021c04f44cd811a1332247c063091d125e0318496892b018c24a42d380c20b4a16bc06105ad0b4603082d085ab018416a418d80be06320c3c05f030d062602f81888317017c0c5418580be0612265c08d0995028604380a0915f14e427943a78e7e0e9a2c4c73d0b11161e39e85868b0b1cf42c242ff81160bfa267c08d099d160e39e85828d671cec35946ad8e761ab2357c73b0d5d22a646888c0913f234444f489391a2224a453c8df1189212e46f884a8fa3237c3e8478791921e1a409c8c91025223646b90608f03235c3c0483f91ae22a2416c8d7107d04964168124905720b44154821905a2082406c82d10191fee41687fa8fb320b43ec488b911a222a43bc88d10ed21864468860909f223442747d7911a1f5a450c8bb114d213645d884c912b22ec44a479191d61e4244dc8eb11412096475889a8acb20942b24883904a220a436c82510d9215641288549103220445847e391021f8a1c6c8af071921fe457887e90d722bc4354815915e20523c2c8d90f091f8646c87e08ec7239c3b148c791ca1d8a462c8dd0ec5230e46d8762917b238c3b1485791c21d8a394c8c70e51200e46287288f6f230c3944791917a1ca22b2c8570ac90e36401838c824b1edc09240158f2200523c6c78d00291e2e3c580148f0f1e1c00a47858f0a00523c0c78100293f760308fdca003048402f90009f6b024c7da4fb181263ec27d9c0931f650eb602983ac8663024c19844e1812a138205cc08f017102d604780b489c7025427142df80d20b7a18bc093062d0c3e049830e8623024c188431381260c4a7b6c0931ed90c5604983148343019c0d041a780ce069a0d4c067035102ce04780b28163023c05840b7811e02da0d2c0670349068e03381a29ec302447b0420981220822103c091040d0836048820c9eb301a47ac50a986ce40e27fbc24b00ce07347fb50a78d4a00c23fcc8bb0ff14296033824b03a606827c2c6891f09428e343828a893b01ac24e50a1849e19c284fc66d0cde42762b7861ca0b7)) (q (ReplayFast.packedGroup 6 0x87a8fbc69d0d5d47d604a80910c96186a8f9c4c90d9547c62648608a3df178c8f6c5590b0947ae04a80911b39241e8f591ed1202053c48351ed8292051c4a951eb91fa246c0a58922a3cb155c2ec8584a3c31a7417c84c90da136762b4861c93071e7c01a9056923f479448f91e11306009406c81a901b610e44d4892f070602540488d9d10420fec0f7909d13f1367647a91eb13f207bc6ce51eb812a02442b789910c3e28cc3108fc29b3b02446ce8762a3cb247c4c1841b1351476629a91d7917a1e54386481d91422072762c8b911793b0645e8e5b912a1ab272ac8a10d99373e814876a935b22f43ca871093230254048856f0cb6187a4c5c98b23b1247e01280d90342247c2fb81a8923f036401281a923ce247c4c849959cde085c721498ba3ae396c10b8e2e923f036401281a9132a45648f08983034206ac06d808f0126009c048843907ce247c4c581ef23ca43a44d6841f1caa3b14712814d04323ad47c68dcf01de415c3cc8fff1fba0b7c76051e581b2033c14691e4a3b3476475a51e5923e47940f7808f0122395c75e82191c51478e3288690932b009406c81a1132a05a48f1499581b200940d491e713223fdc09d873923c2260c1f3891f131607bc2ac88c70fae21dc10d860b04de1884348899493230f9c4c851e99d9a3be410a8e42a3cf0254048909ca3c3478420991e2a3cb262c2f08994a3c70f9c1f58948a3c3104c4d483e112f5477e45488eea3bb1e5445e51dba292160a89fc739227d476672a82191c49475e10982151bfd475610b8e32930726e41f38982a3a73fcc0c251d18332159c2c884a30b99473e37788a711da46ba156c2f91186205c1fc42ab85560ab439b51cd90e2472e443867ea393022c1a087b2816b02d420a80b2a0f7145422a849720f6133a8e3c6870cdd47160898552a387018414a8780a383146422a86b9092d46fe35c8494a37b04843d751bb9de6085476551b9940a139a8dbc08d0a2e22328dac2950575118e2de8463093946ce33a8642a363094c2038206a35f1d2c3b551ad821e46ae12680eaa353043c8d3c24f01d546961aa832b23470a7c18748e9849a413a465c8e91195468624c8030a32f019c8cb519f8d3a1ac28cec4ed09d638028cdc69b0d3e324288bd117091d466670481b91be1465e03585c8a32b14c43bb51938222040c70350818a1e420424a504f86b210e204fd04f013d464644588c6a31f024c1af80eaa31b04640908df28f5f017c3d7518b80ae00c28c4c6510875461e06b80d50eea1c1217ec341052e0c6c17e518584a204bc0d4518384a6101c1af8438a303101c7d9517f90ee23cc43a88a10dce1b2c38e8768a2fb0be43738f26a2f717fc3484fab8dd23eaa8bcc69b0d5d45de2ab85d50b0945d635f8825111d28862ab8a20a03f1a6c80f51718c5a410433f8f71911623ca510c5d52082161442e88ee942710847e14a058ade18620bdc129040d05d60bd801b02e927f6373876a93bf12042cc49cb8ad23f424ddc5690b2102160428a209363224c45248f7917a1e5438940b5820e02d2042c08513be272c4d885d3011a021c2cc859308d6120447b89bb10ea213427b49f38ad2164a4efc9df136345bc4d849df940a26ec8b88a130e72022404685e10bae27f44ef917313e63dc4890517389b24412502ca050e7202340438471203213da8b8ca05226a226c39c88c2a2df1ce4453516d8902165a8b5c85b11221ab43918582a2d317e42c951678ad2165a8b2c75b0ba1458e1c7914ea2c31d6c1ec515f8ace16528aec08303c9456e45e88a10da145662b38592a2af0e3c1d849b1919a26c28aac54b1f59454e46687608d1f0a0434751518bf216428a7c75b03320f62042c13b0e72231c3eb87390112021c461821f102e02128a6c6210c31452e2c2914990c2231a89ec585144b218446a87609257217440d4085925644f40428a250112022c1fec41f07f9451e26c8616a28b1f5c46351438eb6066489dc5f70b9544e6443867ca25b11ac2c84a198eb606642f885ca91ef022404685550ad223da4d8c085144a26763a1876092d711ac356493782d6165a43cc5350cf91f562b48616810b28640428879104221d43fc808701161f54044808b081a104489c48f78c1e27ca13dc28304f603aa3eac9370d9f0dbc192422b86ce1c0a042d14313e602144dd822b13961cf43ea89fd0c9644b43bd84190d9d212e0a7821e8d9f02240468087118e1d8c3eb884f104213d489d853512561a4c12f821c810b08ac4e5873d0faa27f432580850c2e186451090c3136102163ea89fd0c961cb43bd877706ce021426c84d10e0502163ea89fd0c961cb43bd877706ce1b8c2aa822b139623dc042808d0116186c4258a130e061b3c29388a50d1a21742e98583121f11ac280484b8e5a1dec129877706ce1bec07584030a9e43fc141869284571f544fe864b0ad2185c30c822b0e821d5c3ac89df133a288448788cd1032212c8a289b11375243e3b085d30bbe0f8c2c9890f02d225aa4d8c7390faa27f432584d9142626c4893c8a1117926c6046808b0d9e1b4437187250efa449c20189b0a28b023404384f50a6a36662fc868c84571f544fe864b0ad2186430b8089010e022c3bd87770832094c1b3852d0e061b4c36b8737080a04d44d8820707fa08ac4108d990ec5450e3ea89fd0112) (q (ReplayFast.packedGroup 6 0x440e12c91028fe708fc3f952818e964a02834c0f920d111de2288476a5e715bc8a151b38a2246ca840c0f92101490e2f88dee9f3709147cd4429869610a2877c24321dd416e1a1905aa1fb043c87e50198dce40628e3c241248546d601c91b4a37f14748df40a181e602828d6c3592359443612791c691bb090c88642fb86960bea46dc0fd11b9235e28a88da906f091c41b48d1869a235a3dcc06311a106f60de87b8a563143495852ab84aa4aaa94bc255252d49a68fc92689b0b092c6c2449f8eae127a978c36505bd41c612d9070816b041c05a50df849e437a458c0ef1161184e12a8612a52b0d7c94a4fb58daa3ed27b6c35d1ed90a260ea8288a5df1ae43c152ed8e46183a975c2010c3544de044808b226d4ba629992e786c203aa972c5390cf90c967b58324a5c70e5c1eb52e18bde164296fc5f70b9101c60388001001a445a117c103045d4b761f588fea237446c16952db81ee1e0a96ccff320ad4b5e39a83daa5ab069c86981e4a5a7041c05b52d18a5a0d8436b87028f07446c3c152cf836e01d2966c53304b61dd43364c4185363102965c65b14094b260298178a3ab0fbc1f58a5a932b265476642198432475475e52c79c9a37240d78dc0a58b1d443a3874d1b1536ee0e18dbaa587044c0878694a58345e4357869d19c94afe68f847119d1027e01a809e887b16e421e48b7916e1c3a309c1370c254af633d8542a577032c06482cf0f82062a080c295069e0b3a023c101008d4ae60248127039e05ca95bc5690c314ad612a817aa56703cc28987a49ecb1d0c7b28768a563114427584ca9f630a947d852af869e0ee42b1409f81de027c82b52ad838a03d482b50f9887e43e421c52ab8a56185433652a98d4a135c36d52a7812a019c1e983cb1f9e1cdc23480308e030a7416f46ff8dfe03a438051758d3645e43749174a54b014405852a39b8206dc72852a18bb217742ef8d1093874a844e385db13854a862f085d713b54a7e1be8f6e91cb1ae4472529d8ab2160a94dc85b110e1a0a929c29524a546468c88682a5331a143018668a52f1854104529588020cc2949c23701f61eba8e4d04b0fee4722948c3b32305086610c82131c5149a6033806b0b92038c06f89f324d219b2947c245080716a40c343df8eb60f7a112c0df004208942018206a51b0f0c45d528b8c7a4a2644187c4a50f0a541675285883e45f2941c2f91eb54a0637486bca4ff1ba421091aea3a30a6c4714aed86922bb26f7c75b23a136e66f784ef1b7149663ac92588fbb1f74037527d8e621cac2e6527b84de24b293cc8410fcd49de34d86aca4eb0d3c8395273806a401a938c7430ed149be26c86daa4db02bc284526b883e22228dec23d237949a63ab9260a397216c8e5511b8026001488d52678276097c0ee52658f3220cc24752638aae160a92ec0e301be01ac033866f24ba19b2930c06b00ce159c2e64f1b88423c6a92fc74b1f5549762b785cc9b8706ec6e1525b836636ea6decdc3035e36f2726c1c5038206dc726492185ae1f040c648fb924223ea92cc06900ce10bc1cb83dea4af01a4033838f07b541a63cf883920d2123a92acff30315494e1a188e2a09306dc82447838f060b42928c7310e6a0aba927c317081a0c42926c29511cb0d44168483191ca214a23bc50d09d6132c23b88311085492e52383eb1469492622d84e0a48b1d643bc46138c26083a921c60503f1444611e8121031944162b8904588d21cda6c2c1cd0345357e30a85ce98830d2416b4b958486063250bc4d1222108a6114817a936b1d2492190e9206619441b38a17172a26d4620843716812e5692187490e8a43a42178c9a968317cc34691971ecd285e92190e920660d9c3288745172a286c50b8d850df6357c8228b409abf490c8748745220a357c20c87210e7207bc86183faa08b09ec8224b9587e6490c874903306ce19443a48b950872093434885f524830fbc5424b95a48643a421b87210e721064156910520661b8c3288745248a035c293852d0d261a345ca8d5f0bea49041438ce7015e1412922d24321d21b1c115c22b206544161f992430e8247d42b78651140a40cc882852d0be64912923c52d0da611a42715245a1d240cc1b3865123c6172c8cb827b221d127e32885ed0d1a159c24f85c6a4871d143a38d48a4831c74264923f917a2284365523d903e21dc3054875914221d247dc8fb120a053c47f4921a47a24640a58920a47b05240a38950a477019c0d1802501d548e6437821ca46f027491152358e8a1d82919c56724631d6c39b522f8d3a1ab28bfc24d231d406631390190e461c7c3658fe30ed14066313917f203115fe391857f0d6148b626c8506a457027427cc8bd109a13e2914c75b0b8d40663138608915f406445752278dca1a7c36552258a9e029c282522384421f4c2c3509980364262910c5fb13e5487e1b5870ea43b1abc45bc893116d486e3108680a4330efc78e4ea98e7a0e0c21382ac9c3b1a6c39d8f6e9c333aa470e84eb1c313aa627684ef1d51485e25e8590a42b11547fd52138a72406a908d1910cfd232686288c8a41f152c34b520d9ec61daa8fdc095011e47ea905c803241321842c1520781060782902c6212055480e2fe8592a4031b8c3b551ff83de0fea8fec08303c547ee2a585049017225440551f98bda456210fc7630fb2) (ReplayFast.packedGroup 6 0x229c413844d076a0ef47b753a5a74a2f5a9c9d393180d525e3318776a7131cec45388c3271222d444d870f063651faa4ac6e30efd47261a091c88ffb03fc38583470ff9524e2f0913ea92317942eb8ab694f70fbc53d520d87ce0f9455848038eaa0df440148b3a41a22caa47c0cd10fe18f2a46c8bf074247daa45c621205952262ee91cd1ead521e29c9190a90b22d4a0b54838c4e18b455a548187d22b2a994d32928ff1a74366547d8e9640b244cc7fb1131395645e869d1ca951ee2409420a0db198c24d85c88a8b1514836547990ea1b2a6cec02f0af108061008d9ca8ef3ee44475475a1e61272a39c73b271151c62e585cd0a5e19b2a37c7550b5951b606b866ea8d7471408980e906f14f4e39e93d2a8d315c49c25467898e3f4aa32c36f1d894f4e2f193d2935b0dbc4d65139a2721822272c52b09c9518e2b88736a8c3131c890490f898e243aa2fcfb90c15517623591daa8b717849085459914e23b43b44ca187c63282a2bc8a711da1dbaa2ac52b09c5514e29a86210cf9514629c8f5ca3df1b8c3bb482f829647ba23cc781105e11e2a27c6210ef551367ae8c62a897156430543df83320f7aa24c5591ed1511e38f91daa88b1d243a28c5ea8871d3c3b554419fee3ddaa1fcd5b0ab23442980d42b2601134629284d10a0150f6295866ea8770dbc47b543980ca019c0f1543780ce01940f054358e861d243a28c9ea8671a7c37286cca86329bc1f28bb497db2fb4604862317f52fb6316862717d950be1f78a64a85b50b453285df17dd50b62f385db14c13d1e52b85dd17053bde77b8f470cf63bea77bc6770cea3bda7a2cef91e8a19e47a4542b87d60f841f48a86a6fb4df428354298e8e1d24635542791863ee47b4542588b6138a80cc4c920314b862b392e0a847188c89c8f56a843058c2fe85989f571d0c7d5541f8aaa1642a0ec6e90e19506e1f593b2a8331b9c365871d0ed513d629c809d09e9472e2ea91caa82f0dbc38754158e861d246525413809a02c2a08c5d313e5503e8a29304a81b0fa4564540b809a041405854098c6a189c69d540787de29a2a02c09d2251500e1d2832899d71d0c3a28ceaa8030f845b353ff813a231c3eb9128914b229444f86be9fc71bbc9e08fe3235d48261cb8408912f482444b53fd8ab24fee2ab8d30a7f30adc7ca53f788e2476a9fac3ef14e14fce12f8694a7e31bbc3a58768a7df15648ed43a387463dba9f6c09d04414fae2f08c82a7d3040c05853e7829229c29f2c3e716b54f8e4499178a7c322f442b889510120e9c39286aea75b4eb444b53df8c5a1da2101c203086618649eec72d0ef54f6e1f58b16a7b30df43a98790a7af122c35e53d58bc230329e9c27323214f460728286a3b71cf48ed529382324a4a9e7c56f279b1d6c0cc85caa797025c11053c98bfe4d7a981c26f04ce2992052c0a52605013e02780b8a78f11c47ca504588ce41129e2c1e70c314f0e2eb85e11a694f0634f86ef0d954efe34e8ec0a77b11c404e84f6a77711c435653b988e21a7439e8ec0a76f14b407553978ec602743ec8220a6cb4d949cb8be8a6cb0fac9b2530fa61e4ed61f59394a7670f8464553b18a421a329d7c41906d611329d6c8610b114eae23486a8a75314d434653a787d64c1a9d2c3e118a54e8e1588f94a74310bc3ac877aa39718b48e59176a73f45242c4539d84de4e6e3169210a733118429484e2a72f0f84632539587c22c5a9c9c3e119014e462ff8286a71f156c7b7538d8bae2cb29c5c7430e9635ea9c4c69d270f3e44357523f8d3a48fa9c2c7570e6d4e0e137826715994e063119210a6ff1d3431a902ca6fb139c2908508a6f70fa456d53798e3e1db29bbc3e719054dd62438936a6e71ce439d8c1ca6e344043484fbb8e721cfc4bb43ff9f760ffa89cc87122714dbe1f48ae8a6db0fa4572536b8ae200c29b4c5890b060e942bf53678e9e10843b5536587ce2e929b1c3e717514d86140935f87de29aa976c861112d456e296836126bd1c668ad87170e321b4443a860ea2b7230c8ad8fb925d94d7e18b802f09cd3f563748fd4841309440978208a6bb0f9c5d5535b8a961a32899d133244d4d661378220a6af4514110535590c2161a9a9c69b1d814d4634f915aa69f1d2c37487689a47348c3748d1aa69b0d3c824534b8dce1bbc68e5349829e052c5244c238dce1bbc61153479f121cda9a2c5730e6d34de31a8d36a68715cc0ce9164a6830f8463a48859f72221299fd2d503c54cf697d83eb26770f844d2509ba136113299cc6e51a4132ee20f8cbaa66f107c6625335933a1d843a38bfaa66714d4284533190c223544ce529b8baa053c137929b22ed4cbe2a58508a65b0fac1f08c94a657175c3b05329914223c43b5532787d63352992c3eb1b014c8e1f58d82a6432d240a78d28a63f1ce439e8be8a63b1ba48d7531b84920a1a98cc24901d54c5e2a68508a62b0fac6ba4f658bb63d92989c26f23214c4645388cd133944ce8999234a61f2c14986c3e715e14c2e1398a34a6130a941ae8316a60f0f9c5d84bb397660f9c6174aa38bb62a8a982c26f04354c0e2a684830a114c0653783e714b1087e39e814f043d3d96374862d1ec94bfe1b08704a5fb17842ea8bf8a5f725dc97cc3e712894bde1f38bb6a5eb092414651098bc2178c537427780ae4422078c0f104ed)))) (q (q (ReplayFast.packedGroup 6 0xdfc1fd55878bfa27caac2c6c70e05560e30c8958ab0318b44be557f8aae01ac03480651e3e3d3474b88ed11e6216c44585830cfa11ac29a84c49d3f242c4e380e301be19bc4f3957713a6008400b891502ee18040a58e7e9d2f1d043b486b9143d276e035806900ce3a9474b86b91d3d271e518862d13cd264e0bc81e09217242c4ed89c713261d6c92b957ea43f1e5490f51c38e661cac1ed50d186fe1e42500c0e101be01a4033838f08160f541ed8759087d271e1f38a0092bf00e48e190d0921728044858a0112be56044e381db2b05271eac085d314021d1c033806503ba04ec0b489c70aae161443088d50ec22802ac1c06700ca07742098290ab032804ac0890b87de242aac0c06700ca078c0f0957f02c20a42abfca0112bf0fac4af557d8aae44f2abdc5a9222d55e642d9262aaef166c4e189d30baa28023f6c2950fda04028bac74b22e941a62879068885308fc214505b877e416a057c0af0a0d456e36b915aa6e71cfc9b94d85824e361294fc73f253d402e02f900aaaeb0d6c1bc47dd81ea1f72ab8c3b90201239e35c88e711c9445e0d890691f3223040088003222d46f604491bca73f1cf49cf55698e76229aa68c2670fa52a0eab48a82a5ab17d48f14a839506328c1f59575176217fcab88527150653444cf80832aee078c3ab92d501ca1c0aabbc0830aa2078c0f290a902ae43a43bd8657035155d68198a8329a217fc041933f03c6195c12b877caae32a0c84994d1a9a2328aab0c11120715346ab095710ef609343bb83670872102ca68557199461ce43288c710c9631fc2ad83ef07d62a0c5d88281162a55c4ab9c1ef081630faab8cc7f0c425312ab7c3ef150555b62fd8592aac31cb43a08757194655848b7d16f119955861f787611506174cab083eb0b2605a45d8556b86de1132ab4c3ef19451f4e2ac81490b0a1f4c7e5556786b646a2ab2c64b0d25558e137867eaac331842eb8c70933b020c0cc85f703c1232e465899c9f87189c7e1555f811e0254283555d8122025430e555baa064d12aacc75b2855555e0c883daaaab06649e6873522c1554e396872f027155463e490112221553e48b83e912f524061f783eb12014cf6a82933caa9b38ec30e554b9dda3cc42258ef8a6bb506c9ae542ba60250aaaa4c75b0b99551e399872b07b1551616d82aeaa870b7421f54dd8e865372aa0c5590b0d54fe3108690aa7b107c539553b84b610faa9cc19703c554de2b4856d041d54d602a8176a9ff5024a7f8d5aaa6709341185463872e3f32962c75b28c533d69628cf4aa47058c14085fb0d2208c4309859287fb0be41fe432385f20c8a790c64714093c362648fe29e171c843b64e3b812a548a71bce371e4238f418f8f0c9c6f38dc18d83211c7538de71b831d1e1554c620f83faaa5f106c5db552d86aa0c4a918c56f2461427e84f861aaa570d541ad86dcaa530d541874f0584e63c12050c2510345010602080a0aa4f0a7c18a52a3a54607040d78dc8aa4b094409781a0aa47116c018550baa162d5aa90c46709c1547e1ed83d704ae068aa5fc0d3297d4c7e39f931ea9bb4b14a6e543da87a1872a8ec3670e115426a848b9eaa3716a48de551999aa106c6545517871e48c21eec3dd07a94feea5793fb1a114a4e04685192525545620f8caaaa2733043168cbcaa23107c65a550f87b654360998736aa172f1417c8c2aaa13364417c8cd4a68b1d6c9a2550787260e5401855038732540aa82c06901c23532a81c39b006154063b4876f0e96107c664503b87b640ec1eb54ff8c5a34c281dc35f207553f666786ef199153ee3ad857307361cdaa7ccf5f0062056c2c954f787c2310aa7ac19907a953ce914875b29e31cd41eb536fa6de4fd61f593f4a2831cfc8a054ef8bc230daa76c74b19393bb622284471dd9520e20d8a98956f520c5628635156d3cce565862315853bbe777844508963bea777cf33088e3bba038c06300e148369068c64a9d7108420f8c42a2cb067c8b254e9825604b439b54c18e865302a73c29b0fe5539620f931c9a9b019c06f843f07a933d63a28d4c956b33d42eb85e515692af62ba84e2955b2ab42eb85e5157933f62ef8aae99eb2a942ef8cf496e734a457385d91aa529465b985d70bca29425b9cb730bbe293a556ccfd0bbe2ab2a71c559298953865bd8b830bb2295a2e3c5cd21ca171aa6fc2db24a14c061f79300a9bb1d2c6a554db81aa034c22054d9972e0adc612536fa6de30caa6bc68d0d2e195413d54d5856e2f5aa69c69d0d9532866508c28a9a30fac5d854cf87d62f9aa66c5f3241d532e5cd82b7185d53261f48be8a98f4cec4bb54c5a8be230a434c74d10d21da2a61c899065153063a6874f18e952fe06b8670a97b1084a5dd029263952e6476876aa96f3fb48bc54b5912a45e2a59c2812963152c84954af8ab2156c68053898dca4e227b4c54f0a8e03aa69acacd0bbe34d243ac8751ed152ae2ed94aaa95b0fac60f54ab8bce2ae2a54c5db19f1480e0b19202a94f0fa45694d3d8bae34f2434c8690b591c9e393860aa863176c2f08b72a85750aca18540da81a301aa52c5ef22b1528e16082c7006129ee1f38a7aa5ef0fac97b54a187d62faaa4fcc3307c232a27e6c75b1f9952763739388a9370fac6054bad87ce0fac5d6549987d62f829b1d3b318250ef61f59362876b) (ReplayFast.packedGroup 6 0x485250dc55b0c1528560f481eb1ff527fe6d789ff1b5a0c6c6d849ff863a0c7c6ed49bd943627fc50a8a2713ea40644de55f18126024421792089bbb025404986e09bb3159c2f685cc9b5f36bc6ec83211bb957be0168575267b187499e8616a15b196c85655ed8e723b12af5c5f722b957a6238922eabcf0d9c36e55e595a614e454f55dbabb62fa2af1d1790d7e0ac416582f2abc30b2c35f4a6787de0fac53355df89a61b6aaeec24d22c1576e2388bd6abb31c9435855d78c2a3e0aaeac11903110b4e14a82d2a7c74f8c42b45658aca00527f6cfed0d593a2e27f8e8aaba70b7c17955d184fa194c34855cf87d6255aae6c2f103c1572e0a78b38ab9334342f38aaaab8f17842f28aceab8b2cac0a58b0495a317842f28ad0ab870684ae0c02b05bd2ae62f28ab8ab7f1544799c2850d2d2ade55b8f3315a956f63a784271b9d404e3729013244d226617c91f711323d52addc4370345119e233861109cd56e6a748030ab6f0f5c1ed82572a1e48cc0d153bf8e764efaadac5690b2656ce30e95b1a56a185a8a9d16b22a556be02680b8aab7556c01855678a66559aad6c7570cca1deaad5c56f2a4156a62fc8488ab4f017407b8341019956962b395a38eb606642e64fa78e8e188c7d3427187ea146436487f304e22a4a50cc567143156868fc85ed2b3f01542c851f18ab647c2acec129025a1862acdc09306c2558251bca4707ce28daacccf0515d1565e6a58ae10bb2347aa78c72d29e1565628e92eeab2703bc03955918dfe1c0c299877aab1f0d8418b4717ab1e228436594190e2e40a2ac7c8f1117a1c543b555838d1a04443484d558e7a229a65dccbb1aa955fe7048e57042a3972473c51d052a113c47355779422250415b897a839306cc0e281c91b9153860908186a98f0aac187544f84a6101c87f543985563eca743c2391d0d509609981a8a78b1484a1253b187060fea99ec255040d496e12c81a69e8b06fc12f8e4d24b50e76017802d073a418259bcb3704e6290a77bcef71e890cde19b832f055d028609780a09f3f01247cf533b8a52118424e52ffa23e124459dc00d0026238a524ca491676099c56a4a4984e609bc52446f98a3e1be297dc70d2562534a97cc4d90c394b6e3258618a52f049c0d246498c924ec430b4ba387ce0fac5d152698332078a933c6230cfd49662868540a2e3155c2eb93310b0942fe39d913f0e3a4e1a846c7310c3218742349454a0bf14ac2704a538e6a1cbc2e54a4fa0be294c2f08a4ea1132dec5c585e314ad417e2f385e516ed294652894e0a02713ac3864f4d8dd222dc8bc4f1f9ebe164278dc41905960f5a782d31d204e45e2347c5ff0d1d3b8e1c1912908361f3c40b83fa9d3f015c71d4e558e76395274bc34325b5353664e83e11849289612480910222404a4e3c249040d270e07f90888f171144022878a92ab017482f4951877e3f72484c50f120b169486a48f9821a019412d908c9193024c1ae80ea917f145422a848e90d304bc94b4865848a42fa3c9c6d725fd02ce083852109fa02cc00f84e0870314e47e04123917e1e4c091838110d2016c034806707c221944d248bf87d61e4a432c3db0e6a21921c0c79310d20e0402d890b2aee01a403383eb07c2274c4d2925907aa0f6c4db84190e6a22fc39f806700ca04ec0ee825f24221d8c3108623104227dc9e29588917f1cfc8a491768f274bec02d806900ce0f6c39a88690f262544432c5fd117d1e4e4aa890b070221a44bb87470bb649644a5805b00d2019c1ed837b0e6a0f5420c8065144a45dc09d81dd10ca242c3a385db1192079c1fd879310352326485825f0cfe18843119582917f019c03281e31f7a0a42434c86911fe0fbc4bb486987d20fac48a47698832513a2d5c0f700e512363cf905687030e0402d806900ce0fac24683e707b62512246c0e100d20f9c4a283971a990e0602d806900ce531c99e839707b5048e1f589e680b7242c02d81230bb60e041f5895487030e04148890b00b6048c2f385e10ba6008400b943902e249a4482438180b6048c39683811216179c2ed85d313863ef448443819216016c09185e70bc21d6c1f389871f7e240a091c9771216016c2e9806700ca048c148959113ce17740f189148247016c39695930ba6242cabb85dd1f7a245202dd2f912ee563caca92f9138e3eec3a0805b1e0a274c2ab85ab114e219a02dd2f9138e565474b80e30b36037c337890b01a201a402d81230bfa245414782731dc5048eaca89c725f2038c2cd80df0cde016c091806900ce28c44bb890b00ca274c74f838108320f521c0d17124ce2882091ca3101c2037c03489a508823c6a02dd595138e4be451889771f76242c78289d32676155c47c874100b60ecc50f848d0d721ad43b4886911da23cc42d88bf111645dc09183810cfe05444644f05a5f2271caca8e970bfa4be44bb83e912293a5e071859b01be19bc518890b0e5a034403580692afe3d3478f89d31d2e23cc4459563125a3ef448a828f1e09565697c9592938f4be44e3959392ee279cac8c75b2675271e97c890b0b3625dc4e3958f8eb24cea97cc3eb25f156060358067131a4b7c48152f9ab1e242c97c875b0eb256044aa558f80d2019c1f583e7128a1d641ea897d0832232aac6c51d052a239a368c2f90da1562e0f7904c8247048c08c8584ab13)) (q (ReplayFast.packedGroup 6 0x123c4358457244617a2859c08b069640921e5c19500ce06ac1d9850b2c6a36ac1e596332c62380c28a851d216638147068df9012a0d940755631833258c4b1bc4a91c0d0f2e0cc83cb2c62381a1e5d6351b56142c0cc8195094e380cb1b851b0a2a14747058e051c1a1a14b1d866f0cd237e43ac861107960d9439b86d32b2158f62548e02ac7714d40ca81ab076658dc6ff90d700ce464c859507d86860d246fe907d1bf558e629387750d0a19bab1bc199032a019c28585150a3614747028e0b1c1a02543ba8f8b0cde1a14b19563583a658d470390d71bfe12ac701851d00220d9c7065635833258c2b19c1992c6601fc0f25633a32658c6287918b8a1a380c99d8e04a16702fc065850b0a2a14747028e0d012a03ac1b08dfb053642cc16750d7888e37d2828c1d520a108e6830918a841f01a403790571bee00cc14e803b0062418470041d781fa1154031850d011a01941788dfd23a2435c4218853204a08cc11c823b046e08d46ff8e0b1be237cc097820f257a38240eb9050841f0244286870b1c1a3e2c8c386c7099e180c1078208ab870f346fc525984b2068a86bc50d01fa018c04691d121ae570c70550d78a1a11548118491117e166c3f4806521ae08e411b82351bfe37c46f98091230a0ecc1e68df90d723f747068dfb0eea3e2c2038fd6a1af4744031808d0a1a03f44468851098603f42868e0924b2435a8e8c34323a158be3b28642a4770a541a1850f00c603fc299852d1c163814046923b1bea570e11d8679111a2144287853f24b312f48ce523b811a143c031923b1076408c7f39025059e091412083b31be2444c6f951b780c637f407f803900e61e644198fff24b237e41a18295278a0b3c70683b30a6614b47058e05236e22fc12282410b3637c48c28df2a4b337f407f803900e61e64419850b0d6e3834299852d1c16381404688bf0b3616a42cf8df11c120754ae180a1079a37cc6ff823f24b158b60d48df0a57737d447cc44b1bf9004628d88f91c15000e95d8df90376004441c883d1f321e8c0c4818b000602ec82b962b85d636aa008d2bb1bf206ec1758dab01ee01bc3cc87bb0312062c00880c9091d57e62228dfea57706ec1a183bf052a4a1c95d87eb0fde3e6441e95f9031158a636382fd1bf5588eb1184bd089e3802b13c2f11bf948ee22a8515117e12447f48e0d0d7247461758df89fd3166c8e8923b1be2092c7f4523b8b4a40827f4c10903a602840d3923b1be60ecc1ad836706c20d942608dfd1bfe37ec6fc8e0701fe0a6c7f451d18a66382c2cf902189863822455c0f900e50dce18d837288cf14ac23347ff832a0f6237bc08b23a1150e19384258982381a193c70b01fe0ac41a886b90a3a365497f96270ffe214c45583730a861bdc21286310ec640b43fd874d0e9e408419356278d72147481187e90922589600988e4a78b03fc8c0c3512b2913ee27d93c491f314542878e051c0e025447c5073a0b637c2434c0771b5520fe6f8919920e51bd611990cd1bfe08fc1218df31be21854434820f825e103c10746f3889237fa35bcdfd068e03fcaca8df90e16143c6ca82e51bee00e403987990f421e8c41f880110aa0dcc2a18319063611146fd8dff054a46047d88df30d8e022437986f512aa1adc318902cac470bac1778df92b1a37dab10c44b1be9587e35c844f0a3a125ab0ec401082a3ecab0dc51301f21c2c8738076a10f421c2e8561982c605eab0bc5931f7a05ea51fca3b147e17845234ad787de2b5a52eca5d07d20fbc5eb5323a646307ab0ac5e50bce342a8fec5f723f954f6665841b193d331e64b841b198d30f6210841f187516d6210841f187916be2da85af0e6d16e62dc85bf1f9d520ea419519aa7a2a226e1cdc31bae06dc7474dc38396370a7a2d4eb2a313a4e1f38c969c2b53ac20f8f45084253ba708c69b0d852e365cf8b8d0bc22df218ec31d063e0c6c70a431d9c220c747495089949e42229a4d3491565584e5299160ac23171439b560faa064582b06c19703c1582e0cf96098eb6172a52eca9f07d6297273cd6091cf213bc703560989e213ac7025259868a2552418c0f9106249623cbc1b1031516b63cb85acac0f4afc6bd5605846e16940c552bd8a1e4af2b01c7bd1fb20beab00c04d02f157fe02a8178a4b313ac92c55fd9f321e7c03a506381f2150c8319056abf70f641298138abf3004424753e784fa1a42521ca43164e052c5805349a6924f9c5834f45883e108461c4e2d8cda38b40754e4d826a081a65bcc67083632da6dece4d1e8a36f2afbc26f1f9557d61f5896c929f0fac4a755f387d6254aabfc019132527761c1841b05592496492895292630fac49849c987d6258a4e2c9c50bae17844ee49c5938a176c4e4547981b2033c146523f8a721a0a493c09d029e0882492c5d712ad248e8f589230122175c2f089251e42249a90ac5570bae161271cc8c70fae086a710c559029216124d9c2f9012a023c0498091013a38e471084c903de26ca10cc2192afd05de48b8a0323d6275c2f180d9019e009400c828f04e648540b9841302ed48560478091046239740a4892ea13f11ac9705019899251e43044e598e621b82716c0dd01b20254048909e9bb71cec91f4db1883e373a40ac0ef006a415c3cf881507e136be8bb885b110e558a6d6ce591c5a085c7594a278a2a) (q (ReplayFast.packedGroup 6 0x39c07284c31c12167c8d98403a37e1d943838e0c801b4004703850f004637e4119800d1c12100c6fa80fd0cf616a4705825b04aa37fc6f9918d069e0f0c044900b0362502233dd0011c0e100c6fa850f01fa445c6d5800d2041100e8008e070a1e008c6fc80150492093c1268dab1be6382c6ff80f90b522362006d0011c0e143c0118df90b4a00346fa8015049209346d58df31bfe03e446c400d8b4a4004703850f004637e4030823301fa19ec0da84030f8a404441e885510da123c8df92bd0bd6003481283432bd9100e0da80231bf25814201951aa00340042608daaa00340046ff825b1c16595c12b8df104a646341268df501ea12d42548e011c0600ec96c928ea00340046f8824b21ad4006b2780231bf20f0c1a7823324ea40046fa80f5209149d63e18fe7004637e41e1823324ea040407b8df705da37f2b2bc24d04ae37d40d88df0838f071c0118df900c208cc80380891be60944129883f1bfd546e1e18dfe8047008ca8d8df5002a092c8898daaaa37546c0e28023acae1eecb2c8dfd05ce008c6ff90d70496474480048f981f603dc085cdf5002a36aa011d6570f7623e4119825704a637c48c6810b030e383401192f0acb3112c2228df5049a37fa201c23304ae094c12d8df1231a100c70556578f3258ac17482e51bfa37dc07b806e91f30b9447c8dab076637dc01c80750f321eec7f08dff07661eec86b9001849609246f890011be53f86126825704a637d47f08df091f3005447c8df4acab3e643cf8076aca706dc6d55651836637d2211ce0b04b6093c2118df4907321fc41c41c79c1246640e3824b1be9593e0e28df50496444e0db8df08217444c1268df5021606c4a8dc8f91b55444e6ff91132a3557f6b288df4aa3736ac0db8dab1bfe0d4c2118df50492093c6f98e0b0a3e546c01c8df705c2593c07b8dfcaa3709248c695fd11b9042e08588f985ce23e2085c25b1c16147c1298df3011208cc6d580f52ca6546c0858e02aca70d1cb214fe19fc237cab28c4491bf9593e090808904660eec805410b811246f484585a3007638242508e0080470a946fd829d1bee166c01780270046593470185a90b4a382c70485331f161dd412d810b221a58e408a564d8a621272b25cdf5079a108ab24c10f2129000e1b2853505d60ba41728dab1bfa37dc01c96411c06143c45587990fe220cc3dd882d0006039c8db9620800737f41b287030d8e0bf46fd8f5925a20ecc7028455117e133c30180031be2591e1e695f88007166c6fe8dab00d206dc00185a9200238247058df304aa232433486870229590601c85350946590470086c711561e643f8882d05fa37ec9688e051cf2143422884ccac8b1c2cb21c2e91bf959061b285310e0558fe00a9620ac47115424851d1877637c2001c5a50005444e17391129fd312bc70140158962380c00a8dff2c4e47441758df92c4638341778df7098212f41dc92871c0e38043f7850f089e20f47f4848e802b0bac12682f105de37e46fb8295002a37f41a192870fde20f4b118e0d06ce00447f490d5097a3802b1dc4a71c0d444e2228dfca14b12bc70440159bee0ecc6fc8061077e37c488990a503a637cc08b81a7097a12c426080890b3638047018e07008a143c22790f1002958d62248df49f3b0fd40fc400f8486017c1e18921204a40c43f4800f05ad2486004800b124103fe38580ff067e0d8c1af8df91bf60c9c6fb8aed1f3a0dcab19c33f06ae0d646fc8dff05360f0ca86c2d70f824442a6dcdf1079a37fa470c1312a191e5e0898e070a1a143c2888e051c06382c153c5c12675042e0858dab0072043c6fa81131c0e03b406a8237036258cc6fc82a70a1a143cb1a8e051c060b7c99d83b30b36415c7f98796854f03b40858dab021e37d4b198df9036208dc01c808b01ae0354a6d8e03054e0b7c1d9905711c21e641a587bb1bfe062c1e383cf0b3651d2a6dc10f1bea042c6d581b1046e022c02e81131c0e03b488b85a900de382c3cc879d111a42cc1a68dff0b5f433470642a781da042c6d581131c0e043c6fa96331bf20a9c154802f036208dc02e80d7093a16bc2cd85b91c1201bc705867b0f321e743dd887b2166062c3218dff07661d94a6d56358a1a143c2888e051c06382c2dc933aac6708dc1a49048a0cb06ac0d881a11be10c6e1a0831b20ca412ab18c2e905d61adc6d5562d8b3616a4b16534386c600ac09a9343268a0b7a9a1c117005605f4048859b06c601a416f83b32c6206243e28f99107a1e7cb198e0326863e2c8c386d3117e3812b19c253012214c407584b101da21a2b18cdf1037606dc7049409898636aa911c7bb1eb20ecc1e68df1036e062a834c5c11c153f568248df8965b1b1c18b48db812a38142608e070962075c70144b380ca042c0754423888e37fa036ce0b00da167c70481d51bea08ec7ff83cb076606ac02e80ed088e37fc1e68df900ee1e8c42a8423111a002c167442381ae034c0688d95068641f41a88e071d8a236a036ce0b079601b4705887b106619cc1428df5047618f4301848f117e113c7028e010cd61a4a036c199079620cc5968df5047601b40f2887b035603b4247849500e2001c22790571c021e8c42a84230966381a211c5d3047619e446d863d0c8650242118fd4965b06ac12f919304fe0a140ea8e090cea167c596906921aa) (ReplayFast.packedGroup 6 0x84006850b01d619047058e072326423cafe46f18e061c1c36987710e6d1906288851b05cf58dc70142898042009400680ed01f203ac2938e0683ef04bc6f9823f05c237e405e811700420094015800d1c1a0b9c07680f901d6381c29185250a42380c7058e050d721d9c30286f10b3e38240fb88ad108a1be446b826d8d8e493c6fd41f781f2381c2928e0b0a42381430280bf0f9621fc0fb8641042219cc13682891be91bc68e08839106d0b9e706812f1be608fc1708df900c2022405e83d30f6603348128fe710fe408c173859b0de2380c35c849700261ec2378c59b025e37cc11f8021004a00342e085b71c1638243b388372366180c3028e071c0a15142e742e7825e37cc04480bd047e0b846fc806107a61ed442387b311023f9c3788e0b05ce1ae4701933b095238142518e070c0a4ac470042e78ece0b846fc80bd00561be4363924f1bf631041d982e68de30b846fc8061025e37cc04480bd047e0f4c81290230f663f9c01690ed1c061ae41dc82d7a19e0b5a1e9c131025e147c28e85191c16380c7028fa526750b9e0978df305c237e409880bd0056493c6fd83b9047e1064030808905ea0fd46208409187e1fac3f48823204a1bc421442e190da380cae083cd1bfe06741e9812f1be604cc0108025001a0b8407680f901d6381c29085270a4a381430f8e0d1c161dfc30287671a66167c25f8e0885c321b4701812f1be657041e68dff047e022405e8fb11c0e143c2228dfd05c20b9c6fb8dab007225527d8c12f1be657041e68dff10da380c7d88e0d00420094006956121ad3ec6031823f011202f40108025001a147406687cb10fe58c47038fb101d6464c08992ba9f63381c28e823f022e365429085251c0a382c302876703ee20dc320859f26252cb617486b690db04bc6f995c1079a37fc09983d3033a00b4b26933b093a383470285230a5e381c705861f0efe591430287671ad5030e26783f3165902f619f802b018602f416f4403801a21940c2818d1c16166c2d2866f1c121a1cb2840bd8766030c06380bd022e0ba46fe83451bfe0f346f884030f9b58fc6d54403836e21b2200c02d00564bc4369839b268a5932188c4071be503162068fb10811030e6fc834f069237fc6fd84011bf20d0c6fe800d004a0cfc06184b31b560d3c6ff8021235a37d48318e07069237ec1a88e0d019602f4016802b062e1b5421c900307364d143ba90391c1604ccb268df12af6380a061cdf9069e37fc19f800d018610fc1a48dfb069e10046ff40c386a238342968e050a62380c22a85331c1600848318e07069237ec1a18dfd069e37fc06580c7018a030c19f811700561d9437d8311062e0cac1f984071bee37cc14a8605238e1f243e68787110600e43208dab0cf2100a831c3511c1a0034293907ca0731dcc36a8736a05f14b436991b8a04319d428880f910aa220c29f84e90b9e128c3018e010c7618f246fcdab0cea144407c84a31c02415431d87990f4621ec42a863d11be180c27485ce8c7701ac33a80f9048208ec1238df31bea37fc04881cb20aa1e8c42a85e908c214a48d68dfd093a166c294803b0cea144407c905520c61e643d1870b10f6215470688df217a13a43b285cf0c0618ea428c05d0cea144407c888d10a2237c2f484e908c214a42e78603216e523a800c3510b521ae4a864fe980be0184ae18df091b7144c28e85191c0e380c7028095118921b6b2a81848fe7111c0878df48f57144c1a990248bd303e429a8e051cf2143429f442386b640e2128c1d5205d071e0e381d785d237e20e3c1c71b56143c07c8063001a1ae4706853306b61c0c86686c71bfe075c83c80eb1bf6024414d87f31be5075e1a780671be2090c82441c7801a00546fa88db03ae38142959077096637e41ad86b91c1903f67f38c4080474154700400da002381c0068511084500368008e0701f2008c6fc8233038e03f46fa87ab1b5609448108dff04ae094c12d8df1231a382c33c81b3001a38242d187af030e0d443e2886d110617ac2f491b31aaa1d0ca5c400d8f5636ac0068fe8a04303f486b41b5836a3822128d0011c0e03e40068e03004637e404480c31be6094412982551be237fc705800f0b4642923d5c0fd1bea400470380f9004637e43d58089000200246f9825104a637c46ff81b125b2442a7f0c0770f321eec86347ab81fa37d48008e0701f2003470180231bf23f8470684a31c021eac1a783491bfe37ec12d965725a2382c82a8e790cf2432a3d5d0011c0e03e40e380231bf208cc3d54fe1a002381c07c800d1c06008c6fc80610466593c1a890250f3a042e82a867a81fb400470380f9004637e41198015049609346d58df1269a37fa07cc0f901fa042a201c0151be9071e0068e03038e0b362588daa838f071c0118df9069e0b346ff96572caa3f820e3c00d1c06100c0e3867b894638020e3c03b038d100e00684ad1c0500368008e07004637e4119850f001a37c412b825104b2092c6ff8df31c1637d41a7808901fa19ec6d584030b3e382425c8e0100762552201c0231bf200346f882571bfe0d3c11982511be602248008e07049637d407e82591c16018428780cd10fe4094811867901ce039420186428cf74004703850f001a37c41288df3011208cc0118df900c2092c6fa80fd04ae37fc1a780cd10fe409481182591c16))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e2868e0d1c0a1004381425180c247420fbd011216e0632098c365025f0b7c24e83b30b36444207bc7c90fd20a6c1e182ce80c302f408b802d025e04c40998df3011203dc0fb82511c1a0d6c1b3836106ca37f46ff8dfb1bf223e41fa806105ce380c37c8e0b0f6238148e385171ff90b9e07b82511c1a0d946fc83671bfe0d846fd90e101ee094470683651bf201840978df306ce37fc1b08dfb07ea0a6c1ad8dfd11f207dc0748089017a045c01687e70fd23f643e3902505fe07e428a86c705cd09461e087e701ee09446fe83571bf20d646ff83551bf60f4c70183b911a10f4e07b82511bfa0d5c6fc806103ee04bc6f98089017a0f041e987ad078b03e4b1b43c1825e37cc07b82511bfa0d646ff83551bf60fd41ab8df9053607dc07480bd022e00b47ec87c705fe07e436386c905cf180c2738e0484a303dc1288df905c30d8cafc425191f207dc0978df301120944705851f05c236ac17384b11c050b9e47c86b924a6150c6fb42e183ee01840978df3011202f481290230f663f9c00682e11c061ae44728563002600141d98497200e166c0d581a685c307dc0978df3011202f44aa803b0cf5094612885130a3a0b9a128c06111f207dc07b812f1be6022405e802d0f663f9c1288dff03ee04bc6f9808901ee03a401682e11c061ae4957425181d20d7c6fd829b11ca0b8470141f781ee03a406a812f1be602f40168021004a02ec1208235047e382c6fa8dff1f1600541b18e0d1b5637e417095951c0503de0978df3005a03dc1288e0303ee090470582e18b8212720fbc2511c0607dc702812f1be6022409880bd267616dc7d284a3095212c47048e0b1c02381c4288daa84a3094470680250042003407b80eb01da0b846fc812f1be602f435c851d078107de1288e0d004a008400680f701d603b41708df9025e37cc05e851903ee380c35c83c1878237d411a92fe878303b4136c0152b2a36aa0fbc0f7005a12740fb876504a2383428c80250042003407b80eb01da0b846fc8061025e37cc0448131017a166c7d28e0b04821814066887f0c8907de1288e0d0a320094010800d01ee03ac07681f71bfe0b846fc8061025e37cc0448131017a045c1368e03078206747d284431c160fcc1208ffd238d0f061368e0301ee0a9e016849c84db094470682e11bf21ae41e04251804a008400680f701d603b40fb8dff05c237e4030812f1be602240998131017a00b413683c50d8e0fdc70282510de21cdc36a84411bf60ecc0ce829b1fba1f9c3f48fd91082409417f81f1054d094600681f704a237fa1fbc6d304a21cda1e2c26d01ee07dca8e8dfe87830094010800d01ee03ac07682e11bf204bc6f980bd0a2a4bfc11a8df5002a1e0c6d5426d804a008400680f701d603b40fb8dff05c237e4030812f1be602240998131017a045c016802b0eca1dcc3ba87371c1609041368e050a2e181406687b30f6a1f2c43f8fe7108e471c32283f30b360a9c18b8dfb21763f72153c6c7099e593422a8e0284db1b4c41c42518ee60f4422040f785c237e407b82a71bf6142c030812f1be6022405e82511c0614bc29485311c16381470682410c0a1b243da884704d909461708df901ee0a9c6fd829b0a1601840978df3011202f408b8d9504a23834299852d1c16381412080cd204a238c3e590230d6a1aec8e388bf07ee420a128c29b0a1604bc6f980bd11ca1ae43f786f7107a09041e08e0b08aa14ac70240f785c237e40978df30266003407c82891c0e383429185250a42380c705861f1c0a1ae430283c51b5603dc07a8dfd1bea0944704859f1a5e064c2a490fc878b03e421242a78a160b846fc812f1be602f41538241046a382c6fa85330a5e00547068e0325de36aa153c50b05c237e4030812f1be6022405e80cd0f6640943da87cb1fce408c42380c31c1a0a9c2948e030d7258941e0c50b09210a9e0978df3011202f428582e11bf2018406687cb0f6a211c0618e0d204a408c08b802b1c0a0f0418b83f3238e0a9a1e0ce051c1a142c04480bd00c21ed4423902520461b1c1368605054f382c2978e030d72588a136c50b099e1154228867b1c05030e2858117005614c4299852d1c06382c7028605238e115406141f785c237e4030812f1be6022405e8117005608fc0fb8289054e1f2c1e0850b0a6214cc29687b51c06382c70288470c0a471c22a83f504da133a1e0c2a70f9607dc144812f1be608fc1708df9026604c408b802d00561bc442283c11c0a20dc9278f8f1bf6180c7ce43c1805a07dc42286f91c060a240978df3011202f411f82e11bf2018409881330de21ed442382a710461f2c08b802b1b2a11543f5924f0e1237ec3b2877107ea10a439b81f9078a0f0434c86068fd7018400686c7099e180c43687370daa1faa436c7710b8619c2422c1f7051204bc6f98089017a08fc1708df900c200b409881330de21ed442382a70f96045c0158e0b108a381430291c707ea37ec92786d50d8e1cdc26784551c061714b2648459be620dc41cc61909cd20de03086c70dae1faea738dfa8de31bc4705851b0a2e380c70287b1ac9a40bcb0846f18df2380c37885151c091be62e0964c854f07dc144812f1be608fc1708df900c2022405e80cd0c82382c37c850f0a1a380c1538e048df307dc0978df3047e022405e82e11bf2018414480cd004a) (ReplayFast.packedGroup 6 0x381482b852b0c2a13843d1866909d2215483a42cda0160ecc16f425181ee382c0fe80111be604dc0118e0300c237c402f80bd005a0084012800d1c0e44642928df501d608dc0868dab036209442cd85a51c121a1433486030c2a381404684550f5a422c420803b0072132c7008df709d209da128c0231c0602f403841fd8042009400680ed01f203ac2928e0681ef07f412883b3005603dc6fc828986c60b7a128c0f71bf207f41b180611be209140118e030b5200446f98137026a02f408b802b085240c4045808d1bf63814203930905be1b641e7873683fb03dc6fc84291bfe008c701811700c237c41288865202203dc6fc82450b5200446f9813500be02f40159031216637ec1ae81f505be38341ec91610eb21d9c4f640f787a603dc6fe80231c0607f470686b9051201846f882450b5202f408b8443124240c2144c0231c0601846f8811706aa0d646fd8dff07860fdc43241fd81ee37f40308df1048a008c70185a9002237cc05e8117001a0d6c14481f50f5e40c416681ab07660f0c6fa8dff021e10e40fe828683eb00446f9802d0056022c0468dfb03ea3812166c0f71bfa0d6c14480611be209140118e030b5202f408b840081ef01846f882450046380c2d480bd022e23e407b8dab002a37d418b8e0d059a10060d987ae859b00ac045808d1bf6381416686d72b1d0c5e47c80611be209140118e030b5202f435c80c2859b00446f984070de503de47c80f683eb14b436b8317040a139a07bc0611be202f412290488187447c59d8496802300441668e0d084a37e40308df1047a02f4012800d06b60a2406184b3209236aa061c2cd1c1a01846f8823d0112008c701805f017a142c29685330f6a3814705883d08aa16a4247401180c237c42128df9077e37f407b84251bf2008c70180611be20084012800d018637fc0fa850b0a1e004407591931b5622ec6fa41f59bfa030c6ff88f9059a38340308df1047a02240118e03017a045c0108025001a40c42cd85a90b4a382c70485331f161dd4b1c910d09860452061c0f711f20b3470684251bf201846f8823d0112008c701805f017a00ac006848d0f5a236420081f50f8e21042cd85a90b4a37ec1f98e0b1c12030c18b86c70dae381422a84cf0c0619a43439634891b008c70180611be20084012800d0a16143c0758e07021a464c6d5928d1be903de47c82cd1c1a10946fc806103ce554c6f8823d0046380c05e8117005a0034074836706c237fc6fd83c307ea03dc20081f90a36145428786031c16381470384e70dfa19c481b857320690b362128df900c237c411e80231c0602f435c851d092212bc6fe88f9091a0f0c1668dfe895f124407480231c0610946fc86b900c237c411e8117001a0d541ac8dfb1bfe0a6cb1983f5078640042cd85a511a212347058e090fce03e43e38e07253207e2248c0231c0610946fc86b900c237c424883bf088512460308df1084a37e41df848d8046380c28e80611be208f405e808900be1ed441e87b31fce10946fc86b905ad110e0118e0300c237c408b8021004a003407680f901d6381c29285211c163e6c7024425884a10a647c9642884b10940308df108520d741b183571bf637fc6fe83bb080110a62148e0d011201846f8823d017a017c0f38425019a3e640118e03022e00ac00682df07660e6cb18903110ca04e4703859b0b4a382c2bb8e090a4a1a143344429811201846f8823d017a017c0f38425019a3e64aa980231c06045c015836505be0ecc1cd88651c1614cc201877507b110960118e0300420094006851d0a36143c7068e0b1c0e0d94ab0908f25750a3e343828e83eb008c70180611be2022411e8117017a40c42d28e090b52382c80581ab00be1eb43e3844903ea37d410890a28803008c70180611be2022411e8117017a40c42d28e090b52382c80581ab00be1eb43e390dd042211248518df487a701841df8df0859b0d641af8dfd1bf623e437b410b80c237c40108025001a042a011c0232c6d042e86d81131bfe41dc1e18df8804700b4011849d00c237c401080250a6a03e41668e0b0b6212c46d591990216032411b8243047a37d46ff8df3235a37f42518e0120aa1e8c42a83c50a8213a46af8e78878b1c2c2d743c1807603e441885411c0a13a46af410b805a008c24e82cd1c1616c403084b11b56466407c859b1be2045c0c38f990f3e042a166c0f900c237c41228511059a00b4011849d0b3601846f880bd022e0f140c383c10f5d0f16030911283ef101c6fd402380460ecc0308df1005603a416f83bf1bf1008e0308df1017a045c011850b0a5e14a42918e0b1c0a381c122808d01f240c42d18189895a3822011c06103123e643cf84b11b56008c6fc81f71bfa0f14173c8f9021507de012800d03ee0d5c46288db05ce381a011c4b11b5606247cc879f0f863f9c05e82a7004637f405f81f68047018425684a32332008a0dac1b500e50a9e2d581b5800a0b3a0c4c0611be206d412282371c1637d400a8dab054e01846f881170b3616c48cc8188836b01846f88117030a06d4b2943c5895a46620dac015095e06d46fa41f780c237c402f80bd022e00b41e9835906aa37fc6fd8243011607dc1e2902487ef1f0462043d380c237c405e81170042009400680eb096603b40878dab1bea06c411b818520160f067cc80010919)) (q (ReplayFast.packedGroup 6 0x543d9888d204a3f9c3cc9023091e58b42cf83b305ae382200ac00f001a08ec1228df51be200540668dab117e20ec41e8fe70f4601dc0da81ab02fd09b61a1836b0a5a38142998e0b011a03e428580e9001a48ec6d58039236e255411d8df4825f091412394da81ef0ba4256852f00ba37f407b849d0b3617042dc8df123320b9c3cc87a30f3a1eec42a826d05be04bc1d98df3031603241218dff078a0f0433d426d81f20d8c1ae83651bfe37ec706824301161eaa07bc4591c0200ec2308e050a5e03e403988310e1638341b280f684a3440c705420585260c6c6fd41fd9bee035c06a8dfd0e064b44b1441f5801e00342cd85a51be20f340d4418d868623e4007800d0f3a1fa403b82a7035646640bfc3b3034104de700803b078a20c4702810b8f4621542e9834311f24cec251859b1c02408470585c11be203fc6ff83c520b6032411e83c11be503fe6f88243107d03de3d188550f3220b428684a31c02467422889c3099a5614706406180720d1c47c959500e637e43cc80690fe200341a382fd2b2a37ec4648df88047008c6fe88f90a4e003426084a9097e12d46d58e031c1238040e58077089e03fc3cc87f110663ffc0858111026e37e40308dfb0126566c84a80f71be2032448240618222149c007800d1fba25441d98df1035242542cd8061091d04de006806911920b943818dfb1bee1b1c17e410b80464aea07fc8f906ce0d841b28dff1bf637e41dc8fdd1ffe1e642608dab01fb072c03b40f780ca019c8398daa804712fc011806500ce01a46d58df103c246646fc8915077e0bb4481915725b9008e2938e09222a1b1c1ad8113001a008c83c80911bf637cc26084b505d236ac7008df9039600ec80480751bfe419c3cc40cd801e00342cd859f0346075470440cb80ba3d643808dfb1bee022c1a58039200d02f63f880cb017a37ea065c5192c860a94046800f11f23d641e68fe91be2223411e8df3017f58748d840bd8d92590c17e80bb85ca37da011c113084500466d580bf0192032c0118061001a00441ad908e80c3025470285152c79008e0348fd4802337d46fe86f30a164322007c02d0046380c0088df3026a04dc007850b0a3a146c28a850f1c1a382c7028e070c2a139c27086d30e6e1dc42a592aa801f003c07b8e0b017638340fa81fd040a01846f880bd022e03346fa82370801033600780bb1c1a07d407b8e0b03fa08140668df90046380c0308df100be02f40108025002a559c6d58dfd218203f441d883d1fce1e8c153817f00ed03f60118e030176383407b8e0b002a36ac0308df1017a017c102800f03fa07d486088bf0dea381205dc00f01ee382c0118e03019a37e435c81fd040a01846f880bd018608dc1368df4801f08140668df90046380c0308df1017a094405d828f1c1a1ae40078dff06b20d7c6fe8dfb01fe2bb470387ef107a4704b0f8e050cd6380205dc0e9040a03346fc80f71c16008c70180611be2045c05d80f911f2381c6fe810b06b60d540c68e0d1bf61f0c35c80fc851f08140668df900c237c405e811706ce0d846ff8dfb04860f0c8424251840a03346fc80f71c1600446f980611be202f408b86151c0a0234128828f1c1a0d9c6ff824320dd0a3e12880111be603dc70586151c0a180c10280cd1bf2008c70180611be202f435c800f20f637fc364835f1bf50946074820501ee382c0308df1022e02ec07c88f91c0e37f4085835b06aa06347068dfb0f7a21041284205819a37e407b8e0b0046380c0308df1001a166c2d28e09040a03e447c81fd1c0e37f4074868502160d6c1aa86691c1a37ec35c8c4124f20942102c0231c0601846f885a51c12166c0668df901ee382c05e8205046e090c6fa8dff002a0fdc6d595951c1908160308df1019a37e41df82eb1bfe008c70180611be21694704859b01ee382c05e8117040a0a3c70681f507ee594480542eb8046380c0308df10b4a38240668df900be02f41e18205051e38340fa90250f3a1fa416bc1b528110a3e0668df90046380c0308df100be02f435c828f204a408c3f482d6851f008c70180cd051e37e2102c0cd1bf2008c7018205011637ec1b08e0d051f1ae40424205819a37e40308df100be02f481287e9040a38341b08fdd1bf508160118e03017a1ae416a40cd819a0d5c6fe83631bfe0814b1a4251802237cc0118e030c06185446b8e04840b03341ae8dfb011602f41ab8dfd11f201846f8805f06c637fc12187b5108e0d9470680e901ee382c0088df30046380c102859b0b4a382434383d31f06381430188d6840b00546d580cd06ae37f447c80611be20d8c6ff824306ba37ec04580d501ee382c05e8117001a1ebc0c0c1ab051e4662066c0f71c1600446f980611be202f408b8021004a00ac00681fd019a060470681f50a660b7c07583b32062090c6ff877526860814a5f418183020942166c1b700ed060617584251b55033612880231c060334b188e0c819b01846f882cd0302060c07b8e0b03fa00446f981350046380c02f80bd022e00ac0fa853305be03347cc84030eea1d641ec42cdac56008c70180611be21694704859b04a203dc70581fd017a045c0158317059a08dc1218df51bfe0fdc2144205840a10fa214ce0d04a210960118b2d1c050fde299877522190f4e29595d6862f03dc70580111be600b4006808d0002) (q (ReplayFast.packedGroup 6 0x563f98002800b12b4007800d0346000c136800523260792002c00f001a068c001826d000a00546fe4005800a38341368dab1c1214d4007800d034606ac00180ed01ae0dac08a828500ee1e8c42a80cd0cea382c33787752bf103362518e01267617a2002ce09019a00146fe40cd84da003c00681a30006005608781e4800b09b46d58535001e00340d481a30356000c06b836b022a0a14b0d86751c1619bc3ac84451bfe0f24a3a400384da36ac007800d019a0054701812f1c0e0a4c001852f0a62382c706823b048a37d46f88005026e02f470486752c35001614980151c06000c2978e0b048a37c41368dab001e00340d581cb034616dc7044003852609b46d5800d000a37c412282371c1637d40c080151c06000c6fc8293000a37c41218dff001a01ac8c78dfb051e1e647ff8950800b04dc0978e0701fe0054701806b019a000c6fc834304da36ac007800d0352068c1d981ab051e1e647ff8fdd059e0b546fd800501264cec85c80eb1c0a38041b083271c190a3e1368dab019a23e403b40fd81fa382209bc28f1bfe0a4c0978e07002a380c1368dab019a000c6fc88f9053637c41228e0b0b6238248cc8077094604da14dc59b025e381c07f80151c06000c6fc80cd11f209b46d585b70b82382470581cb0cea237c0c68e0510a614fc251919c851f0a4c00a8e030486091c1474293825e381c07f80151c0601ac06680031bf20d0c1368dab11f200341498dfb0536380401d822512aa1e64046800b1ffe38141678529231e0ee46ff429b802a128c701429381fe03340018df9068609b46d588f900ba022c812826d1b5603340018df9025e381c3ce82251c02005470184a10319089601d88aa838f08dc6fa412f802a58f207fc0151c0658dc1128e0b019a000c6fc834311f209b46d5812f038e03fc6ff80151c0601ac289850d1c1a381404a8f8a844b03340018df9068623e41368dab025e071c07f8dff002a380c035800d0a22147c28b8e071c1a38141b39014838f005470181c71c161444b1d41c7802a380c2d8963b002a462a097c0151c06003c00681c7025e068a0e3c0151c06003c00683cb035204be2e086411c1502f60ea81a280c31ae40114015802a381c06680031bf20d0c1368dab11f25654011c0231c19005624580cd000637e41a1826d1b5623e400693c5002a143c70680611bf6024c1b080eb00ce37c405e812f011a4b44702412f80ba2234812895521821e643f4800500ee060c16740bd848604bc6ff4061800637e41368dab019a0d0c28793c51c1a122c00a800f053601846ff8367017a04bc6f890eb012202546f98e05048208d422a8e0b1bea1dd4828951d031a1b1c3fa884305fe07c4267412f86ce003411e82371be637d4048822501d502f60018df90536022c287826d1b5603341a188f900ba003c006888d204a43043cc87e90b3601dc16781ab030602f2030c0031bf20a6c045850f04da36ac066834311f20174007800d00c2223481290c10f321fa42cd8077059e06ac1e180bd834637c2030c50f04da36ac06680031bf20d0c47c800f001a090c6f88061059e1fbc7ff87990b5601dc00381ab0346166c878406180060ee46fc400380060b84066400380d200340018e07202a381405e80611c0502f6001963680c3000c7038069019a09b46d5800d017a382c29288c91bf6008c70686c900c202ea05ec515011a000c70380cd11f209b46d580231c1a0d1c05e8955024b00e405d40bd84da36ac007800d025e091c1228dff1be202f40d0879911d5000e0928e03019a0dac1368dab0d6e000c706418986820dca092c0cd11f209b46d582e501ee37dc70580390a220494706870b05ce0622092c0cd04da36ac17296411bed03360928e071bfa0b4c06641259bfa12a4066c1d71c06033425a8e01089e008c706958d01f30bb46fb40cd819a003470380f9024a37ec0499077052637e2092c1c71c0a380c70381d7024a09b46d5901d10763f9c57641c79c06381c287826d1b5603e40668125001a025483b8df90526071c6fd4293824a09b46d5800d06aa41e41bc8067065637c46fb83bf0525071e1a48782819b049470180e901c603741368dab001a0bb41748df71bf200e40e38e0d249a1fbc7ff883d0f324ab46fa88ab1c0e423c2908e0b1c0a1ee48e080cd1be1071e1368dab0072003c00680230a66381c70580f9210258b41d98292824b09b46d5800f001a36541748df905da37dc01c82d71c061ae435d86b51c1a008caba8e07063203e428781c7057a22ac70587990f3620cc7ff882d0fc255c48da8dff07420d2c2968e05011a115445f895f0b4e16a4b1687b70e520ecc45081251fba0c5a1a5c6b91c1a0d6c00687030d8e419c1968dfa85af58dc169c2e91bf20b4c2988e0d06a20b5a193c5351cf220c422888ab0dca1e6441684cc85a701ac1368dab05da37dc01c82e91bf20a54007800d20f237ec045834911561e647ff82cf12a20ecc6f881a90b820b4c7054317a8fe181426742eba0ca37d2173c67521ce22aa16bc52f0a52382c702808d05a7128c70084ad1c1209b46d5863b10a10af614a803911560af43f187a085270b4c01c8b3c851f41a46f8426dac7e589a0dac2071be500567018df9002a37dc1368e0d278a1f3200ac34300c603e4285800f001a0c9c706852d0a663814705808d08aa) (ReplayFast.packedGroup 6 0x382a003c0051be2000c136850f0a3a146c70391931c1a00447054001800a37c41368dab036e00146f88009038e002403887a110021e6441987f1000a37c41228e0b047a37cc00380131bf2000400a8dfd0006003c8c9800d078e0f3c02b8e03001637dc0308dfb054a02fa030c00301da0bf40c486c70e16461c706400b8006464c0028df101a2033c1368dab001e002c700844f1212123c704859b0d6e0fdc70640578006464c0028df1048a382c13680f71b550036001800900e21e643f880051be208f46f98007002637e400080151bfa035400691831bf602ec14b831a8013001c0098df90002000c076826d1b5601740929006800300146f8800301da03541368dab001a022c04480c1000200246fd8df320ae101c3cc87bb21760612009c0051be2004c6fb829500ae1e647ff83bf059d015e0098df704da36ac01c806c802709b46d580051be206dc0308dfd000e00146f8800301aa09b46d5800d00de004c11e8245046e37cc7058df5232601c43cc87a31ffe215402b8e03278a38348388775076610fc7ee81f680af000c0028df1046e37d48c982451c1608f46f9800701ae0344067826d1b56003c7b080571c020f141e0405780ae116401882a10b7e42e2038c00301da09b443440138026000a037c0051be2000c076826d1b56022c04480c11bf637cc9488ff480c300146f8800301da09b46d5810f1bea08dc8244015800a37c4001810f1bea08dc009c0ed04da36ac02e8fda800f00146f8800301da09b46d58dff000e37f40878df50362004c6fc83c31fe203e2003c00301da09b46d5805d000a37c46ff8243000e40943f4888d0f32004c6fc83c3054d004e1368dab024a00146f88dff048609b46d5805d000603b43df8007800e37fc0028df1000603441368dab001e022c0468001001237ec70280131bee0a7c74f8e01002a1e643dd81b711b9005600180ed04da36ac007800d044a415c8c982ea802737fc1368dab000a37c40db826d1b5600240028df10486000c07683bb00c1001e0028df11bfe090c00180ed01a209b46d5800f0766001c6fc8013011602340048dfb1c0a0a9400a8e011d3e37dc03791931bea06c4030406f801e022c6fd82a5011a381400180d11d3e37dc0448df3001200041d980051be2090c076826d1b5614d4174811500c2466403787990f762e542cd84a11c062194705868707a501be1368dab00db000c076807280c306147f9806e802b004c0048001076600146f88243000603b41368dab002a37f40878df50362474c82b4015802600240028df10486000c00a91932c6900561d980051be209b46d580150f7606dc0c2401584da36ac3cc8224802700146f8824304da36ac1d982e90f1237f2005c29d0471001e00282cb07a90016001826d1b56001c0878df5038a000c06b80d5002a01846fc806d000a0d441a78e0d1bfe10bc383400580c237e40098fff002a0ecc7ee8dfb0006001c03680050eb601c40878df501da09b46d5805d059e002c44692e3046a0c42038c0030f2e001a036c0611bf2004c7ff801507663f746fd887b0006001c0878df50226381c002859b01da09b46d591a51bee3fc40808797018e0d446ff8e0d1fae1dd43b28e0b0cf2190a030c0150006001c087964a802b001c0eb800d001e06840018007021e00141368015002620cc0018007021e37d40898e07000a166c076826d1b56003c28791bf117e383470292d11bf60d24038823b04a100560f285b71c05004e3cc8003000e043c6fa80ed04da36ac0e28076800f00140038e030b82382c2db8e0904da36ac6fe80151bf2000c076818d10a6004c70385110cea14fc251919d1c0238140858224802737f400181112c41001e6fe80151bf20d0c002859b00da1e644198fff000e018416880130925001e05e8e09000a166c0368799106622fc7028dfd002a37e41a1826d1b56000c07695951c1a3ffc3f880d501a2003c0068d951c0e143c86a8e97091e380435d86b5000e004c22b82cf03fa0ecc74f829f1bf60edc1dc87b71bfe228483890671c16489c17340bd80da1e647ff88331bfa00546fc834304da00142cd8003001e00342d98e0b0a36032c24780610026045416781d502fd01b61368dab000603b4007800d00da23ac0d0406d84da36ac6fe80151bf200142cd800301da0ecc0368e0b0b6603f2036c34304da36ac001851b00da08ec6fa919311560a9c00390f10fdd01b600180ed04da36ac02e80c300c2381c8608001115500566fe800d001e0054b2381a0802b001400180d5033201b470185bd0b8a0052036c1ab000603b41368dab00da1e6403b406d800a06640d5806d1c1637f43f8800301aa003405e8dff05ca3d6416f82051bed032e28d8833092902f628d800301da03541368dab048e032a036c005000603542dd85c3002b3f3c16f4005801e00340d480151bfa0014b238df8800b00546fe80051c06003c00681a903460f2c0d583b3000603b406b826d1b5601741658343019a1ae40308e0d022a0a1405e827f00ee06343cc8fff00da0b3c337800b0eea1d648128dff25c608fc0da40cd802a37f41a1826d1b560014701800f001a06a40d183cb000603b43c14015800a380c007800d0352068c1e581ab0766000c076826d1b5600546ff83cd1bf201dc3cc8fff00da446c00180d701aa1ae470687750e0d)))) (q (q (ReplayFast.packedGroup 6 0x30a4616941d1841149629a907f0a2229aa28ec2530415142e61593c90a1630ac4b8896f2b061a44346851d0a43149c004450b8ef6142c615451d8a161dda1fbca1923f2159c1fb85908a3717d42e4451187de30aa285c759260d133e21a9244899b11c42ab8149246d132e39a83970732081caa644b3829e086a257c2b722f1125e357880b079912566b581ef1695124e5d983e107d6329a248c48f09221b9c37483eb184112466508c230dde0f8c64d448f891e36243778d8c891f1b9c3748d86891b4bdca4f44579b16364c3728d908887021c02e80ef24e510a61cb8135138d1096330861b0c2e094c396877e884702747b58328880f1d641eb95bb07b5100e26c95b30aee05cc02a804d2459100668185e515850c7637086db06c21c1a16bc2d7063a384a1fbc68d28821a421e9c5cd024e171a1e7c30d055d0f361bf83a6879707bc133841b1f9644ac9d843c5899221d436543b783de4ec2147c69b277508ee20c86212aa9003611d8673076e1ce42f0828f171a00345bc428f876e17849f283b70bc250c433990890ba60ee41f58b5122c6104c4ce842f15d604ec137828e876f0f145ab867316f617545c1873d211208ec1db8b8d079a0f2c5b343cda97a2e5a1e5d1630826106457783c984de426a1dbc5d51706174c1db8b6707920ee45c443b797222e5c20583b716dd0f264a0893f0332458c209906d083210d421b842f15de03ac5b7826f00fe11340f0882702761f447e543c58ce62dec2ea8b830e7a422411d85d301062e445cb800d171a0f845b38199133a078c116935311ee231c235857d0a6a19d408088770a060f1c263860917110ee632d93ce86e715f47b7434f8d360d3a14dc6e90e7a0dca11dc23b0bc217545c186730e7a2e5c14d87570eb62e34a5e8b66853708ec2f08b9717221a6c2ea8b8307722d9c6aa86732112020c2e9819903c6250449f836b110e227445a83c50e1a14d408083c90b9a1314241829a87930664041848b09321b041658fcd05e6012ca8143c78cb64bca1e2c25f0ce61b8c374870b171a1a041e0c6210eed0ee62f083b8877f1b8c385921b0efd0ee61db8b6f08160f845ab43b78ea61a6c39e838311864d4c2be879086e7229c8eb88ed06a10d7632d856f228d0d4633a934e869f23b41a888ee84772dec5bc8673211250c41a78b8d16f61ce41f583e708962d445ad841322c6267421b842f0276055c10392cb04750d46448889f2bc50d3e39c834f0cea40a49a7434f8dd21ce48eb434b8d321c7490086dc8693008c39892f886871754030432b883e4102193c69b0ea21ca218dc56909b256cc2cb4317ac1248a40ce91a086232224183c8ed103221c439383fa85fb39bc7348e511b8239749468e6285d7081c10682550c2d0b9e6f584ed1bd10b8670c8ea685af025c18e8e9106423a6216ac01d005605ca169c0d527a10b4652182d10292053c53442d19556051c5f142cf820602da166d0af0ef50af62e784c50a421382153c8ab0a1e4992150c08d144d0a76126828d01aa10e214dc5730ae200c439a829585b63f32149c2f928650a3e5bd8b7515d62da413fc73903ed09b639d81f684a3357459f81f7198908ee5ba8aeb03ee2da2112c12d26d5083e0b485930e6a15ac2b694a307610816366881d07f107f6ad8909c83ef45147e541f5a6ba4d8a0ebc627239a182a0e4d4ff1af1071e017830f062a0d8495441b5a9861aba0d8c5390e1906161c78165076104de0c2813720661d1c3a28d2e831b1c7c8a5404b80a6012c0f04189871e3f3209bc137030b1d0c3a28d6283030a143ed417f8a6a1a5209bc7470e8a1d244fa8c7d1ab234bc874836721d210dc3288b40825f05248a541258292052c57e410b82162c840a38bdc821705240a58afa82032e6c5c5853916e1032e95080cb0bca179c67b40ff812a01a41b293b681fb571cae440f9948a29aa07bc0950a56469a066c6232911032e9508d3b2542178c68040c99a5e18b46ac40c7818e2b4c55885d51581031e0639491154d031e2f08aa281872a6c54e85e1153d0306396873507b102fe9e0869f114902f66cb935681771e64ac940778392370a039c1e707ea18742638fe280e317c48ac406f8bae0182036c8910d3a5232030c55708e2160a02bc3070dc1008e26c86e0802b099c1b78eeb1de21b2477240138a02141c08380b080231cf4a71400f8e661cac1eb400d8dd23b12005d2a30376072c6dd400986ce46aa003d5190842520a002c2532a65000e37f87070a5a1b82000c26d000e000400180051bfa04541a38022800b075c0028df104da36ac0038df503620004063800301a2003c1a1906306a20d3c1a48dfd1c0e38346ff8dfb001237cc20391b1234a08446fb87dd0cf243347054009800a37c4001826d1b56001c6fa81b101da3f82003c0010006043c6fe83451bfe0d046fd83471c1a0d0c6fc80c7000a37c41368dab000e380c00487992446166c0fa85a91c120fdc7054009800609b46d580051be203b4166400780020d146ff83411bf60d0c6fc80c7000a37c400180ed01ae033c1368dab001e3d641e383cf28ea06dc2cd820f24461e62000c0051be2000c076826d1b56000406480070012464a003c00104da002c0018115000e58f2005c001019200146f8800301da09b46d581131c0e00267ea80071c0609b46d5851101ee) (q (ReplayFast.packedGroup 6 0x2d346bc826f091a4dbc7e081990f9a1f9c6c9853919e51ad698f87dd07d630545838beb04de516a33ac147269116de0f4840d082a1f74208936f081a104420a880b213a15bc30c81e90fba17c43d78675091907a62b7880b0c32197432c8621213a103420a87dd2aba104418c87b70e1616dc2e987af13e6164409d845b0faa20c40ac87cb0cea19e47e794eb10a61ad45da81e918851ad6137840d087618843a7902d1b421f340ec82f283d309bc39f83e10f5a1ad47e094571346269c0f4851290a74e5458248318ba627cc09d8801106221465e283e9152d20c620f883126e651f46124831883e09bc39f87ad07d21ad4a2b8fc1011207a448985128fab1f743d78c1307c2322c33ac6750b8227cc2b7859100aa116caae95030cba1f743ea45b78ade1864310840d082a1044418841f0b6e229c81688870e962d0cab18d708b6f1c5439f876d182616dc582483da94e304a385c56f0c32103420884150c420c6441e931f114e23b43858cc90d721ba4668470ba63e211c20f9457205a1d2c5a18089263e09bc0f48fc121361c2c5158512907b4c7c660841f205a1d2c6b847b78e7215bc40586190c42103420a87dd08220fac41e90290f6d20f61f5856f1016186432e8621213a103420a87dd082220f420f902a907b1ce42b7955d12962bcc137902b114e484420c8421110e23b42f385e11742214c52d8bb90dea05640b392e108c2132c0188fcf07bd202e20684150fba10440f3883d0c424ad4405873910a2229c44388ed108e0fac429c7b715e6558c2e985e113e62ee2428c80b0e72103420a87dd114e221c41e92b50c4210444288c15160e558c2e985e113e62faa428c3eb10171054206883d256a18840f387dd0822202c5a68d79186609bc39f9211118e174c3eb89f3096634b2405c40d082a20f432e862103ce1f742088851178a0f844058c4290a3107c42387150e361db48069530908f107c461902d102e1c84a98484588320f62418ccc116362f141378830908309bc259483f9e1654c241ec415081a443c2b787be90772ed46198bc51073430c81f483788364ec2419c41121b24d923eec65b25961d5c3bd84690fb920c639f92108fcf557420687e70fa920b6137921090471364282481d9aee178c694480ba21e39343ea4801a49620041f78b0490030fa492547e7881a541420a84d509b2540c3f380ad058a0cf23fec7330fa91fd6605826f15fd1ee61f58bce88d31d6c2b7865b215a4b2c3bd87b9086e185c23486d3040e00ac35447f38b6e284a0a5c7f31632052c51c47f3829e051c54547ef87c20f9c5e247eb8ade196c9658757221e172a3f3d00326120f523f1c0ad02e11f7612982cc8ceb27cc2b7875b0dea173409386748fb72e8c9d247d587b6550c1ec47cd86ea0ddc71647cb8ade55742f880710f461c9c02dc05b24c11f2679086470d1a443c3e1c4a90b911f0692386168f7f41742e847b98ade196c96587570ef64e141298e4c8f6f2ef49358c148f6b0fbc53647b3a64a306a2d9c5b3221e28123d8cc3d198d1ebe02d925c8f5b4c143d5d12b0f391e8e790864726e11e860f3914c8f33299c3cc479d883e56223cccadb07d230723cbc66323291e4e3938592826b04d410647898e921d0c63b4783a9821d546544729a9fe35b2393c15902ce00c2290c1110a411c263a693de89ab1354af746f98e8a3842045c08b2b4d16ae2fe85aa830315440c046f78a1e435209bc673026d073e0e78f9e8deb17c4ad246f386b2405a378c52d0f251b5e03488c88d9b1d94a6e46c18ace568235dc1071d151ae693895008d6f1cf490546b58e7e426a351c39b2a1d144e28987fc8d0b2404aa7467f8e8633d2101c661040514c636d86e10a624b9a33dc3bd272519e60298fc486af0d5c8d4467582e205d402a89ba8cd708f4a7046458e5a4b5a321c4710bc2454a320c16900e103160628c288a2319f4a338608818b308461580c5181e14445f28745292518ee1b686ed0e1d14466158739018a303c31d8bf50ace144453585f11f7e2c0c13790d917a614e47e08621279a4c1a31dcc2b018a303c30ac5db0c0f1d1c89f45e98d360d0c97693ba8b7f122c16594f28b7b155c09745b79ee2558a23cc69b0d4611e22d8c817276116be3a2913e8b5b15a490145ab82ce12142ca45a784e6178c33f40c5818a30aa2b8c73d2295158ea1290d30b2503169af80830189142e39c9310841317ec6f740c5818a30b43a18c290a16188461086e9269e23c43ca8c190e1e0dac1a7417d88fa1642062c50b12de25c432b865507de0f9c5358bb1018a4d840be843501d601f41048be50bf6058c0f242098a16195432b896f018a25c41f38bb10c9605f421a83ef14d603ac03e9361180619445fa855b0e72175c8a5813b0bfe07920bec0c507ce2ec41f78a6b0a16192c601865117ea156c3a386550c42491410494f107aa05f42a18be50bae16b22a1c5fb1f79082616e8702818b0f9c5d887590a16192c2a18397085e0f5c1ec82090189150e285864b18062c0c3288bf50ab61ce43108bc30a8307bca62453f8a6a23da294c4451171142e615850b26bd04be39e812e8a4b17fc9ad450b8a522f941fb850b17e90fde2fd83f68a1714a45f285fb0d1a13ec6018c290a4a142c616863518563eac61044fb937613ec3ea45298a4a142c39e88bd0f2a) (ReplayFast.packedGroup 6 0x2240d581e90b36105420883191c6602cc199833b0d763c0c7748edf1dfe0a5c02284510176018cb0081cf022e3a3c02f90c50cd5018e04481df1cba170408d8feb1e021f7c03187808177078c0f281932c0100f6344864f0ca2194c02180350bea19cc20a8411007a077c0f18065009204340bc8025005a04ac07580f1081a10ec05d40f18eb63f94b07403d88224c7c0f4840d03560c640cc843b123e4d9433d8559007a03c410b914a81e3019c18c809f1bae043407580bb86ea552a01ec559042a08d4078803d2295010e01a85f5082a1044206856723f20fdc40581590ca61aec02180670332170c48f839d0e4e19e4155833d06ea423a021c5f510160fdc34484b703c500d601a8415082217cc8fc86c102e2049c40584a32ab2376201ac5130eca1f242f981e9082a1044206831902ea03e4329864f041602ec03385c10086395c73b808900c600d434b82191cba02cc199833b06721aec11a8e7b1cca397c7348e750a2a11541a08297008a03ec50a91c8806b018c20684150416395c033831905a61a241438f8d223a10fc73e80ed021e37044ca80010a1e39a401a823f068a07e43d282331cf5010e2068415041610440ba8765028e042c0f78ed300860b4c88e814b087e2652021c063081a104420a8147021607bc483820b02ea1a5c10c80b306660cec19c810701d60cfc75e8ed51d923b1c75f80fb00860a5c08c8261027a0a8208cc0630232297c131814305410466031814104c60a82085c10b154a053c53140bb881a07a420a80f90ca6082c20881750a261d943e485f30b3602ec21d8fd7087e400c1ac83b3050e0cfc1b38697043202cc36f8119028e06b40f7821302162b1c7748f070d923c0a08cce5d1cae39447348e811cf6022411a812101f6146481840bb881a07a420a80f90ca6082c327841102ea144c3b287c90be6166c18c81190d2e0a1c07681090206043c4ca814b1cae39446e08001026200d473183c322221eec05d414b883e051e0a3814b14b504c672b8e511cd239f46e08001047e017c1a2803503f239ec11992b30f4a22c4740850f0f5239dc80885b908c204c2119c4e909e2492473a41f989da143208cc40d03d21054105841102ea166c7bc8219011e02cc199833b06721aec083811901d60cfc0fc83650dbe08cc72e8e571cde39447408e5f1cf6399402f829704e108ce0d682131df23c0c7748f0707ea1b240a38a92835b3af47448ed51d923b6c0d6929283f307e41198ebd1d123b347638ec3035a43ba119c0890426046c7478ef91e063b7c77f8ee100be114402183c30fd907e672e8e6f089239a208cc17500ca01a447d82fc81f3104420a81750a261f242f981e90b361034318868d0d221edc16980e7049609340fc8233011203e4750899500be048433580b306660cec35d8f991e863c947888f3b052e1e2a07cc40d0be6144c318868d082a1a4416987b701ce092c126841103d21f240fc82331f0e05d43b2800707661c1c08c8f531cfe085c72480b306663d3c36d8f2b0d9203e208cc1e90b3610543b38e811d62085c08c95d51c961ef405983330f8e3d4479683f5238d08ce3b28ed91d9a1d9c3838eda83f31a443db824b02ea07e474481af1cad07e634887b70496172412682330d1a05d42cd81f903de042c20f8e6e83f3051c7378e510c7e04840fc84212aa1051e0a38149177118fe73f86051cf6152c2e745138f9217cc33981e90b361054208840d0a2619d4318868d0d221edc119824b049a56b452987cb028e1ebc0ba8e571cde394473f9327083607bc88892890c7d1f2e5658a9903de3b348b094828ceb144c3e485f303d2166c20a8411081a194c328820b0f961a5c3ea87cd04ce2b2c0f787e7101605d433a8e569017159c2c847e784d612dc35d8dd3043238a401a805502e2045c0938e8925b223023e6c7d50be61f2c20681e9082a194c10586510a261f243e68ebc8fab103432887d50a251f2e0f4840d0ca2105432985130f9217cc143810f0f961f561f48a988a1b14343d247cb8ca61944169843f04161f2c76687cd83de52023e5d48103de18362228ec88a271f242f981e90b361054208840d0a26188432986510c9e082c604898114e22f1c4bf897d04ce1f4c0f78beb1d7a1b048fc82d30d120a1c0b8813b1f4246a421f8ed701da045c1e58fcb1d123b2476687cf068a10747dc90310a1a1832289c7c90be607a420a8411081a18c434887b704be092c12695ad14a63e1c6048a71178e1f4c0f78beb1d9a48cc28947c9882a104440047b7ab060a1c34847af8ace3ddc2c847ada1ee14848f1470b84be54fa35ac3ef180d19761f78a5e8c631054ac1931b0d2107a60f485f30c61196632c95c50292051c5f446599562291c0a78a6e8c6310340f484150f9116de2f687a323f1144ea978bc683d3144c2bd840d082a07a43ad856f082207d4a1585f100e216440fe84c710664dcc20887db08d622bc249451383d21d6c3a0840d082a1f742088319263e12342db9365114e231c41388ed0fae1964816876b0c4218c450281e70cba1ad42f083eb04de44bc1f39313089a250c28946b5918e1f5c420883a8cbb10449b2840d082a4c7ca49939510751966208840d091a524ca7545b7882207a43ad81f483d3103420a87dd0ade1044405909d0c32188432c865d03d216dc98f86b51462))) (q (ReplayFast.packedGroup 6 0xd60f484150822103401a805d007a017c04583e7027647e498f85d3035a0f846198c07160a04c60f78838811700f402f840d006a174c02e81ad03d21054208808b07c230cc6038b0503de40fc40f88210fae23d40e9870b1425022e1f3803c80bf00f420684110fdd00f6208805d081a10540f480350116174c0d6848d083e017c310803d07d62c5c64081ef02621e7201ecba915e200f45da405f883e174c0d6843b0d22097c0e7813b23f2017c05d814f26c9017e09d91f90ba61a345d48af1176a2e940f785e50b02296402f820b096a3b2a0e7c1cf17522bc413f8bb4839f19ec05d81ef0f563f2a0d6c7570ca21dec8f1814b849a0b32098c81f104221dc47a93790c15042e20d812a80f3194cb05405d80f2490c02e40fb8276267202ec40d00f200d42e9805f00ba19440988415082203ec0e78025073606b207dc40d00f200d42e9805f00ba1944098864f050a03ea02ec40d03d201e402f8199006a174c3469583232e17245298f870a460174085814b0359074e6038fcb1609052e06d843f229d042e3ad877b206610d48c786e10e0501e601a85d3082a104403c81f90ca24dba03cc411082a07a401a80790296107c0e98659042a1884400810b062208660f7810a842b105401a85d303f1074e03c8411082a07a401a814b0ba6074c31081f98d221edc0cf824d2c25074e20f821503a608642f281f915ed074e6038b0514de099c0e9421587d60fa45588a47159207bc2ac923d0f39052e3ad85d30ace1b048fc813b02e2049c2e586210296085439f83eb07d22b2452381ef108d085620f821514de086651a803d14c5085640081f984ce1ad40e9c41f03de3f2c3e78f63102e20fa0a5c49f26dd0466016801f02f104363998731033a04e2079c75b023101e601a85d3082a104420680f30282017c0cc814b00f203be00b802100ca264a03cc0350ba610342088141021a1054079805f029606643ad81ad0e6a0e6c52985cd0ca2193c07581cf01de01e40f041cf8332077c934804902f104361428697021a49a20d6d14f1f9a0d8c21f87ad2065052e0cc875b0d8247e424f880b24c21ff409e4141a3aa214209ed4fb246605c4a8184590de904ae0f78559007f48f49d8403d83de0c4201ac40d006a17d402f803d21ee00fc095813183321d6c034806b01c2173421f873507bd04ae01a805f0bea00f4346869721ee193c142803f081a082407dc0ef03321d6c0f080fb00f204662e6811781820d8c32240798932066403c80f081f706643ad843f018212c484340f989461bd2079c94d07d626e2078c0db2a0603c2077c40d2a0a105420880ef0de610fc80183631f9a0e6cb0092c9067903be0cc84150822551ca7a94fb0dae05e4b0092c900320d5c19e40b397422c240a78c36807f07a420a8411081a19ec01f80b303de4c3a05dd3db15e102ce3f7808b97420fac621403f806a17d4206805f016607a420a820b1d9a00fc19a860c807f00d42fa840d03d2105402f820b01663b3401f8e290672183201fc0350bea103402f80b303d210541058ecd1d7e104401e8ed70cf61a3431086970356166c079803f00224d948fc81d9039a374c74490570776010e1219254807b10340f48415006a017c1058411008600f404585f501de437c05d90b121d23b3424694eb083e10841f58ba081df17d496a8ebd1ff2111c76640bb8332437c8cb85c91f0e555429194fb235a12acabf408b807a10340f48415006a017c10585f5035619cc2cd8ec901160ecc0cc8e89088a112c7668ebd21be3b642e48a53048a3f3402e818b06c63b543e2843f0a2e220cb17408b806a17d402f803d081a07a420a820b01163b22059d1892161022e222844b1d9a3af486f90b0808f103420a804680bf17d4ae84047841610e476484451d9900f601a85f5035607a420a8411007a560c348919727ce022c09890e9008e06640e980bb01de3ce47988f371bbe091c05990150cf6123471e833f00bd02ee01a85f5007a011c0cc808b03d2104407780bb1e7103be01a85f5007a011c0cc840d123e4f9c1ba8b40808f04c404580350bea00f49f39583008606ac33981e90b36105420883190b92017407c832d06720cd409e833f01de12ac02340ef822e3d0a023c1e7106a0464095829701f619ac7578e1f1b9203bc02340fb8f7a1f147ec888305f603ec7a4413d8bea1724291919701d6006401281792b9904c604580350bea00f48cb86912b0606ac33981e90b36103409885c91f0e148c02e917f0dc203e43799115206503e679c8f3701f23a72045c0350bea00f4ac1840d01161f0c098c199123e42a4819843a82333cac74d80f984820462045c0350bea00f434881ab0ce607a42cd841501f202cc1998445011504ae78b8e950233181428b928b0cd5045e7948f151d5a0a5cb01866a81173d247a18f250482181428b863d10fa21fc808808b0cd6378c7c68ea081f300d42fa803d0d22079c0d5867303d2166c18c84451e92090407c8ea10b9219ac02e87c51e86220c07dc6050a2e18f207cce43035606647fb81d3132a027c6f140bb8c0a19ea031c2bf058a00c202fc6390885017629285ce808f02243028517291e46f402e8dc8807b010c01a85f50ca61944344803d00be011c031844b1c79018e2068ff9088e390a023c0350bea010c3448415082202eca58804680bf) (q (ReplayFast.packedGroup 6 0x2c74235808b08222c142068b1b06fe1cfc496892f002e2cc45a187510d3e01cc10285550ad21e444548b33109221cc8f884c90c424ea427942058eb209842c987370e4e0aa400783db086e10d47b38d850d2d01ce34f837f169a107c3778fe3040a1dac26488ed166620642b480730f39098639a83990f2501b620a8017166201b4123c751168501b60458411082a20042fd8b0507c22c5c496892f00da2d1c24085910b3215ac2b6872700c60c14a6f4245860a0aba036c41501162cfc2088801160a17ec5a4869d16861b94036889d116a1af4386848b0a6a1204119c083098901b639f806d0902507a10cc56d02e108562b687e283d3120418d408b882a2cfc045841508222c142068b1b06fe005c59881e916861d4470e41e98ab62ccc01a88008117022c20a8b3908222c142068b1b06fe1cfc00b8b31163a2cfc4538887169214e491f8fc10b3a16840ebce1d1685074e2fe89de83171b8c93741038a72112c389408b882a10445828b4307c22c5c20a8b3904e6291c12f892d125e10342fe808303c607948878191032a059c59f808b0ad200d44dd861d0c32132c23e8e3b254e515403180b3860a1a9c157408b882a005c598875108222c142068b1b06fe2ccc01ec55b1c3900d62fe89ca802f10542088035002e022c059810316560f84400803d162d040e20a801701662d0c0f48b3301161cfc208857b0ab2040c09d865911862cfc34d93d9133a2c5a081c08b0e7e231c20a80170166022c9ca8035002e10540f480b3166615644308587167247b4045882f148e11ac0598415002e00d459c8b43008e2cfc2388b1d16920a6c5a681cf051a02a498b40b3806a005c20a81e90116104420680b31982356c0f783e928362b4c3ad803d1a2250fc0a781031036207c42e87d710ee161c425912108d613bc04b84c70a0e3382081c1ef2b121e7420c84471af21dec7e5862128be1f3a059c1e9002e02cc6ae801703d202cc045840d197e3584081814f04de00d420a873f0822062c66f8d692ad20fa43b188ed26a62b243ec867b29ca11ac11080471ada025c0e785090a9a0a320c5c69b0e7e215c44993ba8167022c39f9149002e10340c581ef1992040c2ac808b029e09bc01a84150e7e20bc8f68587152e11ac662869b08e232ac668829b0ec6230c99387d927b2088462180970a12011c2a680b28317022c137810309661f6439f8762820709bc00b81e90116104420681d31a1232d40f783e915624d940819589103e1f5c07d95f68207103420a81e9002e2ac40a381990eb60ecc65a89d713a6166c20c8445083a5444a7a8d2d05ba56b43bc877b0a6603ac076837700fa3acc7428dcd0206062c7118f991305074e13781e901161cfc20881d303ae529409d81f70cf5075e2088415006a00f404581d304de005c0f4873f294a04ec1f481f71591074e0458017006a1054208840d07c2050401e8c42829b09a42f187d2827b07bc41b408b802e10440f48035082a103409e8c2f178a2c1460381ef182609bc0a688870d0214e45eb90d9011505365e28b05180e07bc609826f0fa221c40e9944b027652945f4413d8822005c2068bc5082a2c140f48c07006a304c13783190c421894314862718661d5c3bd877708321b8c09e8827116a1134617837106da1c340f7826f12ea14e45eb90d9263e2fa446381f7029a1f5c3d29128827b10442068bc5082a2c140f7881907f61c6c453408b80222fa202ec55903de00448a5867703ed005e1f5801680b714e4389403d8bde016c970813d0dea51e425292688043159c03885f10dea1c9c22c8590802f0fbc02e803503d2104401e8739081a005c52d8a6303ae299200bc05d006a07a42088415007a103400b808b01220064012896328f225344ad83e704de07bc4a48e53248605e200bc01700420194033829103ba078c2f88178811700d40f48411082a00f439c840d01162ef45dd83e7174204f45dc85590bc2452a045c05d006a07a4208803d0e720f9c0458bab1752075e13781f681171ce410a88a70822105409e803503d2075c466808b246a300210ac5f704be07e6041926883af017401e827e827b159c03892e10b5611f409e87272a060aa47e6405d806a104420a8afd00ba179c2f08a3515ee4b841f380f90175017620a8411261a104420a880103d210542088afb007a490c57b91ed10c2235491a8b00808f06648fe403d806a1054208813b07d6017402381d7007a267440041d78276070c0eb85e1133a297a01ec047006a10441f5813b007a06fc13781d7933a2992059c1cf051900f6023805d03d2104420a803d027602cc4ce821881670fbc02381e908220fac09d80b3133a298a059c3ef008e1d6c02e8411006a0fac0f4859b082a10340fc828b0166297c2ac814d03ae4fd410a86210ef610dc1058ebd095a130c25c84bf1d72372c75b8ebb089e0a9a10ad44b110a558a0fcc0fb008d073e12695ac828f04d41058253229d049604b850681672f7c0928a6481172ff42f08bdc808f017401a81e9082210541f5803d07ce04ec5d58ba51752252457889450bc209bc0a4855903de29640eb8bb70bee1d5c01a81e9082a1034af58083053a58343bc877b051a559c06a804680bf540c01886a72465017609d94a4807b04ec01e8071081a10448ea403d882210341f5841515e6051c1f380fb0165) (ReplayFast.packedGroup 6 0x1c7438f88970d591ad6158813b22ad1a860f78e2112564ec22d8c1ef0b611a26028822e8cf31fe444a8f550d5e0bd434c86dc8a1b1064a7a41f3899214320f8c1f103e63fea33bc6e3206519d60158d9c89db1cb4a9084ed21c519ae34d938e8c7f54ac08283788c7b136486686de8c731364011944f0c3518c632587310e56185c36985a28c1b0fac06245cf813a099c05e45b980ca429a2d4c0650c9647d41ce85a28b4b17c44f945a38c961dda030d3bb25da018228ac0650582528c352841c888310c437e87788853192c348434f88fe1642173c12703450b5e47081a285870b9c6da42918aae15c20dcc4bf0d2505862ac812e8247176493140ef93fe38dc0dc82d681c71b94a0b40e18e061dda06fc7350b2d02d605a823080d71b9406240698dc6505a033c63d10bd019607183e707d601a44a2806508262472032c06901c60f9c2d483eb128a03844c3806700ca084403585d30bfe17dc148898d0a2a0774068c557027644f2035c0e307ce01a42d483eb128a038403589ab130e08440d580df01a2019c032943703c604ec146899b0e8a0b0c306898c81c317f40b4943680d7038c3a183e700d216a40d58065130e01aca1b813b22e2266c4d089972b021ba4310834f24e101ae108806901c60f9c2d4806700ca17fc2fb890b0522263413781dd0276472a034c5a900d2019c322806b01c217fc500812281c316a403380690c8a01ac1ea80e307d61ce407080df00ca50dc0f1813b04be058492b83db02460e5c0778281129610fcb0c891925b607dc4ac41618eb2541420581608587175cabe41618b52019c034864500d6038c1f58739024625a4077915108d64d4c4b240e38b5201a40338065145a038c7dd897707c226941ea8645083201ac09185ff01de50dc0f191510a8604ec12f85a502c20f6c3ac85b882c324b412f80e101be0e5c21489b7087e4b6c0fb89f680d701ac03385f72a91038e51685a901c6038406f806b00d2019c16189e70bee4b7c2e78189286e26940b08631052219445188441143e1c1c2d142c3945a16a403380650c72174c2fe85ff13a6242c39e85570c620b0c31f81dd04be426a161c06900ca0dac1b782f3058624fa31cca2d0b5201a40338065286e078c09d816904be274c2ab86310c7255ac226893f06d60b0c179463f8b5218c409d81610b0a49ec431882b089916a62d4863f07de0fa450089768c7f16a448a83eb140223fa31ec69b1cb518e60358065104e20a442d87950b0e11ac2628535145a3d74208893e8c6301a4033841907aa269420d840b136d183632895808b9f019c03285f703c503be033806501de078a2dcca1f263a28c2077c28101dd16a62d483e707de240a2d4c9a507ca24522d2c46b00d2019447688f51122201c415844d06d60bcc15883a72bb228322d1c0690dd248644ed45a18dca1c32292d26f0e62451a23cc6a108f1148e2eb92628a4315a48b645178e764d4a28ac7470e922632289c6db0dc20d84a6343118dca0c44386450fa8622dfc2eb8b768a1b48bc279c9b129a513be048931886672fb41998bfc89db1844295952089970364205843e89571b9c38b44a58eb6173493e87350195124639d873d1a2d123e3a3878888c317e42cc44599ebe165a065d2c52ab5031e06580c688af115c2d485a31e7d115e7a085a51e9111563938594889f082c09c441d8e6e10162bb857500610fee653841b19a10fde4c584451316111c6d642e19c320b8470d84f11d550f7e3bc8670849f1a5c127868c878b16347c443c38d3e1b9480c439d8ef61a44290868c86eb3f44240854b0a4a15ac87684c4869f23c490f834e86e3039c270436d850a0452182c3eb0f69090e57383e9185d08fe69c8d771aa61754694423d85b60bca11bc6a7060a1b720c3c1b92caa061a11ac235047a08dc1218eb4846b0db411a823f1d190db67438e8286af3d6436e4345836e06bc6df43419c9e07046e2433f9eda3f7c1eb433b8bae33f2051c6f70f4e028a19cc09325d10cd612984051c990cce60a863517dd0c4627586ca85fb3eb4a29914685f7019402495b8854f15bc2e542a197f6175c5f5429b85360a8454385d714f10a862ec85e518e90a6e53b8c570bbe319213fcd2d0bc635e2138c7792ace1dea130c4910919091e247845683af11c49d693ba81171414952850080e7156c0f783c480db105400b8b31048e105400b8b3100da2cac2ab8411160a103458d837f03ae2cfa036c06d082a022c2088b05125a24bc2fc91510b321cc439a856b0ada0f844008b170e4e018c04182db055e0cb4179406d882a01b400b8b310ab61044582840d16360dfc5a187511c3a2cfa036c411082a022c599806d24422002036c415166615a4036808b125a24bc2068b1b08222c1400b8b31027601541f08b1704c201cc40283cd10020ac40ac933d08b638eca818263860a1a9caa242618832107c5a682058eb2192c3bd4073902e3d8c2b4958903ce4b6c95b8b4d0c421d343b6406d882a10445829395082a2d1c1028411160a103458d837f0e7e005c5988073005a15ac22d933d1666156c0368b4d0e9a3dba036c41500da2c7410284c90822005c598855b04c61b2c3718b050e7e1d64130877684c7104420a8b050e7e449a039c0730bf2022a039c415168e1044039880084c318847ba42058d3a2cfa039c41500da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf2536c04d26f9237646e85e10bb62c7a535c3e707de29ca534cb29242a2cba52cca590bae17945464a599516177c6564a4588f64cba295c89709c6039c0bd852a866b1cd419a92da948701542444a39819e036c1bc4a358e6a15b42b587a50761287e50f91508997036c265498f931e083c62b4a318ba61a5c0634a2d8be606b2515c64b2aca052e0a5877a85370f9c14d4a27a27e1d1c3a4942918ae311c3218c6c944b0f9c4bf4a1f890a11f4436876722d12856a558d34941b05a48fc46958be621c22a4c5f30ca208ac2a486949403069494b856d0b2527fe2fc89bb139615a432495b508fa138a4fbc55b0c6a15024fac02d09c527b622e848886770cec67f85e5157d279e29c93128c4f189c2f085e714ed25fe4f3897f18b5279e2f085db18ad276e64485e118c5274e5f185d717e5270e09d85ff22b926de2eb8d469363317c2eb8c6e8a93152411549ab8bc226962eb8bee91e311ac4dd88f0845708ac87449a398ba175c63649a19a2a175c6a0499b982217845f349978dce35f24c9c1e5024e078a4c6c5ef22bd261e240850880a71214029859893071d9c0be8171006211f4032417d8bfa164c2fe817d0e4d260660585e117c125fe2eb8c6a91bf237c2f08d3c8b6b16d4a9e49778e3e1d243a2944512ee313a4bec5f7039e54e22bbd3c30aed25de9fb8c8e92171d14485462794fa179462d40c98192189c69b49719a32179456e496f9a42179457149699a4217846b9496587ce0fac5d7495fa7aa2f8a4accc850bc2317a4aac3e7193d25461f38c8491635854458494b8ade281430b910f273217224a2c48508fa1eb24a1d30104f3020c7df81630bfa480c2b68278927f0f9c544493788e21ada2e3c735072a171a496cc8d0bc2319a495c08302d217f40f281e104960a32490c471245524760b495869233012c16449158bfa26ea485c7470e9231ba484c3e7189d1f0639587c0920f0f9c92043358c960cd224ac49519a50cd619a877a92070f9c481490587d62e9a1ffc38307fd240e1f78a7e8d2b1f1434a47c18e62192c3e085a29203066c1ec47ff886e1ffa47fc6fb09c123eea74817291f31f8c32a839c8a37066428d48f595a2343c2f38aae91e32f5406284c9180923963b388e48aa70354074855291df14cc475c7c50d2519761f5865c91cb1c9cab648e38bc2175c66d48e1995a176c65748df9a26176c68148dda71a2c8a46dd33b0a05236659b826704de2b3a0efc1df03c201f497a48d781ae039c14648d19f6e53a22a1c759086e150a028c40f00a121a64348ab919f123264648cfb0bbe2aaa464c5e50bae2aea462c41f26fd2306238939e917f053c2b848bb8bce176c55d48b99f6e53ea432c5fd13e621944dd48b1959a178455448ad87de2b3a455c3eb280d22a61f58bf2914b27cc95b959d221e271c0f14769a4221da484d452ba56e14ac44bc5692b6509760cf825c87db2adc1f68332911b034ca3648898ad21cda442c1ef284d220eabc88ec8aef52a4685442d886a03aa215c42b085a03aa2bac5750aee138c4e3861a90db05bc4364881890e164c2c8847f0e4d121e2b587670e4e121c2cc487fab3e164a43ec87d14be177c5ed487d8bae179453044018802175c2ef8ab2841b04a4106487b8e6a1e9c242893690eb0a1400448738be6020c140926890e319441ce486d82ba00c23f1c5ff100a1db43f1464d8d2e1a44326876c90d3177c2eb8aa890cb11f43934181a97e060242ac39b2aad214e34886570ed91bde2ff86f7100a1db2428c3ef15b1212e1f58bf090930fac57f484787d6306a420c6a32a3d20fe163818490770fac60b4839825205ca183c4271f86189c0f78306841f17ec10748358bda202a153c647054d20ce26f86da90630be4994482f8c4e40b21a5c2f506950ffe17c83fe85570aac18a482984de207e04e80bc90371cec76048078cd20b323f6c1ef0ab61fb21ffc4c90ab607bc1ff860e900b195c9f3444f8322113a3fec2390761033626480cc8fdf48e430747ed90ea47823f3d5910ef11f8e79980ea8fab11ac7ca47cf8f9e455a3e8c1690b26166439a846b27460ec23e7c2c705821d9c2c9439d873a1dda3e6c56913e64b6c32593708f9705a48ab47c981aa3dfa3e3c77d049a43e23e2c0d701ce0a1a309c66301d50b0e1618db909d613c46db45438cae1dea27fc6231f81080626c820084f307940f082790351001616680050ef5116625e82f2816b0b6c0184051aa46150c0b185fb0502166434b869100a213fc30980b4816f041405b406580ca116219cc065067113be03284ee894b0194252441d80ca1072202c06508090e76032839c81970194065445580ca1152010c0650041017e032805e84e30194138406380ca018a393c0650e4d03c603280f08a630194298420f80ca083a07bc06501ed08960328224862f019418b423980ca08e23e1c0651d3d002603280088f7b019478f47bb80ca28923dac0651c751ebe03294f88f5b0194a8347ab80ca3da23d3c0652a05151603285448f4b0194a51479d80ca46a23c9c065231d1e4603291ac8f13019488e427b80ca09ea075c06501d51db60328f6680630194018476780ca3d7a38dc6a528d11c5e1cb842f229d1c2e32591468def0194a6b46f3856251ca36bc64b25b62af430d46c98d361d44a5b46bba1fe186a321c4710c86) (ReplayFast.packedGroup 6 0x36246b48d931aee1d2c4174b1199de36046c481d71a512c2e5a68269103e33ca584c4711a512c1e47a8ae68e5335848f68d1e826304c46c1414d969234a46b48cd115ce05346bb41c9a9fe072439486231aad2c0e6928d8703ae35fa57dd2111ae1061e87985cc82632cfc6ae8cc502623252090c121030d2bce924831c95e340f45cf4aed95822b2431a8ae895d7000c36e436186c20c3a56ec6dd0dbe02542dc4ad980aa23ea554c90b227d2a760e883da953700b400f817294cb1cf402e44f389e647da51eca872b7a2a5a0c1cd0103063192134cae91af209a45a64a2795a6060c6454a0d85f22dea4edcb3f198a32540958d5c933f0d6c38149698a7a3fea4aac14903af1a6c0eb42a78eb617d40cc82a692971d642d446bd8d3e1bbc9f8859f0d79243e04188cf8a9613e2451c5430eb2228c32585a30d7614b427186d7005a081a451c42f04091f463ac85a28e1f2244451922f121e534a2d2c481153515963a2874312d10dce0c6913e823f047c1f385a518a21c3c6488565150650544cf8a3d0e72083c6308c992336104442b889322f249dc158846b06e60dec11745a58e1e0f9c08f8c910aca2a0c6528a3d0e72142c42b85d311261f44630847124ee32622b2c56507ce047c6438a3d0e1e2b4463085e10b5e32622b2c11f07ce31444678b15190e28f439c8c910c863184387816908222d942b285a518fe1d8c3ec9573280915961f3811f190e31c44858564919f104c387c11f274d0ff6222870e84e308b4058854f0d2d09861b28778823f098408f83e70e72233c1388c8f14ca325c8e7840b187909c608f8a3d119e098413883e70d3a4efca39846b05620ff45328411129608bc1bd943506e71ce41b9913e845f0ec40b2932f045e52c24a5cb5b18ce527463143fd84c2102c51e84130e72230c40b88bd11424efc08f88cf0bea09c41f3894b002e06b44aa847116b2312461a8b0b18aa07bc1fe4955988a30dc5ad91e118b1250e5868c3718b2319c0f79530919f0984485827107ce1ce489f88a7117a22d4450840b0822233c2eb8a9c920b175c2388c46919f0f9c4a14261975a1a741389365023e0f9c51e8739119e2e8c48285f5277e229c235889d0a96020c4b290f7098a1d1413093d6920b24143a385d7227d233e9dc8bac84e3047c51e827102d228340418aae84e3047c51e8bad04e22e8c51e811f277e11ac405c835157d13e6262933b0a0109c65d685fb0e724efc45e846b114226ec1de84c90926489c4b2411f87ce1ce440588cf114e22d4513811f0bc22d7c4ac80e313b5047e27c880b119e1ce445388cd15e2215c44991f70562102c513922f08d6047c89f850b246a1c7c3a0890b2abe15c409d83b10e6a0aac51e85f70816104c1f3808322ba2d8c4aa960d11ae1f243c4829d04e238da513c4f910160f9c4678739081622f4450894396b630dc17c8aa8919f104427c480b89f22b6408f44f989f2114a2b2c5db227d13e608f83e703ea15942ed84f88acb2eb41f38a3d277e44fc23587471016241227cd0d91209114e0fa936529261d144b2434d88d613e208fc3e70e720d3445e88571142233c56e8a270b362bc434e9473277e44d457682b1008a102c3f8894302760ec41bd89770ebe2bac7b78985188a2d6c08f8453056647842b249438e720f9c4a18857119e2b745788aed117a225446387d712ee2bcc62285e118952bceaf48b0d18b62d6c13793ec95e30f9c3ef9235191d2bb6208834c92ef25dc89f4a2792fe289a56ec73907ce28f41a6894310ae233c46387d702d2102c2088add1622320c6268b611876501464781ef246a504463d4add82d251cc9df82b108d6037e06f83b09287104c1a647f1986e30e461d864318691f7e9f58c5c869b2b741f387391286231c3eb8a3d069a02ec1f581f517462eb41378b4f277e027423582210bfa020c09d81e522be16540f0824b28490d361f38739128622f445088c710ee1f5c51e831901760fac0fa8ba3175a09bca3993bf008a11ac48a85fd077a132489294d31eae0d3414b8ba70576457c3ef813b0fe23f2c825494392862b72575c739117a22542f08581245e4dda56ec1f517462eb4321936495b328f4568c16903a51c564678714959f18849f94acd8d5a1c8c2c346838bc21a0a405c5f11015252e323840b12952ae62a594b10d1a08b40ec864b1572140a565cb7d0bae2e12563cd190bae35123d0d5630f424c124d5c9ab17b6176c5ef4ac39eba2e3a55fc5fb06eb020c1ba4abd866a1cda55ccfa309892abe2fd859303ca07842b6827d03512a8e3118510947b2a8c1f383ef14fe0f9c1f79301150228f42088a4c947b4e244834a3b9476175c51e4a65881628b252fca5f0bc22992554cc632866317a33bc677282d23464688172954b21c406e822a8ccb1cbc2e384990f59184e332861295470f9cab74a9d98e631bc0718b5c9537152c8a8850108ce3662538d30314e10c0e3b3830324a12a661f78a368d2b1d5c34a4a938e7e229a546c73f21a121c63ab88708c87178432147838e8e1e0a545c5db1f4d0cd6397833490cb47ac43243c588ba0f1253bc3591ef91e5e3ab879689231ce424847158e76215a05fc6ef017d063638a818c864f1cec19341fd8ade07f2464d5372c2d1e2e4649596811b02343c54a7392ca3532520d383148209cc59a4a71a616)) (q (ReplayFast.packedGroup 6 0x31847a28c2b0bc2385463840f5895a0ebc205843b0822104c970816f02d216444dd828b252e1cc42b58c19041a03d40408c971852199c14584c11dee30241f78a2681eb10ec11a866700ee0a940038bc3156e127477d8ea31d9e379407a8457024112b61d783ab0276102c20884130ba6330c24884ad0c021d74041815702ca30ac66386a70e6e1554453857111da2cb45108d2d263a347a663c6d50de130ae63083731e8912b62fb82d5185605cc03d86f118421cc485584ac985717dc16a8127025a130c256c5f70516174c37884ad0e5630ac2e880070c421fca661c3ab0bde05bc0ae858b0eba1cdc65fc6a70da932de08f8b9f1963047c6c88cd5250632a264bd52b06f11ef60b787bc991b1a645e941b79bce06dc0e092971ce52ebe1d8873307261bc65ac952b0de1027e646809e8de32ebc1abc35705e51b4e36e8f6d192e0bca16cc6d3175e000e378800305b20aba2dbc737054a1d742db8af28e0b047c06d80dd0e0932be51a8596995b32541f28ada994344fc5408a9e993f063c8878b209933331417c8b90978710ec5e14c97aa56324ea0583790226142236ac5b90daa024c56e4aeb83520772152c0e901ae2bac1bc82a505e5320e6418caa992343cc7cb947498a3349469691cf1a3d0d166288a8708422ba21a0c345068106de75281b71bcd32367918f0f063e38fa644d52905e52ebe5978365aaea2ebc1b282f2990f376c6c8483195ca2a5c56d8ae91062295a382c705012610ec5148941137228cc5178f4522f93216238857e9907314c5b8928319d931fe6648b971b0e362c7548c9c98f753f466a4c77a77e361a506cd25141a32d262ecc5d2696348a639ce671cda36fc7308e6b278a39ca596d435227d15fe45e939f23b622542bf41c7838e2cb2638ccc308363232637c31d01d22d62597c0d501ae1c1a36ac6ff0b721b5406d8b2e98db229c7ca8c6b91da319a496c3e7125930a6614800698bb34ac99c8d2680fb01f414281e2964b0dbc21149b19a2234a429c8cd8860f32c46858b251a3234141838c5c8fc31cec9df93531a350aee0f78ee2813f378471f91bb013d0a5e1f389b0807300e403a879b0fc20aec8da82971e3a3d6479342ad823e3d141564c5f98be319e6628d811b0653946bd4c638262317e74983e7191e4c746494943823e1cec1238f4510ae230c4498f6318be46bc6c88d2d2bd233ca484c73b0ec6208442b88931f2a2f4c8bc871d0e4a4afc89f8909128516d660785b4921315f42388c631c3a242495f4c6399d64afc3a98c5298c332dc20f8421186d317e08f82471b164d9c64e4c579af2355c67983431a590ab66628c951afe0e0c1564c5587ce1f7a1b0c6e106c21b6a4a1c3e712850ab666282ad17212fb6003849118aa2a5c5738a57150e2ba4523812b122e0e0c1b794c1205a10145f684230c42451c54f4c55853642fc5e74a7f94fe31465738ae12b322b6a53fc3e714fd313e6ab8d2d0b7a2d32626d4c11b9d06ee08f86ff048e3d2c0dd8ea498932b9454b8ae714ae45f45744c2d85a63df4ae948cb851630b23f9c8cb150e2ba452387f315a530d60588c34988f179407e88b10bce23d47828d129883099c5db4a219a5235dc6a98a211b2509fe58f827f2976207261fc3e5194d30f6063954a9877303c07e8ae0986b262c5db4c2d8e7629046d0493f947e030c04e80bd1c4a36cc7208e1701ea41641f395e49197232c49f4c2b887627bc614c3ef1e89308607280d3175d287e3b38a1e98331cc46ee8766981f1a6c5e94c09956e3bba602c26f15a5289e3338d3b0392289c7514a3d947a2ba2544c28b148235bc6c18d431b424e6a542cd8b1ae218b46a54a8187ca314a53fca85150229fc7828a8898072f9458e48fd923e023c0488dbd000e262c47e41c59bc6071477c4bf5823e2a5c543838317db047c0038a57152e2b6c572873b05592f966558c530796337a5f0c0d505bd27be4f781c5036637124f7ce8d036e37521c8c3910f5a071c4f74bd38e764e1a51bd1e9146d2f3e56d83e714fd2f1e0168b4a9787001c5d84bbb81ca034c1bc4bb787de2ece1f28b169763199c55b8f48975f0de4ae94bab8dba3db41794ba9a3ee45e46c347ed95ca291c5608ac9152e2b6c54f87ed14ad2e965958cb516f633646848183013a07bc7074ba1a7fa15c2359c6b322f211c46734b9595822b4c5588adb15c217a454f4b8d89be225a5c2c49d09892d065cd8b4115cd2dfe3ab86fb292d2dde4ed8d1696eb1eb49c24afb917a484457d889522f235ba4f7c733165a1eb24ecc9d90bae27ba5b2c23f16212d86a398f95258245e42388d1a96bf3e542bb4b5d938a275c50185d513d5154e2a984c4891f123c89f4b59861e2baa266cb99168e35fc6a88d25099a33b259ecd6d19522cf46964b4b89be4cf23e9cd2915ce2d246b487d319a12d066778d29169236042668d528e9f1d3c57447298f161ca23a7d02d0e9e53b2576cd5719e6360c69684cd169904ae5238aed15922a1c558812b152d2cf65a686a119a92cee30084b900c92cde17784c4966b37740654b2f8d4a2b747cb8706965b135c3704b03960633b24cbc6e5132d2ca66888ce11ade075c6b84b23a2f22b6a590d43d0c312c2e5858b9e963f2b8468f85e31ae12c6613f8ae8903b20745734b15892252ec0b0cb4315c2347c0b08d60905f) (q (ReplayFast.packedGroup 6 0xac453f828b037606f43f281c483771244623827e81eb001c25e80f48263027c01d8007097608d4300409f8816104c01d8c29000e10ec02a8a9b0912100c04f84b90262031c5d84131800e0ebc01d841305aa12e42058a9b00aa12242018173025a049c20884bd18421bc43959470813f104c01d840b000e01540b9812718520a2c04f403b88260a2c205843b082230a401d811f0dfe091c5fa8c411df900ee2058413000e0a2c21d803b097a12e447e8a350b2504ae48f8a35220d00ee2058413000e1204614848505160eac0ae858f0b1a00ec0958cbf0e6e1d7421d8c291196215c4498bcf08d6128c93b85c915c24814571412b800e102c04fc43b097a27ba01dd525123e42ac87292b70b72039c5794007881610ec2088413013e001c08f86ff048e3d146d3803b0fca020c997812b12860ab2095c11f1e8a10ec2fc89ff25c228040dd87ec8077001c37f840b0876047c7a282471e7a1044382809f1bce00ec1d79527195e39cc79381c1141a31242c085ff1e9500ee00386ff081610ec08f8f45048e3cf46f3803b1b4e027c339839f1e2604ac0d585ff00ea00e47a5879f10d617ac2cd8c4d0ec62084658412b800e047c123840b1e8a10ec37f8de7082204ac1d88e730e6a1cbc0e082ab189104ae2058007023e3d1412386ff08761044209813105aa0c546108c2d189242ac4f740078816001c15883af018604ac0418491114e23b445e8895095a29fc1f78c6722f2069e1f28c9c8257102c208800705620ebc06184ad09220ea4160809f025617fc0f088a711da069c3ae85b50d322f4c62f41a78826102c1d785ff22ba424415884ad265e443c79082f08257102c2098411000e0ac41d780c3095a0b1c160809f087606e4177812b036e0a6c0d3824b08ad0bbe20584130822027c00383af05820b1c06182b1095a06e4177932f21225332177c2b1095a0bbc25482f11e42191c88785c885e3124445388ed1212318a177cb370d1a1a5c16c84990c8e417c1698b2f23461b7a0dcc5f3036e496c0d3824b0371001e04f8413000e0bbc07a4007813e104c00382ef8106020426184c105b3093c1438696800f0eac04f84110826102c177875d05e2001c2ff815702ca08bc6638027005e1a9c152831d0e6e51d416c84e10c22131436e93e706121db2003c49108764a5c16a8c21185a05ec1a087b70d2e01dc310854b000e4b4c51b829b0e9d0d0694b813b0876174c25f8c2b0d2627bc310849115521d3a178c3ab013e1044209840b0bf205bc0ae85911376331c398856b054a0c7416c86d309c10bbe1d5809f0822104c20588350be61e8c177815702ca08bc663802f0d4e0a9415e831c85df17cc16a8c2d0de21a5c398872b09520f4a095cf45087606dca9281a524b6069c099861901a6092c61a812a837b39bc0d78bb71d4254944ca41b7856210ec1a08bec836705bc50f409f881610ec208809f023e1bfc38282471e8a369c0d092e1195e102c08f8f4508761044209815d02d206941458ea51dfa29240d994c11061068608f8f4518a2229c3b18c7f11da20848d78cb682634b840b481b715c22ba43a58830813f102c21d8413013e030c0de813101060a2c17781a105e230f20d0c08307621cbc25885c6826306f404f80c3081610ec20980f505620ea425681310eba06848ae81e128f2235c3e4909528ea123e0888b3683430a2c06384568263027c07a82c7058206f42088413081604c48ae81e128f21f240c985b916b104c62058413013e030c07a82b1095a06f421d828b08ae04c403b8c3b179d04c6208809f0186102c21d81bd01ea0ac420984ad0516115ca9281a10e621a6409892f9009e262c5db8a3e826312445e989030261115e0e28a7e83435494209840b0822027c06180f5056212b421d828b07520b1c16081bd09222d6406a80e52a5602c40d0898b0ae61cdc2e285c3166e281429a88bd0f2a552c8448a3f188e3d7441741bd813e030c248840b0876104420985d308ae180404180f505620b0416383a9095a06f40ee87c916b21a6424788a717a631aa0dec75d0c02174c1cf910f03aa16d439886d5193e199c0de8aa9039106f67388efb1d9e06f46f245b596b21cdc0729424895b16d43d84457813e030c26182358816104c2fb8c290ba610ec07a82b114fe0d042d983ef029a2c5459e40f58822102c5d740c381be165c16082c71831027e205843b0822104c09d84ad01ea048404f80c30fca01ec04188390516031c51b91e9176d030e04f875d01ea12b41d783ab0822104c20580c302ae0594663802f0d4e0a9439b849d063a3e2426282d924de47145d540c385160b5494b80c70de2308403b8bc30e6205ec590409f882603d4256809f2572030c258927c8187104c04f807b01ea020c95c80810816104409d8121095a10ec47d8c970e82020c145849109621724aa58621205a24b458c409f8816104c208813b01ea048425683af0876027c00e803302ca01343788c2105161cc4395817b21560f4c03b9471095228dc2018b07127e422204fc0f5095a0ebc1d584110826102c04f8157198e1a9c152831d05b22b743698f6d061256ac1798f7d0e6e47140f185c50989027e09d812108760a2c16a817310721bc46108127025a1cac7c3947124fa01dc310840303fa12a45e787f301721b6458380c32112027c239893e8243) (ReplayFast.packedGroup 6 0x519c899458d8d361afa09bc40b026d1626299831c826f16242de81430e721d8c285913f10421634390867f0e8a04dc8b18ccb168a10648ff45bd8b12050c1a9867f227d16de37494168b1345bc2c4858d02861ce491a87610e3a1c7c4da8747114e215c45a889310ba16dc15886af171e19dc69f45b7a2ae04ec2c28cfb139a16d62fa88708b1b050c1c78739114e233491a87610e3a1c7c3a388570ec6224c42e87d90b1a04ec1d882b10d5e267469f458d8b0a2c9c6838cb32bee34320bfc17f053516260a184690e7245bc91a87610e3a1d1c42b8d3f19f6224c35786b50319051e41f838f0312051c16d8b350daa1cc40ab900e8afb3174a0b8b6916f253945be4353a2c606242b782dd2a76450a14dc2050a86192c3e8843522461aea14bc4d905820d8441f838f0a2a10140c89547228e073ea1c863c82ff1d641c785430c961f448fa86310d76107496882c12a89050e2058413000e047c0a1857d0ba612c40bf849f041e241c54c873907ce0fbc5358a7b149a29e445381ef06de156c45a94c50e2618849d4417f828615f42e980070e720a5c483829b0eae194481982cd0dc6073c0bf91d6852f15f42e9814306a60a5c1f389a286a706b400342978afa1ce40a185d311863ee442b8893114e22d414b808324ee11ac46785d309620f9c2c48905131e31145ad855b06a613aca26458998b2175c63444b1800e192c21485a92b0612c416987c50e5a13bc96d457d800e050c2be849f155115f60a1800712ee158655491fb0d2912de2ff84b0841f083c0b48093012a3964ab644b1800e192c2d487eb27ce1cb496d918502f6481a22bc335085216a41d8843b8e5a440496d41438826050a1a9cc59186e2c340f7860e8287102c21d800708ae050c5128c550ebe1ce442b889307ce001c08f835d0eae13a439c862712b2020c93b917912fa0b3431083530962524c2be8c790a822c3a258c04518b22c345ad8989130a1504159856086a753bc61c4143823e2aa41ae8739114e215c89f8827110e217438f87450e9251148ed8085162625445b189991936323c63e91ed08de11d4989956304de519485f81430a6e14f4314956b06a60acc7fd4307906e0c1c7ad44ad91c2175c2f08cb8894712fc25c8fac88af102c21d80070e72115c25188570ec6224c3ec89770ebe0f9c3ef89590fe21a6c25693bb18b2316c5868b5b03de5012256cc452926312a251c7eb0ba625da22bc90b0e72229c4668a250ec110ee22b8ad121b210ec554445788ae01c6041807088af1ce448388a7116a0f9c1f78a7d149a514453a443b87ce0fbc53e85db14f10d5e240803682db15a40b695b2869317bc3f543458bf21f321a0c64b0c621c2c31c93dc86430f9452b430785ea079c1a442f184ce09cc59c42ef9afe338c6bd8d831e1a3572156d1ed0b1211c466f42ab942e136418e427f9f52505a11ad4171721085e40e8b1083972b846b88d8919d214e49e941c595422acc3218ad483872c7c0b041c180aa06f6026932e836f355c5748d2d0bb2313c57441a195b6345c6a18b3f032717642de41539a4a2dec65a928318c904ce0a48b7a824311f4436411b95d22d345cf826715d903d66688b49194e2b9c69486a11ad103b656d8d171aba3314a688b3e80eb05ec95b403b810617dcaf5960d051900e648f947903b900deaaf8cae800f102c21d841108260e7c003803b0356020c07685ff007207940f0910f01ea047c37f82471e8a379c7398ed1006e046c03a879b1fde054c10b86891c8903d62058413007603b42ff80830072078488781e504fa01c4003841101ea0b041639091038a42640c981330a96141497c868d09a619c201cc03b01da04c404181ab000e102c21d841108260e7c1d583af00aa055c0588121023e1bfc1238f451bce3c4c7228039063e0c84793952d1e6904866638cbf054a0c7464b800306ad03b601d808300e2001c235840b0876104420984910342048415883af05820b1c25681c5004a06f40f281e111ae1f24887824b212a064c09987010e0e2c8407690b9036e2d7c7ca81c913b60c1a0dec4b9000d048620584110076020c03884910342001c07a813b075601540ab81210379068608f8247034106f6248846b0876331c65f802f054a0c7424484b50972000c26c86dd1eda0c241798bbb1efa19b477b81bd191635c46bb94bd1af106f69bb8857112649dc4a841b79bc63d2c78c91811e7d01c60b480710bfa07940f0824b0ac504c62ff95be8077001c205843b0822104c01d809f026206dc08f86ff048e3d146f381bb05620ebc1a281c11ce506ee0dc839305aa0ec20dcc09f097230b425a8696836f04c420980070076027c208840b03760ac41d782c1058e0ea425681b9038a42642a5868d037a496c0db41bd8a960b64597868d049e0ac4256843b299a45cc84882d321ea082c7d2870118e629fc0e181bc838b1f0c65f8c6e837704c420980070076027c20880f500aa2a6c16a8489097230b490741318826001c01d809f081610ec2fc8131023e1bfc1238f451b4e3d2c6f381cb147904c60038485007604c41d782c1183245a2098c007090a1204209803b013e104420580f5075605742c68cbf0b6e331a04fc081097612dc16c403b881610ec208803b013e047c37f82471e8a369c0d0409f8076102c21d8411082630a404f813101ea)))) (q (q (ReplayFast.packedGroup 6 0x26845638083114e131445a88ed0a6a171c56141c58a7e174c39c88c31136215c42e88a711da020c09884c50a6a04b407282dd04520bcc30c836b0c4223dc0fc81c5173a49ac5b641f999ce35240378d1c838b1a6c0e2926b27e233320e2cd8f0da2334a096c0eb04fa1932008c40b025a050c3ac80fd026e174c1c781c5003a006c00f84130d521cdc3578579154a00420e2c413025a050c3ac80fd026e174c1c786af11a20ec41588011154a2964556886914a2226419d412d8816050c09b85d30eb20704209838f01fa04b40e280270052037435487370af208aca3c81f8838b04b40a18413071e051c3ac80fd026e174c0e282c105b6455c7e683db07ae19dc0e6825706f2044c06b86970cd203820e2c143026e174c3ac81c1107e0e3c0a3803120c243cc0e282e51f9a0f6c1eb853f04ae077e3b68b36838b050c3ac838f026e174c0e0883f006243cc830814722ae23e429f82252b4507061c781570d7e0ec20a3c759086a410a096c143082620fc3ac80fd026e174c1c7873905360ee42bb8d3916ba143c09684d5028e0b04354841c828f20fc20984d50eb20e3c19f915702ae00c416d83d70cee0abc21a8c930d3211ac760412d86de020c1dc883f08261d641c7946511ee215c371853511262d8415891570eee197c95a9475211a13144f6873681fb102c07e41178e72237c2bb88dd1a72143c1b78f4d0846238c66b40fd882603f40a1813703be051c13f838f022e0b041638b350d4a1cc42e9840100f2082c65f80f1021903f62098143026e077c0a3827f071e045c16082c7166a1cc415885d3039e03f4323955d062d03f647a8a4f01fa22c41b78f4d07de071208bc143026e077c0a3827f0ba60e3c8ab841305aa2a6c20080f102e6045c39880790f6e18840e08739114e23b4096896f24d60fbc548412d8e72215c44988a711da0fbc096926b269e2a52096c97115420a3c5594117aa2e2d6408b80e50b761eda078c025003604b40ce831722c203c4a9d44018e7223d452780fd0aca51941f786e91566524c56a427f88022964528833b0f165394374827e828f051c1d784ac828f12b416082b10de2050c41f841303be04dc2e981470e0a32fc0648ddd16b21e9407280e9038e19c434685350e72229c47688b50d66268456385c70e9d1ace39c8857112645e43a786b31a391d3e39c88a7116a23dc7ae844515962e1c9bf8b80895b1bc40a1883f0826077c09b915702ae051c65f874916b20b6c36c80c98cfe1ce446f84ad0aee34e4ab4841f11da4c74064902c8e930b74a95871d81060bca378c14303be04dc2e986f1075e0b0441f84130e0a32fc6ee870b858210145a587a48e0b064435f81e10e560b8c5ac83d50e030d9c1af86dc8de3050c0ef8353082620fc09b838f22ae055c65f8ddd0b961cb499e84d909be4cec521803105b60abc184853f0db3020c098837905e514fe2e987391a72143c041836f0a7e13122e5c41d05b640ec15741df82860e3c0ef86d90e021c6c2098143026e0b0416386f10ba6172c06780d9050e478c00845cb828604dc16082c70de21d642e9838f01961e94398819d0b9619440084701826e077c36c82b110d2303c3c546f18eb2174c2d480c70cb615bc4c883168db3077c09b85d302860e3c8ab84130d5e1b6400885430ca21eda008c75911ea293c458836f07de28fcab48827116a505c37192450eee1064310844d04de2a9c5628a8f03de004236cc13b0eb2174c0638a590a861edc17383db07b21b647b690cd0032009456e46d9956a031c39c83db05ba1db451883ef04be07dc51d46af8eb2174c2d48469018d077e0a18137107e077c35782c1075e0ac43ac85d3071e1afc3368093012a2b7437086e30d321b6439891630eea4f3236cc73917a6229c4d0948512691afe0c8885505c60782357c83f08261d642e9838f22ae055c35791630312066416d8f6d0cda2b7404a87751f0e1b82357c7590d5e1ad62dc866d0e6e00bc7c446af8e72024c04a80cf01b62b7437083790dc61a6433b82cb0d121d1435f882511851a264e685d713c119de1ed92b905e519b62dc8031208a1b6c37086fd061d077e41f84130eb2174c1c7817f08d22d7431f82c10a2a10140ab819103be403a31fc083107e0e3c8ab81570b72107401782db05e618fc64b80d7022612742628823091118c665f92328b8b2b5c2e388508b87455c0b48413071e071c43682db2b6e0abc396830909023f4464984c389860bca2dec56922a256a404f864d1efa0bca09bc1370b7a0ac42e185c48c231a6c3084065946a019439b8fb70ff9170e15886410c6108e68f5888922ce3edc11c45bd828604dc8ab81690b7a170a23fd15702d205740b7875908260e3c23f886d05b64364203447f88fe411400945bd8e72215c89f88930e3a16f484f86ac8c7b1d641a48889112e101c16d93aa83d3104c0f446118c221aba31cc639019e24aa31cc7590ece019411c8191201e0f6421b820a8c6342fc89f86278e8e1d1469f4611912a234c2de87608bd71d642dc87370b9356dc16d8766826f104c09b45c7a9ca1ba4a0b8b6a8b8b42fc2e1d13f0e8a2b5a2dec7450e8e0fbc55d41cf871e100c26c83b105820d84398872b25f2451c88781cf2a8d04de09b81430e72229c46692350ec22b5c38e871f17a60ac48ab813b07de15c455545a18b42) (q (ReplayFast.packedGroup 6 0x25545c8464da3ae5194080463d987e2b9a074c30f1f66039407486fd0c79191e1878fb31f6a0394074863d87be1dfa07ac3fb16e603d2318c7630ff620843678b6f1eb62d9a2efc4bf0d210f2e4978917137226a41e589f88ba32dbc52b8b6715de0f2c5c4435f86be1df22e3c01f003a1bf437d830f09c21b822e2c28b018e2e541b8c601258d094e105825304aa1dea1afcfb306be10e401783708007104400145bd8b661efa2ddc0d7170915f63b8905f0db515e68ab88b90f4915962b3873725c21a644b5453f8eb2101c7db88408a3b14b435d44658eb60e3c41f91630332132ca9d80cb044a00c423285d08a1f48c49d581fc895b132c2028116894b1aa49a3449585ca100222fc1a30285116632281390a3a0f52200c2c705820e3c3ad8b3507b60f5c352819d09961e9209bc38f22c606240cc813705ba055c2b98139081640120cfc19f24f903ce1c7841307b6414c07941f9a2ae05740b785b9071e104c2058569178e21b416d82af061207e21e8c6db20be138407390f907b907e608b83dd07aa096488792b6839b1cc408b9547221e496430c41438b72071c0184137907e0e3c8b1818909960b6c2dc80ca822f4014a9d861880232b7404985b9106600c2001c1430022073400181370ba603042e98567075e164a06cc15d02de0e3c31840c18ace164c0ae816f071e102c9198591197e117c35482db04521162001c1cd022e050c1c780030182009406c84cb05ca0f72060c003058e0b0409b80110ba61d9c0608592834703642658ddd0346551a060c1210ba61642001c137022e050c0088413039a174c1c7915708160574001833b06d207e406c80dd0996068c33880c10f6e16447e88a15137a11ac28b436985b608a4a8f82f30e5a485a0fcc143026e174c00881f922ad0cee2b489bb267a116c240852a8007050c008915702ba05bc20581cd022e04dc2e9838f197e37742e18003062e0b6cadb82af0e5a164457980e720060f7218bc16f02ba32fc6ee81f982421ef2001c1430022102c8ab816f02ba073465f8ddd0b8604dc08b84130ba60e3c2b489bb267a2e340fc846b00060b6c56e83090b7a285428b88bb1159073608b81430022104c1c78759039a127c9198699062e0ac41728bd307ae290420c833a862f00440a1838f039a48cc34c8567093e051c3ac8117082604dc2e9873922ae05bc0ae859108d60c5c2f587e708323e443568a410677214439c88a7104e55ac52a43178e72215c44986ad121a179c4fd41cd82860e3c3ac81170022073418b833b05ca56da19dc7591f6e0b8a18bc1cd026e045c0a1801108260e3c0a387590ba61ce48ab840b02ba18f4a8f87e705b610dc18b80cf01ba1c0c3bb866905b214d41b491dd06750da64f185df12210cee7ae870d12761b9449c431782ba05bc01890610f79073609b8117028600443ac85d3071e073416082c704fe0094171c2e52a3d09fe1c785eb0ece05742c941f9a3d627cc5c6886c839b04dc08b81430022104c3ac85d3071e1ce48ab816f02ba17ac049809501b21b7c37082e70e621a641ec8591219a11ac3db8ec11429045e0a18011082604dc2e9838f0e7220fc2058169076227cc15882c10c8216642c9846b08ba1cb4398856d146a3e5c3da809301b21b8408b84cb0ce20f5c17181e528f21a3429a8f95140e28244cb91d6822f036c2e985930e62024c370870313e61cb42aa87390eee188408b89af125215044f841178ba603f63ea859881e70e3c1eb915708163fe433b40118816104c00840c99e0a3c6c8ba401181fa004409b80c90e7203cc158811712e2229c45a88ed0b89045ea398bd30d360fbc56f40f3828604dc00880c9022e1d6c07e85d3071e455c16a8a9b0d521cdc9188401038a194c2dd843d01e654ec8b041c58f6e1a440cf95dc822f102c13f40c98816050c41f8011026e174c1c780c90eb6458c0c481990382132c16d84a521e600c2064c117039a00440678095026e104c0648083038a152c04541c5828604dc07e801103f2032419d82b122ae04ec0e241cd828604dc07e8011022e07e406485d3062e0ac419d883f082606040e680b106a7152c23d88db166d0cee39c8f9116c10736160883f00620ebc0e64317828604dc07e80110826045c0fc80c9107e0e3c8ab822b0276055c0188083030207140588a4483f31ce44d08ac7114e22d447685c70afa175c69f41c58ba607e40e2853504ae11ac39c87e1277e4d4c4db41c58e72071434e869b28762e4a12bc6970d1a131429790a083f319fc39c88a710ae230c44e88ed10ba3ee40fc8257062e1bbc35e8cbb0ed50c5e39c885710ba35945348d4f13ee333212bcd8f1ad634ac24a944919e1071639c81c510ae475c4498c5d0dce1ba49dd8ce4838b1ce4a1d8aca822f050c2098011038a045c012809509964cf417294f0822f03f40e2952705820ac4008814306a6104c41f86ff026e174c1c7840504ae1e9426a8117267a1f0c9cc904509b62cdc2a882e505da0ebc096920707a20da212bc5d302ae07360c89206838b050c008835301fa20fc20981370ba60e3c39c915702ae08ac0e28091012a132c4ec89232aba2714344861b018218840e686970a6a152c7d589a1137e273c490893c84570b6c38e8229977654b47fc800f055d07162e98739080a00c499e84d5098e4e6426d845b038a) (ReplayFast.packedGroup 6 0x6a4166952b0f3a077200ac0010006006c03880830822005406982b1013d04ae6a58d1f0baa35c204fc491117a225404f80f5a2f2581a069c41107621cbc399839304c2034c077cc9705e5027e2488f9280e3000425b800100361044038808322ba481c142827d123e06a4015802d072a42641d882bd013e1cac323839d0dbe195437e87e2813f14c436d86fd03bd01c62ff8000803701c4000401599c6331459f8c951ade35745c8809d0575000600a800100360e3c3ac809f03ae037e2959045112d027e000801b071e027a05cc28b0ddd006e001801b01721044145813b2b5e09fa05cc01b002a000432591f5082256744ff8a9b0f4a0f2a00dc411002a000c06f828b0d4a031c3008cad078604cc3f280b900360dc206fc411002a000400183350aea0ec421489ff0469005600180010822037cad7813b002a03363f6828b05e2033439d88c30eba1d3c44d80bd013a33bc6748cab052633b2074ca29125e26e44a089c1136627e206fc0e901be00540008003082204ecad785d10e3a1fb206fc0150002037c00180c705122ecc3cf93fd025d037e00a800108220a2c00183210fda2ecc1788a81013a01dc02795271c560f9465182f9188501de1d887350b2612e406f4015802a000403b838f0eb214fc16d80ef15361292077c07701d30e3c000809f8a7e0b948ab4077800600540008077027610442ec87ed0ba2300c193847127fa161c43187d91766099c9f6407780060054000841101ea0c9c3f684910e0a231c266826702921f5c9e54015882200040018015027605bc1d783ab04da01dc29f82db143d01de09d826d2b5e1fb494b85d1180617e403b8081013e0b648a8872d073a2edc7c285ce80ef01dc16987c51efa1c0c07740158002000c074838f22ae1d642a182c1058e549c0328095002903a600180010fda11842fc812b013e002a067c3b101be0e4c0dc4015819e0a1c00a4001835e0eac0d981af072a0e3c0d283930e6a000c0008335267a025426f803100f61712000c1af07260e3c397841101d204d40d98395034a1ccc00186dd0b8e02e42ec87df174a00045d941b3835e06cc8f583a90756251406f40d381a6035c40341b3835e0eac0d783930e661cbc39a841101d20ea428986dd01be1bec92441af84ee06cc0d781d7875e000c09d8411080e124424487590d5e075c33f836f09622ca4178876889631f443719464891304ec1e580c7172a1e8c65643cb85aa192cace8173009230b42ef41af80060ec413b8491058e0b0415881b3079605fc357828b0c022e540bb82f1080a397457d81af0c423a3c88786188797000c20883b1009e09dc0d983cb046b180415884bf046a28aa1e5c00309620a2c0638133172908d63a084070922174c25f86012aca192c16987c7114e328437188b5241a321411a43c5858e426424480290e1509de0d98411000647ac13b813b2b5e05740b785eb068a0a2c13fc3210dde2ecc36b8a8084ef06cc2b48bc7076209dc8b341b384fe04ec0d98a9b14860f140a38759000609b42ec87df0796174c06386b3073a150c1438f8521da1f9a1e5c491118e1f5c3d88ba11a122cac1338fca878b09fc0d98411041a56bc09d8003252e12442ec87df174a300c46393fd08e24d520d9c27f0276000c0ae816f036617ac136c92f122e26e450889f904ce09b20d9c00304fe04ec1e584110ba256bc3c5815d02de16e420881b30cda1cdc01783c50b1613b43f0839d0db60c2432b90ed06721db43f3c08109891f8656e88ff0dc106ce396815d02de16e40d99151005e12d42be8d988f170a2c38e86ee84ff000c1d882b104fe1bc62488857112617648bc878b02c117666a18adb01da176468b44078de22b9a13fc7e707620b1c16082e5080e1f840128b3b04fd1f9e20883b10fce013c15880030922215c44980db1766000490647e787620ac43b5c003195a1dac5e9846b0d36288c65747e188c212d425c8a1f019e0b623efca9f15c22ac43e6c4710a2d1ef656d8d5d1a2e1afc2ac85708f632a5c6648cab196a33144aa8b1a81b72c8c5704015819e036c1bc801487870f0c54347a3950223043cfc3e518c91e6e6218c9516ce32048f08ca287872a5c1c183c2864f31946848d011a3e345c65a8153295e0e0c41083268eeb1ac48cf869b1b0d1dae7ca8cac87872a1c54f8ae115822ac43a9869b0aae24da16fcf8302950a265738a9f15c22b045648ad315ca156c31183c283af2a7c5708ab103ae2b6a130c2df051209823aec2f116622ce459985dd27011d3e5c18b8917163d1c9c0432186422d9a38ecc0305162ecc36bc2f1103d04ce5408bb305e238cc72e809d026515d632587c50aea1b5c30b89f5138d13361338001099a34245bd8cd9196a52bc26481ef013a1fba000c1490002174404e8be48e0b2bbc5a38b4327122cfa378cb4904ce2d02377ca57153e291c4148ad287ff36346778ca71aa62e6c5a48d6907fe3342368c46b22a10c462488b030d3a229c42b88c3062622d442e889b2c0e0ab41888cd88d7f345c2f18d6e8d67174c4298a30819b338c6ae8d431afe03346b743138a2e31da077c2d30f8e0c4c34380ee86e306940638370802b036c06e892f122e25045148a2f0e060052352d167097227ca2efc5df0d251a2611082f1180919fe5b88b9716f6075c5c8466994ae2dc45778b7b2112))) (q (ReplayFast.packedGroup 6 0x229c45e88ed112a052463340c380060004003841122ae025412386ff01d20b1c1608a35143e05f40e4866705160a241788f08812b030c09d80950002000c0c781df856203d624888a7117a23b444a8c6701ea06ba0c7c001000e000c20880950922063c061813b114e231c476886118ce075441f81570b7200443a486d903922d9462b934f03b9075624888a711da231c43088b50236101c39494e50dd2505c5b741b983721b7c270905f11d506e64778706831f28cc4dc89eb118a27e2061c0950002001c8ab84910562000c45388bd11da225463380f518d902560018001000e10441c780c302d205bc0ae81a30b7202543a095af0276063c1608a1f0392199c1458b0b01720bc46d18e350e9e40b43ae841f013a32aa0c7c16902ba001c208838f0022063c5ac83172a56130a0c7c02f055e0c241e8870701ce10fc1ee40c38002001c8ab82c1058e030c60c910681c31cec8354095ab6e1cdc16d8c1880cb4cdc6c1401185b60b745ac40018822019400880010eae000c04a818f02660ac4070838f1172455c09d95af0fba06947e685f7107e066416d8031044a061a0d2c1b9017103860018065012a1244461889b01c2205c0008153190611c40d2813b273e174c3f5851703810696001801100ca02540c782b100020ec41c987dd013e020c0d2419799b22cac40f8b7a813f1d5c1308c2105e60b34331899f209e1de204ac00300ca004400087570692027c39d8f91294a04ec0b495af017202541c78564812b027c39d88c31136205c64183e50f350196008800100ca0e3c38d8095032e07540b281571f9a011c16d9479006107560328011000602540cb95af0276000405c8469037312440a687bd0386229c46388bd0cd21a6c45a8861112a3d740ea89b10bc64eec670419780020e3c38d81470eae000c8ab82c1058e0cc43ee8b7f04a6138409986e1021a00c204ac06500020e3c38d80030c8248cc1a494a50d4e04ec136886c80cb000c04a8001002206e42fb87eb092201944618817038222f444a808324ee11ac0d9864d0dc6077c0f181970eae1ddc3bc85c10aa610e20efc757053a1de20eac2ad0cfe26c47ae41b98002025400880030fba069624881c300ca145c3ef920d07ca11c4629409580021d5c00186410ace0d242f794a5027605740b783d304da16e424c8b748023000424f800302661a52000c41100060694000801102d204ec04a849116ca231c43081d703ba19343728d2519da35442f48d74812b06940008003012a0e3c3ac8147114603a409c4095834a00040088169000612dc04a41a58822000400881b9034a1d641c7815702d2059400181330b72145420e863f05b62a720d2c1b9000200440b48003027612dc24888bd10ae225442e81d703ba45e4158815702ca000c0b484b7026616e4041813b03aa124442b8b6510ba075c0ee85170c9a1b8c56e86db05ea3d640d2933b0c620bcc089836b098a23dc2e989b109e20a4466e41dd9a96347c67483431ae1075e6a18d1722ee35ba0eaca4308ba137cad941b9800200440b4800302ae05940dc838f0eb204cc35a41b983720004041801102d205940ab8491000604ec03288c3117a2d9440b8895038245e432686e303aa0ac456e8f59191107560ab816902ca00bc1c986a71f121cdc2be8add06be1b6a0e0ccc91686358409e8c9c8373000400881690922000c09d806503520ac40d78c0f2c0d06ce5848cee835f231c45e8861112a1ac4391869b0b0e347a0d4c15702ca020c09881a515ba1bf437d8365004e1f8a0d2c0931eb216e40774065998a2cfc64a8d5d002a16c44614015998a106c64a40118002000c2088011002a455c032891d0562063e24888c3117a226c44a80e1029303d43ba40e19afe36046bd801b2865027e6718d7f198a2cfc6ae801b03de132438c4065800200543ac838f028e000c008841101d204e441f915705820194158809f0ba6457446b8f8301c104e62ff88f880cb104400180e900c904d66bf8cc5192a27745c8401b993235fa00ac0010022006c48e84910006104404184b7118622f440b88951906054c01c82b1002a11c43ba4015802a325201cc03908220ec43978393072a098461082f303520b340ee865f0f921e72097c52d0eed006e00884110006006c04ac49107fe0c9c38288c3102e226c641879b002a11c49a98cc9027a358200acd7f198a4a0c5c84011802a0004097915705ca0b0441f8759071e21541eb870b002210dc86680950d7504be0008015082204bc8ab82c1056204d43ac8001107e0e3c001809f0ba62d740e0866c813f124404f81391ade35743118d42826b104400a8759000204bc8ab82c1107e0e3c00185ff038219b4099c9d7144627043e68a10825f24741079157058220fc1c7863880e3235c16f401580e2006c00080830072005409782c7075204cc8ae9207078a1c2c3e488d7005a425424e848e8267174c001801b00e200040418039002a04bc16382c1080a104402782b109221c2c09981dd230a063c30e861909ba188425f82ed022a03ac37e81351f661b7434c8bd30273338c6c092131add04d61fb8b43163a2cc45958b390bd22cfa099c1d50f920a7409c830f03ce04cc37187790e561b72099c64d169235dc6538cef1736334404e8ee2825f10441d887350e5e1ccc1c9839504c2144c61082f309ba) (q (ReplayFast.packedGroup 6 0x1645168491003605340e18857117a224c3ca80bf24ee11ac04f82d501be00049998f5c813f01dc24880030002016451688571126070c0a680bf24ee11ac00d875707621ccc1c982610172557c332807b014a03bc04f40bf95b61afc07640b98e66000400185d3097203b4aaf938901720e4403d80a501dd01de02c8075a1b2000202cc003000201d431e8321195a01dc30080c7018605dc05f8059056255a445a873b282e1b8c45e8f910cf22ea205fc13b05aa4a5c2018315017e283455881831d35016600084d507621cd41ca87ad267a01ec2418059267613f426240c3800601d403b80c7195a18f439d832102c23e4406d938924ee0ac405c846b018604ec5d0920c818700041d880d307260e5403d955f028501de03a800100ee0ac416080c309aa47ac43685208187000c656873b17a61dac34d813b11b2030a03bc001000601d431e8cad064201dc09d80e50ad205b426c89cb0ba61cecab488c70e0a221c3eb87a11ae203a69c48d7481cb01dc0b78001000632b439d863d064255a445a848101830004a328f5d0dc614d428085090fca502c06f80b105e600bc15480d70da6139a03ac0030002030407282b10a96036c325834100e9036e24885d91f2245e40d380da81cb000406081bb019e0b5499780df8fca502c02682f317c202c2067c00107621cbc1c9932f04c21f9417981052aea43ec3bc40c18002033c16385f90182277a067c001019e05bc060c4810bf209c499740bf8e7a230c44d82911a9632f41498d5081732d1c6678d671a4a5344572409586ba13542b786a92709006e844801a80eb55943e282d30e061f1a00dcb6716de2bbc5bd8a571712106c35040018826102c00080070822025400d819d2b5e04ec074838f0ade1d6c00181fd220a07340dc8a4303aa0b7408b9161221e16cc95c8f21140a0a2c05c86210b822c2c17884c5032e14d40e5925f042d006e060813b0002000c04a8007071e052400d80df03be000c04a81490002001c1c780c10036037c20880f305b600b43988075107e04cc2e540758276046c3668491048e06844638dcf0fbe218420f951123ca32f2016d5b327561cda00dc0030002030409d801b056203d400d82b10182025439695b30292073422d801f005e131caae87410006000420895af0276247450f89bb00ea0a2c2e98b0b030a232c544902d117a52d4542401b812a030439695b30292073426d802d098e55740008411000602fc2488a9b03ba04b412380e50036376c0f1812283bb124446388c30036213c430889b18ae07749e08d25168e33b49de8b98825b17fc098812c839b56cc271945501ce05ec30c40bf8002030404a872d2b664cec2638741000610440a495af027624744ff852b051602e4017847d16160c54178818500ea232c7798edd1dce3bd47178dcf205a0c7c4738a85017e2e6203ac1171f92039403a418580ca078c20f8c7b1bb5052606083af01820004003838f082202540dc814901e60b7410383d903f2049c1c795b30e6e4a9c0c281cc840f104416e811703f31cc4008414981820ebc0608001012a06e400384110e5a56cc26e872b029200441ea910f024e4ae430c82f324b20964337952b0db10526395872d0e02045a060c001000e455c0608003056202540fc814882471d04396933d040e131c30c8621048e006c8168c8681830004003915705ca000404a8123046a443c003915703f212440018411058e0b041c780c107ae557430c84190e1618840c8811b0d9a40b211ac00722ae0b1c160838f07b60f6416e84ac824700040039157012a07e4248800308220b1c160872d0e561d04aae870b046a095c88781910c32046c310902d118e019420f95112a2a218454b8cbd08e2048a12bc2e507a908d625692952bcd07e6001800722ae24742b491eb0f9e165c8b485d3097611f414587a503f236f45748a4715822b6c569873b273907e6887819b164106e6003856923d605a45e3815d0f4a07e20d2c38f05aa143a0cec007071e48c42b791570582063c45c93ab2679063e00391e722ae0b1c160875b071e100428a82dd033a12b48b040c1880a132ca78401b9afe35ec00d9350812b000404a80c101d3001c1c78fcd008e458c16e90168183000400380950eb603040c781d505ba0b540dc8a9b0d52290c001841101d256bc09d838f2a2e0bec0d285f3038a194c21e876d098906e60008007082202543ad80c1031e04dc0ea8a9b2b5e04ec0018f6d05ba04cc0088731034a17cc0dc80790ed9063e0018001000e0254208838f22ae0ac416082c7046a03a40c78c8d019508d6000800722ae125404a41d5800e0ebc079412182ae1192066c73d141a3692060c001012a000c2b386410bde164c09d826d25c217bc00385670b26104409082c10181030e6648b4303ee358204ac0030002001c2088095018604ec0668491031e56bc1d9839f0dfe091c0ea88a70356020c45a823504ee06cc188864d0e1a174c29a825684ef37b440a8e46846b063c107c46b0625033600180950002104407480c32b5e04ec0b4816f019a0b043f6818f0e76287c0e4866705160bc43ae8e3516161d3c04e86cd2a2a40b20f1cd91083e333a066c001000e030c0b7816902ba000c04a841101d256bc09d838f019a287c2fc8368831f019417740c3812a000400391570562000c06181498922) (ReplayFast.packedGroup 6 0xe600a803702d2000c00882470dfe00042d2828b0cce07246d48f0904d21b34a2c403780220054003800322ae0ac401c8491005b215c46188931ec62ea46334011802a001c2088001005a00dc3ad813701b20754008873105ba0e3c01d801900aa013428484bf0952067c2a2403b85aa2a6c3ad817301e2049c1ec8fd7087e096c05891650942129c2844037800e1d6c1c79157031e0b041638b350e621b540868037041500b60008015000e1044001803b02760164248805d02ae059465f8ddd0022071c3d281430e921b6404182f3054a3dec649846b24de215c461885d1f7202fc069802d01850176248813b080602e442b88c3036e21747b18729269e1ba4a328af080b30004003841102d205740b781a3197e117c16085c28077005400384110002455c16080390076073c26c83610e621cacaae8296807700e40018015000e455c16382c105620e3c378803b0e621cac36a8037089d00ee003915700020e3c2088ddd0022071c3d2819108b100e61ab8000806f066cafd401b8eb21ffa00ac4110002000c00d80370eae190400a838f078e062441f819905b6267409d8157092200e401d8225006217dc0c3403b925e275c4dc89f900ba280a01cc5f523f621c200ac0370fba000c00d80370c8200e424887631042059402c82b1117a22543ca809f007607043ab808312fa0b34310801524ee11ac0608b6715de2dec0858b888077000c6648cc516de1a6c356846b018100e600d80370c82000c01c849100760ac43ee8059917a1d8c44a8821012900ee3ab83b10726098401d80832bd6043c17940398bea06b201bc01b006e20fc1c781470eb20004001803909aa05fc02c813b02ae05a424888bd10ae225442e81d700ee1e94038407793d6275c5ae829080e3000c0b481570002135441f838f00620b6c33b83db19260744235863f24ee31da02cc01b006e20fc01c817f000213543ac800300b201c4aae89d716ba557c2aa945c80e3455c160838f107e000420e87a5052e3eda02cd15705821d641c7800103d208e201cc037071e051c3ac801b000600e40b48491117a231c44a887700e20ac402c40718006006c01c8169006e1d640ab8491118e21dc42b885d027620fc1c7814700ee033c03880a501a6030c0658ba100ba2d7411f8b8b0d6a03a2067c00302d204ec1c781470eb2033c235802d13ae04e2067c22f000101de09d89b9027202fa01cc003006e0e3c0a387590036455c1588039092222f4463889510ee016603b805900e245e4052cb431a963584ac58d7080e32cfc6ae8d432b1635ba02cc05922f2288c09c4059942204e201cc01b03a6000201bc039075e00e41588001006e000c02c8071092222f444a80770ec6208405280cf22f23622067d179168632745cb8d7108360dbc1e440a5992a0c1c09a4077999245e46624071806e247400d405980720b1c1608037003647d420292db230a17fc9034039803600e409d800115a200dc0018059092222f442b87630f2a2174415882101a602fc03880771aa645dc6bb407780ee09bc8bb8b8318ea106cab540779ae22e2c64580e3060e35d2038cc65060e054a02cc01b0bfe115a01cc037003601dc0418038806f000c02c8491117a1d8c01b88951042029201bc0710276000c02c849110ae231c3b1803710ba21dc41080bf019e034e5958b3122ee2ce2067c0c3019601740f788371915032e69891771ab5030e6808d092b16344205fccb5197a45dc660403780e20164248801b0276000400185ff03522ae4235803680e3000c02c8491117a1d8c44a882100e202961588094813f2d2466883fb194e0edc6b44095838202548bc8b3e80e3027c00d83b10e5e0e4c1ca807101063084575409f8006016400d800100ee0ac4163854b0bfe52c434693e90c4219541a9849d166e11ac7ca8015802a2dda04ac1c122f2331464a813d1ab901de00083b107260e542a580cf0262022c24187b480b3006c5688000806f215c3b1885d1042054c016d3fd0b0d006e000801b005a00dc02c835d09aa479c0d2857880b300dc016801b0eb20e3c000800300b20ac416082c7013e152412991fb02860ebc08680ca80b3000c01b8491005a006c1c781470eb200048ab820d15360b541878059038602fc46393530fae11acaaf8c9300ee29b446840778516051c5bf8095014a020403b409581d6184c21b825c80ef0b5409d8759044a05cc09383d90f7e10dc3108613259a151408a86df012e131c3448b33165615647b940598ca217cc0e2403780ea00b600d8759071e0004001802d05620b0416380370de2073c26a829b0d5218040bb841c806f00b400d838f0eb20004240803702ba0b8a016c01b071e051c3ac80010006455c09d805905aa2a6c1878077039e1abc016829b0d5223442aa860115b201342b88c931c6e2dea03bca9b092204ec3ac85d91f121cdc34c80b91f221ab42358c93012a0a2c30080c71dda01da04ac5d909223e44356846b2abe1d642a187ab05ce211404a40b996922dcc57382670fa502562ec849102763e44356846b0a1208b451880778ec62e844158b2b16f62ac41b7826708990166001801b22ae04ec000847f23d609b200dc0010006016403b801b05620b041638a2d013e13548f387ad0129027e24880bf27c6070a00dc0590eae006c3f5856f0cb616f200dc0770006))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce484f9352806705fc019806f00ee1f2c10481090eb206141f581ab0106026409c89570e720244014808f01ba57c44b6894d1236256c4b9849d114e07bc2ad85af116a531431d859f0c6e18cc71384431ba104261f587390f9617ec6138c310a2e229c461846b116a226c0c090130189026e09c8099886a0b74922835b05e501e63ac813901aa021a03bc06f006605fc000936f0eb2061424f87590d0a200439c83ef07d62984531855b118617e47dc839d115618849a991f10a8211ac306807714b501be03c803302fe0fac04c800101361d64079806f17c62f6c4a985ff12962f742ad8e1d06f603b60a3813880df0004037409b97d60a840ae4099800206642fa807d0bea066439c80990ebe026c2a190e92066194421a86e3279a146c453864509161e5c44e82cb01d61b144b6409b97d601d4613409982ba16bc5f140878a861d640528777248a195421640798e7200040c74033800200ca021c4710b0d00ce01980790e72229c476850b0ba61d0c1f580c518464efc07688f11bb500ce03c874302fe1ce428588a710ae22744768893010e00cc02183eb018a01bc5ed86bd17c5010e1cb850b0ba606648a7807d083240ac31093cd0a3615cc4ce849b02f20064215403382fe01e439c88571126021c0c380830356142c2e987650766166c15381990312011c4ce839b14a6437c08c8a432c0205e431084e505860b84019902b00864b3a043c65d2bd2183203cc73910ae224c0bf850b0ba6021c03c83970eca066c1f58209030211ac242847d26a61ab44b68699021a2392043c17f00f2103408483970e720fbc1f58197010e01bc5a88be300062f9a043c0830e721d8c3ec88a7104e166c0cc8047133a453c12f813b0232290c20c844d0442086c074902b068e021c04d8099013a090428f91bd21162d442388dc680f301e40cd8739114e23b40bf850b0ba60fac3b2808304120604235935317e62c045e089f724d6300431088a48303020c4dd859108c2060439687310e6a15ac6ee872705b6045417990fb07ad066e0bf8739114e227428585d30e8622ac34d935308d6164439687310e6a0c14adb86e92bc101e60bf8079032f1ce40c7c65d00ea22aa03cc18f0e6a1ccc28585d3030e37740cc80792b464f3403e852f0c4203ac81582dd0a19063e3b2818703133f348a78363202e011a0c3c3eb0e72229c476806f17c62f9ca728bb880df1ce442b885d00ea01bc5f941098e720fac57b847100ea1e3c7ca4077abe210bc3ac83970a86127c3bd85f90caa4914220807728ea02943b68109098906162b487c1157905fe1f5800102fe07d43ed864326ca0f9c05d826f092605942ed8177002e00040fa87db07ce02ec2498b4f0a72000439c86152456427c0bb418397be24545fe417f87d60004a15817f0bf61f6c0c1848d093e20142b1807d01062abc99f813b02ce056412f83e7285617ec402811f0e7202ec4a480a5130608dc9cb8b4e83070004a15817f0bf6124c4b28739114e22d444e869b26a65074940846b0a6a122c119417f80021f6c0bf936482ef0fac0bb417f80021ce403a896482ef0f9c5d3417391da22d41a8941c82df0f8c4bf416d95ee190c57a41658e72521a0b0c2b708450576238810a82af30545f5864317b1054e9a7859f250101ee00091510b321cb439a856d28ea05c403d84c4829b166c3c141498ad60d3a044c08903e1050e39d8fec827b000485a41378e761b2209ac69b283a4eec29c8bde826730443218be6825b2f442388be280ff154403f836c824f52fc961412387d650ba090c3eb17c5046e21a82dd29e903b6076844513f9045e2b385f108a9045616d8244821b0b6c1e7410b8e72229c46694470ec104161f5887c81eb44fc1b9874505a103ce3a38745115103c62fc807681df56d44f989bb08b614aa076c6e72bd903a639c87431b9d039625e84b903ca264caff405789b249bc02b831d0a66039c35d40e389b249bc18e8b2f0a4e022a06fc1952005036e1a583f881b3151428440d38fca08b493440cf8e6e0abc3b340cd81ce138a061c0930a0e14248ad8545086e4912060cce31aba13246bf40bf814a1b7a05cc30b01d5029637e86fb01d5027e39e88bc812b157c7d740778eda1a5a01bc03719c10156632805518e901d62389352807f188c20d803e80e314e4545405d80ba31d43a88c9c80bb1d4c3aa8d4a80b310a421d85a880ab175464540398baa319201bc5d519b900b659c8b2b0baa2cc200ac75300230e0c70e40079a2211c467040038dd25192000c40b082600540038411071e000c00886ff048e00e43ad833f00b2033400082b10059000601b8059002a001c01c875b0022000407982db05ba017454d88d1034a0154536405d8242001a02cc075007300dc1d78039006e005400886ff000e0e3c20880010006017426a805902ae05941158031062a132c4a08a33137228bc9428a2880b306dc3668247092204ec42b8dcf10ba016420f8055009a4cbc05f405d8072124400a8007006e04ec0018011048e1bfc208838f0002230c7b1805d02ae0594115831500e208bc0c0854b0f6a022a038c66703923cbc35c950880bb12444618f6310ae217405c8729036e5194a728b6e80b305ccace803b8c42516201cc037075e000401b815d00220054003838f082200e426a833b23d621b416d82290985) (ReplayFast.packedGroup 6 0x4565f38be301ba2faa07bc0e5054203744e940f3810605cca3194f51ff20bca014c017005103a6023808302e653d43c882f281cb0fac07440a981ee0b740c14029830200040be802901ca0b740548115000200a40be818101e617fc487846b031244fa054c0f30152060e3ac91fb027103960c0800102fa00a40c180e5022b0414285936e81cb00a40be81810306000407985ff0106243c23580e5090611ec13e818705e644fc206811483131cec1f5935313a504567fc83d5001e064400093bf07d6249406287a7022a00c20c3c46b2745060e00080f301ee02a632e8685060a22ac0828761119a234c8b5879508d64cbc2d080a9010e183207bc5430eb2152c2ff808310aa52c4487868d050a11ec32a8183013203dc3c4850483070afc3e18063011e14120c0c001005205fe0798001019f033c89f417d805204b6000803305622f4c7ca869b07d604b20b9c75b0002267442a92c8819f0fac4d54029882a00a2061cfd10432277a059c481122a030a056c76702f900a600080b321b203cc014803513960c1445585d3094612fc3b0860d119a1b943874029800202cc86c80f300521cec05680c3060a22ac9b783ed01931ba4a2c40c38902557c04185fd03a616440a481590e621cd4243806305b60454179833726f902b6240955f00021d6406483051156030c2e984bf0a02142426380a9015a44cc30684d309ae1e9c0a385eb01d610dc48040c381921d64240955f21b200042c8814913be1cc439a856d1082051c0b8806305d202b420680c3067903263ac84812abe020c2fe81d30b2205240ac81670e621cd42438063022a0b6c067937d065e0bca059c017000200cc15880b30192174c30888aa82d70faca1640c98bfa02ce0598033056244b47ca40b38ada15ac0b940298bf2000401480510d0a0c1445580b508d612f4242847d10f61ebc16d82bf05e602cc1b5860d0dca22dc93b40b580a24544230872d0e621cd42b6856b02d602d4adb4029805217e400090d909023f444ef932f121e0852014c17f000200cc15f82c505ca00a40c082b10eb6529492183ad060a22ac064936e83030ac43ea85f922a22cdc39687350ada3242014c033058a0afc00085f9093e366432a80290a86127c3ac89830ece1a8c42a916905ce470a014c2b1005212743ea8b3682ff000425a854b22a2118439687310e6a15b42b58173284205ac34285c882e7000401982b100c62f4c34d95f482db0a048494165859219d409e415d8b121b6a0abc569040213649ba92f9228e07fc2dc926f0ee2144a097c0f7025d04d695486dd061a00c208cca5f0bca179c5ef408d82fe000404681f5026a17842ed811926c904d61f3817f026a023400081f5260243640bb87470ec22354445803502ee0ef4933826f017504d60008453011b02340998001260205fc09a85d302ae127c1ba415780024c049b291fb0bae16d40bb413582fe02342b0813380021232091c0a52bbd0236000808c823343640bb410d88323c12046c73b092629cc374808c80df01bc70e408d8e8602346e741098bf61a5a05cc4d91f5a48b4aaf8535020e1c343718525084a1b7c32f80b881f3152c2408d990bf24544230869708ce08b428140e997ce175c5fb409b95063292019c00100661ee4000809b006603a41f58bf10c2a302a074c033021203e404d873907d603a457f8bf1018a307c4518bff0ab63dd4442862127422efa084c03301f20fac53380e9183e259c03c40e987d61ce445388ed1076306c374808d2639026e00083eb01d2047c04d80330e72042460587f514ce28643108fc10a72306a084c20914cd03a61f580330136259c07c80e914cd03e60198bac813700cc1f580f907d600cc57f8bad01361ce41538bff0ec61f644ce80470276097c1108fcb013a2efc2068b5481f3302c3fa898102ca306a074c6f50ace26742d5849902b2017a04dca67006700040198739013603a41f58bcd17962f442ed9047246903a60bf803314ba490c019817f14ba267409d809b07d62f245e685e106e5026e019894f14ba05fc04180e90eb2026a074c3eb17b22f445ea80dd8dd203a4046c4452bd901be1d08bd280670004037803302fe1ce41f580dd01f2042404685db17e604343ac8af904de229c44388b517ee14e40d8805b1f821b8c1df8621086e10bc21a90f8821b176c39c8bfb114e05cc5fb408d8af61d7c1f583b30e722bf45f78c0d021a1d64606869b010625744b083b30e72229c461935317a6209c44e88b51f7211ac0c1855b1ede0dec608863b011a167c31b86330df20b2c94381190fd209ac812408d85321824a62854103da023208cc2f3275e0f5a086cc1511863ee442b889317de25742bd869b26a645e4235891503060ccc4fb855b1ee6182c7b781ed053202361c6808c8213042432185db17b504264d28bde81f30374079913e81bb05fc019806f0106011c3e488d728f203e4084817f00de00cc4ce813b008e097c06e85f707d61ce40ab83b912be0434321816d17ba07dc38b8bb8821b01d45ef410982fe01bc921873910ae224c45388b5006603741f5895f026a04ca06ec06f07d60574019817f0106011c3e488d728f2037407cc6f5143203e424c879d047a045a06ec04704be2f7c0b2813280ef08f4018406f800200cc1f5812314e2190c32e88ab00de50b40b2830480df)) (q (ReplayFast.packedGroup 6 0x3f65e983a50ae103ee34d801919b2340429c875101bf1cec4638bd311ee222c1d0844b0d023dbc2ce9190817b003c0178001004f005c28b80190256009a058c5171a3d023e1fe931c80c718b4a2c402f801e006401781b3000e4afc34d801900021cec45e8bd30f2a018c389836f08962dc4006948680ef304c97e8be880c7040429c94d4804f1cec45e8857112a217493b8026806b45dc5c1402f803200ba013cd1f26d23092007c00f004e00d43ac8083027200a41628098806b009c00c800f0062059c0568399057e0b6c079820f006a4542018c5fb2ada16642b6856b090a018c07d88e4801f0064013807702ce003c014c079073202b2007c019004e01dc0b3813b010602b416d8029004e006403b8167015a0b6c1cc8159006217ec39d808f024e22f487d8379112a53c4007952b06aa4544157846b05621dd2047c01901bd01de2fd859908d600be00080248053000405882f2804f01dc0b38159004e00040178027003217f401480b30e7601dc04788bd0f2a0564041872700c60b6c17980bd08d60cb4928859081df17f420680ee8063039437a84990061023e0ac81670002023c017c02f1305023e0ac81670e4e018c3d3826280ef00a401385fd010607840f28191032a1f2446b9649051a0444047847d090a018c03b40fb85b600d6181803481e70afc13140bd80020bcc1b593bf19da031498a805b1b1900a60148001003217f404181d31fa2120486c813b02ce02f4058c2b101e9008e8a3926f00464be44468255067100a6013801900520004058816702b2105c3ac8001085e4b8c16d8982817b15ac3b382db05e653c487d81130b7502c604185fd000207940f088d7049602c414640298032009c00080bd0276037c39d88c7111622f43ca88a7004a11ac07a802901ca1bd424c811680530724079802881eb1cec45e889522f2013c61240f38e761aac15b8c3318262f5c6128c2f02a6484a06fc001122a03762358024817b020c2fe800103ca07843e488d7212a02c6088802508d6023e2ca84630989009639d802526a62e5a013c415004d00d616d925129e2037c322402997162dc40808b9b02061a02013c1810562058c2fe80fc804b1cec9fc93531849006600c803500021a1200cc029006a006401380010592009405880bd2be6023c2eb95cf10e605e44ce408f9262006401382c9011e024c51c85ff1c6d02f6028803321b2014455f80328163000401a89c9016257cc2f080350002272405895f30c86253c05e95cf29261c7c07d8570817b1d1c3b088cd22d611acaaf40b1806a27240148019004e0b2405880332ad2233406e85db017903763b08747017b4364ae740b19f7e058cae780b10ba6176c2cc893312c611ac9fc40b19f7e181cae7405f8e76407a027c73b27c100d600080350052013c05880bd01ba1974400873b07d60fbc52580f30ba60414438936f01ea231c53187d70ab2017c2358581022b152c280932f098e025c7b98acf0441017e39d805e820b19740198a5d05624f1a06ec6c123f205c401582c9030d02f601a83eb07de29843a3913f020a00d402780b107d60fbc5308747227e174c39d8857112602f401980c3090206f44ef40bd856245e445540b1806a013c05880bd01e6174c438936f060a037445540f5a2e61834a4e830481e7142c34a936e817b0fac1f7810501e502c601a804f0e7602d4235805fa6a622aa027c03500be0a2c01480b10eb60fac538804f0cba046407a404f87d60fbc52588010ace43640198a5d009e027405e813d027612144c6405f87d600d402f81190b5e22aa02fc0b125c25294235847d090a056c9df805f0c1903ce3038a60816300d41f583ef02d602c45304035800200a401a804b02aa04542da807d833217d403e804704fa03cc16e80eb0c9e126c28d411582aa00a401a804b01ca06641f58047133a17dc3e488d7027603a4165811502421d7c4af899b0e2e55a4187889d0df2163424586e30dca49f436e80c482430dcc2d78120822b0fac08a815d0bc2257c4cd80dd1829057628583732941055601a80f781ca03b60cc875b133a17dc0aa815f0062089424c85cc81cb0e6414a404ba1b2159c2f88fbf03321d6c019804b027900d6000803481631d1c0c440798eb203b2029c54b0bfe13e201ac08307d600d43ac80b100f204e406286f3013100d61f58083006a014c01480b10bfe152c07b80e513a60a8434d81531122059493b41538dd222d40a9941716a503de014854b0bfe0fac0b988cd11a6224442d879501ee0574062922f02cb11ac27c415d8a9617fc27c846b0d5a059434c84d901c605743474165a4ee4a7460040f787d60484a508b510b6e533a058c17f006b00a407b80530bfa074c01a8481010622040a48fd102ce0b6c39894f10c8a065409690fb01620bcc14f937d0dba0d9c06c412d81ae15345c240f7a8f6014e0008053025a014c0c78029050217fc04181e502be03dc3ac86f70b52059404c40f7832e0fac07b41978e2a05ca0c7c00102fd014e000805283131c543b040538052014c0198181a842121405685fd01060b6c0c482f280a717f4029802905920a7c151802f00560ac40c08add0dc214b427087d5122906260b18fbd03ca29dca784187a1b200ca0c1cfad01890606a39860c82fb1cd443f417387d64cd2014c4150051054e44e88ed02a5) (q (ReplayFast.packedGroup 6 0xb5c7da8408806b000c0008019010a00640008003007a4dbc3a68035001d01ce00c8003001e02440008085007a1a6c0a08243068a503403d80250dca01cc2d28a5c80e7000c00081f300e611ac05a880080f700640008003010a003c0488345281a150c01e8141010e024c06b80d50ab6000440081ef0bf21db43db807b0c4211ac305947724ed024e06a828301e10246000936f010a00f43a88035806a503431a936f0e7603241214035800215a401e86d10a2d003e00c8001000600d40488093107a02f400780a30049003e00c8001000600f4206800f0486001c34d873b114e145c03a8bd3116a11ac52e82b70172442404a940c817b00049b780638e76018c12140938006031c00c8001010a001c20786590521024600c8001000602440128093014700f41219389002e003a048c093012200640008003028200d441e8007007a1a6c39d82430a2e01d45e9876314ba1f641ae940d012a44242c082b72bee003c20a8800812b001c2ac873b114e22d444388c31f72215c42e807514ba145c23a846f08d61a6c5e9858501fa19644bc897514de1054288863b04e604fc00786290c4a46441598968812700640008003006a031c0428141000e20f42ab8001007a1d4434d873b0486145c70e80fd114e0a44237847507120e2c4bc897514de221c45a81bf0b4e18ec8c8862f0c5625a2048c019000600040a0803d26de1d2c39d82430dd236c2042cbf907d22b0201ac035003200040018243107a021486c8a5d0a721d6c39d91d711ee1b8c22583c11f81021639d806326dd00d600c80010006090c39d8035072e018c9b78759085e10341ec80a124124e8492282591f6a0b5a031c8c3114e3d8c45a8037007b2b841f48c24806b00640008003048615ec41e873b0282215c46188a71126226c4438035184a2fe4537851722f21774139846b008a464491f926708ee14d452e940d244e060a01ac73b1186205c1f491371582244c570869b0a2e1d4406f853900c500969b680c4801f295c1f48b56800f53245584003800e000c00c8a2300021cec517800f1372009415389f9008e21cc4ce825f125e04ec0fb4025944600044bd89eb0ea200944eb855700dd00963a8800112f647ac4fc855b00dd001e00c8003145e000c00c8a230d3600044bd800f1372001c023899d28f204ec24b84152aed003e0498091081a0e5caf884092aee0434519400793d61d4434d873b06fe001c4fc91eb13ae2d7405840078ea200f2001c007006a0e5c00185432742051c32a813101d5000e000800f000e00d4041807d081a006400180dd00a5000e04280e9004a1cec23881b316e2000c67940859a5a347c6948be916f61a6c3749417056e487201ac007001e000400c85ff01461d642d485b527f600d405480d9012a03a40428471017a3372074d2bf0109025668f80bd1a0100d6041800101f60254029803500f1025604a80d9984a576c28b40958e7622f404a889516e212bc67440cb856e04da051c00f000e17fc000801900fa028c065890f08d60212065c0cb08e20212065c73b19de33cc66e8ce917ae32ac36685570d360dfc8ef94e481471cec6968d1f1a52544436686e91b9d01f6439807c812b11c401240858e764d4c612873b1f2a215c1d2889310ba2b32027c8b3282d00d623d84830f4d009e44187088037006c0a38544801b1ba48eb4007804e001c00781ab000200641d980350b3603944ce80470bee03b409d825f11ae03a4165801701a6013c07d808501ea003460982b71715003634d847508de11ac000873b01ea003415b9389056625e41f88975018a2c14408922d1c721e140f68c06801b215c44f88c70fae2bbc0068221031a4c4c05186c2810b536407a404f800230bc4ce813b2996013a01ac00f000e009c0008019006a021404a8c131ae234ec2ab80bd8ea201be34d806e812b000405e81ab012a0c6400080190e760ecc45e8795082a032c4bc83f112ea01dc5fc8b05102618ec989882d0a6e14f4317902481971cec45e87951142231c43087d70d362f4c00c83a5056a45dc598826f1c72088404b8f8122ee27a44f2847508de11acafb81eb01961e1c91688431aa21b9497d4095803230946a5812b0aae22fc20a8b42810b13a4000801917d227444ea8d011a3e018e34d875117a6011415a83a11c3a157404a40418ea21ba403140358002003c0038027017a11ac00c80fb006a304c6b88d3b17161a6c2ab875106de0adc0da9179012e223c4488f63151a22d46608037072e35e400d814701b100d600c8001001e001c01380bd01f606ac23a846f0002006439d83b3118e215c4308893008245e401a897907e225d45ab807717f2203c15985570ea20a443c0811d1c3900d615b83a50069010639d88bd0ff211d4237846b010a309450e8d4b02562e5ca6c8557052222fc1b78f55028a2d0c194840f012e332419182f71b0e1e1c91687a90a0e358402084c7284503ee0008be916f6347c15b8c0e817b00646948d891aa608fc34d8751017902c62ab80b0817b155c00c8c2f0e7602c61d18290811f1d2c37488bd0a52373a01bc6e9011d00be8139276804f000400780270002003c00c80b1005e267409d80010e76145ca6c81ae805f006428b873b29b204ac2bf4007801e00bc00c80bd257e0004aed81b3002e1a6c00c800701f611c466e80370aae) (ReplayFast.packedGroup 6 0xc621406b80d630ba014c02916cd02a62fe8090814f156c09b408ba45a15a48b3808b25f1028e2fd86908143017c5da409980061f6a04ac30b082d024e1428090805300a464a401980323202011c5f91396008a048c001004d023e001849281170134094822702e1021e39d8f7280ff000c03f40858aaa183a03fcc5b07c200045ef407d84f601ee32585a306ce1dea024c04903b200040b84077935601da03cc73b118501d6001800126c901c63c9833907bd01be9908c2e80db1324255406580060004539406380064d9202fcb17029e319202dc0031759015e001817726822fe2020c58f2a6900ee29a9138805b2374016402f80060232013c003285500860018a728033329c00c846b192a1cec9a98c9c803300bc58b8c9509b226a40578b670052103c6218413176a0dfc00c835d02ae327402e8c7518ca155c02f4019805e2c5c8aa8c8b245a02ac6548021004e0062017c03b1916329c0178ca900020d7402d8bb518ea15542b48c65029e0102017c03b19160084013914700ae18842358c95193a00bc9a7405b993a329c02b846b0a2e325202bd2f9228e095431081e709b226a42688fad245a14d408380eb193a497c65480010dfa2ed436f82f50616450462140278ad215bc6328c750c5a1754384802711e611ac44588791f5900ee108834100ae1cc48a3803b1929015e02b80e280770844653873b068232a40109173298200ea025c72501b500ce2388c948063367c1678d9a80530adc0008bb4804b1c34a3386ca80431ba464e401b8bf2277a007c54b130d001e34389c70c31000e00080070006259c1f58a10800f00040078017000d003e00d80070006019401093730f66018c0078071004a4c8c2ff806f129610543a88029010e229c45e88cd11424cac6bf80c1244d00a62ff808306ee0a1403f81e513265802012c0030f6601bc9b9808e801f000c00d8021001e00a4991400f8042000c00d80070f6601943b28415006201bc0b380ad057e00cc60e8a93001d008600187b3004a019400180210096018a010c0030041012e0018007009601bc3a8807100da1d843dc88d311aa14e43ca888b00b6112c341406d8006338c60e8539253601b2038d4991a2d012e2bb85d51a2d0096003841500ca006c00380030f66018c010802500ea1ee4038804a80eb4dcc6718b3f1aba14e413784fe804b219401280ee80cb006c003800300ea17fc3d9806300de243c23584810152105499180652932148c2eb933080cb307459f8d17029e155c2c388591ec64c74206806480eb001c20a80070036000c05987b300c601bc0108751019e307459f8d172536053c13785d50a6a45dc42f886310b622843ec888726b2499c04b8d5d0a0a131c26c92271afd01be41d8d7a80c7212c6a14021a93635ba00dc0030f31001e003801b0042018a00dc06f00c6020c00385ff0036000c425874700ea0144140949903ca175c06840758036000c3dc80330562000c00d88491f8e211c39c8b2480df018c003801b0006212c03780538106014a037c46b090252642eb810a80c7006c0018a668047152c2fc8d9901f2093c0118670809f111c493401b800e000c00d8c1d26f6008607280210b6a01f200dc003000e006c60e8b9126f60a042ff808303ca057c02786f700f202641cc82c8809f000c6a18d7b0ea236040018d830dd2013c20780648037001c0019373183a2e446a18b3f26f617fc0318d170aae35ec6c0808f1b061d644a58d5d28ca1b8c3bb87790c4210bc00d40638006001c60e937b26e6360401480631b0500a62ff807902fa00a2031c08f1af5011e2ea8623007901062ea8570803715046624007800e0104001949a800f006c03180410006299c7e3800701ca066408d80470bee267407687170bc20c3c7be891901a638da00dc0630082000c7e38003108e299c31383eb17e20dbc2ed876111a61e5402d87b90036524ca4c40638082000ca5687432926001c1f58c1b183e2fc47b28c168083000c6b78003183a010439f80031b0201bc031804701ca17dc4ce871704be03b41dc813b04a101be0018d830e7e35ec9c586e900c617dca2c823b1b9d018e001937a808301040018d81000630749b98d431722282c5078d7b00c6345c2ab85d50ea20dbc45380b10522476c45a8151028a016c23c4063a6e6000c60e8b9100060dbc9bd88a7116a006c02d8ce2803717f40418481110213e41cc801a8083000c9b98d811a86000c6c180411af5012e1f58bfe807b15649f7901b1ee611aca3340078006299c0259498800700040018685000d00de0f78c06806b07bcac44025873203ca011c0d709a6151c0454019804a006401140258556006697c81ff197d003e45a88ed006d001e00780070d2a000c000936f003200040018062800f00640008003006a001c121803d00de0094372873b277e376c03a91d708d6131c7e98a5c80df00640008003010a00f401a8007001e01ec04387510aae1cec28b807500de11ac52e8a6f265e064c053880080f700640008003007a090c0428035000e1cec9b786e900e6503428b800d00ea11ac29a8fad14b901ce3a6863528b100d60078035106a11ac0018001093e4dbc2f68019048600f434d874b0dd249dc4478f63104a4c749a792810b1a106431085be806b003c0018073072e00d43ac8543085e103492283d90142)))) (q (q (ReplayFast.packedGroup 6 0x6e046801b005d00867b1804a80371ce4048828100a201d400d8047013e11c444a86ad10ae1c8c42e89c30085006ea5980908027000ca004007800e195c038400f800e022a005c091090217f42c8855503a604ec0b4800f01ba002c02c808b00064364010801b002600fc01b8c430eaa32f201fcb170eaa2cc201bc1ef07c231d4645862304de035200dc08b00822c145e28bb517f200dc01f40138016003c0e9816900060084a7b81d302d2120406985fd0b2215541bf8e1d00c9003e00784811015003e00d800f009a17e406e80010185002e207805300261034005401380b24364029808b0902016c0e480910bfa074c0b38591081a155400984c70c1221dc0b49373118d016e046803a80a700ec02c84810152036c0a4840d00b6014ca09937c80b7016424080a90b221cb404887310292036c206855502ce056439d808b1bba004c09a84c700a63dcc052862108661dea02cc0a91395014e24090d9010204b2023c001013100ae37380c4803b17ec44086a70056007440280c90246029407680ea8077000406940398baa015a019c3bb28dd0096087828c8043023402d4011806600040128c1d004a000406c8025002201d4010800700024c7c3ab803327f601940008c1d0d361d645da89750d8e1d04047854b2ad222f47b78517116a1fe41c38383070a11ac23a846f0c7603a45e285090fee103404b82ff0d9e2d5a019c0750eb21d5c00080570bae2aa2012c3eb00ca01d401087590eae009464a85170f9a11ac048805318a5009603a8021000e1d5c9fd806500221d043958001004a47ec2a580910bfe2014098816d01ce00ca012c37d004a01f4069402581e6338a008c759023e0084003875727f60194000931f0e82008c0128bb5183a01aca328b57081a0042012c11f00ca011c012929f1929009608f8065008e03cc003811f0eca026c64086e50072145c03c956918a611ac44d88b5004900e6372912700b100ce05280eb0dba0c0404a4021800200e40198021119a4c7c4534033807600cc030860301e200e4000931f0eb2319400c80650d3e1d5c3ac8c750aae1d04077840f212e310a030c0390eb200ec6328c53192a1d5c3ac8c7500ca1a6c030403b87c203c2019c0f100ca00e43ac87570e824fec01d80331a0231d41be80670d6e1a6c6a1406799ba11c46a1403380761d5c9fd80390eb2019c6328c8b1902314c31180330b06216c44392e5194d019e03280670d3603c43ab93fb0e824a7a033c08b00ce00ec01c8001263e188c67192131b01019e078803b0eae4fec03280390e8201fc67080670d3635ba033c37d0d6e11c46b740478d361a7c6bf403b8eae4fec07880650eb21d0401d8c6506fa387468b403b8eae000402b87410eb2000498f803900ca03c43ab93fb007602b4078403b8d36019c045846b008e032c31188bf01e62c5c057926d098e00ea079c37d1c39032e645880310c2161420a95ca808f011c6458b8b06fa032a078c06500024c7c3ab804117f22fa40478c1d0bd22f5c0788b57271203140798047180d03ce395872d24de1dc48a340f180ca1d5c0008bf9183a1d645da8741081a03c2033c06724c500460088bc481e32f141c185571c39006600c8ca281df31d458b8557117d00e601c8757000201dc3ac816e80731d5c00080770eb203bc1f0803881df1d5c00080770eb24eca076c30915b9039e0738122807300e463a40b381663fea074c0b30f1901c632a807081cb1ba4032408b8002022a071d4950e21037e39e876281b702a44ef40b997ae2c1404e8b568167000c05c80b307d600044a340b987ce02ce05983e1000225e2059c003134d008691a8020811b000405c8001011e000c046809101ae036c05986430a72018c7df8057151616b404540db8006023400080dd01b6018a06ed47b0121036e3a280d70bc2062206bc0010081035610d886f1435034e02d80ad183900de01b8bc481a353040a68d56819f12a446d40c9850a153c08440c7812e0d32060c621059902f621394428177000c05d40b98006259205ac003091902ce0018ba28163000ca0d40ad80064cb2049c00302650176485805c8117000c33d407d8d3611c40a1407b88d62632025c41f0095016634f91f2809315a48b3922d0636089c97c4041800607d2011c001011d002e86c80228013000c0008bbd07c230e2003c007016210a2003d1f50c960024003828304464b6c30d872d00f604bc03e40078c960024ace800b0082052c02c872d000d010600480010c96567402491f504060104396861725b6022c34695830f7610c43be80ad014a03fc27d92c905e5022e00481db0121010600480010c9656742d4807b0b46076c3e281750082061404587028017192c00485432742002c0bd92b7000205d2005c2050fa2192c9d0854323ea0a0428e88748013000c8fa864b016600243bd877d21d21cb4371861725b6131c8c282490126029407f80b50d16047c26082f303c2002c1588ae509e62b6a05ac64b0d1a02c62ff80908013024c12691f50c9602d400483670ee614b40588438816b024481985a30e5a4b6c8c2864b010641fc34581e0816747d408780ad11d209343c883590166168c396840f27221922059c24d23ea192c3b9852d01634bac09c8286815b043c325877b0efa1cb41ad86170a5a47d432584ef00124f7496d40ab879a) (q (ReplayFast.packedGroup 6 0x94018405b800203ac07880b700b6014406a80db0ab64dcc000808f0422009c45e86210f2a3dcc01d80650a2e13ac7ae405b81d61cfc1f080d900c2016c1b781178052108a088c36f28064d6202cc26f00b102a6457846b015103c6000809a81df000c03840eb8002103404dc0af0006026a045c11b28aa022a070d1af00c902de20780b68093000c02440cd8002029205fc72501c102de001804507c200ec0148c0f00c902061f080ef0d290116205801d00a24c7c0138621016e194406780410102000c02280ac816f007498f80270c420294044c0671aaa23b4037408782520bac066817a810b019c043948b004d00762f7856702221642003c00701aa1cec047805101e20dbc461956910ae3ee445a889300ca51441478517181e519447b863b00820294235846d08e613ac15986eb0a76003c8a880890109001e00e800b000d007639d80b6800f01441f980150022003c040805107e60054007873b0ec6208400e86211ee6131c08b86e3000e1504912804c800f195432b80f3000e03ac26780ad250602fc00d41178e765194047401d87e6005439d801d011d043e07e914281ef0134013862101ed03260648621019e00b433e40b381660102065c0410c46015a059c10f011d021e21080ac8103156403a404580ca1d4c000808f06de03c401d93730d36387428b8c0f010e0ed4a328387070a1144022851904ea099437680b280f7480c0484049810201249b380d880d7155c2c34069822e516201ac04b006a01c2024c0cb0dce0202017c8c90121009e0628051005e023c3b188c310563d8c013956b04be000c04880ad00f601a40334027805e012412f917b004d012620c808f018a01441b78049017201343b183250fb20bd410e800303ce0fd405680af08421024033872f0ef50126047802f018a0144024801d914e209c00e89ad0a6a1a4c346825f2ad61064048877b0bf6004200ec0f30dc61ddc032801100d60074048404980ce230c7b180e5009102de4618f63014602da08bc06701ca023a051c06700f7023c93f806480d31a4c0518535002247bc4d6402f80460104026802f018a09bc0348051114e209cab5800300161064056842100ce00443bd4069809a0104062805127fe0352017c02f018a0144026804104de229c41388b5011e55ac20c8003015a1084033800b002201a43bf406f942602da017c0c5009a010413787630fb222f442681e701aa02e4110807b00820314028804d005e01bc07e8119098e0482037c04100ee521c037407b81aa0134020807b01b6188c07b802280f70134020826f018a1d8c3ec80b9044204ec06a8051114e22f4426888700f6045c090c4f500dd045e026804104de03143b187d90172088406a860501ee01ba03dc04d00f61814ab185d322b101ee03d84f6818b0134206803d015e023c06280d51186205c09081270082279c09681170246079c0454123881a048c0574121807a023c06280d5009a103405788c31f72188407b8041001e19440f78a1b01b5045e07e803f00ed031601e812b0ec6208402688a7110e0104090812d025e03143109563001601da062c1210ec62084047812d117a228408e84c7022e03149138064825f03f4067808a825b1034057804d03de047a095c03d081a02bc0268127801e07bc091c7631042047a090c40d015e1d8c41081e7023f20dc05b408b8c32022a08ec61b0115046e30e808a8233187c045411789b2022a089c1fb01150436330808a81fb15bc04540078ca2001a039c73d00e503de1378380815302a42c8403d807a023a024c00326ce02b201ec06701ca1034057806726e6229c476810c801b14e4006401581fa023c020803d118e0054430888b01160d7402480db00ee0294931846b1f5a0bf429a87310316475a01ec00b263d0056032803b001602942ac80af10ae224c463888b11863ee4047804101e645e493b82b9056611ac2378113007a44242c08a65009a03dc00a80ac807b02bc00580a5114e22d44618fb901e200f43128f5d0c7614d429e850101125182089c0a50ab2010406d807715450126024811180ca11ac28b803a81fb03f4047801b0dca019207ec31901fa006c72a803a821f14e406a410d817a02de00180ac804b2eec000804d017209bc05b802528d638c2085c39f00c504260f3940e820f00040264105809a040e1f080ba818709bc061410180260142067c65b0115007e04184c521da033c00f93e881370f84038401b8006026c1f080010189004e00d80128033006c00c40558036015205cc01b017103fe00d95128143006c05040d180360342014c01b005102ae00d80aa80d7006c035405f8036017a037c01b00dd03f600d950a81f7006c32c40f98036040207ac01b1e8903ce00d897a81e3006c4ba40ef803626a2076c01b145d03a600d8d5281cf006c63a40dd803634ea06dc01b17f1036600d8c5281ab006c5eb40d380363372065c01b19dd032600d8b388187006c57740af80362f12056c01b1769029600d8be88137006c651409580362e2a046c01b1aed020600d8cf280ff006c6ab407d803632aa03cc01b19a101c600d8c4280cf006c619406180362d9a02dc01b194d016600d8b1a80a7006c5c1405180362d5a026c01b1609012e00d8b168057006c619802b011d00fe2b4808a8037006c01d40378c2e022a017d2b70115) (ReplayFast.packedGroup 6 0x230c40d88210041007e000803c803703d401a40198e76215c40485fb2ada164409d846b017e0e9a00bc015000e0074068803b0e760212006c007003a015a005c00b000d00160028065000e007406980dd01d2003403f4015800e002c0024013807e005a008c0950c5a014a007c0090a7201f2003c023002a001c39f839f001e006c008840d0ec60f8440680370155004600d8011001e0054003873f073e004c363800307c2040c05a810100be215c1b78423101203640558019016e039403980568037001c00d800307c200a200dc0070e7e004420688a711da00e400180f501ca0382008c00f002a001c39f839f00261b1c002800307c2040c02f80190ab2215c3b1857110ba1f642e9954108d60044014840d022a01c453280b080230054003873f00060f8442b880900be02ac20680130d8e000c002800707c2006400a805f001e0e7c081873f10ae2174aa0846b0ab215c42e987630fb202dc08a8054801f042c003c0cd002a041c000873d002a031401386210036007c00380af008a036c2ab800f1aaa005439e80c5000e02bc02280db0aae004407d8051004e18840798013104e219cab58003014200cc03b865508821f8a00fcd5511da010a00dc73d002a009c310801301121cf400a80270c4203140088007015e011406d801b008201dc6d7401b81e6110409c8090802700540098001263e231c4308025014a031400380af008a036c2ab8091003615c42c385d300ee11ac00f401b8026006c00a8001004a0134052931f018a001c057804501b6155c028836f004e188400180a1001e0ed434e803a801f000413780410426531400740258002018c009801500024c7c01285570ab2003c015810300ae02c4084812e805700540008036804b0054000803700020054081801300024c7c00a876307c202443ec802b004a00bc058802d2bee03ba017c40d016d00ae00080570026000498f88c710c2161c2b885d307c202440029177005602c400794b104be07dc077402b802a004c000931f118e21848bb846b0122010400fc0050a961034a58801f0d19004e03a8015002600bc0838075002600bc00d873d009200040154049809200040334049914e23b49b380ef0ec6208445388ed083e12ac6e7876f098e1c84310953103ce07bc08e402f803600e4373802e80730e7c05a402f8e7a229c476803901c1004e00a8001020a01d439e801b114e23b400980490002005420680b700ea1cf400d803b005e013c033402f816e02d402b873d118e2184017846b0dce1d340398ddb28b2131c310811d03ce049410f404f804e036c310874d00d1004e03a801b0e7a024c37380590026229c476936701dd004e049873d0036103405b88a711da004c4fe800301a1004e00080150e7a229c4768043081a005406f87d90026013c081405981261cf406f809f1042228400d88a711da1b9c20f89fd283201b43b787210e9a131c310953103ce046407e804b8002015a00ac0030029011ea728064802b00541f08065008e303c01d4047882a00a200ac015081e0004057401588261054056808f263e229c4768051002a016c04980e5017900561f98047016a005400240478eca028a021c067263e009c310806e8073000c07a4037829e040a018c059001100be0a7806a805b024400880cf01fa04bc887913a804b17d481985b521ee1b8c8ec80ec802f021c0454005800a221cab4803a800b00040178005003a024402b8017008e008c39f88c710ee00b429c800509fe413412f81e7004a058c0184025802e0004012873f118e21dc016958b020500c6a1080c7046100be01680170046011c29c8005003a000401280db0c461a04137805d009900b600b8047000a008c01283f3007e00b42638037023618840868031110e4b942e9802e8063001401f802d098e046c0f38001004a2064549811e805b001400b80470046000401f93730151001600080990062000498f885710ba0014031803902760f8401640398ab2010c01d402d8122000400b8023004a0fcc98f88c71116001401685f70006020c00895eb2c1a097c0608380805b000c33980cb00aa4b92002c00100c600140188001002e00b41378102805b000400b931f005a079c01194870baa04bc02b402d804a00c400b8091000a008c29c8001263e19cc3b187d91186205cac488370072521c1c084b3005a1884087804a8073106400080170ce64c7c463888b117a1e54008802304de112406480e2800b005c0118001263e231c44580050c42033c972803900e90016000806300620f840018061002e008c29c8031000200941f98673263e230c40b88bd0f2a2134008805501ce521c148813b000a025c89884c7023a079cac484190892038a030c02501220fcc00880fd025e450c08982cc8063009400b8001263e00c402ec415000f001c01d401781ae005c012805b8076003c001800102020194003837f01020adc0538056800f0004003401780024dcc01d80d7001e000c0128415018a0dfc00b806500ba19ac02b40258002016c0078041004603c400080eb081e009445e87f9118e1f5c01880470026040c04e8110804b03c420780eb00021cfc012804c80b7016c00080b300c20132059c05b00c200040814061881e03c202dc00300b500c6000808f01ee0352012c6730422000439f8051011e02e4059836f04de))) (q (ReplayFast.packedGroup 3 0x54206873b0ec6208400d80048013001c001827901210016005803b0e76001400788a7110e002400880030002023c3ed801706de05849da40118046002c003801d012a03e400880c30d010026002800f000e00fc01d8007000602440008101002e0adc00c400580120014011803b0e76230c7b18013008e0232009c007007e01ec003803f22a211f4235916900461034005803b0042004a004c00500761034003803f00124544235851700c9003e003803f00f5001620680070046002c01d873b003a19cc002807901fe003c7e0841500610016339802300761cec4618f6300160cac0024023802a024a010c73b0ec6) (q (ReplayFast.packedGroup 1 0x32001c0010046001c2108009001600ec39d8003020202ec04c8445022d001e002802300761cec003801d26fe012a004c015003e000c01d800907c2) (ReplayFast.packedGroup 0 0x8c00280070002000c207803b0e76231404d40078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37705 : (runProg 6 (evenMask 217) (s37705,get4 s37705 0) p37705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h61 h64 h84 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s37705 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z635,(R Z4666 u124 124),Z635,Z635⟩,⟨(R u94 Z1475 94),(R Z5392 u115 115),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2291 u124 124),Z6893,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3756,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z797,(R Z4808 u115 115),Z797,Z797⟩,⟨(R u100 Z1749 100),(R Z5486 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7169,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3988,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1053,(R Z4947 u115 115),Z1053,Z1053⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5759 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2873 u115 115) u120 120),Z7470,(R (R Z2873 u115 115) u120 120),(R (R Z2873 u115 115) u120 120)⟩⟩,⟨⟨Z500,Z4312,Z500,Z500⟩,⟨(R u57 Z1244 57),(R Z5280 u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,(R (R (R Z5860 u114 114) u120 120) u124 124),Z2151,Z2151⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R Z4703 u115 115) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1560 32),(R Z5408 u115 115),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2401,Z6920,Z2401,Z2401⟩⟩,⟨⟨Z269,Z3801,Z269,Z269⟩,⟨(R u65 Z845 65),Z4858,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1846 100),(R Z5503 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2521 57),Z7261,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4082,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,Z5013,Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5782 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z7639,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z540,(R Z4358 u120 120),Z540,Z540⟩,⟨(R u28 Z1290 28),Z5313,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2195,Z6313,Z2195,Z2195⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z720 7),(R Z4745 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u96 96),(R Z5428 u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2425,Z7004,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z308 7),Z3837,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z892 84),(R Z4874 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5570 u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2636 u52 52),Z7323,(R Z2636 u52 52),(R Z2636 u52 52)⟩⟩,⟨⟨Z446,(R Z4248 u124 124),Z446,Z446⟩,⟨(R u7 Z1132 7),(R (R Z5048 u115 115) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u36 36),(R (R Z5804 u114 114) u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,Z7779,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z560 28),(R Z4548 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1352,(R Z5335 u115 115),Z1352,Z1352⟩,⟨Z2233,Z6744,Z2233,Z2233⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z759,Z4790,Z759,Z759⟩,⟨(R u65 Z1698 65),Z5469,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z7098,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z328 71),Z3876,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z997 84),(R (R Z4896 u115 115) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1919,(R Z5736 u124 124),Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),Z7419,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z478,Z4287,Z478,Z478⟩,⟨(R u71 Z1171 71),(R Z5216 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R (R Z5830 u115 115) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R Z596 u92 92),(R Z4604 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5376 u114 114),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2254,Z6848,Z2254,Z2254⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z647,(R (R Z4684 u114 114) u120 120),Z647,Z647⟩,⟨(R Z1499 u125 125),Z5396,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6897,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z806,Z4812,Z806,Z806⟩,⟨(R Z1763 u114 114),(R Z5491 u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2489,Z7184,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z365 71),Z4014,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1062,Z4952,Z1062,Z1062⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5766 u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2877 u115 115),Z7487,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z517,Z4331,Z517,Z517⟩,⟨(R u57 Z1253 57),(R Z5290 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2162 u46 46),(R (R (R Z5866 u115 115) u120 120) u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 Z684 94),(R Z4716 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1579,(R Z5412 u120 120),Z1579,Z1579⟩,⟨Z2405,Z6928,Z2405,Z2405⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨(R u65 Z853 65),(R Z4862 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5508 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7267,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4100 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5017,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R (R Z5786 u120 120) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7674,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z545,(R Z4364 u124 124),Z545,Z545⟩,⟨(R u94 Z1319 94),Z5319,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2207,Z6705,Z2207,Z2207⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z733 71),Z4750,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 Z1614 32),Z5456,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2429,Z7031,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z915 u114 114),(R Z4881 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1879,(R (R Z5579 u115 115) u124 124),Z1879,Z1879⟩,⟨Z2735,Z7349,Z2735,Z2735⟩⟩,⟨⟨Z453,Z4256,Z453,Z453⟩,⟨(R u7 Z1141 7),(R (R Z5054 u120 120) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),(R (R Z5808 u115 115) u120 120),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3022 57),Z7791,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4564,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1379,Z5363,Z1379,Z1379⟩,⟨Z2237,Z6760,Z2237,Z2237⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z771,(R Z4794 u115 115),Z771,Z771⟩,⟨(R u65 Z1704 65),Z5473,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2449,Z7124,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z332 71),Z3880,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4903 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1924,(R (R Z5745 u115 115) u124 124),Z1924,Z1924⟩,⟨Z2830,Z7430,Z2830,Z2830⟩⟩,⟨⟨Z482,(R Z4294 u115 115),Z482,Z482⟩,⟨Z1177,Z5225,Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R (R Z5835 u120 120) u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z602,(R Z4615 u124 124),Z602,Z602⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5380 u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2264 u36 36),Z6857,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3582,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z652,(R (R Z4688 u114 114) u124 124),Z652,Z652⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5400 u120 120),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2332,Z6903,Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z810 u96 96),(R Z4821 u115 115),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1788 u36 36),(R Z5495 u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7203,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4040 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1072,(R Z4960 u114 114),Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R Z5772 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7535,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z522,Z4340,Z522,Z522⟩,⟨(R u121 Z1268 121),(R (R Z5301 u114 114) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5871 u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z700 u110 110),(R Z4730 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1594,(R Z5416 u120 120),Z1594,Z1594⟩,⟨Z2411,Z6941,Z2411,Z2411⟩⟩,⟨⟨Z294,Z3824,Z294,Z294⟩,⟨Z864,(R Z4866 u124 124),Z864,Z864⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5545 u114 114),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2585 u54 54),Z7289,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u65 Z427 65),Z4192,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u94 Z1107 94),(R Z5027 u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2022 71),(R Z5794 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z7701,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,(R Z4403 u115 115),Z551,Z551⟩,⟨(R (R Z1338 u92 92) u122 122),Z5323,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2220,Z6720,Z2220,Z2220⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z742 71),Z4775,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5460,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2433,Z7049,Z2433,Z2433⟩⟩,⟨⟨(R u71 Z319 71),Z3861,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z940 u20 20),(R Z4886 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R (R Z5584 u120 120) u124 124),Z1899,Z1899⟩,⟨(R (R Z2744 u54 54) u61 61),Z7369,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z460,Z4274,Z460,Z460⟩,⟨(R u7 Z1148 7),Z5198,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2074 100),(R Z5812 u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3032 57),Z7839,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z576,(R Z4581 u124 124),Z576,Z576⟩,⟨Z1386,(R Z5368 u115 115),Z1386,Z1386⟩,⟨Z2241,Z6772,Z2241,Z2241⟩,Z3452⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3735,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u32 Z775 32),Z4798,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1729,Z5477,Z1729,Z1729⟩,⟨Z2453,Z7142,Z2453,Z2453⟩⟩,⟨⟨(R u7 Z336 7),Z3884,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4937,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1937,(R Z5751 u120 120),Z1937,Z1937⟩,⟨Z2839,Z7443,Z2839,Z2839⟩⟩,⟨⟨Z487,Z4300,Z487,Z487⟩,⟨(R u32 Z1202 32),(R Z5266 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),(R (R Z5845 u115 115) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3254⟩,⟨⟨Z615,(R Z4628 u114 114),Z615,Z615⟩,⟨(R u28 (R Z1418 u20 20) 28),(R Z5384 u114 114),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2272,Z6884,Z2272,Z2272⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z663,(R (R Z4699 u115 115) u120 120),Z663,Z663⟩,⟨Z1553,(R Z5404 u114 114),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z6909,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z262,Z3783,Z262,Z262⟩,⟨(R u1 Z819 1),Z4825,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1793 100),(R Z5499 u115 115),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2507,Z7227,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z389 1),Z4058,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z5778 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),Z7601,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z529,(R Z4349 u115 115),Z529,Z529⟩,⟨(R u121 Z1276 121),(R Z5308 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6053,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z713 7),Z4737,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u96 96),Z5424,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2415,Z6976,Z2415,Z2415⟩⟩,⟨⟨Z298,Z3829,Z298,Z298⟩,⟨Z883,(R Z4870 u114 114),Z883,Z883⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5552,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2632,Z7300,Z2632,Z2632⟩⟩,⟨⟨Z436,(R Z4236 u115 115),Z436,Z436⟩,⟨(R u94 Z1116 94),(R Z5040 u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2044,(R Z5799 u120 120),Z2044,Z2044⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7727,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z555,(R Z4416 u124 124),Z555,Z555⟩,⟨(R u28 Z1346 28),Z5330,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2226,Z6726,Z2226,Z2226⟩,Z3413⟩⟩,⟨⟨⟨Z87,Z3707,Z87,Z87⟩,⟨(R u71 Z749 71),Z4784,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5465,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z7071,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z324 71),Z3868,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z944 84),(R (R Z4891 u114 114) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1905,(R Z5715 u124 124),Z1905,Z1905⟩,⟨Z2764,Z7392,Z2764,Z2764⟩⟩,⟨⟨Z470,Z4282,Z470,Z470⟩,⟨(R u71 Z1163 71),Z5211,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5818 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3057 121)⟩,⟨⟨Z583,Z4588,Z583,Z583⟩,⟨(R Z1390 u92 92),Z5372,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2246,Z6794,Z2246,Z2246⟩,Z3458⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3741,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z785,Z4804,Z785,Z785⟩,⟨(R Z1735 u36 36),Z5481,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2463,Z7158,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z341 7),(R Z3967 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1032,Z4943,Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5755 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2851,Z7457,Z2851,Z2851⟩⟩,⟨⟨Z491,(R Z4307 u124 124),Z491,Z491⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5272 u115 115),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2131,(R Z5852 u124 124),Z2131,Z2131⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z625,(R Z4644 u124 124),Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5388 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 Z2279 100),Z6888,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3559,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z641,(R Z4668 u124 124),Z641,Z641⟩,⟨(R u94 Z1476 94),Z5393,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3757,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z799,Z4809,Z799,Z799⟩,⟨(R u100 Z1751 100),(R Z5488 u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7173,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1054,Z4948,Z1054,Z1054⟩,⟨(R Z1973 u118 118),Z5760,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2874 u115 115) u120 120),Z7475,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨Z503,Z4316,Z503,Z503⟩,⟨(R u57 Z1248 57),(R Z5283 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u46 46),(R (R Z5862 u114 114) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z679,(R (R Z4704 u115 115) u124 124),Z679,Z679⟩,⟨(R u32 Z1562 32),(R (R Z5409 u115 115) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2402,Z6921,Z2402,Z2402⟩⟩,⟨⟨Z270,Z3803,Z270,Z270⟩,⟨(R u65 Z847 65),Z4859,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5504 u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2522 57),Z7262,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4084,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5014,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z5783 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7652,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z541,(R Z4361 u124 124),Z541,Z541⟩,⟨(R u28 Z1291 28),Z5316,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2196,Z6337,Z2196,Z2196⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z722 7),(R Z4746 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1605,(R Z5429 u124 124),Z1605,Z1605⟩,⟨Z2426,Z7005,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z309 7),Z3839,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z901 84),Z4875,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5571,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2637 u52 52),Z7328,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z447,Z4253,Z447,Z447⟩,⟨(R u7 Z1135 7),(R (R Z5049 u115 115) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u36 36),(R (R Z5805 u114 114) u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3019 57),Z7783,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4554,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1358,Z5336,Z1358,Z1358⟩,⟨Z2234,Z6749,Z2234,Z2234⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u32 Z761 32),Z4791,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1700 65),(R Z5470 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z7103,Z2444,Z2444⟩⟩,⟨⟨(R u71 Z329 71),Z3877,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z999 84),(R Z4897 u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1920,(R (R Z5741 u114 114) u124 124),Z1920,Z1920⟩,⟨Z2825,Z7420,Z2825,Z2825⟩⟩,⟨⟨Z479,Z4288,Z479,Z479⟩,⟨(R u71 Z1172 71),(R Z5217 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z5831 u115 115),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z597 u92 92),(R Z4612 u120 120),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1398 28),(R Z5377 u115 115),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2255,Z6852,Z2255,Z2255⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z649,(R (R Z4685 u114 114) u124 124),Z649,Z649⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5397 u114 114),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6898,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z807 u96 96),Z4816,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1765,(R Z5492 u124 124),Z1765,Z1765⟩,⟨Z2498,Z7185,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z366 71),Z4022,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1064,Z4955,Z1064,Z1064⟩,⟨Z1977,(R Z5768 u114 114),Z1977,Z1977⟩,⟨Z2888,Z7508,Z2888,Z2888⟩⟩,⟨⟨Z518,Z4332,Z518,Z518⟩,⟨(R u57 Z1254 57),(R Z5296 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2166,(R (R Z5868 u115 115) u124 124),Z2166,Z2166⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z686 94),(R (R Z4721 u120 120) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1590,(R Z5413 u124 124),Z1590,Z1590⟩,⟨Z2406,Z6934,Z2406,Z2406⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨(R u65 Z854 65),(R Z4863 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1851 100),(R Z5540 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2570,Z7278,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z421 65),(R Z4103 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1103,(R Z5019 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5787 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z7682,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,Z4366,Z546,Z546⟩,⟨(R u94 Z1320 94),Z5320,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2210,Z6713,Z2210,Z2210⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z736 71),Z4768,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5457,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2430,Z7033,Z2430,Z2430⟩⟩,⟨⟨(R u7 Z316 7),Z3858,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z917,Z4882,Z917,Z917⟩,⟨Z1893,(R Z5580 u115 115),Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),Z7362,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z456,Z4258,Z456,Z456⟩,⟨(R u7 Z1143 7),(R Z5055 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),(R (R Z5809 u115 115) u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3029 57),Z7793,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4571 u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1381,Z5364,Z1381,Z1381⟩,⟨Z2238,Z6764,Z2238,Z2238⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u32 Z772 32),Z4795,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1712,Z5474,Z1712,Z1712⟩,⟨Z2450,Z7138,Z2450,Z2450⟩⟩,⟨⟨(R u71 Z333 71),Z3881,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4927,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1925,(R Z5746 u115 115),Z1925,Z1925⟩,⟨Z2831,Z7438,Z2831,Z2831⟩⟩,⟨⟨Z484,(R Z4295 u115 115),Z484,Z484⟩,⟨Z1182,(R Z5229 u114 114),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5836 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z605,(R Z4616 u124 124),Z605,Z605⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5381,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2267 u36 36),Z6858,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3583,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z653,(R Z4695 u115 115),Z653,Z653⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5401 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2334,Z6905,Z2334,Z2334⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3778,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z811,Z4822,Z811,Z811⟩,⟨(R Z1789 u36 36),(R (R Z5496 u114 114) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7204,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4041 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1073,(R Z4961 u115 115),Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z5773,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7538,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z523,Z4342,Z523,Z523⟩,⟨(R u121 Z1270 121),(R Z5303 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5872 u120 120) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3333⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z705,(R Z4732 u124 124),Z705,Z705⟩,⟨Z1595,(R Z5417 u124 124),Z1595,Z1595⟩,⟨Z2412,Z6942,Z2412,Z2412⟩⟩,⟨⟨Z295,Z3826,Z295,Z295⟩,⟨Z871,Z4867,Z871,Z871⟩,⟨(R u100 Z1855 100),(R Z5546 u115 115),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7296,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1110 94),(R Z5034 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2023 71),Z5795,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7702,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z552 28),Z4408,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1341,(R Z5324 u120 120),Z1341,Z1341⟩,⟨Z2222,Z6722,Z2222,Z2222⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z745 71),Z4777,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1668 1),(R Z5462 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2434,Z7053,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z320 71),Z3862,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z941 u20 20),(R Z4887 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1900,(R Z5585 u120 120),Z1900,Z1900⟩,⟨Z2757,Z7379,Z2757,Z2757⟩⟩,⟨⟨Z461,Z4276,Z461,Z461⟩,⟨(R u7 Z1149 7),Z5199,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2080 u120 120),(R (R Z5814 u120 120) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3033 57),Z7850,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z577,(R Z4582 u124 124),Z577,Z577⟩,⟨Z1387,Z5369,Z1387,Z1387⟩,⟨Z2242,Z6775,Z2242,Z2242⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3737,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u32 Z777 32),Z4799,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1731,(R Z5478 u120 120),Z1731,Z1731⟩,⟨Z2454,Z7144,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z338 7),Z3885,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4938,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5752 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2848,Z7453,Z2848,Z2848⟩⟩,⟨⟨Z488,(R Z4304 u120 120),Z488,Z488⟩,⟨(R Z1205 u20 20),Z5268,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),(R Z5846 u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3255⟩,⟨⟨Z618,(R Z4631 u115 115),Z618,Z618⟩,⟨Z1447,(R Z5385 u115 115),Z1447,Z1447⟩,⟨(R u100 Z2273 100),Z6885,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R Z4700 u115 115) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1554 32),(R (R Z5405 u114 114) u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6911,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z265,Z3784,Z265,Z265⟩,⟨(R u1 Z823 1),Z4849,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1796 100),(R (R Z5500 u115 115) u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2509 57),Z7234,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4060,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1077,(R Z4977 u124 124),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5779 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2937 57),Z7602,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z531,(R Z4350 u115 115),Z531,Z531⟩,⟨(R u121 Z1277 121),(R (R Z5310 u120 120) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6057,Z2189,Z2189⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z714 7),Z4741,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u96 96),(R Z5425 u114 114),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2422,Z6978,Z2422,Z2422⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z885 u20 20),(R Z4871 u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1859 100),(R Z5556 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2633,Z7302,Z2633,Z2633⟩⟩,⟨⟨Z440,Z4240,Z440,Z440⟩,⟨(R u94 Z1119 94),Z5041,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2046,(R Z5800 u124 124),Z2046,Z2046⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7772,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4535 u115 115),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1347 28),Z5332,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2228,Z6731,Z2228,Z2228⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3708,Z88,Z88⟩,⟨(R u71 Z751 71),Z4785,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5466,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z7073,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z325 71),Z3873,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z945 84),(R (R Z4892 u114 114) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1908,Z5718,Z1908,Z1908⟩,⟨(R (R Z2766 u118 118) u125 125),Z7394,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z473,Z4284,Z473,Z473⟩,⟨(R u71 Z1165 71),Z5212,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R Z5821 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z585,Z4594,Z585,Z585⟩,⟨(R Z1391 u92 92),Z5373,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,Z6795,Z2248,Z2248⟩,Z3470⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3750,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z788,Z4805,Z788,Z788⟩,⟨(R u100 Z1739 100),(R Z5482 u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2472,Z7159,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z342 7),Z3974,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1044,Z4944,Z1044,Z1044⟩,⟨Z1951,(R Z5756 u115 115),Z1951,Z1951⟩,⟨Z2865,Z7458,Z2865,Z2865⟩⟩,⟨⟨Z492,(R Z4308 u124 124),Z492,Z492⟩,⟨Z1235,(R Z5275 u124 124),Z1235,Z1235⟩,⟨Z2136,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2136,Z2136⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z629,(R Z4652 u114 114),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),Z5389,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2281,Z6889,Z2281,Z2281⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z644,(R (R Z4675 u114 114) u115 115),Z644,Z644⟩,⟨Z1485,(R Z5394 u120 120),Z1485,Z1485⟩,⟨Z2310,Z6895,Z2310,Z2310⟩⟩,⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z802,(R Z4810 u120 120),Z802,Z802⟩,⟨(R u100 Z1753 100),(R Z5489 u115 115),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2485,Z7177,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z363 71),Z4010,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1056,(R Z4950 u124 124),Z1056,Z1056⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5762 u114 114),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2875 u120 120),Z7483,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z514,Z4329,Z514,Z514⟩,⟨(R u57 Z1250 57),Z5284,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2159 u46 46),(R (R Z5863 u115 115) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 Z681 94),(R Z4707 u115 115),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u32 Z1563 32),(R (R Z5410 u115 115) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2403,Z6923,Z2403,Z2403⟩⟩,⟨⟨Z286,Z3805,Z286,Z286⟩,⟨(R u65 Z849 65),Z4860,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1848 100),Z5505,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2550 121),Z7264,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z410,Z4088,Z410,Z410⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5015 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z5784 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7656,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z543,(R Z4362 u124 124),Z543,Z543⟩,⟨(R u28 Z1302 28),Z5317,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2198,Z6489,Z2198,Z2198⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z723 7),Z4747,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5454,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2427,Z7008,Z2427,Z2427⟩⟩,⟨⟨(R u7 Z312 7),Z3840,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z902 84),Z4876,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1866 100),(R (R Z5575 u114 114) u124 124),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2638 u52 52),Z7334,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z450,Z4254,Z450,Z450⟩,⟨(R u7 Z1137 7),(R Z5050 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),(R Z5806 u114 114),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3020 57),Z7787,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z563 28),Z4556,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1359,(R Z5338 u124 124),Z1359,Z1359⟩,⟨Z2235,Z6755,Z2235,Z2235⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u32 Z768 32),Z4792,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u65 Z1701 65),(R Z5471 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2446,Z7114,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z330 71),Z3878,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4899 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1921,(R Z5743 u115 115),Z1921,Z1921⟩,⟨Z2826,Z7423,Z2826,Z2826⟩⟩,⟨⟨Z480,(R Z4290 u114 114),Z480,Z480⟩,⟨(R u71 Z1174 71),Z5218,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2105,(R Z5832 u120 120),Z2105,Z2105⟩,Z3211⟩,⟨⟨(R Z598 u92 92),(R Z4613 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5378,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2258,Z6853,Z2258,Z2258⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z650,(R (R Z4686 u114 114) u124 124),Z650,Z650⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5398 u115 115),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6900,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z808 u96 96),Z4817,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1779,Z5493,Z1779,Z1779⟩,⟨(R (R Z2501 u110 110) u128 128),Z7193,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4028 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1067,Z4956,Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R Z5769 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7518,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4334,Z519,Z519⟩,⟨Z1256,Z5297,Z1256,Z1256⟩,⟨Z2171,(R (R Z5869 u120 120) u124 124),Z2171,Z2171⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z689,(R (R Z4722 u120 120) u124 124),Z689,Z689⟩,⟨Z1591,Z5414,Z1591,Z1591⟩,⟨Z2407,Z6935,Z2407,Z2407⟩⟩,⟨⟨Z292,Z3822,Z292,Z292⟩,⟨(R u65 Z856 65),Z4864,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5542,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7279,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4114 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u94 Z1104 94),Z5022,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2019 71),(R Z5788 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7684,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z547,Z4368,Z547,Z547⟩,⟨Z1322,(R Z5321 u114 114),Z1322,Z1322⟩,⟨Z2212,Z6717,Z2212,Z2212⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z739 71),Z4769,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5458 u114 114),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2431,Z7038,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z935,(R Z4883 u114 114),Z935,Z935⟩,⟨Z1894,(R Z5581 u120 120),Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),Z7366,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z458,Z4260,Z458,Z458⟩,⟨(R u7 Z1145 7),(R Z5056 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2069 100),(R Z5810 u115 115),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3030 57),Z7827,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z573,(R Z4572 u115 115),Z573,Z573⟩,⟨Z1384,Z5366,Z1384,Z1384⟩,⟨Z2239,Z6768,Z2239,Z2239⟩,Z3449⟩⟩,⟨⟨⟨Z141,Z3732,Z141,Z141⟩,⟨Z773,(R Z4796 u120 120),Z773,Z773⟩,⟨Z1718,(R Z5475 u114 114),Z1718,Z1718⟩,⟨Z2451,Z7140,Z2451,Z2451⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4932 u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1928,(R Z5748 u124 124),Z1928,Z1928⟩,⟨Z2832,Z7440,Z2832,Z2832⟩⟩,⟨⟨Z485,(R Z4296 u115 115),Z485,Z485⟩,⟨(R u32 Z1191 32),(R Z5232 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2119 121),(R Z5837 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z606,Z4619,Z606,Z606⟩,⟨(R u28 Z1410 28),Z5382,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2269,Z6862,Z2269,Z2269⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z654,(R Z4696 u115 115),Z654,Z654⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5402,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3780,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z814 1),(R Z4823 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),(R (R Z5497 u114 114) u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2505 u128 128),Z7211,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z386,(R Z4042 u124 124),Z386,Z386⟩,⟨Z1074,Z4962,Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R (R Z5776 u114 114) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),Z7553,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z525,Z4344,Z525,Z525⟩,⟨(R u121 Z1271 121),(R (R Z5304 u115 115) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u122 122),Z6029,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z707 7),Z4735,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1597,Z5420,Z1597,Z1597⟩,⟨Z2413,Z6943,Z2413,Z2413⟩⟩,⟨⟨Z296,Z3827,Z296,Z296⟩,⟨Z873,Z4868,Z873,Z873⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5549 u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2629,Z7298,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z430 65),(R Z4232 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1113 94),(R Z5036 u114 114),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2030,(R Z5796 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7704,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z553,(R Z4412 u120 120),Z553,Z553⟩,⟨(R u28 Z1342 28),(R Z5325 u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2223,Z6723,Z2223,Z2223⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z746 71),(R Z4778 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5463,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z7059,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z321 71),Z3863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z942 u20 20),Z4888,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R Z5586 u124 124),Z1902,Z1902⟩,⟨Z2758,Z7384,Z2758,Z2758⟩⟩,⟨⟨Z467,Z4278,Z467,Z467⟩,⟨(R u71 Z1158 71),(R Z5202 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5815 u120 120),Z2083,Z2083⟩,(R u57 Z3034 57)⟩,⟨⟨Z579,(R Z4583 u124 124),Z579,Z579⟩,⟨(R Z1388 u92 92),(R Z5370 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2243,Z6784,Z2243,Z2243⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3738,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u32 Z778 32),Z4802,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1732,(R Z5479 u124 124),Z1732,Z1732⟩,⟨Z2459,Z7148,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z339 7),Z3886,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,Z4941,Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z5753,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2849,Z7454,Z2849,Z2849⟩⟩,⟨⟨Z489,(R Z4305 u124 124),Z489,Z489⟩,⟨(R u84 Z1209 84),Z5269,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),(R Z5848 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3257⟩,⟨⟨Z620,(R Z4632 u115 115),Z620,Z620⟩,⟨Z1461,Z5386,Z1461,Z1461⟩,⟨Z2275,Z6886,Z2275,Z2275⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z4701 u115 115) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1556 32),(R (R Z5406 u114 114) u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6912,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z267,Z3786,Z267,Z267⟩,⟨(R u65 Z840 65),Z4852,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u115 115),(R (R Z5501 u115 115) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z2512 57),Z7244,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4062,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1079,(R Z5010 u124 124),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5780 u115 115) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7604,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,(R Z4351 u115 115),Z535,Z535⟩,⟨Z1282,(R Z5311 u120 120),Z1282,Z1282⟩,⟨Z2190,Z6257,Z2190,Z2190⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z716 7),Z4742,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u96 96),(R Z5426 u115 115),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2423,Z6988,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z887 u20 20),Z4872,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5557 u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2634 u52 52),Z7303,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z441,(R Z4244 u120 120),Z441,Z441⟩,⟨(R Z1125 u118 118),(R (R Z5042 u114 114) u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2050,Z5801,Z2050,Z2050⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7775,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z557,(R Z4536 u115 115),Z557,Z557⟩,⟨(R u28 Z1348 28),Z5333,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2230,Z6733,Z2230,Z2230⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z754,Z4788,Z754,Z754⟩,⟨(R u65 Z1694 65),(R Z5467 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z7078,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z326 71),Z3874,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z948 84),(R Z4893 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R Z5723 u124 124),Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),Z7402,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z476,Z4285,Z476,Z476⟩,⟨(R u71 Z1167 71),Z5213,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R (R Z5826 u114 114) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3069 u115 115) u124 124)⟩,⟨⟨(R Z593 u92 92),Z4596,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1392 u92 92),Z5374,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2249,Z6818,Z2249,Z2249⟩,Z3471⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3753,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z791,Z4806,Z791,Z791⟩,⟨(R u100 Z1740 100),(R Z5483 u115 115),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7163,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3976,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1046,Z4945,Z1046,Z1046⟩,⟨Z1954,Z5757,Z1954,Z1954⟩,⟨Z2866,Z7460,Z2866,Z2866⟩⟩,⟨⟨Z493,Z4310,Z493,Z493⟩,⟨(R u57 Z1239 57),Z5276,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2138,(R (R Z5856 u114 114) u115 115),Z2138,Z2138⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z631,(R Z4655 u115 115),Z631,Z631⟩,⟨(R (R Z1471 u30 30) u61 61),Z5390,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u100 Z2283 100),Z6890,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z646,(R Z4680 u114 114),Z646,Z646⟩,⟨Z1487,(R Z5395 u124 124),Z1487,Z1487⟩,⟨Z2313,Z6896,Z2313,Z2313⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z805 u96 96),(R Z4811 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1756,Z5490,Z1756,Z1756⟩,⟨Z2487,Z7179,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z364 71),Z4012,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1058,Z4951,Z1058,Z1058⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5763 u115 115),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2876 u115 115) u120 120),Z7485,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨Z515,Z4330,Z515,Z515⟩,⟨(R u57 Z1251 57),(R Z5287 u115 115),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2161 u46 46),(R (R Z5864 u115 115) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z683,(R Z4708 u115 115),Z683,Z683⟩,⟨Z1566,(R Z5411 u115 115),Z1566,Z1566⟩,⟨Z2404,Z6925,Z2404,Z2404⟩⟩,⟨⟨Z288,Z3806,Z288,Z288⟩,⟨(R u65 Z851 65),Z4861,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1849 100),(R (R Z5506 u120 120) u124 124),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2551 121),Z7266,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4096,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5016 u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5785,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),Z7659,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z544,(R Z4363 u124 124),Z544,Z544⟩,⟨(R Z1313 u30 30),Z5318,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2200,Z6597,Z2200,Z2200⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z725 7),(R Z4749 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5455,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2428,Z7015,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z314 7),Z3841,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z904 84),Z4879,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,(R Z5576 u114 114),Z1871,Z1871⟩,⟨Z2719,Z7339,Z2719,Z2719⟩⟩,⟨⟨Z452,Z4255,Z452,Z452⟩,⟨(R u7 Z1139 7),(R Z5052 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z5807 u115 115),Z2058,Z2058⟩,⟨(R u57 Z3021 57),Z7788,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z564,Z4562,Z564,Z564⟩,⟨Z1378,Z5339,Z1378,Z1378⟩,⟨Z2236,Z6756,Z2236,Z2236⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u32 Z770 32),(R Z4793 u114 114),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1703 65),Z5472,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2448,Z7119,Z2448,Z2448⟩⟩,⟨⟨(R u71 Z331 71),Z3879,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1002 84),(R (R Z4901 u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1923,(R (R Z5744 u115 115) u120 120),Z1923,Z1923⟩,⟨Z2827,Z7425,Z2827,Z2827⟩⟩,⟨⟨Z481,(R Z4292 u114 114),Z481,Z481⟩,⟨(R u71 Z1175 71),(R Z5220 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R Z5833 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3231⟩,⟨⟨Z599,(R Z4614 u124 124),Z599,Z599⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5379 u120 120),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2261,Z6855,Z2261,Z2261⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z651,(R (R Z4687 u114 114) u124 124),Z651,Z651⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5399,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6901,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3775,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z809 u96 96),Z4819,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1787 u36 36),(R (R Z5494 u114 114) u115 115),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2502 u110 110),Z7198,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4031 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1070,Z4959,Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z5771 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7531,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z520,Z4336,Z520,Z520⟩,⟨(R u121 Z1265 121),(R (R Z5298 u114 114) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2177,(R Z5870 u120 120),Z2177,Z2177⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z692 94),(R (R Z4724 u120 120) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1592,(R (R Z5415 u120 120) u124 124),Z1592,Z1592⟩,⟨Z2408,Z6937,Z2408,Z2408⟩⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z859,(R Z4865 u120 120),Z859,Z859⟩,⟨(R u100 Z1853 100),Z5544,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7287,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4116 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,Z5025,Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5791 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),Z7686,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4400 u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u94 Z1331 94),(R Z5322 u115 115),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z740 71),Z4774,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5459 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z7044,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z938 u20 20),(R Z4884 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R Z5582 u124 124),Z1897,Z1897⟩,⟨(R (R Z2743 u54 54) u61 61),Z7367,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z459,Z4272,Z459,Z459⟩,⟨(R u7 Z1146 7),Z5193,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z5811 u120 120),Z2071,Z2071⟩,⟨(R u57 Z3031 57),Z7837,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,(R Z4580 u120 120),Z574,Z574⟩,⟨Z1385,(R Z5367 u114 114),Z1385,Z1385⟩,⟨Z2240,Z6770,Z2240,Z2240⟩,Z3451⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3733,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u32 Z774 32),(R Z4797 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1720,(R Z5476 u115 115),Z1720,Z1720⟩,⟨Z2452,Z7141,Z2452,Z2452⟩⟩,⟨⟨(R u7 Z335 7),Z3883,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4935 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1931,(R (R Z5750 u120 120) u124 124),Z1931,Z1931⟩,⟨Z2836,Z7441,Z2836,Z2836⟩⟩,⟨⟨Z486,Z4298,Z486,Z486⟩,⟨(R u32 Z1197 32),(R Z5233 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2121 121),(R (R Z5841 u114 114) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z609,Z4620,Z609,Z609⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5383,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2270 100),Z6869,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z657,(R (R Z4698 u115 115) u120 120),Z657,Z657⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5403 u114 114) u115 115),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6908,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z247,Z3782,Z247,Z247⟩,⟨(R u1 Z817 1),(R Z4824 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5498 u114 114),Z1791,Z1791⟩,⟨(R (R Z2506 u110 110) u128 128),Z7218,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z387,(R Z4044 u124 124),Z387,Z387⟩,⟨Z1075,(R Z4964 u124 124),Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R (R Z5777 u114 114) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),Z7561,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z526,(R Z4346 u114 114),Z526,Z526⟩,⟨(R u121 Z1274 121),(R (R Z5305 u115 115) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6041,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z710 7),Z4736,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1598,Z5421,Z1598,Z1598⟩,⟨Z2414,Z6955,Z2414,Z2414⟩⟩,⟨⟨Z297,Z3828,Z297,Z297⟩,⟨Z882,Z4869,Z882,Z882⟩,⟨(R u100 Z1857 100),Z5550,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2630,Z7299,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z431 65),(R Z4235 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,(R Z5037 u115 115),Z1114,Z1114⟩,⟨Z2038,(R Z5797 u115 115),Z2038,Z2038⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7719,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4414 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1343 28),Z5326,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2224,Z6725,Z2224,Z2224⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z748 71),(R Z4782 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5464,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2437,Z7064,Z2437,Z2437⟩⟩,⟨⟨(R u71 Z322 71),Z3866,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z943,(R (R Z4889 u114 114) u115 115),Z943,Z943⟩,⟨Z1903,(R Z5712 u115 115),Z1903,Z1903⟩,⟨Z2761,Z7388,Z2761,Z2761⟩⟩,⟨⟨Z469,Z4280,Z469,Z469⟩,⟨(R u71 Z1161 71),(R Z5206 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z5816 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3056 121)⟩,⟨⟨Z581,(R Z4584 u124 124),Z581,Z581⟩,⟨(R Z1389 u92 92),(R Z5371 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2245,Z6789,Z2245,Z2245⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3739,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z780,Z4803,Z780,Z780⟩,⟨(R Z1734 u36 36),Z5480,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2461,Z7154,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z340 7),(R Z3955 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1028,Z4942,Z1028,Z1028⟩,⟨(R (R Z1949 u46 46) u54 54),Z5754,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,Z7456,Z2850,Z2850⟩⟩,⟨⟨Z490,(R Z4306 u124 124),Z490,Z490⟩,⟨(R u84 Z1220 84),Z5270,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),(R (R Z5850 u120 120) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z621,(R Z4642 u124 124),Z621,Z621⟩,⟨Z1464,(R Z5387 u120 120),Z1464,Z1464⟩,⟨(R u100 Z2277 100),Z6887,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z4702 u115 115) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1557 32),(R Z5407 u114 114),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2347 u125 125),Z6913,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z268,Z3787,Z268,Z268⟩,⟨(R u65 Z843 65),(R Z4857 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1845 100),(R Z5502 u115 115),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2518 57),Z7258,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4064,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1082,Z5012,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R Z5781 u115 115) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z7627,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z538,Z4356,Z538,Z538⟩,⟨Z1288,(R Z5312 u124 124),Z1288,Z1288⟩,⟨Z2194,Z6305,Z2194,Z2194⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z719 7),Z4744,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u96 96),Z5427,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2424,Z7001,Z2424,Z2424⟩⟩,⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z891 84),(R Z4873 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5564 u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R Z2635 u52 52),Z7316,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z444,(R Z4246 u124 124),Z444,Z444⟩,⟨Z1129,(R (R Z5045 u114 114) u124 124),Z1129,Z1129⟩,⟨(R Z2052 u36 36),(R (R Z5802 u114 114) u115 115),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7778,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4544 u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1349 28),(R Z5334 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2232,Z6739,Z2232,Z2232⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z758,Z4789,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5468 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z7091,Z2441,Z2441⟩⟩,⟨⟨(R u71 Z327 71),Z3875,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z969 u115 115),(R Z4894 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1914,(R Z5730 u124 124),Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),Z7407,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z477,Z4286,Z477,Z477⟩,⟨(R u71 Z1169 71),Z5215,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R (R Z5829 u115 115) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u28 Z3081 28)⟩,⟨⟨(R Z595 u92 92),(R Z4603 u115 115),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1393,Z5375,Z1393,Z1393⟩,⟨Z2252,Z6835,Z2252,Z2252⟩,Z3488⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3754,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z795,(R Z4807 u114 114),Z795,Z795⟩,⟨Z1743,Z5484,Z1743,Z1743⟩,⟨(R (R Z2477 u46 46) u64 64),Z7167,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3986,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1049,(R Z4946 u114 114),Z1049,Z1049⟩,⟨Z1963,(R Z5758 u120 120),Z1963,Z1963⟩,⟨(R (R Z2872 u115 115) u120 120),Z7464,(R (R Z2872 u115 115) u120 120),(R (R Z2872 u115 115) u120 120)⟩⟩,⟨⟨Z499,Z4311,Z499,Z499⟩,⟨(R u57 Z1242 57),Z5278,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R (R Z5858 u114 114) u124 124),Z2145,Z2145⟩,(R Z3263 u125 125)⟩,⟨⟨Z632,(R Z4656 u115 115),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5391 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u100 Z2286 100),Z6892,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37705 ok37705)
