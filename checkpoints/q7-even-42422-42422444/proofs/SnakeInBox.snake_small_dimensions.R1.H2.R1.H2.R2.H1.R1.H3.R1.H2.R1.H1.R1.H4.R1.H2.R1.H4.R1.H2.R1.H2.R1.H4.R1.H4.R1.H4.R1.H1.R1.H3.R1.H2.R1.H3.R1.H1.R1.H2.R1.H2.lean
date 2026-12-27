import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s23919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12885934144) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 900818888232075316) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569875) (lf 1117019159479009382) (lf 14698569875) (lf 14698569875)) (node (lf 3178809) (lf 6272631660065350516762) (lf 3178809) (lf 3178809))) (node (node (lf 109960827576454) (lf 810733699934355484) (lf 109960827576454) (lf 109960827576454)) (node (lf 1387139475112755220) (lf 8486457137089800208438) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1794139) (lf 747672312316477448) (lf 1794139) (lf 1794139)) (node (lf 3539303) (lf 972867685371740196) (lf 3539303) (lf 3539303))) (node (node (lf 14161207443) (lf 1008908577555300392) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 9150566950839874437184) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644882632) (lf 7231799293808627335180) (lf 16644882632) (lf 16644882632)) (node (lf 98959536488459) (lf 118753161953328) (lf 98959536488459) (lf 98959536488459))) (node (node (lf 1302679) (lf 1008911876090232876) (lf 1302679) (lf 1302679)) (node (lf 44535120453701) (lf 1117019159478976588) (lf 44535120453701) (lf 44535120453701)) (node (lf 3547567) (lf 6272631656766815633428) (lf 3547567) (lf 3547567)) (lf 868392))) (node (node (node (lf 1204359) (lf 15435874380) (lf 1204359) (lf 1204359)) (node (lf 102266058326154) (lf 954862084163272756) (lf 102266058326154) (lf 102266058326154)) (node (lf 972894631594852500) (lf 7969624018563054534664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227975) (lf 828746998529589274) (lf 3227975) (lf 3227975))) (node (node (lf 702640716170477700) (lf 963856087936237596) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 100064014712886) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 7010591485112017682440) (lf 1826911) (lf 1826911)) (node (lf 3473779) (lf 972868784883105830) (lf 3473779) (lf 3473779))) (node (node (lf 810733704834072708) (lf 119852807847976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115691405471) (lf 109958276939848) (lf 106115691405471) (lf 106115691405471)) (node (lf 2023635) (lf 7231862344203410636812) (lf 2023635) (lf 2023635)) (node (lf 9329164332) (lf 909828285167910968) (lf 9329164332) (lf 9329164332))) (node (node (lf 105563720745104) (lf 8456339500) (lf 105563720745104) (lf 105563720745104)) (node (lf 118760746287240) (lf 1035944469642133588) (lf 118760746287240) (lf 118760746287240)) (node (lf 3260687) (lf 7453250299084138692628) (lf 3260687) (lf 3260687)) (lf 16643981356))) (node (node (node (lf 2483134469) (lf 136353804124246) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 9150593965840568942644) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621101266) (lf 6272568599774962565128) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211601) (lf 765702099828031524) (lf 3211601) (lf 3211601))) (node (node (lf 1433745) (lf 1116978477548732444) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 102263037919290) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708973726) (lf 7969876220142187741192) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 117656804573195) (lf 972868784883286054) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 963870386419851398) (lf 123152013983784) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1597507) (lf 8486511190180933402696) (lf 1597507) (lf 1597507)) (node (lf 7986667575) (lf 7453250294686092181516) (lf 7986667575) (lf 7986667575)) (node (lf 8456536075) (lf 107757508804676) (lf 8456536075) (lf 8456536075))) (node (node (lf 15235080355) (lf 1035951066443415596) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104516) (lf 1035945570495938646) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3293467) (lf 6051225692985136201750) (lf 3293467) (lf 3293467)) (lf 105565330604086))) (node (node (node (lf 188423) (lf 15435907174) (lf 188423) (lf 188423)) (node (lf 12550840499) (lf 864791189114060854) (lf 12550840499) (lf 12550840499)) (node (lf 12691792317210438565960) (lf 7231862342004387381256) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3440987) (lf 7231952429390097743908) (lf 3440987) (lf 3440987))) (node (node (lf 3288473609) (lf 819754091852234792) (lf 3288473609) (lf 3288473609)) (node (lf 11511308769138242388008) (lf 1116998268757835840) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 195719848542244) (lf 5682263784414951669772) (lf 195719848542244) (lf 195719848542244)) (node (lf 14362435670) (lf 93463857643562) (lf 14362435670) (lf 14362435670))) (node (node (lf 15944730714125) (lf 981883680853491756) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1008923970718318668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735135) (lf 882782498147827724) (lf 8523735135) (lf 8523735135)) (node (lf 10469851164) (lf 999910174259544138) (lf 10469851164) (lf 10469851164))) (node (node (lf 1368103) (lf 8486322028001467220020) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 1035951066443448416) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326251) (lf 747680006884605974) (lf 3326251) (lf 3326251)) (lf 117660227125306)))) (node (node (node (node (lf 155659) (lf 119860189937736) (lf 155659) (lf 155659)) (node (lf 31339370061833) (lf 954862082686812212) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734814781461) (lf 5460866824533992112136) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473723) (lf 6272640667264605274138) (lf 3473723) (lf 3473723))) (node (node (lf 352267) (lf 8486313007608072929308) (lf 352267) (lf 352267)) (node (lf 101716973625493) (lf 8486466144289054965814) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275482) (lf 765686708141637640) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457387) (lf 765703199339659302) (lf 3457387) (lf 3457387))) (node (node (lf 1220629) (lf 981890277923356712) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 1008911876761583680) (lf 102816283967642) (lf 102816283967642)) (node (lf 1630361895557480490) (lf 6051225687487578062860) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 109960223064104) (lf 122053173428272) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 12819095707) (lf 105561572507692) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 136347898544204) (lf 44535120453641) (lf 44535120453641)) (node (lf 3260681) (lf 738671707447132180) (lf 3260681) (lf 3260681)) (lf 12214255660))) (node (node (node (lf 1335435) (lf 117661971955796) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 8265105214304626065460) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 666607514862911496) (lf 52232775721031) (lf 52232775721031)) (node (lf 3457353) (lf 7453367395972985421850) (lf 3457353) (lf 3457353))) (node (node (lf 139275) (lf 85770363306012) (lf 139275) (lf 139275)) (node (lf 135802505339063) (lf 864793389747929146) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690001951) (lf 828737103596027912) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375481) (lf 828753595599355942) (lf 3375481) (lf 3375481))) (node (node (lf 7822230220957683957892) (lf 8456339496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911309471) (lf 954873079279550536) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691)) (node (lf 98964502642699) (lf 999900278654894136) (lf 98964502642699) (lf 98964502642699))) (node (node (lf 123158188507280) (lf 1117009263874179116) (lf 123158188507280) (lf 123158188507280)) (node (lf 58829979639883) (lf 116556689129556) (lf 58829979639883) (lf 58829979639883)) (node (lf 3195157) (lf 81371242823700) (lf 3195157) (lf 3195157)) (lf 109963242962996))) (node (node (node (lf 9463472261) (lf 14630600794) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 1116991671688265780) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951382) (lf 675614715594063880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3391829) (lf 7453250307880231714852) (lf 3391829) (lf 3391829))) (node (node (lf 1695883) (lf 85770363551772) (lf 1695883) (lf 1695883)) (node (lf 31339772813353) (lf 900825483691229248) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843297) (lf 74772159971336) (lf 1843297) (lf 1843297)) (node (lf 12080701492) (lf 999890383050244134) (lf 12080701492) (lf 12080701492))) (node (node (lf 85232590831888008332066826) (lf 136347495727144) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1035937872303915080) (lf 13624713411) (lf 13624713411)) (node (lf 16577781975) (lf 855760899175481356) (lf 16577781975) (lf 16577781975)) (node (lf 10469343260) (lf 7969903274725300846660) (lf 10469343260) (lf 10469343260))) (node (node (lf 29140078338083) (lf 126450683117612) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 3522845) (lf 7010456384819777716246) (lf 3522845) (lf 3522845)) (lf 117659958689846))) (node (node (node (lf 1237127) (lf 1032298) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 864791191127326774) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 7969732104954111623176) (lf 136903762043093) (lf 136903762043093)) (node (lf 3342687) (lf 8191183121224739258404) (lf 3342687) (lf 3342687))) (node (node (lf 1187981) (lf 1035926877187244072) (lf 1187981) (lf 1187981)) (node (lf 136902151184565) (lf 8265096213702441074752) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 666609713886167052) (lf 1892455) (lf 1892455)) (node (lf 15033524320) (lf 999892583147356202) (lf 15033524320) (lf 15033524320))) (node (node (lf 10537361557) (lf 98963160465452) (lf 10537361557) (lf 10537361557)) (node (lf 116561655931074) (lf 117656200593484) (lf 116561655931074) (lf 116561655931074)) (node (lf 1040505) (lf 909804095509413900) (lf 1040505) (lf 1040505)) (node (lf 12080021544) (lf 118754638495824) (lf 12080021544) (lf 12080021544))) (node (node (lf 88859811120685952419553286) (lf 7822284277342989189172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396644407632502259728) (lf 1035951066711900256) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3244337) (lf 972859988790083606) (lf 3244337) (lf 3244337)) (lf 136351925076026)))) (node (node (node (node (lf 548883) (lf 13422641224) (lf 548883) (lf 548883)) (node (lf 58826892337187) (lf 1035926877187440692) (lf 58826892337187) (lf 58826892337187)) (node (lf 1531270608053633044) (lf 6124949611188743929864) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3309887) (lf 7969741122048971030554) (lf 3309887) (lf 3309887))) (node (node (lf 1400971) (lf 819740899189112860) (lf 1400971) (lf 1400971)) (node (lf 99517749035156) (lf 1008906378800791606) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610245066907) (lf 765686710825992200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244399) (lf 7453250308979743342630) (lf 3244399) (lf 3244399))) (node (node (lf 10182981046450943836164) (lf 109956263641128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823350956091) (lf 1116998268758032448) (lf 69823350956091) (lf 69823350956091)) (node (lf 13503584176538181550126) (lf 693631313126834188) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 9060728872) (lf 882806686732550200) (lf 9060728872) (lf 9060728872))) (node (node (lf 14966841503) (lf 109959619084332) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 8486511196778003169364) (lf 48933166948361) (lf 48933166948361)) (node (lf 3195149) (lf 8191093040436098662420) (lf 3195149) (lf 3195149)) (lf 622636))) (node (node (node (lf 1597603) (lf 126458065109076) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 981883681524891700) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 666607516339306504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244363) (lf 747687701318516772) (lf 3244363) (lf 3244363))) (node (node (lf 385035) (lf 8265105201110486532124) (lf 385035) (lf 385035)) (node (lf 100617327796375) (lf 954865384040333370) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195735) (lf 7231979435594699227144) (lf 123710025195735) (lf 123710025195735)) (node (lf 3539321) (lf 8191183122324250886182) (lf 3539321) (lf 3539321))) (node (node (lf 10256777031044682629126) (lf 1035944469373550632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144299262110) (lf 8486466154184659615816) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8121147495) (lf 6789149493632830849036) (lf 8121147495) (lf 8121147495)) (node (lf 105562445430848) (lf 882809985938522174) (lf 105562445430848) (lf 105562445430848))) (node (node (lf 2885984291) (lf 117654455762988) (lf 2885984291) (lf 2885984291)) (node (lf 113263322349706) (lf 1008923970986836054) (lf 113263322349706) (lf 113263322349706)) (node (lf 3227927) (lf 882786895523250196) (lf 3227927) (lf 3227927)) (lf 119858847760436))) (node (node (node (lf 10000375941) (lf 126458870415456) (lf 10000375941) (lf 10000375941)) (node (lf 91880723694654925561987088) (lf 1116991671688314932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 6125012661583527231496) (lf 66526426882133) (lf 66526426882133)) (node (lf 3539285) (lf 828752495148138532) (lf 3539285) (lf 3539285))) (node (node (lf 1433759) (lf 5100634152) (lf 1433759) (lf 1433759)) (node (lf 66524279136297) (lf 9150485886046581620800) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101313240) (lf 909801896888844296) (lf 15101313240) (lf 15101313240)) (node (lf 12483354682) (lf 909820588183650346) (lf 12483354682) (lf 12483354682))) (node (node (lf 102814874558611) (lf 136347495776296) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 1035937873914544200) (lf 15235375299) (lf 15235375299)) (node (lf 2039929) (lf 972854491231944716) (lf 2039929) (lf 2039929)) (node (lf 105563585773596) (lf 111056043720774) (lf 105563585773596) (lf 105563585773596))) (node (node (lf 55528894341157) (lf 126452293746732) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 119853881786458) (lf 5302214727) (lf 5302214727)) (node (lf 3227943) (lf 738672805482364950) (lf 3227943) (lf 3227943)) (lf 126456051843126))) (node (node (node (lf 9740061023700435124228) (lf 85768618180636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6863008549520194945170) (lf 8265042165009354391606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622493385) (lf 747672308155727880) (lf 123709622493385) (lf 123709622493385)) (node (lf 3424613) (lf 882795692287361060) (lf 3424613) (lf 3424613))) (node (node (lf 1812111379) (lf 100060658843688) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 954868682575216704) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400238163494748198) (lf 666609715362562060) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 15435874315) (lf 101160438923312) (lf 15435874315) (lf 15435874315))) (node (node (lf 1302559) (lf 1008906378532012076) (lf 1302559) (lf 1302559)) (node (lf 116561454579844) (lf 1035951066443415628) (lf 116561454579844) (lf 116561454579844)) (node (lf 991297) (lf 909804095912099852) (lf 991297) (lf 991297)) (lf 13422362664)) (node (node (lf 1035927981061849222) (lf 8486367063997741006900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 123153758896224) (lf 6107619411) (lf 6107619411)) (node (lf 3375413) (lf 8191210135125922136086) (lf 3375413) (lf 3375413)) (lf 116561118134336)))) (node (node (node (node (lf 1138821) (lf 14362001484) (lf 1138821) (lf 1138821)) (node (lf 102816082649251) (lf 8043735278220454035508) (lf 102816082649251) (lf 102816082649251)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178821) (lf 7453250302382673575962) (lf 3178821) (lf 3178821))) (node (node (lf 80999653353768227677749252) (lf 864776895462899740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930775) (lf 100064014663734) (lf 34638441930775) (lf 34638441930775)) (node (lf 122060489244826) (lf 909801896485978120) (lf 122060489244826) (lf 122060489244826)) (node (lf 3482023) (lf 882796790993518630) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626117) (lf 109957874253864) (lf 99516339626117) (lf 99516339626117)) (node (lf 96111964126363120197550110) (lf 1116998269160849472) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 811059) (lf 6272631652368769122316) (lf 811059) (lf 811059)) (node (lf 105557411594251) (lf 909828284765225016) (lf 105557411594251) (lf 105557411594251))) (node (node (lf 12953297041) (lf 6711509036) (lf 12953297041) (lf 12953297041)) (node (lf 14564270277) (lf 1035944469373681748) (lf 14564270277) (lf 14564270277)) (node (lf 3326221) (lf 7453232284685629177876) (lf 3326221) (lf 3326221)) (lf 15033172012))) (node (node (node (lf 1409359877) (lf 119861129461846) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 981883683269722164) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 666607519023661064) (lf 122610110881943) (lf 122610110881943)) (node (lf 3457357) (lf 747687702794911780) (lf 3457357) (lf 3457357))) (node (node (lf 81605370723245044590002182) (lf 8486511165991677591580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 981886981804605498) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099727) (lf 8191210127429340741640) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359103) (lf 7969876236634862157862) (lf 3359103) (lf 3359103))) (node (node (lf 118209782210711) (lf 1008926169741606952) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356228145) (lf 981894677043822664) (lf 35738356228145) (lf 35738356228145)) (node (lf 8523800663) (lf 8191102043237306908684) (lf 8523800663) (lf 8523800663)) (node (lf 109959619084299) (lf 999903577189695550) (lf 109959619084299) (lf 109959619084299))) (node (node (lf 12013838499) (lf 1035947767908483116) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 117654858530902) (lf 44535388921925) (lf 44535388921925)) (node (lf 3162395) (lf 972858889278636052) (lf 3162395) (lf 3162395)) (lf 12080463924))) (node (node (node (lf 13221666949) (lf 15435874404) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 7822257256844736544822) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 6125057697579801018376) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277145) (lf 909817289648767012) (lf 3277145) (lf 3277145))) (node (node (lf 1187857) (lf 123151745122344) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 981890277923455040) (lf 66524816023593) (lf 66524816023593)) (node (lf 15504007363) (lf 74774173319176) (lf 15504007363) (lf 15504007363)) (node (lf 1105996) (lf 8191183124523274141738) (lf 1105996) (lf 1105996))) (node (node (lf 8043492070650799079562) (lf 900818886352863276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55530505183301) (lf 1035944469373550668) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712130745) (lf 8191183108030599725068) (lf 16712130745) (lf 16712130745)) (node (lf 117658213859356) (lf 7382630470) (lf 117658213859356) (lf 117658213859356))) (node (node (lf 11074289796) (lf 7379517383576880857140) (lf 11074289796) (lf 11074289796)) (node (lf 7449731143) (lf 1035947769519194202) (lf 7449731143) (lf 7449731143)) (node (lf 3408169) (lf 7969732112650693017622) (lf 3408169) (lf 3408169)) (lf 105565599039546))) (node (node (node (lf 79174032212100) (lf 85768618213404) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387139475112869924) (lf 100062269636662) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1008925627905638600) (lf 7453232278088559411208) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3359079) (lf 90165322760228) (lf 3359079) (lf 3359079))) (node (node (lf 12013707411) (lf 100064014286888) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629418) (lf 9150548936441364922432) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2040039) (lf 8191020978444014092300) (lf 2040039) (lf 2040039)) (node (lf 1032203) (lf 107756837699632) (lf 1032203) (lf 1032203))) (node (node (lf 4228112407) (lf 963872580610506796) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 126450683117644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3227907) (lf 972854492708667404) (lf 3227907) (lf 3227907)) (lf 14630469672)) (node (node (lf 31338833174565) (lf 900818886621462580) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295916691) (lf 126452293746788) (lf 14295916691) (lf 14295916691)) (node (lf 3506485) (lf 7969876227838769135638) (lf 3506485) (lf 3506485)) (lf 12885721152))))) (node (node (node (node (node (lf 155653) (lf 13422395464) (lf 155653) (lf 155653)) (node (lf 31339370061861) (lf 900818888634728500) (lf 31339370061861) (lf 31339370061861)) (node (lf 8043744303020015894674) (lf 126452293779558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227961) (lf 738675004505620506) (lf 3227961) (lf 3227961))) (node (node (lf 109960827576452) (lf 7822230220953321111580) (lf 109960827576452) (lf 109960827576452)) (node (lf 101716973740197) (lf 954863183674900534) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909905947) (lf 765686706665242632) (lf 52232909905947) (lf 52232909905947)) (node (lf 3359083) (lf 999889283538616356) (lf 3359083) (lf 3359083))) (node (node (lf 12013756563) (lf 1035930175722176552) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454634) (lf 981890280339488832) (lf 104466155454634) (lf 104466155454634)) (node (lf 61030076604459) (lf 7453160222693544607756) (lf 61030076604459) (lf 61030076604459)) (node (lf 100059182333963) (lf 972888576092618800) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 1564831) (lf 105559827677228) (lf 1564831) (lf 1564831)) (node (lf 48933166964805) (lf 126452293746764) (lf 48933166964805) (lf 48933166964805)) (node (lf 3178761) (lf 738671705970737172) (lf 3178761) (lf 3178761)) (lf 16643981352))) (node (node (node (lf 1335431) (lf 868428) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 9150539922645040398388) (lf 26941055131685) (lf 26941055131685)) (node (lf 117112082825364) (lf 630578722004631560) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260743) (lf 828746999200677914) (lf 3260743) (lf 3260743))) (node (node (lf 702640716170477700) (lf 1008892084881031196) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957911) (lf 1116992771602710582) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 7231952413996934955016) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506547) (lf 91266847473702) (lf 3506547) (lf 3506547))) (node (node (lf 954848892909928580) (lf 123151745384488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372719) (lf 1117002666804346952) (lf 106115691372719) (lf 106115691372719)) (node (lf 2023603) (lf 738667309400621068) (lf 2023603) (lf 2023603)) (node (lf 98962757812235) (lf 7969903268128231079992) (lf 98962757812235) (lf 98962757812235))) (node (node (lf 123155906789520) (lf 1008922871206674476) (lf 123155906789520) (lf 123155906789520)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 3293455) (lf 765693307895758868) (lf 3293455) (lf 3293455)) (lf 1032236))) (node (node (node (lf 4630618117) (lf 14362329174) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 1008905281033994292) (lf 7449600047) (lf 7449600047)) (node (lf 999917878962176150) (lf 675614714117668872) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244369) (lf 6789167521225479897124) (lf 3244369) (lf 3244369))) (node (node (lf 1695889) (lf 85770363502620) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 1116994970223198266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 8191237149027105013768) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 10470121500) (lf 91266847653926) (lf 10470121500) (lf 10470121500))) (node (node (lf 1269787) (lf 1035951066443415592) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1008916274808094792) (lf 4765294659) (lf 4765294659)) (node (lf 16712130791) (lf 765688907835981836) (lf 16712130791) (lf 16712130791)) (node (lf 136347495776267) (lf 972885277557702724) (lf 136347495776267) (lf 136347495776267))) (node (node (lf 12013887651) (lf 123152416636972) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 117656200757334) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3326235) (lf 6125012669280108625942) (lf 3326235) (lf 3326235)) (lf 109963377180726))) (node (node (node (lf 319495) (lf 136354877866086) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 7822284278442500816950) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987498056) (lf 738665110377365512) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3473755) (lf 828752496087728164) (lf 3473755) (lf 3473755))) (node (node (lf 5435957257) (lf 864790088797028392) (lf 5435957257) (lf 5435957257)) (node (lf 106115288719541) (lf 105561572606016) (lf 106115288719541) (lf 106115288719541)) (node (lf 1603336999258325028) (lf 6051198665889813790732) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 14630871130) (lf 972870983906541610) (lf 14630871130) (lf 14630871130))) (node (node (lf 156132597514260) (lf 1008905279020367916) (lf 156132597514260) (lf 156132597514260)) (node (lf 97926681079912863791333380) (lf 117654455763020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735103) (lf 7969876222341210996748) (lf 8523735103) (lf 8523735103)) (node (lf 136349911810076) (lf 972888577569128522) (lf 136349911810076) (lf 136349911810076))) (node (node (lf 56628540153895) (lf 9150404814656219037748) (lf 56628540153895) (lf 56628540153895)) (node (lf 101553310987325458780586000) (lf 123152416669792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3522861) (lf 765694403246637078) (lf 3522861) (lf 3522861)) (lf 123157785346106)))) (node (node (node (node (lf 286731) (lf 123158724870216) (lf 286731) (lf 286731)) (node (lf 10920724715757726105608) (lf 981883680853688372) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933972254741) (lf 5534653800828964536328) (lf 48933972254741) (lf 48933972254741)) (node (lf 3506491) (lf 6789149501329412243482) (lf 3506491) (lf 3506491))) (node (node (lf 614411) (lf 9150395794262824747036) (lf 614411) (lf 614411)) (node (lf 101167217918116) (lf 9150548930943806783542) (lf 101167217918116) (lf 101167217918116)) (node (lf 1558297154224209946) (lf 7453250292487068925960) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506539) (lf 6789167522324991524902) (lf 3506539) (lf 3506539))) (node (node (lf 46732801122323) (lf 1008911876090232872) (lf 46732801122323) (lf 46732801122323)) (node (lf 855786745484361882) (lf 9150593972437638709312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69826438324327) (lf 6125012663782550487052) (lf 69826438324327) (lf 69826438324327)) (node (lf 117656804573224) (lf 7231979461982978293816) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 14966579355) (lf 109956263641132) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 963886876946251860) (lf 48933166964745) (lf 48933166964745)) (node (lf 3293449) (lf 7453223277486374420500) (lf 3293449) (lf 3293449)) (lf 12482723884))) (node (node (node (lf 1597579) (lf 119860995244116) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458404) (lf 8486466143189543338036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775720983) (lf 6789068426640514777096) (lf 52232775720983) (lf 52232775720983)) (node (lf 3490121) (lf 8191237158922709663770) (lf 3490121) (lf 3490121))) (node (node (lf 253969) (lf 954848890023739420) (lf 253969) (lf 253969)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701855) (lf 7969822176946659196936) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408249) (lf 7453313359374526644262) (lf 3408249) (lf 3408249))) (node (node (lf 954862087519248516) (lf 963886874261880872) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7084410014100092207262) (lf 9150539933640156676168) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135255098540210) (lf 8191093036038052151308) (lf 135255098540210) (lf 135255098540210)) (node (lf 102263910547514) (lf 101162452385848) (lf 102263910547514) (lf 102263910547514))) (node (node (lf 123158188490896) (lf 116556688949292) (lf 123158188490896) (lf 123158188490896)) (node (lf 99739700883462732043010058) (lf 1117009264277127252) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3227925) (lf 828743699994705940) (lf 3227925) (lf 3227925)) (lf 12080218164))) (node (node (node (lf 10000343173) (lf 136354072559706) (lf 10000343173) (lf 10000343173)) (node (lf 104465350082726) (lf 98964503035956) (lf 104465350082726) (lf 104465350082726)) (node (lf 1777753) (lf 675614716265152520) (lf 1777753) (lf 1777753)) (node (lf 3424597) (lf 765702101975515172) (lf 3424597) (lf 3424597))) (node (node (lf 1302663) (lf 1116978477951549468) (lf 1302663) (lf 1302663)) (node (lf 66524279136309) (lf 7822320312737077985344) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690018385) (lf 972852292208869384) (lf 53332690018385) (lf 53332690018385)) (node (lf 12080734260) (lf 972868786359828518) (lf 12080734260) (lf 12080734260))) (node (node (lf 85232590957989897410068490) (lf 8456536104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 109958277136456) (lf 14161584323) (lf 14161584323)) (node (lf 16577781943) (lf 882782497342357516) (lf 16577781943) (lf 16577781943)) (node (lf 98966515908636) (lf 972885277557784644) (lf 98966515908636) (lf 98966515908636))) (node (node (lf 29140078370853) (lf 136347495727148) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 3195173) (lf 8191048005539336503318) (lf 3195173) (lf 3195173)) (lf 119858981978166))) (node (node (node (lf 1368199) (lf 16644030584) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 9150449851752004452406) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 8191093033839028895752) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 7969849213937586257956) (lf 3514795) (lf 3514795))) (node (node (lf 1187977) (lf 98963160465448) (lf 1187977) (lf 1187977)) (node (lf 105565532897460) (lf 8486457142587358347328) (lf 105565532897460) (lf 105565532897460)) (node (lf 61029808136231) (lf 6789068428839538032652) (lf 61029808136231) (lf 61029808136231)) (node (lf 1106020) (lf 855785088431358000) (lf 1106020) (lf 1106020))) (node (node (lf 10537361549) (lf 1116991671687872556) (lf 10537361549) (lf 10537361549)) (node (lf 954873085387358340) (lf 1035947767908483148) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1040481) (lf 76971183226892) (lf 1040481) (lf 1040481)) (node (lf 12214255656) (lf 122053173428304) (lf 12214255656) (lf 12214255656))) (node (node (lf 127005875298467) (lf 8043645206227906461748) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 9150621011627589025888) (lf 1728595) (lf 1728595)) (node (lf 3260721) (lf 82470754451478) (lf 3260721) (lf 3260721)) (lf 12483280954)))) (node (node (node (node (lf 548899) (lf 136352864600136) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 98963160662068) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 6272523563778688778248) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935))) (node (node (lf 1663115) (lf 819740900799725596) (lf 1663115) (lf 1663115)) (node (lf 101167217803412) (lf 9150593966940080570422) (lf 101167217803412) (lf 101167217803412)) (node (lf 122610245001371) (lf 828737101985349640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 765703201487142950) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626131) (lf 954873077803057192) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956087) (lf 105561572802624) (lf 69823350956087) (lf 69823350956087)) (node (lf 974947) (lf 7453178237092054122508) (lf 974947) (lf 974947)) (node (lf 8456044555) (lf 7453367412465659838520) (lf 8456044555) (lf 8456044555))) (node (node (lf 12953313437) (lf 116553870311468) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852041) (lf 1008922871877861460) (lf 48933703852041) (lf 48933703852041)) (node (lf 3244301) (lf 747678905225494548) (lf 3244301) (lf 3244301)) (lf 14227767340))) (node (node (node (lf 7158066364012550996100) (lf 14227947604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 666607517010395144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3342667) (lf 6789149506826970382372) (lf 3342667) (lf 3342667))) (node (node (lf 647179) (lf 981870487385358364) (lf 647179) (lf 647179)) (node (lf 105015642742935) (lf 963872581550260282) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 855758700689211400) (lf 123710025195727) (lf 123710025195727)) (node (lf 3187075) (lf 828753598283710502) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044238822162438) (lf 116555346772008) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864796144030826654) (lf 963880278534307912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8121147479) (lf 7231871351402665394188) (lf 8121147479) (lf 8121147479)) (node (lf 954873081225707592) (lf 7969876249829001691198) (lf 954873081225707592) (lf 954873081225707592))) (node (node (lf 2886000675) (lf 117654858416172) (lf 2886000675) (lf 2886000675)) (node (lf 119860593516682) (lf 8486511197877514797142) (lf 119860593516682) (lf 119860593516682)) (node (lf 3277079) (lf 882786896194338836) (lf 3277079) (lf 3277079)) (lf 123157382692916))) (node (node (node (lf 11074117765) (lf 15033253984) (lf 11074117765) (lf 11074117765)) (node (lf 11215841098488869093392) (lf 98964503085108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287348809) (lf 6272586614173472079880) (lf 53332287348809) (lf 53332287348809)) (node (lf 3359063) (lf 855774093315014692) (lf 3359063) (lf 3359063))) (node (node (lf 1695903) (lf 116553870049320) (lf 1695903) (lf 1695903)) (node (lf 35737953542185) (lf 900825487046672448) (lf 35737953542185) (lf 35737953542185)) (node (lf 6913040483) (lf 7969903241739952013320) (lf 6913040483) (lf 6913040483)) (node (lf 12483387450) (lf 972870983906361386) (lf 12483387450) (lf 12483387450))) (node (node (lf 120409073885339) (lf 8456585256) (lf 120409073885339) (lf 120409073885339)) (node (lf 1017928978064244931) (lf 1117002666804592712) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 8120901689) (lf 7231952416195958210572) (lf 8120901689) (lf 8120901689)) (node (lf 109961632350236) (lf 999910174259494982) (lf 109961632350236) (lf 109961632350236))) (node (node (lf 88253503491431971867082756) (lf 136347495776300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6375989323) (lf 1117012562409193562) (lf 6375989323) (lf 6375989323)) (node (lf 3260711) (lf 6789140491931134230550) (lf 3260711) (lf 3260711)) (lf 12214681654))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548240924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 900819987743703094) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 6789149491433807593480) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457381) (lf 7969876235535350530084) (lf 3457381) (lf 3457381))) (node (node (lf 1812127763) (lf 1008906378532012072) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261812) (lf 8043744292016778559552) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504007335) (lf 7453151215494289850380) (lf 15504007335) (lf 15504007335)) (node (lf 16644104312) (lf 972878680487821360) (lf 16644104312) (lf 16644104312))) (node (node (lf 2080595991) (lf 100062269456428) (lf 2080595991) (lf 2080595991)) (node (lf 116561655931012) (lf 123152416637004) (lf 116561655931012) (lf 116561655931012)) (node (lf 794689) (lf 7969903243938975268876) (lf 794689) (lf 794689)) (lf 622632)) (node (node (lf 1035927981531652230) (lf 864790091615698996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430150867) (lf 1117015861346893920) (lf 14430150867) (lf 14430150867)) (node (lf 3391797) (lf 882787995034877974) (lf 3391797) (lf 3391797)) (lf 117660629778496)))) (node (node (node (node (lf 1204357) (lf 14630469708) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 8265096207105371308084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 119311307415701) (lf 630578719320277000) (lf 119311307415701) (lf 119311307415701)) (node (lf 3342661) (lf 84667093352474) (lf 3342661) (lf 3342661))) (node (node (lf 81000833945388945089052676) (lf 900805692481929244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772698647) (lf 9150620988537844842550) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060489179290) (lf 74772159791112) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359091) (lf 91264163119142) (lf 3359091) (lf 3359091))) (node (node (lf 117108525670533) (lf 1117002666804314152) (lf 117108525670533) (lf 117108525670533)) (node (lf 96114251527134608856825886) (lf 981894675969966152) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 679987) (lf 738667307924226060) (lf 679987) (lf 679987)) (node (lf 6711246859) (lf 101160439038008) (lf 6711246859) (lf 6711246859))) (node (node (lf 15100780689) (lf 126450682921004) (lf 15100780689) (lf 15100780689)) (node (lf 119310502109321) (lf 116555346903124) (lf 119310502109321) (lf 119310502109321)) (node (lf 3162383) (lf 747678909386244116) (lf 3162383) (lf 3162383)) (lf 819244))) (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 1008905279289163828) (lf 4228243499) (lf 4228243499)) (node (lf 135804250415255) (lf 5682272789415183171592) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490125) (lf 7453232293481722200100) (lf 3490125) (lf 3490125))) (node (node (lf 1187979) (lf 9150593952646429409308) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 1008908577824047162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099679) (lf 882780298453483528) (lf 122610245099679) (lf 122610245099679)) (node (lf 3383707) (lf 8191237165519779430438) (lf 3383707) (lf 3383707))) (node (node (lf 819742003734659206) (lf 1035947767908483112) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047669808) (lf 9150566955237920948296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8523800631) (lf 747674511339733004) (lf 8523800631) (lf 8523800631)) (node (lf 1008923973335646294) (lf 972881979022901310) (lf 1008923973335646294) (lf 1008923973335646294))) (node (node (lf 15235063971) (lf 1117012562409111596) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1117010363385938006) (lf 44535388921869) (lf 44535388921869)) (node (lf 3195163) (lf 81371243003924) (lf 3195163) (lf 3195163)) (lf 136351522422836))) (node (node (node (lf 13221798021) (lf 868452) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 837769592960401462) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 6272631650169745866760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3342681) (lf 90165322580004) (lf 3342681) (lf 3342681))) (node (node (lf 1140957193) (lf 7113900072) (lf 1140957193) (lf 1140957193)) (node (lf 11511056563710617616424) (lf 1008911876090331200) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15504007331) (lf 8191327221019652587528) (lf 15504007331) (lf 15504007331)) (node (lf 14228185172) (lf 882798990151155754) (lf 14228185172) (lf 14228185172))) (node (node (lf 8043618171440365453450) (lf 98961147199532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 116555346772044) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711884985) (lf 7969849200743446724620) (lf 16711884985) (lf 16711884985)) (node (lf 119857237147676) (lf 999917870841004102) (lf 119857237147676) (lf 119857237147676))) (node (node (lf 98967120789636) (lf 7822239241346715402292) (lf 98967120789636) (lf 98967120789636)) (node (lf 7449862223) (lf 1117012562409242714) (lf 7449862223) (lf 7449862223)) (node (lf 3162411) (lf 747680004737122326) (lf 3162411) (lf 3162411)) (lf 109963645616186))) (node (node (node (lf 900799099506311300) (lf 1035913683047645212) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387139475112869908) (lf 1116992771199696950) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1117012018962530504) (lf 747672310303211528) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3408231) (lf 972867685371658276) (lf 3408231) (lf 3408231))) (node (node (lf 14161191059) (lf 900822184887795752) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 963875881829974080) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892553) (lf 666609718046916620) (lf 1892553) (lf 1892553)) (node (lf 1138814) (lf 107757508788272) (lf 1138814) (lf 1138814))) (node (node (lf 6375596055) (lf 102263037575212) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 7114358860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3252619) (lf 6051207677487115059220) (lf 3252619) (lf 3252619)) (lf 15033172008)) (node (node (lf 22542605918217) (lf 7822320306140008218676) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 136347495776356) (lf 14698602707) (lf 14698602707)) (node (lf 3522869) (lf 82468741365782) (lf 3522869) (lf 3522869)) (lf 126456722931776))))) (node (node (node (node (node (lf 286725) (lf 116561655005256) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 9150485879449511854132) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 1117019159881777254) (lf 1744981) (lf 1744981)) (node (lf 3277113) (lf 7453223280784909303834) (lf 3277113) (lf 3277113))) (node (node (lf 106507) (lf 7896017197248293535772) (lf 106507) (lf 106507)) (node (lf 101716973740181) (lf 954863185017077814) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 6789167505832317108232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391851) (lf 972867686848200740) (lf 3391851) (lf 3391851))) (node (node (lf 14161240211) (lf 1116994970222805032) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454618) (lf 1008911876358930496) (lf 104466155454618) (lf 104466155454618)) (node (lf 1630363545429098570) (lf 675616915288408076) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 100064886702120) (lf 118753162035248) (lf 100064886702120) (lf 100064886702120))) (node (node (lf 1826975) (lf 105560230330412) (lf 1826975) (lf 1826975)) (node (lf 40136939708425) (lf 136347495776332) (lf 40136939708425) (lf 40136939708425)) (node (lf 3211529) (lf 6789140490831622602772) (lf 3211529) (lf 3211529)) (lf 1032232))) (node (node (node (lf 1597575) (lf 16643981388) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 954862085505450036) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551593620) (lf 6051198663690790535176) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293511) (lf 8191210137324945391642) (lf 3293511) (lf 3293511))) (node (node (lf 79174300680324) (lf 85768618475548) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015777091751) (lf 7379562422871689527354) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701915) (lf 828737102924939272) (lf 69825498701915) (lf 69825498701915)) (node (lf 3539315) (lf 7010591501604692099110) (lf 3539315) (lf 3539315))) (node (node (lf 954862087519248530) (lf 6711509032) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115691372703) (lf 109959619117128) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859795) (lf 7453223273088327909388) (lf 1859795) (lf 1859795)) (node (lf 98963160465419) (lf 8191264197013148352568) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 123158188507292) (lf 1035944469373550636) (lf 123158188507292) (lf 123158188507292)) (node (lf 58829174317131) (lf 1035944470984310868) (lf 58829174317131) (lf 58829174317131)) (node (lf 3326223) (lf 855765297221992468) (lf 3326223) (lf 3326223)) (lf 100067638165556))) (node (node (node (lf 2483200005) (lf 123159932829786) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 1035926877187637300) (lf 11745452199) (lf 11745452199)) (node (lf 1108004270019068054) (lf 6789077433839769534472) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3342673) (lf 7010528450110397169700) (lf 3342673) (lf 3342673))) (node (node (lf 1302667) (lf 1035913684658733084) (lf 1302667) (lf 1302667)) (node (lf 1515577) (lf 102263037968442) (lf 1515577) (lf 1515577)) (node (lf 1008928926440472734) (lf 882780301137838088) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 1105960) (lf 7969903258232626429990) (lf 1105960) (lf 1105960))) (node (node (lf 50031738724379) (lf 123152416636968) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 9150593976835685220424) (lf 5033730115) (lf 5033730115)) (node (lf 16712130775) (lf 7969759128750899150860) (lf 16712130775) (lf 16712130775)) (node (lf 8456585227) (lf 999906875724578884) (lf 8456585227) (lf 8456585227))) (node (node (lf 15235113123) (lf 1117015860944044076) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920055308) (lf 1117010363788755030) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3440925) (lf 6272586621870053474326) (lf 3440925) (lf 3440925)) (lf 12214435894))) (node (node (node (lf 581639) (lf 15436071014) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 8043645207327418089526) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 7453223270889304653832) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490139) (lf 828752496758816804) (lf 3490139) (lf 3490139))) (node (node (lf 5436219409) (lf 954862082686615592) (lf 5436219409) (lf 5436219409)) (node (lf 136901614297269) (lf 7896161332227578953792) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603336999258325028) (lf 6124985642184786214924) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 15033491552) (lf 7969903260431649685546) (lf 15033491552) (lf 15033491552))) (node (node (lf 1279038238836817932) (lf 98962757812268) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853827) (lf 1035945568885194828) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438225983) (lf 8191237151226128269324) (lf 69826438225983) (lf 69826438225983)) (node (lf 10470015004) (lf 999910175333400650) (lf 10470015004) (lf 10470015004))) (node (node (lf 88858040197222780681601030) (lf 819754096684089396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396576851988690042896) (lf 1117015860944076896) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178801) (lf 82468070096918) (lf 3178801) (lf 3178801)) (lf 12483067962)))) (node (node (node (node (lf 548875) (lf 13422592072) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1008905279020564532) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 5682227753418909384712) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162431) (lf 7453232287984164061210) (lf 3162431) (lf 3162431))) (node (node (lf 1155211) (lf 810733703289798684) (lf 1155211) (lf 1155211)) (node (lf 101167217918100) (lf 963870384271835190) (lf 101167217918100) (lf 101167217918100)) (node (lf 1558295504352788506) (lf 765686708812726280) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3539307) (lf 7231889380094826070054) (lf 3539307) (lf 3539307))) (node (node (lf 46732801187861) (lf 1116998268757737512) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 1008911878103760960) (lf 1564735) (lf 1564735)) (node (lf 61030076833839) (lf 6272586616372495335436) (lf 61030076833839) (lf 61030076833839)) (node (lf 6711214091) (lf 855785088968278072) (lf 6711214091) (lf 6711214091))) (node (node (lf 12819095703) (lf 1008916274136809516) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 981901275455766612) (lf 48933703852101) (lf 48933703852101)) (node (lf 3326217) (lf 738671708118220820) (lf 3326217) (lf 3326217)) (lf 12885426220))) (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 963869283418030132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 7010429355525432049672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162443) (lf 84667764621338) (lf 3162443) (lf 3162443))) (node (node (lf 647185) (lf 9150539909450900865052) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 7896107285733515526202) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 8191183105831576469512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3449251) (lf 828753596270444582) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1008922871206674472) (lf 1237015) (lf 1237015)) (node (lf 864796144299327662) (lf 954873080621727816) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 2023543) (lf 738667312084975628) (lf 2023543) (lf 2023543)) (node (lf 105559827677195) (lf 999900279728750648) (lf 105559827677195) (lf 105559827677195))) (node (node (lf 1335331) (lf 981902372551442476) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 981902373625217110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3162391) (lf 828743700665794580) (lf 3162391) (lf 3162391)) (lf 116560312827956))) (node (node (node (lf 11074084997) (lf 14630764634) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 1035926877456089140) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 7969669054559328321544) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473749) (lf 7969759141945038684196) (lf 3473749) (lf 3473749))) (node (node (lf 1433735) (lf 100059182366760) (lf 1433735) (lf 1433735)) (node (lf 35737953558569) (lf 7896107289032050409536) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338129) (lf 999873890375745544) (lf 6510338129) (lf 6510338129)) (node (lf 12214919222) (lf 828755793683021866) (lf 12214919222) (lf 12214919222))) (node (node (lf 87421711769747) (lf 1117019159478976552) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 1117002666804543560) (lf 15235326147) (lf 15235326147)) (node (lf 16577650871) (lf 909804095509233676) (lf 16577650871) (lf 16577650871)) (node (lf 100066027552796) (lf 999906875724660804) (lf 100066027552796) (lf 100066027552796))) (node (node (lf 55528357437477) (lf 8456536108) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 1008926171754922074) (lf 6376005711) (lf 6376005711)) (node (lf 3162407) (lf 6125057705276382412822) (lf 3162407) (lf 3162407)) (lf 123157516910646))) (node (node (node (lf 1122313) (lf 85764860084252) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 900819986133090358) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 738665113061720072) (lf 136904298930391) (lf 136904298930391)) (node (lf 3375461) (lf 882795691616272420) (lf 3375461) (lf 3375461))) (node (node (lf 1204243) (lf 1116991671687872552) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780468) (lf 954868681233039424) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13208400242012121219142) (lf 7010429357724455305228) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 1138788) (lf 882806686598234160) (lf 1138788) (lf 1138788))) (node (node (lf 10537312397) (lf 98964502642732) (lf 10537312397) (lf 10537312397)) (node (lf 109964384813188) (lf 119855223881804) (lf 109964384813188) (lf 109964384813188)) (node (lf 1040449) (lf 972854491232124940) (lf 1040449) (lf 1040449)) (lf 12482723880)) (node (node (lf 819750800901554310) (lf 8265006135112823734324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 1035951068054077536) (lf 5839167571) (lf 5839167571)) (node (lf 3309873) (lf 7231952421693516349462) (lf 3309873) (lf 3309873)) (lf 109964048269376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422805064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1116991671688069172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 630578717843881992) (lf 119311307530437) (lf 119311307530437)) (node (lf 3408193) (lf 765696602269892634) (lf 3408193) (lf 3408193))) (node (node (lf 1155085) (lf 8486322014807327686684) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1008906380545622070) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 882780298319101960) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309935) (lf 7969759143044550311974) (lf 3309935) (lf 3309935))) (node (node (lf 117108525670547) (lf 963880277192015912) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576148527) (lf 1116998268758081600) (lf 34638576148527) (lf 34638576148527)) (node (lf 974899) (lf 693631315811188748) (lf 974899) (lf 974899)) (node (lf 9329164328) (lf 882806687403638840) (lf 9329164328) (lf 9329164328))) (node (node (lf 15100797085) (lf 119852807847980) (lf 15100797085) (lf 15100797085)) (node (lf 12101460473106039095364) (lf 9150593983432754987092) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 3260685) (lf 6789149498030877360148) (lf 3260685) (lf 3260685)) (lf 14362001452))) (node (node (node (lf 1089541) (lf 136353669906516) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 981883681927544884) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 7969660047360073564168) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3375437) (lf 7010510435711887654948) (lf 3375437) (lf 3375437))) (node (node (lf 647175) (lf 981870489130188828) (lf 647175) (lf 647175)) (node (lf 135802505322663) (lf 963872583295090746) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195679) (lf 855758701360300040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3219847) (lf 882796791127900198) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044239291965446) (lf 116556688949288) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 860289795624386718) (lf 9150548940839411433544) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8121147447) (lf 7453232280287582666764) (lf 8121147447) (lf 8121147447)) (node (lf 1035937874518523976) (lf 104458973921342) (lf 1035937874518523976) (lf 1035937874518523976))) (node (node (lf 11208532131) (lf 117656200593452) (lf 11208532131) (lf 11208532131)) (node (lf 119860392116362) (lf 1008923972731666518) (lf 119860392116362) (lf 119860392116362)) (node (lf 3293463) (lf 7969876226739257507860) (lf 3293463) (lf 3293463)) (lf 12080414772))) (node (node (node (lf 13221601413) (lf 136354475212896) (lf 13221601413) (lf 13221601413)) (node (lf 11215908654132681310224) (lf 1116991672091082804) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769431) (lf 6789095448238279049224) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490135) (lf 882795691481890852) (lf 3490135) (lf 3490135))) (node (node (lf 1695919) (lf 117653515894824) (lf 1695919) (lf 1695919)) (node (lf 66524816023605) (lf 954868679756578880) (lf 66524816023605) (lf 66524816023605)) (node (lf 7181475939) (lf 972852292208951304) (lf 7181475939) (lf 7181475939)) (node (lf 12886007872) (lf 7231952432688632627242) (lf 12886007872) (lf 12886007872))) (node (node (lf 120409073868947) (lf 136347898544168) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 109959619362888) (lf 1613893) (lf 1613893)) (node (lf 1693419988264353848) (lf 7453313345080875483148) (lf 1693419988264353848) (lf 1693419988264353848)) (node (lf 10469605404) (lf 118753162035270) (lf 10469605404) (lf 10469605404))) (node (node (lf 98967120789636) (lf 136347898544172) (lf 98967120789636) (lf 98967120789636)) (node (lf 7449731147) (lf 119855223963738) (lf 7449731147) (lf 7449731147)) (node (lf 3309863) (lf 7010501420816051503126) (lf 3309863) (lf 3309863)) (lf 136351656640566))) (node (node (node (lf 79791760605864921497911300) (lf 810733698323677212) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579221) (lf 900819989488533558) (lf 31339638579221) (lf 31339638579221)) (node (lf 136903762026697) (lf 7231871349203642138632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3506533) (lf 8191237164420267802660) (lf 3506533) (lf 3506533))) (node (node (lf 10134659219) (lf 100062269456424) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 963875880085143616) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 666609716033650700) (lf 16577781927) (lf 16577781927)) (node (lf 16644137080) (lf 101162452189232) (lf 16644137080) (lf 16644137080))) (node (node (lf 4228112411) (lf 1116992771199516716) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 1117015860944044108) (lf 56630687899719) (lf 56630687899719)) (node (lf 3187075) (lf 909804097925365772) (lf 3187075) (lf 3187075)) (lf 14227767336)) (node (node (lf 8486322024707295297670) (lf 9150449850652492824628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698586323) (lf 126450951569508) (lf 14698586323) (lf 14698586323)) (node (lf 3424565) (lf 7453367393773962166294) (lf 3424565) (lf 3424565)) (lf 119859653066816)))) (node (node (node (node (lf 1335429) (lf 15033172044) (lf 1335429) (lf 1335429)) (node (lf 95668988559498) (lf 954862083760619572) (lf 95668988559498) (lf 95668988559498)) (node (lf 118761551708356) (lf 7453115184498247565320) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162439) (lf 999883785980215322) (lf 3162439) (lf 3162439))) (node (node (lf 81000834017446539126980612) (lf 8265042150715703230492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1035927978309894198) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 972852292208689160) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391859) (lf 909818389160394790) (lf 3391859) (lf 3391859))) (node (node (lf 117110136348821) (lf 109959619084328) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405495) (lf 1008916274136842312) (lf 106115691405495) (lf 106115691405495)) (node (lf 1666396739890462770) (lf 6789140486433576091660) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 136348502523948) (lf 972878680487936056) (lf 136348502523948) (lf 136348502523948))) (node (node (lf 15101075613) (lf 7114162220) (lf 15101075613) (lf 15101075613)) (node (lf 13490495625) (lf 1117009263874310228) (lf 13490495625) (lf 13490495625)) (node (lf 3211535) (lf 765693303735009300) (lf 3211535) (lf 3211535)) (lf 15435874348))) (node (node (node (lf 4630585349) (lf 14362116182) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 8486511179185817124916) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631447) (lf 6051207670890045292552) (lf 122609976631447) (lf 122609976631447)) (node (lf 3539277) (lf 7969741127546529169444) (lf 3539277) (lf 3539277))) (node (node (lf 1187975) (lf 1008892086894460956) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 1008908579568877626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708973774) (lf 7453367386077380771848) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473791) (lf 909818389160575014) (lf 3473791) (lf 3473791))) (node (node (lf 963857191810515078) (lf 1117012562409111592) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575609) (lf 981894678385999944) (lf 12953575609) (lf 12953575609)) (node (lf 7986798679) (lf 6789167508031340363788) (lf 7986798679) (lf 7986798679)) (node (lf 136348502524004) (lf 999903577189777470) (lf 136348502524004) (lf 136348502524004))) (node (node (lf 11476983971) (lf 119855223881772) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 117656200708182) (lf 42336231399437) (lf 42336231399437)) (node (lf 3244315) (lf 909808493958610964) (lf 3244315) (lf 3244315)) (lf 12080627764))) (node (node (node (lf 1105927) (lf 16643981412) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 9150422830154240180278) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 738665108900970504) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359067) (lf 972867685371478052) (lf 3359067) (lf 3359067))) (node (node (lf 3288473613) (lf 136347495268392) (lf 3288473613) (lf 3288473613)) (node (lf 11511308769138242404404) (lf 105559827775552) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 126459072495778) (lf 972852293685411848) (lf 126459072495778) (lf 126459072495778)) (node (lf 14228217940) (lf 882798990822244394) (lf 14228217940) (lf 14228217940))) (node (node (lf 8043618172539877081226) (lf 954862082686615596) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 1117009263874179148) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905708208312) (lf 882782497476739084) (lf 136905708208312) (lf 136905708208312)) (node (lf 10469802012) (lf 118754638495814) (lf 10469802012) (lf 10469802012))) (node (node (lf 98967120789636) (lf 7896026217641687826484) (lf 98967120789636) (lf 98967120789636)) (node (lf 14966972619) (lf 119855224012890) (lf 14966972619) (lf 14966972619)) (node (lf 3195179) (lf 6789149499130388987926) (lf 3195179) (lf 3195179)) (lf 12482871354))) (node (node (node (lf 900799099506311300) (lf 1116978477548273692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363446580124630417428) (lf 100064014467126) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1117015867454570696) (lf 7969741112153366380552) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3424615) (lf 7969903257133114802212) (lf 3424615) (lf 3424615))) (node (node (lf 10403111059) (lf 102259682132008) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 981890278594658368) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711999689) (lf 6124994649384040972300) (lf 16711999689) (lf 16711999689)) (node (lf 2953117707) (lf 972885277557686320) (lf 2953117707) (lf 2953117707))) (node (node (lf 6375858207) (lf 954868679756480556) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 136347495727180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3318163) (lf 6051225691885624573972) (lf 3318163) (lf 3318163)) (lf 819240)) (node (node (lf 31339370061863) (lf 7896107282434980642868) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430134467) (lf 8456585316) (lf 14430134467) (lf 14430134467)) (node (lf 3408183) (lf 909809593470238742) (lf 3408183) (lf 3408183)) (lf 12885770304))))) (node (node (node (node (node (lf 548869) (lf 117661166649416) (lf 548869) (lf 548869)) (node (lf 31338833158153) (lf 900818889976905780) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933972369429) (lf 136347898544234) (lf 48933972369429) (lf 48933972369429)) (node (lf 3359035) (lf 7969732114849716273178) (lf 3359035) (lf 3359035))) (node (node (lf 221195) (lf 810733701544968220) (lf 221195) (lf 221195)) (node (lf 99517816152213) (lf 8265105215404137693238) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 7231889363602151653384) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3441003) (lf 999889284612472868) (lf 3441003) (lf 3441003))) (node (node (lf 7748434236364146507923) (lf 102263037575208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466155389082) (lf 8486511185782886891584) (lf 104466155389082) (lf 104466155389082)) (node (lf 1630363545429098538) (lf 8191029985643268849676) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 105557411561483) (lf 118754638495792) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 10671579287) (lf 1116998268757737516) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 8456585292) (lf 48933703852103) (lf 48933703852103)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913)) (lf 12080021548))) (node (node (node (lf 1204363) (lf 1032268) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8043744285419708792884) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 6124985639985762959368) (lf 1761367) (lf 1761367)) (node (lf 3342663) (lf 882790194058133530) (lf 3342663) (lf 3342663))) (node (node (lf 85771571798154) (lf 1116978477548535836) (lf 85771571798154) (lf 85771571798154)) (node (lf 105015777091735) (lf 7822284280641524072506) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701911) (lf 7453313342881852227592) (lf 69825498701911) (lf 69825498701911)) (node (lf 3252619) (lf 7231952430489609371686) (lf 3252619) (lf 3252619))) (node (node (lf 954862087049461892) (lf 136347495530536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911309487) (lf 8486457146985404858440) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859763) (lf 738667310071709708) (lf 1859763) (lf 1859763)) (node (lf 1116991672695062580) (lf 972878680488017976) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 1008911880251736208) (lf 116555346772012) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 58829979623499) (lf 1117009263874359380) (lf 58829979623499) (lf 58829979623499)) (node (lf 3178773) (lf 909808493555744788) (lf 3178773) (lf 3178773)) (lf 105565196386356))) (node (node (node (lf 4630683653) (lf 14630551642) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 98963160858676) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568621101206) (lf 7231799291609604079624) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3375445) (lf 7231889378995314442276) (lf 3375445) (lf 3375445))) (node (node (lf 1433739) (lf 1116978477548781596) (lf 1433739) (lf 1433739)) (node (lf 35737953558581) (lf 1116994970625966138) (lf 35737953558581) (lf 35737953558581)) (node (lf 1004422578034032798) (lf 909801896486158344) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 1138728) (lf 972868784883367974) (lf 1138728) (lf 1138728))) (node (node (lf 85231410240267290920763402) (lf 123153758814248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 1008916276150272072) (lf 5033746499) (lf 5033746499)) (node (lf 16712130743) (lf 828739301008605196) (lf 16712130743) (lf 16712130743)) (node (lf 10469310492) (lf 107759522070596) (lf 10469310492) (lf 10469310492))) (node (node (lf 1351717) (lf 123153758814252) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1008926170010091610) (lf 1695823) (lf 1695823)) (node (lf 3490077) (lf 693636809208578070) (lf 3490077) (lf 3490077)) (lf 116560447045686))) (node (node (node (lf 1122439) (lf 16643981418) (lf 1122439) (lf 1122439)) (node (lf 12550856883) (lf 864791190724673590) (lf 12550856883) (lf 12550856883)) (node (lf 119311441764553) (lf 738665111048454152) (lf 119311441764553) (lf 119311441764553)) (node (lf 3318163) (lf 7969822192339821985828) (lf 3318163) (lf 3318163))) (node (node (lf 9731940489) (lf 1008905279020367912) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 8043735284817523802176) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848296484) (lf 6272559594774731063308) (lf 195719848296484) (lf 195719848296484)) (node (lf 15033171979) (lf 972870985383084074) (lf 15033171979) (lf 15033171979))) (node (node (lf 156132597465100) (lf 1035926877187244076) (lf 156132597465100) (lf 156132597465100)) (node (lf 117111478853765) (lf 1117010363385823308) (lf 117111478853765) (lf 117111478853765)) (node (lf 14093884494345342271550) (lf 882782500161093644) (lf 14093884494345342271550) (lf 14093884494345342271550)) (node (lf 360488) (lf 999917870841004112) (lf 360488) (lf 360488))) (node (node (lf 88859811084653856798556166) (lf 864790089602433076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396644407632502292496) (lf 123153758847072) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3211569) (lf 909809593067372566) (lf 3211569) (lf 3211569)) (lf 126456320278586)))) (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (node (lf 58827026571307) (lf 98962758008884) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522515988) (lf 6051162634893771505672) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244351) (lf 747682205907861530) (lf 3244351) (lf 3244351))) (node (node (lf 1269899) (lf 7379517370382741323804) (lf 1269899) (lf 1269899)) (node (lf 828761849185206420) (lf 8265123229802647207990) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245066955) (lf 7969759126551875895304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162479) (lf 765703200816054310) (lf 3162479) (lf 3162479))) (node (node (lf 10182836931262867980292) (lf 105561572507688) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738356244535) (lf 1035933474257403968) (lf 35738356244535) (lf 35738356244535)) (node (lf 13503516619794991923246) (lf 693631311650439180) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 136347495235595) (lf 855785089639366712) (lf 136347495235595) (lf 136347495235595))) (node (node (lf 14966579351) (lf 109957874253868) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 1008922871475208276) (lf 44535120437257) (lf 44535120437257)) (node (lf 3178765) (lf 7969732111551181389844) (lf 3178765) (lf 3178765)) (lf 13422362668))) (node (node (node (lf 1597587) (lf 14227898452) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 963869284760207412) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 7231790284410349322248) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195211) (lf 6272640672762163413028) (lf 3195211) (lf 3195211))) (node (node (lf 253963) (lf 954848891365916700) (lf 253963) (lf 253963)) (node (lf 105015642841255) (lf 900822188511789114) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658228184424395685918) (lf 828737105609293832) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473785) (lf 7969822193439333613606) (lf 3473785) (lf 3473785))) (node (node (lf 10256632915856606773254) (lf 116554944118824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144299327646) (lf 963880278131654728) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8523817079) (lf 6272640659568023879692) (lf 8523817079) (lf 8523817079)) (node (lf 105561572507659) (lf 882809985267433534) (lf 105561572507659) (lf 105561572507659))) (node (node (lf 2617548835) (lf 1008923970718318636) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 981902374967394390) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3211543) (lf 7969822183543728963604) (lf 3211543) (lf 3211543)) (lf 117659824472116))) (node (node (node (lf 13221568645) (lf 15033204832) (lf 13221568645) (lf 13221568645)) (node (lf 26941055115281) (lf 1035926878798266420) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106603593) (lf 675614718278418440) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490133) (lf 8191120070829955956772) (lf 3490133) (lf 3490133))) (node (node (lf 1695879) (lf 105557411594280) (lf 1695879) (lf 1695879)) (node (lf 66524816023607) (lf 900825485301841984) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101321433) (lf 74774173237256) (lf 15101321433) (lf 15101321433)) (node (lf 12214951990) (lf 882798990016774186) (lf 12214951990) (lf 12214951990))) (node (node (lf 102815008792731) (lf 126452293746728) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 109959619313736) (lf 14161633475) (lf 14161633475)) (node (lf 1117028512710705334) (lf 76971183046668) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 102265050841116) (lf 972885279034245188) (lf 102265050841116) (lf 102265050841116))) (node (node (lf 55528894308389) (lf 126450951569452) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 1035947767908565082) (lf 7449747535) (lf 7449747535)) (node (lf 3211559) (lf 6272631657866327261206) (lf 3211559) (lf 3211559)) (lf 12214632502))) (node (node (node (lf 40134926016521) (lf 810733698323644444) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550824083) (lf 7896107283534492270646) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 6272640657369000624136) (lf 136903762043081) (lf 136903762043081)) (node (lf 3391845) (lf 7453367401470543560740) (lf 3391845) (lf 3391845))) (node (node (lf 1543675923) (lf 98964502642728) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475188) (lf 9150539929242110165056) (lf 136351858475188) (lf 136351858475188)) (node (lf 13208400242012121219110) (lf 7231790286609372577804) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 15436144742) (lf 909828284765110320) (lf 15436144742) (lf 15436144742))) (node (node (lf 86321998758028) (lf 864791188308672556) (lf 86321998758028) (lf 86321998758028)) (node (lf 954873085387358340) (lf 123152013983820) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 991329) (lf 76973196492812) (lf 991329) (lf 991329)) (lf 12885426216)) (node (node (lf 1035923583015338118) (lf 864790091213045812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 1117015860944126048) (lf 6107603027) (lf 6107603027)) (node (lf 3326257) (lf 828744799506333718) (lf 3326257) (lf 3326257)) (lf 12885524544)))) (node (node (node (node (lf 1106053) (lf 14227767372) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 98964502839348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 6789032397843495747592) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 7010528444612839030810) (lf 3547567) (lf 3547567))) (node (node (lf 42334217805837) (lf 837755301054070812) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638441930791) (lf 1116992771199893558) (lf 34638441930791) (lf 34638441930791)) (node (lf 122060489244874) (lf 74771488702472) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342703) (lf 828753594659766310) (lf 3342703) (lf 3342703))) (node (node (lf 117110136283283) (lf 1008916274136809512) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705591) (lf 105561572851776) (lf 69823216705591) (lf 69823216705591)) (node (lf 811091) (lf 6125057699778824273932) (lf 811091) (lf 811091)) (node (lf 98959536521227) (lf 7969876246530466807864) (lf 98959536521227) (lf 98959536521227))) (node (node (lf 15101075615) (lf 123151745384492) (lf 15101075615) (lf 15101075615)) (node (lf 12101460469257547055112) (lf 1008922873220038740) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3293453) (lf 7010510426915794632724) (lf 3293453) (lf 3293453)) (lf 14630469676))) (node (node (node (lf 872488965) (lf 14228111444) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 9150566944242804670516) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 8191020976244990836744) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440973) (lf 7231871364596804927524) (lf 3440973) (lf 3440973))) (node (node (lf 647199) (lf 1008892085149630492) (lf 647199) (lf 647199)) (node (lf 135802505322647) (lf 8486484160886587736122) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 7969849198544423469064) (lf 123710025162959) (lf 123710025162959)) (node (lf 3416479) (lf 882796791798988838) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546408279781031942) (lf 1117010363385823272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 963880279876485192) (lf 1581121) (lf 1581121)) (node (lf 8523800679) (lf 747674509326467084) (lf 8523800679) (lf 8523800679)) (node (lf 109960223506504) (lf 972881979022819390) (lf 109960223506504) (lf 109960223506504))) (node (node (lf 11476967587) (lf 1008926169741606956) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 1035945568885309526) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3326231) (lf 81369229738004) (lf 3326231) (lf 3326231)) (lf 126455917625396))) (node (node (node (lf 11074183301) (lf 15033417824) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 7379535399074901999670) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 7010456377123196321800) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178841) (lf 90164651491364) (lf 3178841) (lf 3178841))) (node (node (lf 7600842271574581133446) (lf 119852807585832) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 66524279119913) (lf 963875879145537600) (lf 66524279119913) (lf 66524279119913)) (node (lf 7181492323) (lf 999873890375827464) (lf 7181492323) (lf 7181492323)) (node (lf 13422878792) (lf 828755795293700138) (lf 13422878792) (lf 13422878792))) (node (node (lf 6862900449933387776138) (lf 819754091852234796) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734412161093) (lf 1117002667207360584) (lf 46734412161093) (lf 46734412161093)) (node (lf 16712130777) (lf 828739302619283468) (lf 16712130777) (lf 16712130777)) (node (lf 116558702215196) (lf 122052099571782) (lf 116558702215196) (lf 116558702215196))) (node (node (lf 12080947362) (lf 7084369478396991160372) (lf 12080947362) (lf 12080947362)) (node (lf 6375989319) (lf 1035947768177016922) (lf 6375989319) (lf 6375989319)) (node (lf 3326247) (lf 7231862349700968775702) (lf 3326247) (lf 3326247)) (lf 12214845494))) (node (node (node (lf 9740205152083120300038) (lf 963856087935975452) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339638464533) (lf 1008906378532192310) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930377) (lf 747672309632122888) (lf 136904298930377) (lf 136904298930377)) (node (lf 3539301) (lf 882795694300626980) (lf 3539301) (lf 3539301))) (node (node (lf 10403094675) (lf 1116992771199516712) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 963875880487796800) (lf 34638576050203) (lf 34638576050203)) (node (lf 135255434215590) (lf 7969660049559096819724) (lf 135255434215590) (lf 135255434215590)) (node (lf 1106046) (lf 972881979022753840) (lf 1106046) (lf 1106046))) (node (node (lf 6375596059) (lf 100064014286892) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 123153758814284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3195139) (lf 76973196574732) (lf 3195139) (lf 3195139)) (lf 14362001448)) (node (node (lf 26940786663461) (lf 864790092957876276) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 1117019159478976612) (lf 14295916739) (lf 14295916739)) (node (lf 3473717) (lf 882787995705966614) (lf 3473717) (lf 3473717)) (lf 123158187999296)))) (node (node (node (node (lf 1597573) (lf 819276) (lf 1597573) (lf 1597573)) (node (lf 102266259726474) (lf 8486457135990288580660) (lf 102266259726474) (lf 102266259726474)) (node (lf 118761551708308) (lf 630578719991365640) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211591) (lf 7231952423892539605018) (lf 3211591) (lf 3211591))) (node (node (lf 81000834017453136196747268) (lf 900805695837372444) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407855654) (lf 1116992771199942710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999919527894007962) (lf 74774173057032) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424627) (lf 91264834207782) (lf 3424627) (lf 3424627))) (node (node (lf 117110136283269) (lf 116553870311464) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691405487) (lf 1035937872303718472) (lf 106115691405487) (lf 106115691405487)) (node (lf 2023651) (lf 7010501415318493364236) (lf 2023651) (lf 2023651)) (node (lf 136347495268363) (lf 999900278654812216) (lf 136347495268363) (lf 136347495268363))) (node (node (lf 15101075601) (lf 136347495530540) (lf 15101075601) (lf 15101075601)) (node (lf 14564270217) (lf 116556689080404) (lf 14564270217) (lf 14564270217)) (node (lf 3244303) (lf 765693305211404308) (lf 3244303) (lf 3244303)) (lf 868396))) (node (node (node (lf 1409392645) (lf 126458199326806) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 1008905279691817012) (lf 4228243495) (lf 4228243495)) (node (lf 135804653068439) (lf 6124994647185017716744) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178833) (lf 747687705479266340) (lf 3178833) (lf 3178833))) (node (node (lf 1302673) (lf 1035913683048103964) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 1116994970223149114) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265145767599913156766) (lf 882780299124572168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1105931) (lf 91264834388006) (lf 1105931) (lf 1105931))) (node (node (lf 963870385950048390) (lf 119855223881768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953567416) (lf 1008916274405441608) (lf 12953567416) (lf 12953567416)) (node (lf 7986798647) (lf 7231889365801174908940) (lf 7986798647) (lf 7986798647)) (node (lf 136347495727115) (lf 909834881834991684) (lf 136347495727115) (lf 136347495727115))) (node (node (lf 12013854883) (lf 123152013983788) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 9150621006130030886998) (lf 44535388872717) (lf 44535388872717)) (node (lf 3277083) (lf 972858889278717972) (lf 3277083) (lf 3277083)) (lf 102266795671606))) (node (node (node (lf 73735) (lf 1032292) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 7379562420672666271798) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769417) (lf 6789140484234552836104) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391835) (lf 7010591500505180471332) (lf 3391835) (lf 3391835))) (node (node (lf 5435957261) (lf 8456077352) (lf 5435957261) (lf 5435957261)) (node (lf 11511308769138242404392) (lf 1035933474257207360) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 195719848542276) (lf 5534689831825006821388) (lf 195719848542276) (lf 195719848542276)) (node (lf 14362402902) (lf 882798992835510314) (lf 14362402902) (lf 14362402902))) (node (node (lf 1286173) (lf 963869282075574316) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 116556688949324) (lf 55531042021381) (lf 55531042021381)) (node (lf 8523800687) (lf 7453367388276404027404) (lf 8523800687) (lf 8523800687)) (node (lf 126454307012636) (lf 122053173428294) (lf 126454307012636) (lf 126454307012636))) (node (node (lf 12080947332) (lf 819754094939258932) (lf 12080947332) (lf 12080947332)) (node (lf 14899863754) (lf 1117012562812010586) (lf 14899863754) (lf 14899863754)) (node (lf 3309867) (lf 7231871356900223533078) (lf 3309867) (lf 3309867)) (lf 116560715481146))) (node (node (node (lf 109960357789828) (lf 85770363043868) (lf 109960357789828) (lf 109960357789828)) (node (lf 1387137825643986964) (lf 7896161326730020814902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867454554312) (lf 8191102041038283653128) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457383) (lf 8191264186018032074788) (lf 3457383) (lf 3457383))) (node (node (lf 12013723795) (lf 963872580610506792) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 981890278997311552) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040009) (lf 6789077436038792790028) (lf 2040009) (lf 2040009)) (node (lf 9328492584) (lf 5369282608) (lf 9328492584) (lf 9328492584))) (node (node (lf 1302683) (lf 981890277923356716) (lf 1302683) (lf 1302683)) (node (lf 1646665) (lf 8456536140) (lf 1646665) (lf 1646665)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935)) (lf 15435874344)) (node (node (lf 26940786663433) (lf 8265042163909842763828) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 136347898544228) (lf 14430134419) (lf 14430134419)) (node (lf 3522871) (lf 972859988790345750) (lf 3522871) (lf 3522871)) (lf 136352327729216))))))
set_option maxRecDepth 524288 in
private def p23919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c28e469b8d4214722bcc69b0a3900562bc80148aef15dc00a505385ee05d411d83189fab018c7ea4fed81e601847f64fc78a8a3f1a7d2c0911f493e9e0488fa6814b023405241ed80d607b21d8c09307610ed604983b483eb01ac0fa41f180d607c20f7c06b03dd07ce03581f28437024410d421d8122087210fc091043d3de60488f7884430244110413b80d204ea0a0c069028102060338080814f0234053413f80d204fa09ec069027901f6033807c9eeb023c7ba4159811e05620abc08f02ad056e047815a9ef7013c7bd4f7180d63dc27f1c18100d23f8a2c3c5870d4e17a412a4feb81c23faa2efc0e90147023405145dd80d2060409d4597842e17742ef86b50cce179c2cb825101320cdc829506d844a088c6924fe5809201a47f2506b8c7e0f9a834c185099e068a833c4cf034941960c284c697bb130c26283fb0939184633386108c1f07f45ee45d18ba21a9c3074bdd84023262319c6130c6516e635985b895ff2f7457f5063830a1342830c1b503b1417e033804d00f9417627d807ca0b701240338fe4a0b301347bf503f802a026481f85928aff15fc04e4fc980d204f400d8fc88107013c0415057899e111282ac61d0b0515f602f808b0afa4112829c15f03411ade02f86b6a0a3109c2634ff58d3a19ea1d7c347075d02e67fa80b89fab08e47ea462f8d6a18ba1d9c0930765413e02f904e9ff302e47fc8130a09f01cc0038376876f024c1db504d871e0f8a825c29d025d410e82183b6a09300dc04e45a38172168c33386950a211ade0ff86b6a08b0f2402f83472089411e02f904587120de235bc6b71fa9167e2cf80b8a087009406b504181d2035a2cfc59f201e01d22d2c5a5017140fe3538578875f140c1d74f93a01e190a5eec56d17b9166e2cd80b883bf077c0f346b79f26095234ec6b70d3a14727f0d00f0bd117562b28510825f017c09786670baa079400780051fc104be02f858b0b6a04ba7facff503d116f67fd85bc9fcf005405c8fe70aed40f633385de8c4f184c313457f8afe02e22cec59d01713fbe0da8feea077017c06d809900e640e68078592842b0bdc10a50378112085281ac56d13e540ce2b48868a063019c0258fc8a05f19143098598a05b12b4434502b8bbe199c2cb502990d215b43fe501fa03e21a280cc833021a1d82603d019180d197e35b865ea04f15cc5f850258b4602e2324c6b70c91408e12d827aa043096c13c501f8ad2219a80ec56914a1406e0c48334a03315bc5f850178ae2301a80ac0e9014116a62d486b50b093f5e034818d1fad075614481d485f7096c17d45db8d66176a809c04d00fd404635385d0a01f1a9c2c34feb80c607fc7f54fb780c202e47fc813685f709e47db82fa8c0f1aec303500d81a60cd2803cb150ad22c5a2c8c6b50b213fde2f282529fb714747ed866c9feb3fdc2e845cd80c6401a2bfc59b0d66163a2bec627017215fc2d245758b9a17542ba857d0b0618947fa500b8b3e02e27facff500e940261a180b906f2167c310c6a70c41401e0d981e6a00b05b40d05003868e10c41be45b180c216822bdc06101c2082405c859b0b3e15d42bd85830b6204be0388003025d400604c82510b221ad42f34079809601e27ffc061025d3ff6025807a8b43168405c4ffb8d4e16c27fcc5b11fef1a9c2cf45a18b4216cc09745ed8afa17b27fac00706f13fce2858966814302340b680a09fe318042d6c6b30b593f4e03880b91fa6160a7f7c24900d60a940f645bf8d2616fa13bc2770ed13fb60b9812e9fd700e40384fe98d6617322ddc6b50b751876359861c9fcf1ad42ce4fe581ce01e27f1c0f502753f8609780711fbf16b435985829fbb1ad42d44fdb8d761a6a7c3c0931f0d3f662be85d48d0b1adc3424fd7854e04ea0efc5d5017215f42d141d783ae00740ef415d811e05727eac1b303c9057607e815c8bcb02e42f28fd38d66166a050c05101413f4606083349f9f01ac12481b503d93f360358249036a07ba7e5c5690f453f260758078865f023c0ae432d865e034419645ff81a60cc22c0c5810bfd3ede7db86069f8f11a42ae4fc5837e07042954fc3828a058a2f9c6b70be510ce29e837508653f0612f828c9f7f064419880d509893ef62a382e70ab93eee1f984691f73047420f4fb78d7617c234fc69f0a39192e356864a8c171994335860a9f6b191c32ec6bb0cb93ece27c89ca9f6312247d7c51d0cc21ab434f46538d76194a7d6c305060e09b410e4fab9f5214aa2fac6ad0be93ea6016802f09b93e9e123821a9f4b091410e4fa3889e3e861f6840c9f3f006c017836a9f3b358c1148efc9f370c141848f99812206dc123821c80ff019c1cf807e9f2f03d40904f9584a63e4e2e686b30bc91836359860c9f23030c06981a280f7019c075807a9f1f188c2d9c6930b653e36130828a9f1706142614f898192033c01941b9837206ec2954f8787ba0eda7c2c55b08fd100e07d8402897f061425f4f8387920f9a7c0c0eb0302068a7bfc0eb1efb019c03c4f7b81d6019c1cd807a835703d409141a5835602fc0d244c180ce0e7403e444787c61874359863e8887111c2908442897b130406984bc9ef306f410d466f8d6e19ba7bbc3a709191ae635d86b89eeb04140ac4f7387ee0fe40194f71837a09140fa4f6f89460fc42434f6d88a60f841cac3750729) (q (ReplayFast.packedGroup 6 0x34be5d5856d15dd32260348442989f0fec86d4c4188ca0fcc7dc4c3989aa1392611c05b21091736178818303521514236832d0aba44642e6465b8ada1f022e6d0a90a8a0cb40c181a903420bd4236855d0aa21324213830902d205ac0a981510bba0ccc06a8249088a14941fe84f7076e44742e6865b192e320c6388c9f193213ac28188608cb7109c6a790290d2e00e432d8f071da6140c781465b8cb60e2c1c98efe8cb7118c32d80728d2f369c6d485031b3917360c181a90666092411784c90342057c8148c231a9e1a5c2e68ec51d223af46cc8c891a6917360ff8c39209a06cc2c185db1fd240dc2e682251ad11a5e2a88c410a0634bc0ff8c4f1b7635bc7ac8f5d007208941c98696989f34ec7b48d79071200dc6274d3b8716118c32d80769a5f3b2c6cd8ec31a7632261c58039189f089434b4c41987234bc7478e95006e0d1c1e8838b1aea0dda61cc55118723b846cf8ee30726310261cc1ff0aa230e47738da30716310688d8fea987313ac3bf4c23989e31046118c13192231bc6468c8909d60eec4104c2380c2022c2818c23199e320461c80dd007e08941a381b301de40fa627cc8b19a241b482e8cc719a631e48008387213a443a620cc410a06313a88ed05905220baa88dc4630cb7196c2c650a9830643ea6bbc0e919e935c68548d7707aa35c288cc26105d540ae112902aa1530f24854502b813240ac81b5117874e344a88ac17301e6051a837c04720dd444e048824701ad16a61c8840b0b5201ca888c0ef01e633822d4c5a902213fe60308ff88b7b05cc0a385bd0261443e0d99036a21b016c019510b89b2152c295510983120bfc123832a9f4f0bfc7d351078a8e0b942ae5105863a099c181510383c60b34752510189a6138287fc6790cd943f61fd8498825703dc0ab41258256006c09250fb848e0cca87cc4b3076143de1fa841ca1eb11cc87750f389be0dce335868686d30da400f8372a1e317ec13c50ef87ea107a876c51909bd43ae13083088a2f192433784df0a2e1032874c3f50845439e1308290a1cb054c0b750e387e61082870c3f3083d437e12f828ea1bb112c26850db82a6126286cc3f5092d435e0cd819501ad435608e8290a1a7171c868c10d02c9433e2f1822ca19b18e433150cb836e0872864c08b0112410626a8508a0370fbc2464ff5848e0bfc80d462580c618943108fd92016002c0f34e25811a41026f8cff509dd372e02a80a29b9337240b98df09b93372c6e4817b1c49372e0bc817502fa372a6f8c17702ea37c2863c5910c3d353e07180db01c2353a862c37920aa01d26bad05500e535a66ba84eb1ad1430e02480a2a18303f42ee50bf830e03f40ab449189223dd285ec05b03b2075c018811d06e142ee081826102ad130602784c0a1730dc41cc841ea13b42742f050b781ee05fc0b48156a16b075c0ec8263051942ce06f8043077e02727a9cf53079a0f5c7a84f539ec20f2c7a950b18902131a857c08d02dd42b63138376a157097c14550a9879e35d2853c027027542960168120a14700dc1c783bf00e6428681c809aa13f0e4c039858d213b19141f4509b831e04ea84cc01b1ef9425e8488330a12b03440d0509385ee05d40a350918666099c184508f8642035a846c123025603e4145508b86860dda844c5d7210f184c28750858d6e0dba841c29b1fd93f5604c810f0b56164a2e9c5d31fa942062dc8148a0ff00dc038507d877e026a83dc55b05e1411e1f69046a0f30a0c0ed5077818202fc19850758cc63dba839c03106d941c60dc81d8826f10c409b506f88160442836c3cb198d41ae21c8140a0bb08948369059183941360708feb00e200dc679459781c208c40448225006e165a824d00f00e9411e2bc85f0a077166c835500386860de2800c0dd01ca35c22e9c5d30c0a0b6a32ac6550d411aee17a833706551ab6356858a8d4f026435385928d6f0d341a5852a8d6b05dc2cd46b380963df2352c23303ee037402082290d490b06160813c8b0f161c03846ad8bda094a160c54d05750ae615c852305811a9e80780708bab0f6c2ea46a5810a40022bfc0850afd077e03181de8173018c05c457d87a215f2351c2330d6d15d60328574842b022410a469f81c641321d7c08b075d1a661e990028d2f021481d469580ce4172349c3cb208d1a3e042904883ab015c0ea407580be01d2038c05f00e101ce02f807280ef017c03b4147810e051a0f2c06303c90276042809c813f021404f42178112085a0a4c0870291052e043814a86f301941bc4099810a02621d6c08b07590dde032837686fb01941be437b80ca0dea0f3c06303cd07a603181e8826f018409b413180c204c2099c061026504d603081348757022c1d5409b810a026a03cc06900f119f6356869e8ce31ab433e466b8d5a19c200ac6a70029180e35386028b571a9c2d5459b8d66166a316c6b30d1d185e359862c8bf7185c2fd45e38c2e178a2e4c6170b91199633586648cab19ac32a464f8cd6193a31dc66b0c7518ae335862a8b8f19ac2e346898d321a2233fc6990cfd18e634c86388c531a6431446738d3219ca2bcc6bb0af11a0e35d86828cf31aec33c46138c261a5a334c6130cd1196e309865a8c8b184c322461b8c26186a333c6670d29196634986588c0b1a4c30245778d6a15da2e5c6b50b951476352851c8d43) (ReplayFast.packedGroup 6 0x3224035806907160e247638dff1e0a0f5c02e817b08621b0407081ff0466166c7fc8583000601c2385c1ff0e1530d661a8dbf1b720e4c6db4dbf87160e246df4c3580ce30d46184d6da2ca35b41c583891e4d35b678e83931e3530de8b58c371ada45628b9c1b303bd45c60e8916f850245b637184e6a2b30e2c1c2838906fe451c7a54c37986e35b48b580231b5a45b41c98f1b03aa456473c516d86fe3d541c791471e8545ae6b6837f00ce45ac6658cc9071a451c65d516b80ce0dfc8b58cd50702451c660516b80ce0dfc1c38383228e32fa8b2c067194a32ac1c38ca88bcf172c2f350a983ee42a2895c2250afd35b68958c3706fe019c012801722ca45a466b83811ada330a8b4c4cf2235085e1e5806722d2321c11c8d99198a32f410b8c94a2d30334011821ca2cf33441de8c1ea2cb019c8959161194944ae88d912b070a0e3c2678f56a25730dc88d84cf2255458e2b886d4a2570dfc012801722560e246b68f4ca257009400b8f451adb106c1b746a5819602f40d181a902be05b419b86a51ad936b60358ec122563afa6d5ce7b072639e261bcc3700ce30c46db83931b7245846d54c37986e0e2c1c48dad1b7e45862ad9156986f019c61b911b00ce4582354c5550af21aa28b0c4cf186b30d41c38c32a2bf188c31085b320160024098515d8a4a147c222515b8926130a8acc1fb0d89412e11f904aa2af1bcc8aac5690ded454e2f98280a2a33c6c8a7c3851e29453619e81a89b33033c01283b08e7b0d1c1d5472782e6366238ec71d0e4e074439e514b839e40828a4c1d109cd451e012801706d9451635f8ff8a28744e4652514186ea39b289fc2cd0d8943160098005218944f626984dea2770fb4219513987120e3c7885137a26e36c61c4838f1b6144de0338c2f98620e046175135a18e026a899c025002e0dba898c64507c944be0338cdb07123d6a879c54705ca43ca896c42d1b9938e671c82051d3544ae0358067070e0e4c63b512984f6449e37184dea24b07dc0fd8c9ca2473524880512184b2073c26991010a7e3f6a372c6e50dae114c36f51198d8a4464366511f8a8e157288ec1cf1ce9446e372856b0ded44660f186eea2271bbc36b83750dbd443e0ff81fb1ca143ce035806904be0afa32ac53d0caa10ca878c39f0101413e2c486230712413a854c23303bd15d62ba81e6a14f0d0c1c18376a13b06bc844c24103cd41261f1903da092190a127c049049d170606980c3035116fe1a483b68b2b08dc06e900a842b3f140f6400f85ee089410a81470006003c81542158b8216fc81e8595042a001404c5087890a052a815c231205541b6030817b2049417619e83028da70ff42f0c3510a55093e073807c842f0194275808b0a0606cc10b908903cd085e1278217210e1782127c24f0da6143a331c6890cc5413634185f0a07f04f416146b18bf61ac42aa50398f6a1d74086882e9f6309740a28fb09f73135426b8b789dc70fcc767c54d0a553a8e1fb836c9d230d6c209864d0ca219cc2fd84e50a3209f2729c35b1c8b135426f4e4186b2137a71ac1832225385e1ad85169c2b134c26f83c11c2718ec33a4e118a9a1102704d0f30a09380e1328117052137c625284869b9f1a0c2824dc380aa177a6e0cc731d4e0e147544da59d163aac2818eb29b2f13546acc4e11a9343c433b4d398a063a8a687c2991c69341e1138ece9a0b39846eb829b1c6d34060e684e698af078c6f84c5385f6031c0628335067d31462378dba987730ec68283b91a0130ee1dd83bd1bed30b66ac8d07053634e2395c46d1b751c861ae86f58d421b1e327840c85f70bec37a86c70ad21c82382c47108391ba627086e38ce617da370c25904f51b1e17d86f50d8e15a439546dd88ca4382369c66720491b1e7718019067a3dfc36386d30dc21b8c70146d3818e00a40f68091011e37147048e151c2e314c14e86e88d8f00647bf833d018e00a40f680910dba1b8c36986c70df631bc1028e888df707ec0fb8c828da7031c01481ed012238bc72086d318b61ba60ff87048dbb0cf404682f70dd21b8c36e46e9844e088c6a446e380323a42370c08d011e089c1118d0e8dbb347c1128e528d9715bc37442fb85f6067436546d39c8a373c14e8e2e8d9f135410985068d971ba42b586fa8d870e9c24342fb818e00a40f68ee30dba1b0c6cb86cf185a0ba405d80c50d961b4c36386e3028a1b8461d82fb08e6068a61dc6c7017600647be8029011e370c61d81fb03b6370217dc0bb00323df416280c9018a023c62882fb1c2210ac2638e1285f70a740fd82fa98a3023c628829d067a315a6cbc46907e615142224c2d8126023c7dc46dd85d21b7461686ce8dbb1b0c365810d0db930b6369802700320ba409080c7005207b405d8f7d018a0cd436386fb062e365c61681ff1b4940a626a8213074e1422800c27b1fd717ec3284e03811a02440478d091c0208947014fb987ea12727b4c3f11eed3b8e06290a68c131a243044ec58ce6137a761c1cd22013af626a84e09d2300a40ec4e8f806e01cc81c868e9b7715142ae492f848a06f40f7491f9fbe3ffa489c05501490716497891f06b2244a0e1c1c3038a14aa6d4c52b038a0c226d1c089046240926cfc1b503dd366e26784c49b3303cc7fc4d7583f606bc0e94d6f83120bfc0ab4d69830a035a69dc1b70435))) (q (ReplayFast.packedGroup 6 0x348e0c28d9a8b7b03cc2de4d1f81be428a1d7c3d1075d1a6603286989a3706fc6df486f831621ba2d0c18b0b4134560c0813c8d1f036c347473984c20c0a248c18b09211c361228f788dfb3b8476e83851919176610b85d90186029c0528c8b003e0ed22ecc21707660ec4645801f0bbd085e10b80b3014902a638680a9010a022c2ec86fd03ae349234ac3b307620fd42bac349084502a62ec870d010a022405480c3042e0ec4018801f0ae9039e1d983b100620d3c86d8220815302a43868085011217640eb80e68aeb0774073c6fd1a3102a605480b3803a007c058c21d01aa0ec2054c5d919121c3404280a9016203541d880310d2a077437e86f11a4634b42758d1681633224042821d036e1bf46918d2d1a2e13ac34a86f0815302a401880e70762035410f40a98bb2322438680a9016602c404281dd0dfa349c6918d2d181e345c68d838909d607fc2ba40e781ce32243868087010a06dc68a8d271a4634b46078d2b1a12345c1c482ff09d6347c378856509f61ce268ac6fd0bb1342e27585748e1b176438680e9014a014c05386fd010e022c0b58e048937054c24d470d8bb2342c06183b10062007c10b85d90bbe07743864d0b814e029400e801f00a60ec406a821d0e19322e0a9871b893214a4184470d810e022437e816b1c011bf637e81cf03961c6a10bc0c10186087401883b081cf1764685821703ae02240458e49010a3504768870d01ce322c10286fc8e1b0214044808b1a82021c70c816b014d085e68585d919123454060821d003a06dc0458085042e021c04580e70e1a177a68ac5d91912342c68a81d7010a022c10bcd25042e35340fb86fc9a2b3224043808b014e029402480530e1b05ac7068e051a2a1bf638681d10df9345668a8c6503fe396268ac1f703f63262685c087010a02241ee83b1076600c400f83510926342c6868d1181d20292685c087010a3224110821d0182091c05283051a2a3444685852309d613dc3784f2583a208b2780c47109a13b660a98d349c7306d40f64dffa19e1a32392c26705751c8e33584e08e2f38447f1470188ce10722ecc7170e461c9486486870cd6135427081cd0e01082e0e6820b220219bc2ec4dbf854207c26dcc1b503e136b629482be8b9b0cf42e64dab84c20c122bad0c50ae92e0e1ae8c3892230d741ad891096a32d441ac8b8297472e8c1ae8b808d4f00dc3534d6d81ce430a6aec1b703b134d61fa8498998f136c0194c89837a3e92353c0db0d4d1a9671c81ff0d4931d607590f090eb0604074900490df0f748ad486d90da21bc43a81cf10f121be0e581cd110d21b6436887103a221ba334c0f5054604ea2cbc08701e605cc7f3406789d6422202ec0690cd201742cb806707160e246ff406780d2019c1bf8c4d0706451c6234c458702335a02ec05d0cd3458433446e587de103235fc1af215116862498158842f02140458d3480bb165c8ac911b0b2e01741c1838700ce32fc10b842d02120dfc36f8025002e1b741b7405d8b2e085c1bf806719aa0e041e58cc1188a1afc6448c7501de019c02e8fff0b4216bc04280011fba1b946104c8980ce039464e4c7586fe019c2cb8cd50702330410b8109019e032c0bd912f226643bc87084c68d7f032c14a8669042e03bc0338cd50b2e0f2c35f80cd00d631f414e8333196d3116035806718fa08cc64e46bf80d6019c63e805d067a327465b823301ca0a740bc86bf0b411cee2908529058519a62cb821700d2019c3348c4501de32a41e5873b02f610c4649806700d231140358c73046603948a2473b8cd2019c6b69169195919a6334873a98973cb479285031db130de0bd843102611cee2cb838507123c522cbc5970e7619a489c8f1a8dcb02f4012801701460dac0af86e48e7719a42cb91610e7530c68b186f28e771cec1c983911e811cee7a1838f1ea91b9620281108d4b07ec72b459780ce33241bf86d9228e366465d83b9198d085e2cb866900ce085c6528ca3070232a210bcc37094201a42cb86690e761a940658217017a068c1bf855b1f0a11f420b811d0892153417742178b2e19a461b806900ce017426486e5042e32ec6248c3102f6332480a83cd1836021406f83bf192e08cc81d421780d2019c6258c4702f6085c65f4c4b86860e041eb806700ba1cec625817b0862405460f8c9b18ea189c1be84eb19b131d6042823301ba1692625c06900ce311c61ac38118951cee033913718651b962cb866900d6019c360cc7718ea0e0463d459780d61b04372838f0b2e3afa385c5490891165e372838f0d82008c3858db70b2e06bc0ea8e788e171b941c7866922a1165e372838f0d823bfc0ff80cd019602f400b80231b3208740528f511eb23b842cb8d6a8dcb1b04334806b1d6a3be40ff806b1d6a033406580bd002e008c6cc8ef9043a02947a38f3f1db635740d985978a06165a360c389070a19a435291611e2919a61bf9146895f16dc33484ae8d4b30dc2508c8900d601a403380231ada30d4352870b07ae1b9464e8cd5189a31f4072823308621b040ea906d18d23f640d781f703ca0a7465b84d1019602f48a646e5894232241bf84d10dc91c2e03384a1191201a46648ccb1892132c21584d10e751a966b684a1191201a46dc8dad0d4a0e4c6fd8eff08561c2a352cdad0942008c78081d51b5613443524db98942) (q (ReplayFast.packedGroup 6 0x15a427c887c8dc345d433a45f990da21ec1ae80b1111214248b08d9912b615a44bb849509f204344e2897521a21b842fc864f22c525de2b4856d09f2261a4adc3a310da2224058850922c236644cd8989092a25dc4ad810d224e413c106912f0bed266e2b8895b89f2275243dc0b1111214244d0856909f2267a436c0b1111214244e685691f6514261d1887911d2142443d886d10fd14261ae83a3021a14242b5895b0cda19d4341864f2336104c86e89c092b70d747224509821a0e8c4ad89890a1227544c78977133619dc2fd916b0dc1266e5c18997839e237a4c7c267220a0c742a382e719120aea284c35d09aa449c106850892b704341ae84d50ae6271c26f84d10cea112c8ba48e9933626848cd86870ad215ac335899f132e41b4729898a90f326644e68879139204348cd86870c9615a42b589cb137e41b44c783571f46104c20889b108960fac862488981620e8c4ad888911d222342b484f9111523a61d180b112b6222447491a90746222450b856909f22852474ca4b0ad213e45244889910e27bc474888d111221b68cd86870cd621b2474c35d012e0f0c31b86350cd61a0c5c181cd11de466c47449ef910e285c508919b0d0e19ac50689f120da394c4fc4887941e292c52288872336025c345863b13dd12562a58093230a441424a80b30386456c01940b18162322a4f8c4d713e228061ae84de93e3285c2b48a1493df0f0c2b4918706ae29248368a0091c727bc4fb89f111c6466a4adc3a312ca256c4b6835d1c1213e42b4896a9c13259426a8ff31c11472e343867109d947262fb86732201471e12c853f0af1238e343866b1d86238a7bcc4d70a163de2399c05d0e65471612c8278a05740ac8cd51c38a960afa45dcf4711751c966448724a15342a413f51c1850209fc162851b0aba112c20790c309c13a467488814a37f13ec5a351bd8ada21aa8ddc2d312a946e62b6885ea2f345e44fb51b7844e41027f9cff312d946d6521850b147946ce12c82c703a209e28d8c3c31c2613928d7c35d012e18f28d6c6731c8946ae34385f504fd46a604b835d234f0f0c7098e44a34b014c2ef51a384b235661658d58a34315842824899915215b444c4d49859635245c145e1869e17824e2c9d50ad627128cfcb05162241b4567519d839e23628b5c2c911bd434616488dc8c7b04341e186370c7a192c2e4841121a20fac0a18498a1a707441ae916a8e370434589910515321c6c827814321a617e2893c5690ae204344c489cd1342441426a835d12ee449c827519b89ae142c28251998a1613e44b348ed839a23b28c1c9ef0ada292a79fc56f1e7d085e2b48a4a816302c40598217230546564d5856b134537fe8ca8dff232f15a45d44dff8ad22d7c4d58dff173d46562b48a2490db21b45c148a3915215ac4515193918615ac45b4f478ade3d1a5b9cb730ad62e1a8c8c5fb04fd46368c7856b14ee46344cb518f934229f48c6c1d104b209fa5bacb750ad62e225f2cbff0ad62f928c5cb6f0ad62dfa8c4c96d0ad6258a506ca170ad628328c3ca4b0ad628ea8c2c267063a0c128c1c153024e05ba6ffc1d1012e37fc82040b1805a00bc058518180a6028a8bfc6e304fd45f633a86770bf6193c8bdd17704fd3f9e16a8fe6a2f3142c4f851778a3610428bac64f082545ae5c191699c260f0a5cacb950ad615bc5d54bef8ad62fba8b2c2c91219458e86e841291972b842b68b889177232c2b588ba948329542b58a40a2c310040aa84989c0b073c880488587c23812440c881110a3e861ae8fa0a2b7099c885509182b242428acc35b1f69454e133832906051c5e38b8442a2a3024c7b9841d083e0d2408a8032a29b142c8515017895a121a2bac093006604842ba50078d0e19ac7224b0381ee0482580cb030ada15a45804b03960615c45ef460b8c160bf2577d0070ada2bba803caf10ae22eaa586d0070ada405a585cb0b0ade15c42b48b0c96172c2c2b6857317e52c2e58c856b1615451e2b08486a28b15ac4004ed1a26e15c4768513794aa15b44fa513383120cc2897c6892081443e00f81da819f009406783b6a19f11b4862c5450881430e3278674a153146c20750a3895a42a2550c8c91752254c60190a3154204340f18d7ea1530dd47af50a392a6073c5fe5089821a1d92369c34f005e151422486d304ce04ea843d1530d5537c61f78df08807100c295501b87fe14aa7dac3ef20363ed420645098a12137a62bc3ef09ae14dc2858c56a0fb05fc0ac502781a206a2582cb050ada15cc5f34b05962615ac582450986e61422574cae90ada15cc5cb4ae995d215ac5784aed975215b457649e9944a15b44f44f7986ea13b24f6cf79148615b44f64b1786b63e8a584cb090ada409a584cb17161141b623b84d0962f15ac58b504f85961b82824c259205719f4343501da03a294a802c7f306ea1fea7f3c2cb14d13f6616582d70ed52bbe2b48aee9f4b28942b48a229f0b15a45894f798ae615ac4fb4f5188b211344034b95972a15a45cb4f478ad222f279fc56914853cb63dd8ee18ad21ef276ec17f02ad3b462b489f69cb305fc0d14e4981c64122007c235001d3866071904e9c2b03ac0404e0d81ba40aa2cac0850b2938161ac8e149c03039412a457d81c615f2351c0e10d4536fe100910e9b3705dc8434d75807635d26a6c0df20f9) (ReplayFast.packedGroup 6 0x25c677459790f62de429b887c892b260c0ce887886bf0ed41d984f901aa00c410e834907461e8c42f81d106be050c184816f04ce42240fa8d871d22360c6bf81fd12210d7e1af835d1f6a21321afcb6d22b22c92107c3b301a60ed4017834f219e04f427c906d09a2112c06a80310bb2024c1d188990ada083c26a835f11c6263c0ce81f502b227bc7d6835d067a391433686750d06193c282863511010d7e27c89612332257c4ac90a312cd083e4b29183033a221a094c0b1076617e426880d5076a00c410e801f03ba0d241a7802f01a6024c107901d161a06748828159025204ec7d68309067a148c224847b09f607d4450856912a2274c5fd8b85153e072c1ae8d04841f02c41d985f909a203541da8031043a0d3c01780d30bb20e8c107835f0ad215b442e84d50ffe0674882815902760c24291844908f613ec3d081d109c219b4341919b10c50d7e05885d90bf2083c108c5690f75083e1d984d1089603541da8031043a007c0ee8349068200bc1e380d301260e8c44c88b31146074424a819d220a0564094813b2112361c6718d891b1a35f46c08d7b06be037c032820f0422165a24ac4951602049c0b781431f6a0d7445288ca914727542b89127114522ce5ff89cd16fe15c4589819d220a230c0ac8129153240e404b8fad05960cf467548a39312067443f4899942e292c4b68a3906ba0fbc206864d0ce618e43448b83236e0f0a2fcc0b1076603541da8031003e07741a483a3114613e42fc88b3113222fc5848b730ad6263c1ae89c317d207d40e88e371cee13ac73648bf8ad62f8a44cc4ff117d17e605883b50766228c27c80d50062087400f81dd069217641d188990bf215b42b58a1b1302263c27f889b03a2288c51fc35d1cee158473a4a2396e22c74285835b1ced2606583898115b6142c0e8835d1ced286e2b58b05178e2f844c783ef09ae14dc8cd9049152117e62fc866d0ad6461c8c48a0d236a0d745c18edf044e359a44cc3b5076613e406a8031043a007c0ee83490746286c42f8899131e13fc0fa899103a2209c1ae8e6d1cea39c473b8e37099a13ac5f64899913207445118b7706ba434c72382251ca9288e2b98ae306ba28fa50dc4ff1391228e45180b1076603541da8031043a288c4d88b0b0ad215ac8828be516ea27145e58a9309aa0d740e883ef04b214ec50d4a4183da13da511c3b301aa0ed4018821d003e07741a489b11616284c8828a2317e62e244ea835d03a228fe73a84cd1ce1288e26a856f138e2f345bb8a9503a20fbc1ae82590a6a286e7ed8c3894272ffc508c56f17cd22ce27f88b2941f0d741ad8b20917f291c51f8a13149a221450148b397fa2fc45c38c03110a2d52438c893118622cc45f8c5710e127c6164827893432f345b68b3d110a2f624c8c9c71322274444289a08bf3197434185f89393290c5258a17149e221450349c196ae15ac5a249b7899a15845f949b19e7e29024cdc56d162125de31b83c092eb3dbc5b4451786ba145a4adc35d115746b4326840c914f425c7d648a58ae22b8a451cc070ad22fba450caa114a5226e2b589b712e226fc1f782590a76135434d867d0d1219848a38504913326242b989c69113025c0b3488384ce0c248a981588c6b15847f9850b1422278404b8c2c892b056424a45f9a33628cc6f88a3c892b424418340b1892a176405885f90c6a269c5d48b5b11562e6c04b85690ad62e9c5c9906d06d22ca4092901906b233ba31ac0b1092a1d5c2fc8495074618d441784d50f26074440b809723620d6441a84ff100918f65748aef20da2cb42b68aca8c6b17e424a83a30aa22bbc2b48b9f135613540e88635220a468c5424635841a37fa2fcc0b1092a17641d1895d141228844418a25143a025c26a8569144615ac50d906d06d227ec1ac83c31aca18d42b08dce8a1308348204495874602c424a87610f721e7c28491af104514265bd8bfd012e15a42b5863d17f62f8c1ab906d1695125605883a31112142424a85f903a20d745c1886d0cda19d433b86830c9e17ec8bd90890ad2466c3b184f90ebd17e605885f90eb9224680084128bf3125444485090746043404b863d06ae17e42b685690ad6467c42e898f09f21c6e38d81cb112241b448c489189fe2cfa38dc71b20da2d244d88a728e372a444d88be08bf3222428484950746025c31e8357169e17e427f8bfe8bf312541d188890a12025c31e8357169e1764058810d22c215c42b7871b16262f9c059812909a233c467c819708d604f45de843119bd125628488890162125445288a909aa074444c85691146229c836898f113622441ad82590a7630e4336857907d60fb486788a0892b222428480b11b320e8c08685f912b613540e8886d06b625d424a85432382075c2fb81250d1246846c844958ad245845ba88cb1646125453d84d104b214ec235827f208e2d9a4bac56b0ada25d44bb898f133641b45368b1f136309648d5919a933715ac5b8918d209a466a4bbcac920da2b6a4bac56917022dd48cd868709a217d4325844b2151256e1d1918b0ada15a456e8b7d131e29e412c853b10f613e443ecfb920562de243dc3eb07da433c5b145f9821a2dfc0e885f9171221b41ad84ff164921b6086917d187117e626a83a30ae22b8c270866d0cee1a0c2fd9041231e08348824509911202c428485f910fe)))) (q (q (ReplayFast.packedGroup 6 0x33c80f442f819e214c2b58868842f0dd473d40cf8162033c10b83c388e6134210bc0cf01620e8c10b83b50062007c1a78351069213e40b2849509fe076c1e1842f0ad617d4345859717922ecc5a08943095a0d6488e459789aa466c343866b2202137c0e78359122d10be27f83c309aa26844e4842f0b2e2d445e091ad20e9165e4c881d10e462054330888512e910be5bb8bed176a2d1c4a3837506b2073c73643c3885e2ef45a789c917ce114c1e1442f8ad62cfc5d88be1229a2f1a1e1cbd5177a2fe45a78a9917ce128c1f884d704b2195210bc0cf09f202c41fa8499019e059476c84ff02860e8c2178217139215ac345421787ea165c2b585f50c7621448cd83c3131a085c4d7459789aa2644363859711522314442889e8b2f13542cb88268d8f2ddc2cb88bc885f462c8c9885f0ad626fc1e1842e8d1727fc51e8217145118ee45888b9042e22722facb6116e2085c58e442f97ce466c5f041f583a246720b2c4692189033e058809302ca033c0fa83b3076a03540698031005e007c1a783490c7617d42ba41f5936205941da8351069e007c01883b301aa10bc06780b107460874363915117ca2c2c5ba89c5220a0744369868b09aa07d42b58c051546221412c8b570812119c3308f6f178907d626a8a9303ea096420486868da72f2c2b58bde8d8f05941da801f006207741d980c3014a10bc5f28b751176271404b81d11a5634b44db8d268d7b00bc00f81208ce3152c26d852a885f05941da834f003e00bc018842f019e02c4338863b13611a2e520854909f611f2338c42f1da107ae292852103d518f618483050bf3091c10e442f82ca033c058842f076a00c4017801f069e17e431dc19d0ae917e61da80310766035410e9105003e033c2fc9151089615a42b78a13138e2a540e88259059618d629a86b104f117e61d983b50062035410e802f01a605648c2830904ae15a42b78a13138e2a5426a81d11ab110be0b283b506920d3c01883b301a603540588093085e17d62118169043a229a2ecc1ff195117260e888d683d707ac27b442f81a610ba0b2c0b107460fd476c81650b9229244458a1512d6135404b85d906aa0d6420e8a0508e226c22ecc8ed236117260b280b10b923b643b145c982ca1e84058816507ea1264435885d02860e8c2e48f0116ea0f0c8cd856b09f62faa2e4c1d109aa0e8c412809723620d6440944098bea19ac13f840909c90f0e346868b0b9218ec1e142178a721354285919b06ea472a0b2c0b11db2059410b85691119085e0b280b10746085c2b484d5142e25b404b85d9140e3c044d845d986b245a47204165816205942b48ed90ec9059605883a30ad20594780885f104e1e8c26a8597812e07448d88359102905961fa849902860e8c50984d502ca15bc5bb89c7012e07448d88359237d059626a856f16ee271c5f6809703a246c488083550cea108c2e3810902c9157e02c836c89071524295442f818606821e1c09707860594204c3550212108a0facbf323362faa085c6870ce213ba058c10b08122d6c4d38a2101620ed41a48351069e007c01883b301aa2e6c0ee81d1085e2e9c24a84f915062e840fa84ff165224cc1ac85d8885f102408591968813102408580b107460ecc1da80d501a600c4017801f069e0d441a484f9092a07d42af84ff043a077424185f90ad610bc5cc89a5150224c45938b5917220744164835909a2156c730442f89ae142c29b919b0d0e1a2433586710d7a165c27784ed033a433c0ac830706120c3412b85670cfa10bc53f81e3125517e65cf8b5f13562a145968ba5126a0d640e885d983c638da2cbcb8f13463b0c496455f81620ecc20480d3076a13e41a4801f0062042c0ee86d313d218f42af856d173e2d7c4d58ba517160d640e891408abf2b9c5788aeb229a2b9224ac2670a8e14aa241ca25143a282450f89fb23360d6480344098812042c05883b3076a03540618031005e007c0ee821d014a3e942418bab173a2d744d481d1172a067445680971a5615846964483a20a3e9406180a503ba034c2b48b95171a2e7c5af89ab150a067426a81d104b20b2c29a8159115e09e404b85f11a1234ac24185788813042c577435f86b6394c11ec6c70ce9083e1ae886c825307440e788ce821702c405485d907660ed406a80d3078e00c4017801f069e0d240ee821d0bf21344225812920da13e48678127027a083c1af84950812283c08581d10f3d042e6c38e471cea39b46908dd71ce239dc085823d01be05ec2188ff888132f445bd8bb917ea2d2c1ab8408892b28d45238a4d145a280c5078409895a0dd47a2435f876a007c01881dd06be294a107c0b1076a007c01785f9076604a409384d120da0d3c86784f908960354018821d03ba0d2406985d9041e0d7c2b684950b2e0744204819d147e2b6456b8adf229a2b22204c4d50746056418482570e461a1c27085050ce6157c2b0869b1cea10246c8459789f2134422583a311d20d74722866d0cea1a0c327919b081a0fbc4dc4495816217641da801f006207742fc84d1089604a4836834f219e00bc093820f06be15b427c8495033a2bd45678b0f229a2bf224ac3a301620ecc2fc83b5025213e410785d9003e00c40ee84d1089641b4017812706be15b424a84c901aa08741a480d302b2220c81c83090e36095c438859706ae) (q (ReplayFast.packedGroup 6 0x71c75e866d0cea1974327844507d6103424489708b9b0594236819d113e05ac26884b709fe066c04081950e560b14369873301ae17340eb82eb064e0c0c644866112fa15b44d5466186d2126c0e281cd1cba31a40ff8e3c8b9b0594236854503361344395819d113e05a40a184b102a2441c14885cd0bba071c1818ebd041a19b43419041088a0fac4db83a70cc215b456a49b795ce15b45c64987833a0592495c9870c8f15b44ea44b593e21b9224dcf9d1ce50aa65ef85091711039e0b28647033a2bbc0738b01161a142446540e7961a054c18480e7113a126c1548aee8937054c495863c8553054c1828309048e18f4011801d1f361b4c14582a913420fac0b2815311160424106840f0c9a1a2482083a3093612cc86b40e782ca034c25a80e70935191e0b2819d0c8d229e1ac848a8c8f26dc44f8153028613fc57f8833141e1b94323865d114e2f0c2b68af6914f0fc48168488847b08f44f78bae847b229c5b689bd171a28e41ae83ed03a208f24dbc89f02a6050c4db88a709fe27dc4fc85090ada2b5a4fcc56d15c927de25683f113ee192e284864a93ef15b43f849ef8ada2bca453c9ef0ada229a4f7c56d15cd26de44f815313de26dc5c5850916d126de44f814307e2198428488268cc326ac5af89b70cc23dda4f7cb6d175e26f45c6835d07da103432686731706073449f489f9f360c1431e889f12560b9414546618cc219ac75e49c58a7214ec54549b7839a24d24d7c0c3098d26a61f6895a934b0d6c591464b8912198432586e506b6200a4cbc3591a0125c61ae897092ef156c6f6497186b62c6a331c6631eed250e22a883c921327dc13c48b983a245fc61c48b38a9214ac44dc4d9198d15862b48856859714d4165416582ca15a42b088568e470fcc870842308ce1aa602d836d0d4300c40ec4687a3762c62245cc39074e19b432e848a8ccb26dc7cd45618ade05960b2885502ca14162b5886a89070ff426c8482897740bc1f1440986ba2e0c86186e48597096416586a88783150437a41918322213a0b2c165109e05940c8c56b10bd05964f7819102ca0f0442981910e4612f44f7898f09760f0426a80b1108a1ecc33283eb0a360fc44d78bb516c207441d384090d0e14142b089a88ccb199453b8971152a2a1c1d381d1095a26a2332c4d504b2226c35086651076207442b83a7202d226e29d8541176906461e0885313de22e40c883c1131e13fc1b488450f6620b440e83a713f2074444d89c68c73250c61c4637916617c21e0c9ef0c7205944f78639097615ac4c787230f7a213427f88690ad60f0453e8a8d14ea0e9c4d243c189aa15ac12c8977104e096426a856b074e0f841ac89090782271431b49778ad62c944fd8b3691d307444cb472393de12ec0c846398ad627bc45c89ff09fe23a442687230ad618e443447238ad646545d48b5f165a074426a83a707c20d64391897691d315ac51288e9147127fe4f788b9032127ee1d3890893f30fbc1ae83a7187219b432e8487094202c41ae83a703ae39ba4fbc6e3187127be4fb856d13de215a4fbc9ef0fed27c68618c3893df15ac2b988009353075c73f49a587c20d647b790cd078124262a083f11351229e56c8af312120d741f6823d847a2e0a25dc261023a0ba414644b985ca26920c8c98f02a606442a28c4f07f612e425d8bdd134209bc09d88a682a300b40a849cf8126410a4e4c35b0de905964c781648b93073c2e4419182a60644294863d07ea24aa4e2c9b503a21c8a0b2c54507e611a420f811502ca426c22249c38c5619d24dcc46921c1229e2a283b1088a007c23488a69173098417488b9136f05a414649a99f5e3dba4cbc99712d9269e1ad8b5e84570744126822a934b047414647258a7214ec4ee44a7894a129c41c42c78e4a0b1c169876a9347135428349a19b5218f20c8c15321b612740c888829323178c33b498d839a1da24c4c1d11b2d260e0f184ee9303198c28244118822430c722497583a247124b5c35b13f114261d3835d0dca3ed432681430d1214241844965823a1094148805b12c31adc1b6495fa292137c26989ce921325fc0e6890892871974336493386ba1b94498d0c309cd24ae00e802d114d22e613082e9117123b6178828c8c73209c31c881491d315ac5068a530c72281a456c8ad100922c6458880a91c7040409f48c587ba0eca45fc3fd0a5522ee7ee861e91733e6c14548b38cba1222458c44f107522b6229882891530ec400f88a7824e222a452c259039627c2451c88b00aa05ba450c2a50605227e0c1889d861243ec182489987ba0ec2446c3571f4518e61f783a708b20d5c1f0840d078218e4326488b9a2205ba22fcb9708be2cb22e8c5d10631221e42a881308b220d2442c2d30f051b1e36387a50f4e0b3c3dd4191818a0642441c3dd0989220602e86d690e321c4181471b902a15a440946d3811e00a431e46c78d8e1c6c369487d8a5e14d42988a9c90f704f415c487993ee0b64477415182a218f2438c26d04de00ca436c08f215d1c963e082c90edd1c6e16a82c70fa91b4e8b28a6a8d8f0b2c16a87c08d170bac2ae4655839609e231dc3f308d210720c8c0d103223eb20a7c54704ce0c0c1828c89029e054481f45f5a20a0c74392459786920ed20b2c3f302c910be02880a2819f3d347ab838519ad02c6058842f0786) (ReplayFast.packedGroup 6 0x11642b48886869f0d3c1db4969857e0aec0c6813c92cb32ac77981ff1d5d257e05f89ae92b709240f74883910612720a6c14d0302041a495cac7061e2a8a484c25f1d9d23ae17b876c91a70b643c242c185820ae2465cc9b1df60e1477f48b991321272456c56b122d1c762a5868b0a55192e325871c91570c4452b48a9807201ca343c68718be36fc71948a78396408244fc2bf110b040429548798a9a406a414c11300651cce178828a8e4b098c13280328d1709a439244b780d6033425b42a3854614aa332c43b086e14aa16ac2d50ad21992343c6870d151c9613580328e3b2aac18b8a6a8df70a4c148825f05e11a1e10281f718e5117e08e829288b3116437d845e85ab200416a868714a90b5616a887888b32d5c5d5845917e51bee22e845b168d1bd618787ea894f129c42284ad10751b4e7a888ac8d8f2134353c4a310851a2e74b8dbf192519963dd88850ffd19863ff87d5059a1e0a167c2cf05b21daa32ecaa7062e298a325c3130622297231ac2c70ed1170e2a385c281f303e407d852a8b9b14bc4e245c384d60aea284c185098912e61698800896f01a4065833105710c7e18f908e893719941454489906e2054227884288671fc43f6844f0fe50aa615488348813117441442ed8f2611443ca42a99026113c420426fa1961ce2011c165033a008a0eed16d04f1066e2b487d682a337dc62383891be5053e3ea82c90f0504a6222909b0881008e165802281cf1354720402384de039c01181290a52095c291826d04ce107c20e810902360d5434581dd05da1b1c733871d09724544791814f02a2274c0e88a5082a30e9c51b88b91375053e0a9849c8253039c0b281290dba0fcc0a7854d02d226820a7c0e702ca04a436986dc8253039c0b286f502a2008c1378195027a04a45868ed109aa10240a7841f084a192c1f5835502861394336865d16020aa424484a11e01053e0b284c902be0bd40b681691f3618f47038d291bb200c488a83b50b863a0473e864501be0eec7c1412982ca008c07386f5033609bc0af82f509f204a420f84250c960fac29083f706aa244c0a184ff0aba1a2c1da84c1029e13440eb82ff054a128424d84b70cc219b432e865309122eb459c843317ad126e28485cd0c6a140c74a8ed31a8a323c37d82290d4d04a627c81650dea0544369816d02d234542a3814f1f3618f481884ff0aba2684152803108320ed43928129093623ac0e68968825304a42b688e88e4b38f47428e7d1d02381c6ec8c691cba39ec11984eb02e615f224dc49b0ada27ac8bc89e7074e3d8a24dc96d140e285c1ac849a8deb05941fa81530c7a00c437a46d3832a05a444e4647a0620e82011c26f01ce0594238846508e6191c0118ed108121c94133864b02a62c340a186d28e4b0594323826701ce008c325847108e609bc2328153161a3b4420481430e4a108c1aa89090a360aa2392cb0d1da210241f582a996020aa45ab8b8906b218e631c8f768047039c323816900451b4e34382a9960215b41544023882e099c3698165060a18f4193802300621bd41da84cf07be435a37aced921f21272323c26f02ca039c239913708122c343638d9704b229ac2b68aa2881310240e886468dcb030405f83328c9718f400e888a8c6b33747658f071dce35e401d81af1c1917366698f031dca35cc01d81b11c1914267268e7d0a063a1225cc99f03a22852204c12913e909be0b2819d04de0b2e2b48571100109be073816504c204741488f9b02a6050c0e3826f09720b2c20f842507d614841aa89651e021284273866d0cba122458042cb81ce09bc0b284711882047413082911f36054c25c8143038e2c3458091bd05532be45708b1915a212b4453426f82ca098408e828d04de107c290896509fe0bc2137c47305e1039e0b2819d01ce1424130826705961424133826104ae039c26a86350ae209bc2e6864b07de0aa44b78a6103a21022325c97f14ca2b640e88d488b9b27ac4eb89e707de14d4390450981ce154458680e70c6a15c42e685510ad22c042848ae28b9b05942e6856915f626a4571463581ce154457742cb8ae227cc4c28a6903a23f9c12c863485531354165423d8d561552073c0e7047a261c15443c186ba2692154c26704c209bc6978ed105522c0449581d1096a0d7446542a993a62e145ed8a9f162a0d74154423d84ce09840b2823d0e560674175423d82ca06741e084ff04de192c11e8aff141e1b9432686730cc313e44af423d878209bc130823d0c960fbc27f826704ae256c45582c706b626244c5464b95da099c12b82c71b2e26240e788d2878305940ce8261078212de81a8a52878313fc137826104ce095c26a84b7047a0fbc1e087250dea0d744b543c1942e28bc4f2835d078109be130826f0a5205940a990db093a12cc45444b784c227a2154d1b31fd61b92073c0e7096e219c0b280e7096e192c0ce81650b9a0aa458085090ada2b82325c0e7096e20d22e6c4b1189d12de0b284c902be11b427f836909a2067425b84b1113e0ecc0b4816b0b9a2bb45078f4f1dfa358c6da8f4b1e920f54072803f0776026c81783e68b9b0594236819d113e05ac0b4814309a212c425b83b3094213fc1b485cd0cc2075c39983ef0c951cce4b88d631e96126c7a483bb132919860b2846d0a8a134425884a109fe054488382910bba))) (q (ReplayFast.packedGroup 6 0xbdc0a5488581fe22125b4c3cb19e11aee118822314ee1aec81b4b67879e33d25b1c38919e908ee044823b20152d8635b910c96bf01ac534807119c600d40da803d00661adc6774b5b867205e467582ab19bd2d660c7813c96a333a410280e5046e24bc129822319cd12a625483e8962b03ac6bb8c090bde081401d869087cb33a40758f7d01d613046778b5107b2007c63a808119ee0dfc8538cf50c42039432183e507d22c54265889919f12d462138c7519ee10b466f8b3f83023f2252ac01b00f51a4607180748c5b013c7bf45ef87120e1c1c08c0919ee3dec67744cd967e33940da80e50c5a18fc30985ef0d22188433383d900ca0e241f484a909d224bc6cf8ce70492368c676817919be13340f882ab19d51336104833914a912a61c483d90d2641141bd84cd19e612a41a08cf8969702248b94b4983ee2d166718cf5167f2ca482c8c08967313ac1ec862120220de400980669653039412081ff071225ca593c3cb19e90d060b880e507960d041bc86210c860fa4264889910de00bc670817502e633b466f82b302750d061a08898899b003411b80e5079601942d2864507d20d1c67983411132133467c4b21a0ae1122589cb1319820e247a54b1387020e1466a4aa985163f04533c0570245296e54c8b13061e2b024fac9f514ce0c5c55449f586260c4452d46f592561bd4400492b93ea1f5a325c64b125527564ea89c708b626aa58fc569163b15bc4e34b1b817e3df2578caf1106d2c663c98749021a1e1a243c3f1090d2c5658a8dbd077a33d258ac3bf077233ca51fc0e3207a28fa588c4f70a012c3e5d18bf6961b0d741f68410961315bc4a04b0780b60dc2580c0db1d1d0d161a283b9147e140c320862f075928fe1dc8a3e95ff1da43ba810d0e8d2bf6071909e95f740bc1f24af79ff2280c579c01106ed06261848189060527d64fa87c095e342243de4aed8206055a575c56d128d12262058383100910ce244856d086522ae18988aa95d32a14558830f15e12b9e40a856d0fd92b96164877095c71dbc2b6878495c30474436498188e2107a243c3a71302121a56fc227044a360a56dcadb15be303c1118c1495bf08941138c5c95bb31bc2818c80811f024404790ea95b7304c62d822919052b660ce91bd0ffd2b46075905e8e9b1f1c086874c947715bc3bd49bf82be2b4213bc20704ed12fe24984be826703bc099496391ce28ec0e6896283eb07d44df81cb12810f161e28e1309cd1a0628c82788b0316043404ad7a0aa288a56ac56d0ffd137e7ed84de95070904541909c8c33187430c44478796111c5114ad181be288c1dd913493ff05e44b8485581c627fa282c50510a91b1e3dd81d110b917962b68bc4894f129c36388568ba303942f241e9847e0a742e881e885fb096c10982fc930714fc4c14acf839e0b2412c8d96842b092410a4acb85760afc0c6889f1dc604f2564cc67071639e2563c01d20e52aae02885de954f098c1454aa381d6068a550c38f1df921e643c80328df70fec1a7429f83c6097414f45e78df60bca128c05f00c2019462441d381c208c40d8803b0446081412885e703a529de534820514ed2a7e1f990e1083a01647cb4a938dba1194543c05908391b0e1f886c2950708a406e8f948e030fcc380497387b2342a4abc95713be072c4b94957839e07344ab4a69807629a2540cde918860e2c6f24a7f80560db204cc037013129ee2b4885e826303cc0984a7987ba16fa53bcfe104a129ce279852a94d70db4017812094d308140384a65806e01ca531c0970f4129860ab8a578036295a52ec089010e34322f2c2370bca282252bc02f06d909c6018802f04e21ada52ac23104a90a5e6e982971b99186e67e829719fd166630d859894a706f412281ec934303f44d04a51803601f2527c1d720c2293612f82e300ae0a320efc00d0026077a524c3491131291e07a813e948b06340a04a4389661342356c0e10d5a01d251fc3c907c928f608e8fc086a3149424c849d06a22262176c2ed0f4128e61718fc0946f0b8c8554a3580b625fa2cfc05f0b3d28b632285ee93ef05244fb807294530f5c8534a25879610b48534a2387a20d1c1bb4a2181fa16822d4c0390b5104de0bd8136943f386c6e384311c3928760708074943701ac03485270a3e0afa50ac25b0af1284e87f84f0941f14ac20b8290941b0f2c70c4a09846e38021e9c4a107a5281607a8d148bab090c2ea426d84da0c0a501c06122bd27fe1c7803d00e51c9e043872693f701647cf81228097012c03e436b80b20daa4fcc265051921e63458878801f037400747318ad215c439849f78b7616124fac3110f7d27ce060902693e305fc197492b92562c624f7cea503f632821a9c3fd06a522fe2a688be93d71e144f4c56b0ef5279e3b782d10f81279625890fc93af084c453904d0a0d06a60c190770351274e7668e43045234f24bfc09312fd27167358ef70452356a4ddc9bb1da635441138e5c937726ec11182291a8926ee69482251c9926de34589af87f63b3a4d4c21305f12696027807a9343061c09e499f808635324cac1b70441221e2b48886931709841464985a30a0cf46d582ee8987130c708497d92fa215c2b7886a92ff0d24019497d8ad215ac42a4887910e1ef24b8c0ef02610f4e1e98f5292df15a44b5c56f10ad221e16b878488b3) (q (ReplayFast.packedGroup 6 0x9c1a2c30b0b3e162c5ad85ed1411009e6dc81b507ca302401a803d19de0e640ed80271f81040e1a2837880430f946048ce90baa0ce41228ce706fe01d467181b5018e01ac006820919d633c401083c709ea0eba010ccef07ca3024674820919d6175419c8cfb048a339c1bf807519c633d41e780d500be0d0c1d080211b720aac66f81030c420ddc21384311a4633e2010c3e51812017c006813509d213cc34980210c42040c66f40758076081403a858b0bda094a1ecc1b500b636e428081db04be0b9414643c780d60f94604800d040a08246718ceb036a36e415683af80b641e45b0433999ea33a41f28c09026a33c41e5833909d213d42798cfb046e0d141bc82050412338c67584cd1fde38e4155851119da0a8466f85650a5605e467c857d19e60f7424789ce86f30f94604830b006a00ec8308ce2868b0f2c1f28c09071217542c1858d0c3a1914254433999e233a41f28c091b3e338c01d82050616162c2f68b5119f5094e1188252863300f41c78a3e86170e2434842f787aa0e3c1a242a39f8a07ba129c22304a508ee0068670820f0f2c1c09002820b339467d8b290615040e53b8249048a33b46738cfb02f202245bd4067852a04ea013c3d919ee08dc2ea838b004e339c044806119ca2d244b9406199ee0e2c7f78db919da0aac66f842d02f22bda013c2370baa009c4978b4919c9009e1c5897316e9008609e813b086e10ec151400d99e22c9c678800d19ca0f946048cfb19ea2ca4674400d801a019c66f8021049233b40bc810719c204140818b8d16d900360068cf9004209146738cfb01122e1c67485d500ce337c030824919da05e42d28633004e0354076802d026a414419c4027820e3384678848109260ebc6794021820e3384082802f00360084013802d03da07bc279871c84370f7425f414789920f8a006c02d028e3394006824916e2051c672800d00ce337c0bd8cf10862041c6708b8701da2e447db808903bf339c0d9c2ff0e1904de27481ee801b33b467880ed00ce337c0d981370b6e189c7fd814719ca05ec2188061170e2e447db823b001906ce0a38ce5052a019c66f817b0942041c6708105005a07c40f6870b16d9051e674830b0baa019c66f817b19e210c45c381ff028e13ac67d41478c4a077c1be410799f6041c672806719be05cc0438cf107b21afc67441079722041c5b4802d028e09141248ce719da06cc30941479716041e0a18cf100ce0084013802d026a051c1248b9103da0a54135810708020ffc10d83c707ae035c4af8cf88437019c66f8173010e2e1c07685b0828f2e440338cdf09d233b467d82f719e20f640b98b87010e03b47db842706f200b43098ce7028e0bd410d414799e2019c66f808702e603b45c38fb7085a33dc2188cf900c24094308859d0b760c642e881468c2733c40338cdf010e05cc0768b871f6e10b467b843119f2018481286110b3a16ec84990530ba3057c19b906686f305cc30942f799e233ec1ec806719be05cc0438061170e03b4017802d026a0a5467485d503da294c2ce85a501aa339c2dd862705ee052c24083b719e60d1c6cd837d20a233e2002c1ff143a00140f243399f6e06ce14a81f080cf33ec6748cf101fa3384033837919ca092467681b3010e2ce4604805f07b200b407f8101168a2d2c67583390ba233d25a5c0ff020200b41558b8f03e12d161048ceb055607c427a8a729673019c060909886f30de45a48cf086f306cc07e8ce1010e0de467c83db19e21afe2ea84eb0d7e2d121bccb670baa0c2c0d9806301fa33840438b87201604d467884eb167202e41c5829520d633da0d9c06701fa33840ba8ced07ca092467d8c0919d233946788b2919e9019e6788cfb0366009c010813500ce035c5c18ce5170e03641f28d770bde25cc60441b399e22e0c0d98ce480cf2e0c672806719e206ce5c28cfa80cf33c467a8b8319ca2e445c98ce719f606cc1e380fd19c22e1c00d806709d6175c5a5862702ee0de467c834707ba33ca5c9c02d04390de61e380c306f21a4c604837f00f92da65b48cf4970b2d246744b8381fa33840438b87170a0a5415982ab19da33ac0ba8cf100ca33ec5c1870d07b2339c5c890250c22414c19c8ce8972329dc67a4b8f826a05045c6c54914e52e1e5c38cfa971700b40f74b87846e33a25c2c02d03d92e0e13580fd05660c125c0c4cb079a2bf2338c135027907ae13481eb0ce12dee1e78243201528760ff8a1c96f30e048044b75925e339209accf5026a0f345bd423f8c8a0f8a09accf514ee04d46728171030205fc0c1823f19bd29de071830a8ccf0e04845423f99da3384888823f053a2dd22eac0e106170f9460441bf81c20ce411a8a770632088c67382f50e1904d60c08cdf030633b40c28cf902fe3384068813503de07b4274829519f63fb42da86670ba904d60c18ced02fe338409a81bf037a0c2c673413587ca04d40c08cde826b30245bc813516f7061467c4b79981203440f681b511d7338c1028ce8826b33c42188171052a04d42d98a0d19e90c2e18588ea96eb021c2d8400d801a339c1be84e9125d2dce529808919cd2dc614a81ec8bd718142f543e599e20f9467d4b6d89d2184e67a824519ce02246748cfb00c208bc06a80d101ca0f3c2d2859d0c2616ec28785110a0615946798cf9098e12042498ce12222) (ReplayFast.packedGroup 6 0x18ce41a8763021a1eea312c527097d184e2b587f68c1b15b442b45f38be61fe2304c545153e11122f9c77d05a61ed22f7c9f514b5055e0ab849c8a5f14d42978a8c89df14dc277400f82ea003a2edc3d10e79175e1e586668bab036c53245d1885228a20d9c169036516ee0428a5c830f0fcc549415d830e05722d5c26b113d126e130849a881309cc47442a988120aa22d4c121024a016487b413182e604c204cc2250131169602a834906d9168e2908dac8acb05f42b285a280430084589838b070e0e0c65f4021804216941c8838d199116967a08393197500860108f428b3f450c78d459d849207ca2ccc9c31ed90f1e1e390c31401162e234843b1f8d0a7e29f829e80eb061403a458188e6107a2bec473027a03d4080841e8af70d747d08ec50c99147626984ec804300847aa4511821a104a277c4d70a1613ba204c51108ae1022288c80508a2201a287c6d3116220b2283c3f50dba11942588716899b111407a8128898b07cc1248302897f0af415f8249054512a61b685590d6d125e174828b0a461572226c4d3140110ee1f990e1083a01641b6802f069a1104222818f027619a47714411841231ea200c25d0d390f9602183610b32026a1ecc1d10cde17cc34084e0878f11347d043af9c66397c14e8dd283bb134c29e851c82b7096c0ee415782ae056c0c5849686f732fc1dd8cbc855b30ec6fa41c5855a07144924379812a08944e943458f860b343f64041806e01040218c608683007401681228673030484a41c5838a0ab41ab891885f3016484242b18452089472342ad92220712152c75f106204343db427f81d2029a129c30f062e2b4a122c0f10b5108ee02b805302dd07961ae841083bf0a7c2c08982837f141c30482f8837b03dc0ac41b381ee41f209bc20d220a2af2082c1cf020a0a0209acc931de20e3c7764111805a006c0ec410b949a28da082c6e309c5040e171833e817b024c1ee8d6880ef05fc55140759f221312033c5210a520af2030d19b09ae042a013c0d103dd0086589838f1995004e0428231044a3fda006c06b0025002e12d81d105fa084c792816104fd00262d58110800f149c28f82ba800b0f340be859a800724ac37a8313062e1f62000cb8716d20f946048001001633940018005054a33ac1048ce8800b0f946048fcf11d5000e00180070b1617b42c1861d000a337c0b98ce10002002c6728ce900120abc15a8cf1001a338c0ef802101b2094a006c0211aee030405e80bb001a06d40098cef026e041a004c0210006001c2c185db000a337c0b98ce10002002c6728ce901b203041f28c09001a04d40138ce700123f3c67140279ade0664884400983621aea001c00100163394013800519be008406c83e51812017c7e98003007616c467182950011009e044808719ce06cc670400b99d200841f28c091aee01846784007804235dc06c83e5181201dc2f78cf0800333a400383e51812000410281ff00ce338c0da8ce48003008406c83e51812001466f8ced02f200048258ce48003001c1f28c09000200ec6718009836a008406081ec8003001466f8ced02f20f94604805f004203647e9800719da001466f802101820224000800b19ce002467181b700ce009c2c18fe900ea38e46724075853a0792033c02101820f9460481ff03da3392013c02101b20f940388c088013001c0028cdf19da0f9460482050012339414e870280132dcc003cced000e3394013806719de00340448ce7037a022c6798021017a28d46718009052a001466f817901b20f94604807519d102be267821a80eb3ffc7ef8a6880cf009c0048001052a001466f8179004203641f28c0919ea0e3c48f8072804f001466f81790042036406083e51812017c2cd900b0b06188467a802719d233bc03a820519c6367c67884e9020d009e0028cdf02f20f94604805f004203642cd8583052a02f405d800d19d215ec67582a1055a004c6718b1519e1004e0da8b60800f001466f8ced02f2008406c83e51812412c0ff8ce8800b33c411d8427000a160c30e800719d2009c672823307ca30240ff8fe9001a04d467a83cb06ee004c03381e4800f0f945b18c08800b003409a813b07ca3024674802719ca07fc11d84270042036414a800519f210e467b838b00ed001611983e5181207fc01083d71aee17bc1858005000e42b42eb402799d208ec01080d901760f94604800d026a04ec2a682ab056233ac10480270b062d7a013ccf119d204d4006813b056208ec2a68427004e13a427981030a5610f467c40278c1a04d4006813b055633ac1598ced004203046cf8ce307ca302401d8209046a0a5401081bf19f602bc0138d7682070f5c30e802107ca30241bd83891aed00860108cf080eb00f41c78690804333d46748021020901865948cfa804333a42ea83e51812017c006806b0672031c1178245049233ec6738ced011233d41e78cf1071201d467181b5099a008427484f50206144428782090aca140c6758cf919e60ebc1a08b7919dd00861f28c0919d2175419c822f19f60914673824919da33d4678838900ea338c01083cf01120f646dc8cef007a009c1048ceb00c2156c280402787ca30241c483cf0baa0d12010c33919f633a467a824519ce02241248ced045e17541f28c0906fe01d4671802119e20dfc1e785d507ca302408184e91b72))))) (q (q (q (ReplayFast.packedGroup 6 0x14542aa412988fe04a25cac1ff1dd527d622f811d13ea03324d1c2130a16268a5b3c54907e611945b34b9388e2191e32388be829b04fc0a080ff029919fe072867e8133036c04c4b9192c62f92247c087091d077e29f81de8b1715142c5401381ba004a030c50b00c12aa612f8aa888a3114443141e982f207a25c7c05921192c5652389f9027d04ae57b83b101a604ac58a481786b60d6440b4b8d81a629825c1c54907e6119c09448e791ce1c1222ec45d106d26062b48a7691030fcc36e8187022e220239ec4570e79250e3668b8321a924ae04782611316045c4c440c7818e24aa473c36706ca29743778980909f250c427469188e2067434848e5827e291c1fc841e8b5311c487b8a4316da0d941d8445b91ce116c47240f781ee16a25c5c36700ae10925b9c145222d14c62988b72970f2e9422d8bec94373e341308a1a80d300c4017801f03b201a25c2d0fd217e110a5c1c36706ca1c425bfcfd90ed10ff601783fd02512a5654a845b15092dee145829302321c425bcc2d10fad15961ed856494cf0a2c146811114cd226e131889a96eb0d742884b738a6614d45444b718ade2fa25b6caf721dd2da6084816696cf133436e4b63824a00025b0c56d166d22b6456891c84df0344190826e96bf15a42b78a94928f15bc4a34b5b8ad223e25a8ca750ad629c25a5c0f516b103e607c8122969315a43c24b4589462fb259cc5711f0920c63ae881f012e1e6a228c83108a220fa594c031003e0762593c56f17d9019e03382a2962b34d41ee8af69627281415c4a61a1d2298469a4af787ea055c07b849c95bf293c569ca93057d2abe46189cd012e2dfa552c40911dd0ca61fa852a864f0c9c19480d6953f0a345268aa89527097c153813d01ea0a32543c4570eed297608f8a5c94ff2a1c20f4a779086114441b4a699086115442b4a65833e035a52fc2e3147918de31b902294bb045c0194a5b93420b0a526c0f5057d22ae2d589688e6f03dc091431f863e1cda44cc1831fa2068a333c4650ccd1d4e23284d08d2304743a9841e861f15a45a74253861e297c187825315490c3e348830f115629d235fc6bf1131123612e82130919070e0e18220947f0b4c3d4400b89aa002c2704a358ade202a331c14507e2198a305c259224512361d383f1028a182c2464a1b837a3e6a331c663205118de0a28636936f19b434189a293130fcc440497f83020502476c25b13110ef61de88e991d20eec1dc8d5291d33c4c1df8d5486f70dec8b383b9077e30721decd571e420ef478a416f93e205ba459c4251163107c02d8ea28ea7047429488ec8dd71bac3a9489b86820a420dec159037a044487348798dc623a200bc01710f102f600b80bc910b005c44d4881802e22ca438c01716c120a600b8a348e3b005c38e4737802e21c239ac01712fd1c9600b89b6863f005c18f4711802e1c92345c0170d1515d600b85748def005c71a46f3802e389206bc01701ad00ce00b80328ddf005c7b946eb821a1ea236fc35d1005145e12e8fda88031354200423d8a2e08f233ec25d0a6a19f236dc0ff1fad0f0659583c116991b6600b811910511b5e07a813c875f221409e437b86f630621b0c3851d6d0a5e1d788b1052e37521a1c34306c11b4612d912284fb096413e44b7896e0a42366c11d096e4352364c11d0e224352362cc7b18ce07dc64d46938e220a42035cd93185207ec6c1406982460a4202ecc4d053a32da00bd15709fe005a012c4771f79005e88d86d70e6a017400b86f305a21b1200bc295058a01ac01280170e560db437586d906b213e488991191d6901768aa86cd0dae1cd4162805d00d601a415c831d0e6e1bcc36486f70da21cac7de847304b61b7c22584f90dd61b6c29c83ed0d261bba39bd0f30de51cd68ab84ff110119ae33585c48e2314a420f4709823a108a36ac1fb1bb5017602e82c5110213fc61844b78a52108a24ad17704f5033608e80cb884614a4146405d986201ac034805d0b46286c24a84b680bb1b5406680cb09fe0ccc36684f900ba0c4c388405d8e1244fc02e470980d61cd488187088e231cdc38882cd00b928a60fe8c5c943b150c2ae4a11840a31f2005c66d0cee181c2f185fb001528061fa8f7493eb016c85a462989a618a24e7c3bb0d1d258e2b48a1083eb07d44b149c98a063bba4e1c9c31aae03946a349c381ba037c7784973812e00021eac3cf07b60f547b0496d844634721b1c3bf00860e041a181070c320d8a247c0850116344a1a7c48f07ba0d3a495c0c5011e0cc243cc54d088a457429488788a5f14cc297492587920eec1f1902f0139247e04480850116350245fc471084921e645f88789233378c6f585031bcd0ab661d82ad1a060efc6fe467f879e0fa20eec1cf23220772314c6730c5219fc271839703f613c2488c5d7218e42ca35ac0870d6923ae7258d27044a396a474c4d3039e138a058c0b121b122c614d8d0e913f1024477882d839a073c4b647b1809e0dc239ec56910851c363e387d508a21f22385cadf00011c0e01f80dd044a03c40b08fd48deb3e3c0984231811208c480546e186ba1b8450046d3839e472434e46bf8d7a1a5235dc4d31c811a76169914a8d27134c4e4460987e611a4304469191562aba340c01914fd19c606d907e8cd320ac08687b08aff0eec2bf466787e610722bfc3c90afd) (q (ReplayFast.packedGroup 6 0xd8400e85df058a1554355866f01960b14100413580260bec01a8103026a112c20e413580260ba401a82fb0a02040c70182e3096e047c1428885026a140429584f506c208563c182390d4a07fc1c488ca826b177c16285010a5e1554355866f110a13a429584f506c20854065c1350472032c0fd84e684732fd40fb8aa0842b0b1429782018aaa1aac33780e683cf42740f382331e0d04d61b081350d4a032c0ff83891df504d61b08be109d607dc4658c9506c6325a073c5691296254c0738928820714a41fb8a5d0521032e1b08385071e35ac35288cb1cf22a0c7ac40b599660e0465a40139772004a056c9a10571004e0818a37052600d414580130836125c29385230a5208545884013847200d40658103051614a420e8473146e2c541498f8d216e133c69a8f8d146e1c6c1458293202a42dc0cb833f04c60884264833704e62eb419a83b3045e01040098687026a1e02009c2ad05b6004c1004041816e02b405a8d7107aa0f4c0208e871ed63ba47b28f09044615fa16dcbef05b6080c40342ad8fa61e0211cc103051614a42918a37042b085419f423185ba31ca09ac1351386247c11c8da518962f0402f8233071e23a481d81771c3d004e11c801305360ab43c88755103618143ee40139a9e017c1f38be700262f64338838f201e377c746817b0461181610981451b89040e3548103181a00d4302841d0a4214942ae8b108c0b032c01a8103162a11cc38d8c0d08e60d842cf8b8f0c0a0a6c0a8c151179a2e82302cb5b11ed040e354803515a610742908adf0205004e6f08e0f1d263a7c69b817300250f9e34b8ec8840308e41008135178236941c786a31da908e65e2837b15ba08e416d80e504aa28b41f342db97d63262100c2db040218146038be695a700d40658473149e2b4c280408f811e314a3e9c7d305a2219a5e5cfcd067d2ece420884b095a21aa065c0cb17652f2624b891a976728dc7c68bc8974330d462440cb9652032c543c05b06d9032e065847d1235032e01a80cb0aba14842918b29051a047c1b6841c819700d42ab80cb003a06e420b90b481972a1c0ec811f01952e3e1b081fd17d22a8664b88cb07023252543c05b083642d250fc9230ad624a2403cbef17ed1cde54387828d2f31fc1c78eba8c03330461083bf19a90b7675483891d5901c62878600807b330c6228ccc806b385416e889b006a09847c6873720ba0ba4644847b055228440108696806b0b7401a8497138100d616e889b044228dc23d84790aa20ba427c8197099e0a2c14981f1217640542948109211a126400f83b5100e0a4c8468035171e0cdc139859f06c201c401e860f038a2f42508ca11224a31a40ff8e5c94233a845088e3c939331a474083891cf522b65a4878285bb2b4416e88ad13831c6c4b2c3690041201e4038810915b0ba4456491b80421c6a403c80d100e2014586880285bb071c19b8273089611ec23c855105d213e40cb84cf180a0cfc7e68bb31f32299c294826104c60a1c85d827f09320cd40ec8bad045e007c01a83b106d2208c16e8919901a20144018933101122b62ae852314cd03865f2884904660382424caa11e091c0e51a89c08d83015c8384697923a15a448d45d381be40ea100c2010ba60b6c30285890ce234fc1c78d42847308e41208c908c1f183c0fe81ff1741183e3078ecd13923bd2307c2010c1d180e3018c7b070e31da301c38b07263afa300c8ad0bd725942c3c58703fa080464e458798fa08247504503981631f2170cc7d1d820e2476342dd85ba370409a80e1185631546428703182d038607081ff0b0d0b7628182dd03fa0b8430086030b5a17a412a80e101ba2f2a16ec69712320a6c16e86010b5a3fb450f81328a072b7428180e1041209542f582e08a073a641c28e9a807b2fcc01b803d0a050d861b086c080e30a2c2918f8d0a52070c19b827300e22b6c3cf48239066216c424893310451a86350836e981b3f3c19f4123805e007c091473784c2439c31e80590e6d302e75c83851d81302606080d10345301e2c486708a0734fc6af85031acd301658a825f174d2b4e12f854b05760c9412f854b15a501c65fc80710ee12fe61048207040238c2275cc6318da303c62c8c6718c213ac1b14bf798ca31b42818c5a97eb318c633838118c12fce5f4807097df081c1008e3f1c5e140c71d460f8c1e2fae64f850319052fa6100836186c20e3c1c48eb486c30d8475f4be79a6e0e3c6994be5807200dc0004be19832307c1c08c1a97b33a2469c8e9c97af32541c08c9695bb2b7463c4bd1990e33142818cbc80e30b84302858900e219c40718d6b070a35825e6c38f070a37ea5e5cc0b1822420c6064bc991320cfa5e2ccd919a2140c6464a0999aa32745048cdc85f70b8c04782fa975f3ff456889a5096d167e2cf8baf229e32a25e0cf2b1e42140c76b4bb99ffa2b441494bb5852214a42104adf946e097c1928ade97670ba451b825f0a8e0c8c1928d9f15a5136629384d909b6297414645398a723de25d7d1390702328a5d6c0d520192e9e145828d00ae06aa498c35b12622c5a5d1c3851c592e3e5c7829291730fd445c834909391c7688588850e392e168808be882ab12c45c289e5096205542ee84429307135c28589829743329c657850319092e6e26a84de91730fd445c8d349733073c8e24b9784f2) (ReplayFast.packedGroup 6 0xfb4390403b80760c2a16ec70b1b010b6e26e8402815b02b4182424780aa091a156d0c1113a0634182429b860606241994293900a1b7c4064287a0c60682137c11f03310996722913d10c10806253820084ab165c5248b8d0d290946445824782de029405f832e8473134c27690ff09c1080665c8f3907123cf20dac1b504022e7210acae90cba0c441898a5884030d5c1ad8b7c836b0d641ad8b5c83331bbc47341299e7632dc1c48f36823b114c3e640cd90ce1d8c420884b0fd2217441286630f4101a65ef8b8917fe24cc5d5406191061262020c56b10c900d61908daa802f15a453440139c2a005c51c80130a9a097c0858a37006a01046dd90610d8210dc15f40418026005c2a6810b146e076483081bb1621005e00b819d006a0cfc00980170326059419a824903322eb437b80cd023a3eec1b4804100c20a4a020c035067e023c00b8199002605945d68fbb06d213e40c9833504921bdc0668337023205b4020828b00c32ca40da8200808309cc29382870e220da403483530f1e0e8c56d80410ad624745fc8686808301045a38a711682245c29d81e300c1047601a801700261c6c08e828d0a52148c13289f50251047600b811d08fe2592100c3b10ee2074c4084017802e28dc009854d006a097c1008a4f057d08060098a370a9a097c0f3c10b174e065e1f99070802f005c01a8201032e033400986a90cce079a09ac85f104e1fac4268765026a21a20f3c1e714cd080600b8013032e00d4066828b03cf14a42918b20808325140208b4283a7183c5ec8da504122b720dac59f06c20544020829b0ed501a62cf836102a20104034829b119901065c7859e802f00d400980170a8a3f1c27c804104be2aa45d383ff097d010601a8017002630247e38a67006a0cfc0c182610669005e01a833f0306004c0d180bb002e11fc1f98041146e097c2a68ee30372136459484dc808300d419f8041113103860f3881c808300d4009801708fe262c7c680571256140200bc035067e060c0d180bb1f22004c0208a371472042c12f854d063a42dc00b81ab05660fcc56583510985005e2a682bf036a005a020c035067e060c6048041066903367f189f90275010601a8f8d04c20cfc0c18a670d5243dc50d4035808200d41b48013019a1194174897c806b010401a82e9002603840ce847e81c30fcc384405d8ade1e0a020c0130082017417485010a920a2436e8369033e46040cb833d0992071c171842702222ca42ee8b2104a203841fd8f751c72294c4e083b5091e08bc38d844b099e05446e481d30206353c07788231ff23d4c1d483a51035074e1bd8be1007a1e441e985d303a502d610080b5070a0e3c79a42019e6232c41c48f2e81c3004c17485010a922c842928b1080bb01041748c09040211fc22c804104020a2417482e306d238e419e8337022209fc2ee805d0e36140c07081ff1091080600982890e45017663e860100ba1f12070c50301c2180402e88f083a7326c60f82251919040e6d88db3070a36da06bc3d7079a3322065c38f07123be2038cc2f186501be61281f7184d01a656d8069071e0e2477c8edb03a639b2034cadb11961bf40e988ea808301c402082910a52148c13282e3002617745904041850a080422580cb06d2226c03882fb05d20b8c0098427066e1404274854902061c6c19e84cf033e065c7f19015216e43f46e4806904420ed42dd83df01ae08bc0208b2107d608540a8823900de1c9c50182471c4e38ac34c8e28848f0e3c5d1423986f62b6c4cc899306be267210ac369038a1d9c56d805f1a9e40942f682551caa341c6a541038a920b8c19e8fe302060fec590420181960da401a41e9812e0e9c8d340cb80e2004c17182e916ce1402038c2e905c601c414885230a4e098c0658b1083cf15bc412407185f60ba4009828503ce11fc08f8e0300e1079e1718fe3067a0ba40f38459113627ec0658a11038a3ccc6fc8eb9053a23cc2b788f683cf047c7018013050a0bec174807193121402009c071002606be0cc8080819b07a41b4407180e2004c06681af03ce0ba4354845e819b01c400980cd03d3047445886c8819b0da4038c071002606bc17480cd03cf067423c41af8026067423e40e780460c3c5a64071806a004c066819d1792008448d84f9220e36e403840358042039a009c035175e004a065cc0903d9004e009803501960a240d7844b116506be06586a900260ba438d80350026032c14490e905d20a0c17182c5084606bc1f581e710ba2ecc433886b0faa1fa4425876309aa17347d841e78a5e1554355866f040215a442f87a3132e209a0d7cf9b04de2802081c1b31b55032e065801301cf0ba438d40cb80260ba406580e70e6e0d546e1873d0f4221743b18825039a025c60783930789039e0658355006a004c17182e9058a040c20d829121ce148c29382630a0211f452080d1099e298407388250f061e8442e8bb310ce1d8c3f4884b039a04d60a2848a81cf14bc2aa86ab0cde039c7e58d0114f5040e0658ac7006a004c17d81030196370c1718e03027e0ba419b82730a0213a453f841f00660a1435b89c909ea284417081af03ce173c80885cb0bd228246a78d751376088410e82f5045e091c12a8a8103d23bda065c0cb08960082065c135006a004c01082e904c6140426d84e9141e14b427a8361042a))) (q (ReplayFast.packedGroup 6 0x3340368a37110d0bb640f882f06ae2032149c8170525033603682c505f615440478f8d019909be20f8a7f14d61072131c4d3078906361648b9882cf06340b3424387ba1afa11ec2430ac9059e5498a4482af05fc69a413787ea16a41768157066901b62b488270ad229ec11e8167163a15bc0368165157a23b45f8406d847a29ec03685690812059c58e856f128e22f404b82630cee178c2fd8f25204204da131c56f081244044cb8bed09f628d20b3c19d00da28dc53d856902ce08f420487a307b21aac13186770bf609e4140851502121554225841f04de3c042489185066509be36e846484c73af427384e106aa144c33385550896191c22b423d8ad201b451b87bc82cf25ac0ce87bd104e102411e82630bee19cc273816706ba24d2131caf10501059e680821906ba13ec0b3423d935621fc1ae810d22dd01b64b78b490aa208f4131823d0ad201b453d87a309f62d9c29784650aaa1aac1ec8a170cde0f644cb8a06847b067403683a90ad21544177812510be20b423f421986ba0d64596406d843228ec10c806d0aa215a411e8013011e250c06690e71556258c58e8b27039a15bc5af8f4706160c845bb423d92c615442b78b5f136209bc5f6421980da15442b4823d1296253c47c871504de23bc00983d5043109be204860a847b01b42a882630ad201b42a882ef10be20b411e85010896067c19f859d0d0e1304323426380260f54047821988e21a4c13780cd04c63e34831905d130a08640d98a4314c908f62018e6680db15a44b58b49033a08f42b4830f0026226c42f844b0fae01b4413423d8ad221f411e885e861f122c22d848b10fa0d4c24585690aa215bc5af89b1061e271a22dc47d12c6123422d8569170e1024880448d8ad22e1c4169100891706742a882ef0ad2217c44f812508ff2bc46c2447d8aa219dc2fd8569152a27544d8897517210c161338a5b060911ae06f892488af15a45e1845716a911964218457102911761f68a1488a303542ff440f8d4a0fc463144018a4a1892095cb6d21de43dc1a4812a85b70fd416d8328815b099c18e9105191202b21d1c18105710cd617690e886671e143de88a70fd50cbe47f890111fa23ec7b689028643025c0f18d16861f14d435888a485f72dfc16882d70f490bb635e812a85b72bb4030424780260b2a105c92f114107a622e8814826b234c40040cd8ad20a440668569026a209c1658b4914f6004c2b487d712d611ac44d856909f601b60f888650eca1e8c0f181cd012e082c68b806d1b860e8209ac0cd0ad2209c16585691c062d242b7824710ae004c19785070ea61b7433384a102120d540f4813513a221fc4de913d0cd63f0a09ac1cd026907a644b897b157207a4562424797222abc56088c30a0e1d4c76e827f17aa23145b98bfc819b033413182470fd221743c18763104a1e840e680970442219c13f82131a3109964f78e5e848f0b2c12383a904ca15a4148cb790f0909962978a7b0ad229dc11ec5550d5619bc0b3823d104d091e06682cb002614a413188e712dd059e5d28b9f08ca24d2066c0cd07520cb417882cb0c9619843d0885d1cbe07343c140cd8a9e03341488109061e0a2c44d8123058a137429583eb02ce1e0c17d885d06421144176870d09a61fa428b826482cf15a42978a770aaa1aac324840f15622e7c5d48401150905162b68954819b059c14582c5028a0e8c19980cc828b091c29781450669059e148854f02ce0b6a232cec31355059e399801305220424238864706aa059c066445f8a16159a0b3c52f02cd11563be82d90ff102360468a1113761bfa229c25f0521100e2388500874f212c1d38824859f0b3c4f343a387461e0a1f8c6a518ee07dc64b43e796fa2f4c1d38bfa837b26dc75e418984c20c240c481bc87bf08ec44543d396522c1a1afc1111c050cd61d183350d56197c342835f11b6236446888d7074e0f4a1eac69100250f4e46a8f6f11ad0f1629f81e314263b0a1e0c7670f021dcc8148778876317f4337913c875313ec0094335866a15521d2c1f11b722a9a190c321151614f454d43218a7e15045df41458aaa1aac32f832102890cd62b7877b05a21f32190cb1f0aaa1aac33781cd1d863af45b842478f420c8419a81cd048d0cce199884f039a1e6422a879487471dec22a8776828b15bc0a2435f961215bc4a28923120240a449c430b981207ca132c1cd06be0c2a0b3c26502ce1e6c1d187970f3e1e2c3c483f104ba2e6a1d1c877136626b44bc8fc30cd639120b3c3a31a0219b433a86830b8e0e940b387610eaa40a43a741679f86059c04b87dc874b1d6c444881a87471f9441e883110b21f3c423885b0eba059c26b83f10cfa1712132c7670efa1dcc3b687790f0209941b9902886bf3b0c5874335866a23721a9c56f1282248c11e892c866b24f44a88873126e23dc482848d124d0bee17d885c8667213c2b788531d7a19b434187e30f3220748148844848f033429885550d5615bc337865f028a3af45c2414596de2ec45f18bc7157622dc0a28f6882df05bc12388a2865f380c5c140cb9196032c5eb42db82460d0416d425586ea08e20abc25514ae055a0dac1b507810c865be8bfb157e230454b8bd3139612345dd430f8256178457b42fb8faa1fa412e82fa8617139461c84d318010bee3ea882510c6210441a853f09a6) (q (ReplayFast.packedGroup 6 0x2c0148019058a0764855400b80ea0b1400581031f82046485581eb03b1040e09a800b020601d412f82c514ce097c44041358016152c03a82c5038a01d412f82c514ce002c03a825f058a3f0485581c1023e4182005c075058a05140b38a3d21563f0408c81090a9a002c09a8867106a41c41f581e51049059e162807504be299c0818145030e0fcc16280750a9a41c48554145801601d409a82c502ce051451e8fc10212219c4128aef161a0d5a0a2c1670206070c005813500ea097c16290ab14ce015c81890611aba051443381d38a023c045c98a4903a5070e03a825f058a0a320a2c1451219059e0818075001604d41628167033a0b1403a825f14cd059e12f8a37179628e45898167057e14b42d18013063a0c3408481c72062042c51e847103323c043828335036e12841aa8a7909ce19b433a86b90b8e070c0e988c715863f0c5ed41c392aa253422f89508383152c14841bb89f62f2a056c0ad0026097c2a682bf146e416451c810b03b206ec85e812f84be19941d040ad84be153415f81e7146d01d603a813500161eea03ac10300160b5409a82c5033a1e8405680748207002c09a850480eb040c3f4400b8a8e0b1403a872b0aba11cc00584f9004d002e0978075058a151c2ae84730016090423b827706b613e4225872b0386340433682af0382008c10f82b1056715b43d342b185a61fec3f987d909a614dc22e42af86b6340433a864f039a144449887ae80170b142a380750aba11cc23b872b131e002c0ce844b06d204940eb831f0526361c27386eb0cea24c432787af10322dd43ac400b833a1e4c3d687df0eae002c419412f858a151c03a872b0aba11cc27c847708960a543ba87710efe0d6c269913d0cda19d432986790c561ddc1f683750a7a0e5489d8397086a13c428e80e302f604ba13bca3f0fd909063d682d30fe104be120812e84a3073c498421f8f0a12e43de4209962e18a432641398f72073c09c402784be0714013828f022207e64b48fcd1b3e0af4068813c838b097c8558fc10232044c830896880eb01d40e2860d0fed07162b980752289070e3c682d30f0d07063a882d30e95009e1a0802712b629344b44027857a0aec01386d680eb151c162807504be28dc0098111149e31444b4407589fe0b1427c807503ae3ef42258c7503823f1c0e181c506d20a4c22d41c5905a07340fc81cf12ce1ee44ac895d09de385c33d41c3858a07047e384ff131e075c19b8135052a122c1b481c509ce19b430381c31bae0b7c3b4876d0ece0bf43c041c39f7a31d4630898f0a8e10dc0e18e47066e0a5419f8e5505661a8c71b41c19f7a31d427f82c509f2064c4c781d70a8e11e4104847d08020cfc243832303de0abc0e0801d1f8a0ca420b8250841313fc27c82038ef61ddc3bf877108061dca0e0c547005a07bc2d541398f72074446d40678a8e019c15c407583ae3ef42258c7509f213fc03a84790272121c101847f04d207044d7835282730b146048f9109f23ef427f807508f208242ef86f3003a07bc09c42099f7a13fc03a8767131e302410f8c7503ae08241b481c51caa0ac46904209824a09dc0abc0010e1608a46ce407589fe0b1427c898f1812087c7c88fbd18ea075c2a38fc707460c9403a81a30de6036423e840102ae0ecc104848705b611fc56384a708b63a1c7418e7f18d60bdc727420983ae287c18f820906aa139c33686750d0618ac1e0832e8413129c1bd8e831cea0c6473f42079b0608246124203824a07341018207163230a216dc1f50ad620b20abc15705b5122e0fa856b154904e619281390571116e72a820918c11086101820718510e8e2a3842103de0e8c22d4421805a09a42104487890e122a1a9c36905260d4c48c448d8ee60d743ba448b97f228a462c4487840607e41038c70863f0c7c3b381cf0f0d09de58c827715b511fe60481ee8207219c0058762815b17d42a680ac80e3040c03842df85be3fc47f6447d9a2a3ea41d7415780ea055a22dc5c310f5115e2398fbc8843345415e425583a20952204c5250a5222aa201c3590b321aea1e2c36d0841002e0e8800a86af179457c43539cda39c41c48bf4868708644d3419b898e134209ac2c50aa204d4014801903b242ac16a819b0d9604d20cdc19d019904d62a98135110e097c4b782c5068604d44b7888706a628dc08581d9037635748828a4f038e0b1482c801304be11c45658521083a0d54273866d0b0e1a0c2b4819b12510d4e51b810b03b206ec52782c5002628e412f89af066a11c41a1c19d14cd0cd65028a4305720c8c1928a64863f07444c64291a38603d44b4422d8c320d0a003c0c709e6001a0c4c08f05950556018910e811f25bc0ce808e8257075c036408f92de023c2b48826811f0b2c2b4829102aa0cd42b4808f019a004c2388b8b1aba2ca40e38f01033e2e4c1aa84e70cda19dc34185e30256062418f87a3012e08b443482130fd50c7e46488b510fe40a444b419b91be24fc4a99029120d04ae09584b3063d0556066833516522c1c2b4819b0a6a004c0e387a306a62ea44578ebd012e19dc33985e30d5e08b42aa820d0426112c53b8ab102aa06221a9c4fb06ba03346dc91a50f461e144328765012e078c699433583ae0332199c4ad090d04d62b481348643073411640cd819a0b2a187c25909bd0bbe1ac815a819b) (ReplayFast.packedGroup 6 0x10bc69880431d4e0e746398a0d0cb211842658eb1030a068a021c5d700860efc11640e1885210b47588b4b1bb9028675680a108ea038420d8ea7077e09da050cea908363a9c7568381000a200c1df80a11a610a0e25e84a71d6109de80a8d3084d70e2c09042538262382a090cad70ba903ee092812101f6107210cc0490431093e028816d10ea004c7cb4241898231ca11dcc73006e0164213834b069a0d244848eab1d5208c44df8f9684532924220422581be2bec04d421f9a2a377210cc0051ef9081e1df83e481d700142608ea71342109c1cf90131d52093c7198e971a6208a448840e9877e12ec4cf409d9ef63aba002c207000a030474b80eb18e6080404e8b00800b03a400241b9a2621632074cead07763aac1df8a491d4d03662138a22800b001475480bf0182030c7568eb10de634c40758c73006e3a5c2658eaf040203a475580d9077e3a9c7598349046e06e435680e707322a1a0dccead077e3a9c74b8229044a38cc745805b1ab9036605f80c101861bcc6988e97013a02fc06080c31d5a1bcc69880eb18e60f3410080d915f61a3a074cead1d2e02fc06080c30de634c40758c73079a08041a383bb01d2273c2c9858f0c42185c51184a3075503a6060809d8452089471990cb1d1500167588ea901d234c475980051d2d00ee24085be800b02140328ead079a080406c80c3017e08dc33f86430c8218fc80785910b36001435a80eb007605ec7528e0b18e608646ee80371d5603f404e83bf0276268475382b70df606e4414403b98e6039c01d8e32843331cc01b805f1d2e021475683cd0402036406083bb08d60f8c72482250c7e039c74586b5000a34ec70582ff1d49081e0748d3084030dfc75682311d520e044d28ea6813b027404d822502be35bc74541f7887237720f4c6e32041071600587d48253004c1748c50805704a40e2802a83cf3b1c78281ff19a902ee05d8a1083cb385401041d989263e1a0abc15705b9074e00e90a4838b0e4c1c58f348387180c17041c1890212f20dfc19d0a0906f6572800b0f8506d60da89fd00262d8456641b7862e06fa0dacb2f036a073c48a41b5836a06dc55681c10da22cc20dbc1c1166e2cc42698b330a1624540e784e1037a19b41068679130629bc88281b6836b06d448a41c1966e15a427c8b34836f15b456641b580160b2453741a1871206620cdc9c915920e4c1c38c6283332f94039419180160b1a0c3c7d702df15ac3e641538c360a6414e8d30825f04f4392813a8257002c1678660818b0314237808100f602fc00d813a81cf121c34340b3a1de107c21283f902dd0246005812a80d3329c656848518a9015e0cc809103ae13ec49784ff1aba015c026805b003e06dc0e388bf033a08ec05989952196137424d830102a6035417880690a9a04bc1614069a0ca134422580231672266c03440918332357402b8091016706dc7d383de81233574026805b0166133c04880210322039c4ca40919aba016c02b80b3099e10940268191038e0aa4258823b028600840488569033502ce6ae805300ae067402d81911912265405990e50476050c268844b004606d421181870a420c141658661034106d62258b39036a0f9c5e98fb517390686165907b077a2df20cdcb3b165606d45a68b2316a60fbc31c409196ae07a404841918322075a0ccc165132906466ae80570026013402d89951316156c0108ae682cf21e434e413f887a10fc0dc413580a6076208fc3c907721a7a083c1070c3e164485981cd06c5044e2d6861d08620f5c5798c36818b04fc0a0801b163502ee05d80c5022607dc1f8842d187d044e631842d18790316352820503fe44b205dc113085a374436a8c4281232d3c5aa8b2d032212d459e408d8ae6243a015ccb3070e32d200cc01305e213e400c402994a60a6c12487388033004c178855b023e02ec436828915c2006403d802903e200ac048836f011a143c01081668177047c06280130176068208fc01305e2156c08f828300260bc40cc811f15a2008409a419994ae2b1c2ac8870823f004c1788199023e156c364411f8332004c178811f1ffa26942ad8bb4823f004c178855b0026066c0cc813505e2047c87390ef097a0cb40018200823f0a1408f84a90041066e00982f1033211cc09a802120c60a1c0618559038243d40cd41c1850a047c4b0419980260bc41b48e15026a156c0104191969e0864592416780261e3c1429063202a05a444e8253065a10cc4e2413580262b9a089c3f11cad033e1358faa815b1b1c3d040758a421022012cea907ae3ac2005c02500161bb2012c02500ea002c16280ad019e1cac58240ad946e004c0dd80ac804b002c089802509f2033a089c0751472004c51b802504be0b140dd81c0804b01d409a82c500ea0094855825f1f82044c0fc8547001606745c8414580262c2a012c075004a04d600582c5004e033e22a885c804f097c2a380271f82045c0fc90aa804b01d412f82c514ce0b1403a8a37019e2f2c0099059004a042c0058199036e29ec4a481d317f5033e03a801304be002c1628a67019e2e42081c51f0801033e23a8fbc807b033c01e8389071e3d1203ac88700ea002c2f940758016217408181d700163ef422b819d2072049463a80750ef904663d08825024a18cc05389730ec5040e005819080eb1084103400b80ea)))) (q (q (ReplayFast.packedGroup 6 0x1e475380551d5a004408a404b8142012c75840a187ba00d46ca80931c1603c403e8d311d5e00140508ea7014e029482d815f003e31cc8378245076e169c05584812101028603e8d3101330014489409380fa34c400280991d62024c0af85a10036028a049cead1d5e026475883dd092616fc75380351b2a024c6ee80ef20de169c30e8a251d51024e04c8eb10316124c1ee8093000a03f40ae909b04ce0c9c160409980fa34c40b5807d1a6235b4025407d806a365403e80839c160584004407d80fa012c758849318e63abc754838b07ba3ab4004815f14423e2c0508ddc80fb3abc7548ead070e020a027ceaf006a3654002818100fa006c027813d1d4e438c24440839d523abc01a8d951d5a00240af81611c16020c6ee80a110de3ac42658098814300d46ca84c901323ac424985a1005e3e1a04cc42d079605ec08980990cae15a42314083944213447c0404b9d5e00d46ca8c7300722e04756404395ae01ca008c3871d51002675680df006a365401f80431d5e012c753838d0816267c103859300220022025c0431d5e3ab406f80351b2a00fc04a8ea9070e0f2c11283bb1d560d2404181d9069e29e4705841f09020284639804b034102861a487b081073ab475483cb1d5e001475884cb15fa0902021cea91d5a00d46ca803f0796010c75383bf07020892021c043000a0e6c04140439d5a037c01a8d95007e31cc68f8ea70462175402185830b1a0eec3228eab013a3aa41e583e909920284758821b14f2382c240804a8143037c1e583e90226377468a80fd0141015606c803521c201541a4837081b30e642d2409d87323ab404e80d918e5027621383491d52027406f80351b2a00fc03983cb0b0618741bb801101d2377421c8eb11d520f2c0328eb3006a365401f80df00e61634322900f1d2e19fc2ca84ab102903a650685b3026230dc70581d91d6103660028082813b3aa41c3809d0461012e01a8d9502c203c42c185850b7216440a480351b2a0584002817702ea3ac475283dd0dee012a050c4c9030200d4002813d0346006c445409981de10c42578c3680f3174445d906e806f21547c9811e806b3aa40028037085e34c475680a11d5e03647538383006e00d42648005079605c406f809907c631cc32180790c4228946ee40e19d5e0e1c75640d99d5a0364070805906e1038601b812281b33aa40508eaf070e0f2c01b80350992001407983491d56372c69880df077603a41f18c730c86038431080d881e7101475480f301c231cc0508eaf070e04ba070cea901423abc1c380e1022b0e740da40f38832101475480a11d5e0e1c01a84c9084e118432b861d14463aac38b84b11f0d03a60508eaf072617542c6864501b600d426480f307c5028600286b318e63aa40508ead04620f2c04c8ea70836026475380e3006e00d426480051b960dac69883490baa3aac2c683bb047d02867548ead000a1acc63983cb0296026601b8035099205c442a8f930d3d00de01b816d1a61012e74580991d2d00de8188c73006e012c753815f006a05a40ca819d1c1602846ee8fe3140a2794756823b0462010c1dd83b51d55028663980db00be021475680e9014203ce1e58ea881d331cc2c182310ba902860b985ad0b72166c7f69115045e0c5414a82f506563a92025c04b01b603ca025c15f006a132400280a100963ab4754837f079603a2050c15f18e6347c75640438baa036c8504035808604547538059025a3ac40c2803501ea06ac7f18a0502d2049c2a6825f215604fc35b88291f122f7201acddd1d5a00d4757812d1d62045475380a106fe3aa4216839d18e606cc50685b30262382c2498eab024209da096c005008604b46ee8079045a3ab408a8ea700b205b47f18a051a6208ec1b8412d806a3abc215812d1d5a132c2508228845b3ab401a8eaf0996128408a8ea700b2010c0d58ddd085608a6221883a822b001411682531d6200d47578ead022a377421582291d510456002818100f20452129d031000a0614756811598e604540d142298dea175a0b8c005077e10bc69840359d5a028401a814b87323a9a01ac03501e740c463940358086001402f80e310aa160c2d685b9022a41a409281a503463ac40b8818102fe060c1e68ddd1c1600d4752813101e63fb435a83150fc6128c0a5411582be05b411440a1808600140508ea7022a012c6398479084e3ab442a8583049f18742eb8ea8845b382c0b48e588453347c69841159d5e010c22c8dbb1d5e010c28740a186d2010e754811501423abc7568405070e08b421383f3050a094c2658eb11ffa093c21f8c731a62010c1358ea704523aaa142c22d07e602847578ead070e045422285450e0506ce50685b3026206cc705425381423abc7568387022a202a116c0a11d5e3ab41c3811501c206d208ac0a11d5e3ab4202837f022a08b47538ea901c2010c6988ea9045a3a9c1bf80a11d5e3ab420285d70742188c32c846109963ac40c2816d154508b608a837f01423abc756840506ca0e746398ea9025f09dc07085d50b1219642c185ad04d6118475584cb1d6228140ec82531bb904561bf80a11d5e3ab42028005084e3aa4116811b022a1c04260836518e628342d9865908c2132c7589015030a05a46988e0b04d604c47558ddd01260ed41a8812e845b0284754842706fe3abc7568405000a) (q (ReplayFast.packedGroup 6 0x109c45680af0efa02cc3bf807d09fe00440eb82170ee1008e456802309f213fc02340238efa008c24687750826193433980af006e43b44484023804601243bb86dd0ef615bc4dc87828093012416280af006e01743c182f30a6601b42aa81c7210d017602482c50ee602bc008809c80930174024877680bb008c36e877b1f8e0172024c02301660124213877d008e140403e8dae809302bc0498daf09fe0122011c0af0046012427f80af0046012427c8047815e012405382c50ee61df43bf84d30dc21dd47e38203033a011a011cb490f061dcc0578023024a02bc3be8047016f13e43bf409d815e00dc14086e30efa139c8808359016d008e05780370efa1d9c3c280230eda02743c040b78efe13f43b840b389f222b2057c0af00262b8a057c4ff115902ae094803680fb11cc23a8202808f011c3048776808f1e1401b87470a7a134c3c087670022142c107825500fa27ac3ba8771008e11dc45c90f6814f002c31a40a594be0f5201fc00b068900e601c803e81430a84105409f80b61a8204ec25b03a240842fb85f10d12181c36785631351026e1ac81cf22da063204cc2e50a8e097c17c8c23051d011e87a847301ed00fe01f80471831024e23a809308e2141204ac00b011e04aa049c56f08e21582045c2710abd010e4c380b2806f00dc3d687bd0f563cb43da80930f6e022c3d78043010f2c5c86186ba806f1ef43d580950f521ef401b87b30f6a024c77087b70f7614dc26986bb0b1619b43d780870cf20dd422b84f10f4a078c3b4409589fe0842049cee109f21eea045c0450f6a3b843dd84ff0f521aec336867908da1da42b687a71f7a1e944c187b8810f0acc3de40838fe215b441b407d8f0a1dcc3bc83330f0101e61d3886680ef2094531876280a72e54650405180a2014c873407392ae238446681d111e9019644f894b139a072c5254011863e0042030c2b50545017e52388e3029901562b587d6809f3e7c09d404b8c662d8a024c00b05f6053c3dd40458ad61eca021c4ff0f5100de2b587bc806b060c551400989ae142c004402589fe004a008c79b0f6a072c3be4009842609740db4005840200940af80091a623ab400a800501c600da002c0111d5600147548a230c4e1634012815f001234c400a80351b2a22a401bcfe518e5009600280151d52004475580351b2a3ab40128f8118e608c401c80e3008500967568005002a3aa40088eab006a365426480251ada34c400480df0776111c0b0837f1c1603ac02740259d5a00447558ea907a231cc1188024800b0014022402580223aac01a8d950072038c01b80731d4e163432283e30776370c6984005804a109c00a818100223aac01a8d95000a34544d0801b020203fc83481a31c160a34758849f1efe121411888090eb611c43344025884e00540c080111d5600d46ca815f004a31cc01c80451a2a01544d081011c1601242678eb11d5a08c40bb848501c627da022c427002a3aa475784291d62011400d8b58808b3abc2138015030200d4022814100ea447c20f82a8808b00942138044809301841414045802a060401a8141027a0e8403a802f217100962138b3f002b3aa40028ddd00920054218842d1d623abc834815f20b6002469840158092009401a8d951bba00447558ea900be288c00a85af0c5e16442ed8481008a3ac42428e0b0096057c0b58d31007e026c06e8e96809705fc1bf8a5502b1011675480111d560d1c1e88ddd004a017c1be80150b5e18bc1d685b50c22288c1bf8049006a36540778065011600147598da50a1a142c82f8e33008a15dc0d6804b1c1601e403b815f0b7a0bd411040798bf20cfa03bc185000a01e2025c06500223aac04580351b2a03bc1a380450aee06b40c2862f0bb612041bf80051f4e3a940bc804b00ee01e60d384cf01c101de01a8d95008a3f742c8815f02d6043c69881c9013d012e19b831b05ea29444f8401580223aac7548ddd004a017c511837f068e0f4402480351b2a03bc032808b000a04cc09889ff052a382c752905f1c66011402583ad0c6200540d88ff51d15012e008804a80bf00d46ca80111d560d1c1e8861f0c4618bc2d983ad026604c44ff82951c163a94025cff51b4901266398025046200d46ca803900223aac75483d11d5a038c0dc8072804b3ab40088eab000a0eec1dc8d3112263a9a008cead1d520124753802518e6215480780e300be012c00880771bba2684705808700f205dc75883dd1a4501e61e5900b1d6608dc74b407787960044025805500923a9c0128c7310aa160c2d6900f01c6017c0028c371d62133c10d80bd1c1608bc04381732015015601a8d9501da03bc10f404b80923a9c025858310aa0094639404b884e01241278ea6804b009410c8d30804b012475380351b2a012c21380251d523ab400480df077e175c1e5838102be05843108e0b0c86051c03b40258096025463980db18e6109c0248ea7002200d46ca8ea91b8206642c1861d0b5a422c05b802512e207da025c0351b2a020c00889a11bba02bc75880351b2a03bc0248ea71d5a3aa41c083cb186e10c42db86272115012600880351b2a0264698809d1d523ab400480df02c2382c7bd8c73046206642c189a11bba044c0578eb0802301f4698804b0092001405180a11d623abc7548429009600d46ca80931c1603c403e8d3102be) (ReplayFast.packedGroup 6 0x1be2014c261005101260058555172e144c37440418b3e011a01ad0210fc5003e01a833e800313fc70a800100d60172000c0d1004600ac00082e91f7a0124026805f083a10941f5810902363dfc02084f909fe0044007808b012d017e27f8fbd00be2b1c051405f8c5a01340248fbd0056109c02f80bb0045013600082e903ad012600082e901920364026862d00910366064800105d2017402d815509fe0db202ec4ff00b9032606c8425019213fc7fe40c980020ba40e9802b084e3ef452380d10191036606c84f91f7a034418540d98c5a008c0158fbd084e25fc05d40d5892229fc581841e81a313440688fbd09fe00040c2819d010e00ac21388e500460ba413783f503ae131c05d80d509f207ca068c4ff06d213fc0f280468193008c0158fbd181207b405d40a389f207c204bc11d008d022e2a08259012e17dc2f886730af2022c42c8ebd10c1022e12c81dd09ae216a007c0011f7a057c011833d02da05a47358a111cba34a47038a53001e3932035c4ff06d100ae01184f90055010e7b88d1b098900ae27f8043005601ac2a2800105d23ef406480a3163200dc04585f7114a1d32064cfbd0bba3ef406480d1218200b407f863c81a3177401682208193000417482c51f7a032486080d900da177408480db1632034401b40db87fe00bc00d83c481b30c2436d83068193151400082e9058a028c58c803701a201b406c82570192195206cd05d0001034645380c98bee022e339808a81470fcc222408b854a3b0c81c406b80561514021800105d20b147de806b1ee2346c0f8859d1b7207cc00e802d03a60c0c06080d10276111422183eb07f612840518157006e01b43a486370f2d01ae01580431f7a00041748545011638540eb806a816f0e4c02340958716011a045c09d024900ae41f8fbd0f92078c70a8fbd00021f240da81c31ee2346c2ce8843060600ac18b806c810f26947fe8424808700041748fbd008613e40438a2b15122d9427f81b501362eda043c4ff0b160da40d7805d8042011a021c4ff0082010c27480870a8a3ef4045844507d60174406819d22422d42045c5451f7a064c09d83ff01fe3eaa043c5451f7a0ff2021c0870002007c03d8fbd036a0ba40108369008615644c3808a810f06d402ece1500420da42af8042808300041748036800313fc0098037008215742908dbb09fe000402e841d0a1d0176000805d0046073c27f804104e6021c2ae8521033a107405b812503ae36146c38c25072206f2000c05d0046073c02082730002021c2ae8521143a3ef404a819d083a04940eb8d8e812b02540c340bd83c60b2400240418082017627f880d1b763ef4000883d04e6075c1ba87cf0efa00441648e6280833ef400084d3008213fc316827303ae01cc1aa84e3010e19dc2fd819b037a0a02020c05d04b200042698355010e44a2000c001143a214450e8040816739a40fd8cac812f0b2413e40018aba1484000819d016609cc27f826e800302cc139819d024a021c50e827f00021d7c41080970f3902de27f819f010102ce0128036810f02cc043855d0a4604241468a1d09fe00dc410877f101e026c42c40b38aba148c084828d006e021c50e8fbd0046078c16480050b3a0cfa04ac1e30592073c0028db91ccd021e04a855d0a460424146852d143a36ec7de84ff010e27744f088e113b2277c1ba80b70166276a05bc55d0a460a3429085810089021e27f81090aba148450e8dbb1f7a021c2c087cd0fa21f243e7804708061f12043cfbd0f8e13fc6dd8fbd06d21f2408684ff012a15742968a1d1f7a021c44a819d02dd021e0868087111e2034536819d09a60f1c5384087821a021c449819d0ad62a42043c44f06ea0fb4269808706b623c43148f1704ea1a6a059c44f06b6082204ac55d0212148450e8dbb1f7a2a3454e84ff14ea2a6404a8a85010e29f204ac5810f9a100c53e4017977a2acc1888af4802b29ec8198015002d01be51b8a2e802b15a44c0857108ca3c04400818508ca26042a88095031201bc2258f011726257c263859706ce0d940ce80cd0192357434580b30a42107c50281d705c6293c26080150c1e02ba059c1d706be0b8c52780b303f101be4c08a7b089643dc45c814306aa40cc72286750b8e15a45348569089643bc08485711002058c0ce876480d701ac037820503fe35fa059c0c9110a13da053c0a703fa1762053c411000902761f984cc80fb353c07280dd183d01b603e806d0fb215b43f5406d804613fc3f284f90fce1fac2b587e3008e004c01b806d039e1f7c88089310cee1f842fd872b031a0b9c3df406d8fca01b403ec7e90ad21faa036c0370fd615ac2b687e30fb2115c27c87bf0fce008c269818d039e1ba202ec2c90045012607d8424808f2044023871b102a142c27c880e808f203426a80230e361e3c5738013006e06f44eb87db131e2b3c3e14023915a02dc011844b00921574162877d008e12343ba8773015e00dc269844d0cda19d433b864f0bf6125420391c70ed63ef457140498efa011c2468775015e00dc29685430a8a151c3bf87770ed6134c1f6830e808f22b427f877d09f21dfc3b987710d7619b433c858b0eee1e0429c87848047008c0848785008e1ddc02486dd13d101263c28023015e2bfc2b5877b0ada06743b74047915a1df43b980470eea15ec26980b6808f))) (q (q (ReplayFast.packedGroup 6 0x24234854d0e5613fc21d409993720022048c0911e4101160228012812f0a4c1764045808a0022049ce6318be01f473240919e521214711408f8ada1fca028c051083d022e2b68864808f0e040234089870e011a042c385008d01f61c4804680f30e3c02340778722011a038c383008d01be1ba8046803f126400f406b893a007a01ec18f00790186030859c80cb00fc14f4035869600d2015c4270055015602a810480c700fc0ef4053807e014a030c24900c1017e01f826480bb15b446f405989fe2b1a02bc5730fe500361f0804680130034004405187ea007a00aca5303e21674136400d94f615a400a82cb011e0034355866f00a2091c51b81c7220213ec60140518596024404740158596023c00686ab0cde3af40e38a370029012669a801e808b11dc000403588320daa010c0210742011a018c343008d007e0188051006a004c4268045003e014401a881b008e01745478bc7013624e201ac81b009200040288013003e011c23684730f9600dc41580231072223432885fb114a1e5a00fc057009201440188007008e007c5188a0b06b21aec33a864f006a28647d180ab144d00d60288047000e007c5188057009200c450586bb0cee17ec173898f0016115c7e380350806289a00fc01f009200c44c7806c803f211c028800b008e007c49083590b92056a00fc0570016007a02bc0490062263c02880070016011c27c8bcf14662adc49d8b6b039e0bba028c4ff009100660038018809b0d6c023404980920022018c031109901262b4884c80870e34023403d88720eba01cc9d3008625b46a3403583ea00d43d94033807e008a018c56d0fe900be3fd857310a1009e27f8006802b15a4032400d859600344b7854d033a0334048810b032e0142006c00b14f615a400a85550a5a14cc4da800d00de28bc12f82e3149e04444b4400d83a20122003c047001a0b9400380270512140402c825f002607ac01780cd0d9a11ec24187310db100be00682e50011009e03b800d0066017c02c8027000e0a540f58071019604d403e803105563fbc0a880b5099e013411a817901de00f42d883d7005d00c60268033000e009c02f8077001a0b940f58135019601f4038803909d201640358013052a13dc1b0852500c608cc211847b099e00f42248057054e432c05a823d02fa01e40ff8031017101e65f080d7198a336464883bf2255015e2248339054e015c1254077801a0b94280406b8a421534211847a80670034172803280bf0034172801300bd016600682e50026016402fcad11ffa179a02cc007004100ce00985e6804f00341728144801b001c005859f15a242aa003c0270a96003412f80130066017c86f805901ea0be420c852b000e1c7202fc02700660b9412f854b0d6e004c2af85e68067016c2a5825f0d6e04440f586810065009e28082e501323f1c013400d801a0b94280805f0d5201ac12f90d50a960be2035c01313f601642a5825f022e106403582c3018e1c72035c54b04be29ca02fc6a908a5003612f801300be152c8e182bd018e0a2c2a5825f0222003202fc25f00be0af42a3850080bf004c06385010206097c2a382bf0d6e256c7e68b7b003a0a3c883841b01f100fe042805f002613fc01f82d10011017e01f82d1001200fc16687f9058a13e440084ff008e017c035855d08da184a02fc05f0ff501ae01f82cd09f21fec27f80470ff2151402fd00504c61e3201fc03f038a0b6400587c1001600fc0e2808f0f9d00fe27f808500be004c01f405585ae015202fc08900ee132402f806b006d017e04480790016017c2b489e281130dfc03c80130016196a042c88700aa00da03bc07700f3002c3eb40778ad601da02fc2d700bd01de00587cc80ab017c03582c900160152035c1910592002c3e680010592002c162872b08e611dc3e487c70f8609443e7405f8592071202ec56b1099012e2398000805f00bc7ab83cf1ebd010e4e98379044e3942018c3d7005f0f341ed8f58803f073c0f48e0480131414004805f15b2010c03c87a100ee007c31981250232012c06080c30bbe0ecc00e8da71b1608741118da0803f002456c8043003e01dc03c882500be219c42e80ad09aa46c46928aab00b9007e1da8031005e007c1fb85748087002401b885d00862174004803715b21d8c4128867041e20d41fa81370162090c25884b3093a348c06a405f8012075a02ec35506b222fc4094043839e1e0a004c86b15aa00241d488628013010c02e8a370faa21ac03687a10012219a02ec85d008601b443581c7220219b434187a11346219a028c01304be0b8c2a681bb153d010e42e80af0f42073402e8835104a0d74130886b0ada1ffc00981bf00a201dc53382e30faa13ec431804303c6345c1e98d3280bb217405787a1039a21ac412886709aa141402e876300ee15b43ff801301262e4c1aa8c39236219d403c85c716d243ba02ec86b014a2b52028c0510bbd01360268571009a01ac026805d00be15a43a2405d809a017404281c700ba01342b48a3701160224394408b80d60132044c1cf009a15a43894085811e01ae2b4874080bf3af41b990c880bb01342b4872e809b017c035804d0e0e1c6427c872d0de201744c88ec280d715b437c404d809a017c0008477002602a202fc73f0e1e1d0c864868d0bc61c7c02ec08501120c82026c6e70ad6) (ReplayFast.packedGroup 6 0x1c00480a3000a075c00640078012021a000c09d0002002400980508003002c0038e15014600ac0048015030a42c400080b5002e0164188806c802f01bc0168f5d1eb202dc667400b800e008401780a3001600ac42b804b09a2418c00980b92162107c000873b03c221a4432853d00de135c278867b0cbe1b0c4134007805e385405180250056024c41f803300961344831800721620d5400080b50072005a019c00b007e215a010c00b094202ec42b808f007d002e264802f004a00ac05180ad1c2a03142848009001602d404d8021002a129403c83550126005e55a8a2f0046059c00b40139ffa004c003402f8056003c04e8018805b142c2b6806a800b0284002401f80660f6200ec0330675006e0198278802b02ec047809a802710642af834d0146004c00280991a3614aa009c005158e3ff40ea800d801a008a008c02500bd003e02a80048017014402180488013014c0024007800a014c0104005800e00240eb80050156011405280a3002a002c00740058146004c0048045000a027c005801115a20102008c01300120114002809f0016001c0088e631cc2011c0174013800a011404f802b06d1001604e8009002a011423c80970016031c002802d04d225a40208415054500160048097000e07bc00981db00360afc1338004803700240f7801300ea011423c8015012e033c4d0800900162d6402480410e6a0212009c04508f200bc0048015012e002c00d89690a4e099c020805b000a268409e803d009201a4069803a800b002403a800b000a00540338013015202c400f40158012025c040807b018202fc00e801b03de04f44b4807d0571002604e8033002a0114004802f00ba25fc0c0802b009d0056051803500e60054038856b00c101c601a80730ae6005600a807100461f34019807f10a1005601187cd000e00dc43280bd0b3a36e400a8003014d01fe0f1831301920012039c023000e075c022802f20b63dec019807f003a07c404e90f1015e02440398e63008e3982048c00503c6011414b8091053a054c06181071bdd03262ce8db9014d024678580471e1900d602280a51c2a00d4022804b014a0da201ac045014a00d2022c033013a3854022802e80fb099c048404580fa011478e407d811201f465540b5819202d405b80891965032665a8f35012a3cea05accb700fa3cda04dc09b016a33340448cda816b02dc03e8f5a811f128c2568856801b023c0068a10811f079c20780950d8901de012802900be01dc0018f3080ef0094014808f016a3cec03b8cb4816b02cc02680b48003000422840c7800227ca00bc001002d031600081a880130314004406780ce0022061c977001102ee1e18008817315f400440b5800217ba001c001000502ce00082148163000489940af80021b92056c0010b8102ae3958008815300047df40a588ee002204fc46f001102662ac8008812f151c004409380021fca048c0010661023e000832c811b00043f7408380021fe2038c0010fed01ae00087fc80c30004400405980021fea02bc0010f81015600082ea80a7156c004404b88e60022021c001008500be019800909fe00bc7938f1b012a01c465489a51e2900be0178e1500a900be0178007013e0242017c0090002028c78d8473009601bc017404b800200ac02b883a803300640034045816e329201fc0010056023a01cc001011d009e0008082804b009c004400d8112103a000c0090002156c00640138382008c02980b2801b003404e8369004a025c019801300223982009c02503ad003600480010ab600240008475002600cc00689a503ae003e0088092801b002400080390ab60034025800e8073002400084750ab600d2006c009000211d470a80330ab601040048001082a11d4009804b0056156c27c816500b200cc70a81d704420cfc03580610072026407388d9001a2342003c009004e001c02280250ad600fc0464007808a00fc01280071216001c5754025804a0022022c00909fe011402f8f0d00be011470a8ca100fa3c3a02fc01300520cb2029c0530d4e215a029c4ad0149011600480250012009c001805f0011001e00484ff00a6011400380290005014e0228009000e014c196805f89fe00a2029c053000f00248838477000d014e02f8023001200fc27c8db9000a014c27f8ad080bf002427f800909f2001c0098f8d0006004c70a80071f1a0cb41d2805f0045029e01f8ca11cbe0814775404382d20692014c0a9001200a4130855b0516262c2ab80ab006b00cc020402984c2004c00382ad001200a42ac80190056111401a80a9004100d613080351846439a014c26105161aa40098007005200cc00280a9004617ac05681ff1946010c05340ad992601dc77640ab8836308a054cffd15a2439a052c4a51075028e27c8008813b13fc004409b9eae3d9c04a8cd680cb0ec4032409983ae00cc048c0111cc901ae2d2816b00d60704042c09100d301a403e8f1f1c42121478c4079907e12b45a2405d80ba328c03e8f1080bb011c03c8ca480570024234802b0a8a02744dc40559e2a32a40428f1a805700ac0038467220e0022015c09b001211a40158b0500aa13543dc80550a320264084800b001209ec2fb867309aa18ec1aa813909cd0156004863b06aa11a401580990212002c051805522e2017446740a3801211a401589ed0137)) (q (ReplayFast.packedGroup 3 0x60518000800b00b400240018116000401180070052009400b856d001e004c006801900c900060038029004a000c00a8007002238548dc804d1962002479980b70001001e051800b000e022a000c00100ed00660008030802f0004059401580020da2009c0011509003e0008b9e801b0004558400b81460164003c00710be15b40418007800e003c005803700461e8c030824d003e3b0c36986150cee01b42f1826704560834181830d0039002e01b802303ae15b40e78e050cee17ec00d851b0cea193c0168537047202341ae840d013a02540448e1518cd001e0008026800b134c0314001813a00040158019001e) (ReplayFast.packedGroup 1 0x4e8001000e00a401280a30006008c041805900da018400280568007001c01480250005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23919 : (runProg 6 (evenMask 217) (s23919,get4 s23919 0) p23919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h94 h99 h104 h116 h118 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u54 := (R u118 Z2772 118)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u118 (R u116 Z2905 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2917 116) 118) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u117 := (R u126 (R u120 (R u118 Z2800 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have good : Claims4 f s23919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R Z5357 u114 114),Z978,Z978⟩,⟨(R u121 Z2128 121),(R Z5864 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3581,Z7308,Z3581,Z3581⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4941 u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5468,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2295,(R Z6817 u119 119),Z2295,Z2295⟩,⟨Z3792,(R Z7557 u104 104),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z428 65),(R Z5108 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1490,Z5630,Z1490,Z1490⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6909,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨(R Z4127 u84 84),(R (R Z7714 u88 88) u99 99),(R Z4127 u84 84),(R Z4127 u84 84)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5240 u86 86),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1819,(R Z5745 u102 102),Z1819,Z1819⟩,⟨Z3339,Z7083,Z3339,Z3339⟩,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4854 u12 12) u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5378 u117 117),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R Z2186 u122 122),Z6727,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3645,(R Z7355 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z294 u86 86),(R Z5003 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1369,(R (R Z5505 u117 117) u127 127),Z1369,Z1369⟩,⟨Z2401,Z6839,Z2401,Z2401⟩,⟨Z3839,(R Z7584 u88 88),Z3839,Z3839⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5140 u84 84) u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1582,(R (R Z5659 u102 102) u117 117),Z1582,Z1582⟩,⟨(R u121 Z2956 121),Z6951,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4252 u86 86) u127 127),(R Z7754 u104 104),(R (R Z4252 u86 86) u127 127),(R (R Z4252 u86 86) u127 127)⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R Z5267 u86 86) u102 102) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5779 u117 117),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z3386,Z7112,Z3386,Z3386⟩,(R (R (R Z4782 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4874 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),Z5401,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2236 u99 99),Z6752,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3690,(R Z7501 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z321 71),(R Z5045 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,(R (R Z5576 u114 114) u127 127),Z1392,Z1392⟩,⟨(R Z2450 u127 127),Z6859,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3939,(R Z7614 u99 99),Z3939,Z3939⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5172 u84 84) u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨(R u57 Z3034 57),Z6976,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4691 u114 114) u127 127),(R (R Z7798 u99 99) u104 104),(R (R Z4691 u114 114) u127 127),(R (R Z4691 u114 114) u127 127)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5293 u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5810 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3447,Z7174,Z3447,Z3447⟩,(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1268 121),(R Z5432 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2264 u12 12),Z6798,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3737,Z7523,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z340 7),(R Z5073 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1420 u12 12),(R Z5606 u102 102),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6885,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨(R (R Z4016 u12 12) u76 76),(R (R Z7668 u99 99) u104 104),(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩,⟨⟨Z657,(R Z5200 u86 86),Z657,Z657⟩,⟨Z1734,(R Z5718 u102 102),Z1734,Z1734⟩,⟨(R u64 Z3219 64),(R Z7011 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩,⟨(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7834 u104 104),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩,⟨⟨Z917,Z5322,Z917,Z917⟩,⟨Z2041,(R Z5838 u114 114),Z2041,Z2041⟩,⟨Z3525,(R Z7222 u104 104),Z3525,Z3525⟩,(R (R Z4817 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4841 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z987,(R Z5363 u102 102),Z987,Z987⟩,⟨Z2145,Z6713,Z2145,Z2145⟩,⟨Z3594,Z7320,Z3594,Z3594⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4947,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1328,Z5476,Z1328,Z1328⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6822 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3806,(R Z7567 u88 88),Z3806,Z3806⟩⟩,⟨⟨Z440,(R Z5119 u84 84),Z440,Z440⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5634 u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6918,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4142 u84 84),(R (R Z7731 u88 88) u119 119),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5246 u86 86) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,(R (R Z5752 u102 102) u127 127),Z1825,Z1825⟩,⟨Z3355,(R Z7088 u99 99),Z3355,Z3355⟩,(R (R (R Z4769 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4859 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z5383,Z1088,Z1088⟩,⟨Z2194,(R Z6737 u88 88),Z2194,Z2194⟩,⟨Z3656,Z7371,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5011 u102 102) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1374,(R Z5515 u114 114),Z1374,Z1374⟩,⟨Z2408,(R Z6843 u104 104),Z2408,Z2408⟩,⟨Z3858,(R Z7590 u99 99),Z3858,Z3858⟩⟩,⟨⟨Z491,(R (R (R Z5147 u84 84) u102 102) u127 127),Z491,Z491⟩,⟨Z1591,(R Z5668 u117 117),Z1591,Z1591⟩,⟨(R u121 Z2963 121),Z6955,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4311 u127 127),(R Z7760 u104 104),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5275 u86 86),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1885,(R (R Z5785 u117 117) u127 127),Z1885,Z1885⟩,⟨Z3413,(R (R Z7127 u88 88) u119 119),Z3413,Z3413⟩,(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R Z5406 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2241 u99 99),(R Z6757 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3708,Z7506,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5053 u117 117) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1396,(R Z5587 u102 102),Z1396,Z1396⟩,⟨Z2454,(R (R Z6864 u99 99) u104 104),Z2454,Z2454⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7624 u104 104),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨Z621,(R (R Z5181 u84 84) u114 114),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5693 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z3058 121),(R Z6983 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R (R Z4734 u12 12) u76 76) u86 86),Z7804,(R (R (R Z4734 u12 12) u76 76) u86 86),(R (R (R Z4734 u12 12) u76 76) u86 86)⟩⟩,⟨⟨Z869,(R (R Z5298 u86 86) u114 114),Z869,Z869⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3458,Z7179,Z3458,Z3458⟩,(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5439 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z6802,Z2271,Z2271⟩,⟨Z3757,Z7528,Z3757,Z3757⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5083 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1433,Z5610,Z1433,Z1433⟩,⟨Z2613,(R Z6890 u88 88),Z2613,Z2613⟩,⟨(R (R Z4024 u12 12) u76 76),(R Z7686 u119 119),(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5204 u86 86) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5724 u102 102) u127 127),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7016 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,⟨(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R Z7845 u104 104) u119 119),(R (R (R Z4752 u12 12) u76 76) u84 84),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z942,Z5342,Z942,Z942⟩,⟨(R Z2055 u56 56),(R Z5843 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3547,(R Z7244 u88 88),Z3547,Z3547⟩,(R (R Z4824 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1030,(R Z5368 u102 102),Z1030,Z1030⟩,⟨(R (R Z2161 u46 46) u58 58),Z6718,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3611,Z7328,Z3611,Z3611⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4955 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5488 u114 114),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2334,(R Z6828 u119 119),Z2334,Z2334⟩,⟨Z3821,Z7572,Z3821,Z3821⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5127 u84 84) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1557,(R Z5641 u114 114),Z1557,Z1557⟩,⟨(R Z2850 u56 56),(R Z6925 u99 99),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4186 u84 84) u127 127),(R Z7741 u99 99),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5257 u86 86) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z5769,Z1833,Z1833⟩,⟨Z3373,Z7092,Z3373,Z3373⟩,(R (R (R (R Z4773 u12 12) u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4863 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R Z5391 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z6741 u99 99),Z2207,Z2207⟩,⟨Z3665,(R Z7490 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z309 7),Z5022,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1381,(R Z5550 u127 127),Z1381,Z1381⟩,⟨Z2428,Z6848,Z2428,Z2428⟩,⟨Z3864,Z7594,Z3864,Z3864⟩⟩,⟨⟨(R Z515 u12 12),(R Z5152 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1603 u127 127),Z5675,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z3020 57),Z6961,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4468 u127 127),(R Z7771 u104 104),(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5279 u86 86) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5796 u114 114),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3425,(R Z7145 u99 99),Z3425,Z3425⟩,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4884 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,(R Z5413 u117 117),Z1203,Z1203⟩,⟨Z2245,Z6766,Z2245,Z2245⟩,⟨Z3715,(R Z7512 u88 88),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5062 u84 84) u86 86) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1403,Z5596,Z1403,Z1403⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6869 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R (R Z3994 u12 12) u76 76),(R Z7637 u88 88),(R (R Z3994 u12 12) u76 76),(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨Z631,(R (R Z5188 u84 84) u117 117),Z631,Z631⟩,⟨(R u65 Z1704 65),(R Z5701 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3071,(R Z6988 u88 88),Z3071,Z3071⟩,⟨(R (R Z4738 u12 12) u76 76),(R (R Z7818 u99 99) u104 104),(R (R Z4738 u12 12) u76 76),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨Z882,(R (R Z5306 u86 86) u127 127),Z882,Z882⟩,⟨(R u7 Z1990 7),(R (R Z5824 u114 114) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3501,(R Z7204 u88 88),Z3501,Z3501⟩,(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4915 u84 84) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1282,Z5447,Z1282,Z1282⟩,⟨Z2279,(R Z6807 u88 88),Z2279,Z2279⟩,⟨Z3778,(R Z7541 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5091 u84 84) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5616 u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2637 u52 52),(R Z6894 u99 99),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R (R Z4031 u12 12) u76 76),(R (R Z7692 u88 88) u104 104),(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨Z705,(R Z5215 u86 86),Z705,Z705⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5733 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7022 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z967 u84 84),Z5347,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3563,Z7262,Z3563,Z3563⟩,(R (R Z4828 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4850 u12 12) u76 76) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1060,Z5374,Z1060,Z1060⟩,⟨Z2171,Z6723,Z2171,Z2171⟩,⟨Z3632,Z7337,Z3632,Z3632⟩⟩,⟨⟨Z268,(R Z4980 u102 102),Z268,Z268⟩,⟨Z1347,(R (R Z5498 u114 114) u127 127),Z1347,Z1347⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6833 u88 88),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3830,(R Z7580 u88 88),Z3830,Z3830⟩⟩,⟨⟨Z483,(R (R Z5132 u84 84) u114 114),Z483,Z483⟩,⟨Z1574,(R Z5652 u127 127),Z1574,Z1574⟩,⟨(R u57 Z2946 57),Z6947,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4203 u86 86),(R Z7748 u99 99),(R Z4203 u86 86),(R Z4203 u86 86)⟩⟩,⟨⟨(R u80 Z798 80),(R (R (R Z5262 u86 86) u102 102) u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u116 Z1858 116),(R Z5774 u114 114),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3380,Z7101,Z3380,Z3380⟩,(R (R (R Z4777 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4868 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),(R Z5396 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R Z6747 u119 119),Z2222,Z2222⟩,⟨Z3675,(R Z7494 u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z317 7),Z5037,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,(R Z5565 u127 127),Z1388,Z1388⟩,⟨Z2438,Z6853,Z2438,Z2438⟩,⟨Z3880,Z7608,Z3880,Z3880⟩⟩,⟨⟨Z538,(R Z5165 u84 84),Z538,Z538⟩,⟨Z1611,(R Z5683 u117 117),Z1611,Z1611⟩,⟨(R u57 Z3030 57),Z6968,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4511 u127 127),(R Z7779 u99 99),(R Z4511 u127 127),(R Z4511 u127 127)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5287 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,(R (R Z5803 u114 114) u117 117),Z1925,Z1925⟩,⟨Z3441,(R Z7154 u99 99),Z3441,Z3441⟩,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z5421,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z6793,Z2253,Z2253⟩,⟨Z3729,(R Z7516 u88 88),Z3729,Z3729⟩⟩,⟨⟨Z334,(R (R Z5066 u84 84) u86 86),Z334,Z334⟩,⟨Z1412,(R Z5600 u102 102),Z1412,Z1412⟩,⟨(R u121 Z2547 121),(R (R Z6877 u104 104) u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R (R Z4006 u12 12) u76 76) u102 102),Z7649,(R (R (R Z4006 u12 12) u76 76) u102 102),(R (R (R Z4006 u12 12) u76 76) u102 102)⟩⟩,⟨⟨Z647,(R Z5196 u86 86),Z647,Z647⟩,⟨Z1724,(R Z5712 u102 102),Z1724,Z1724⟩,⟨(R u116 Z3106 116),Z6998,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4742 u12 12) u76 76),(R (R (R Z7826 u99 99) u104 104) u119 119),(R (R Z4742 u12 12) u76 76),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z5315,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R u7 Z1996 7),(R Z5831 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3509,Z7211,Z3509,Z3509⟩,(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4931 u86 86) u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5458 u102 102) u114 114),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2290 u76 76),Z6812,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3784,(R (R Z7547 u99 99) u104 104),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5101 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5623,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6898,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R Z7705 u88 88) u99 99),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5226 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R (R Z5738 u102 102) u114 114),Z1788,Z1788⟩,⟨Z3321,(R Z7033 u119 119),Z3321,Z3321⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩,⟨⟨Z972,(R Z5352 u102 102),Z972,Z972⟩,⟨(R u121 Z2119 121),(R (R Z5856 u114 114) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3569,Z7268,Z3569,Z3569⟩,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4838 u12 12) u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z981,(R Z5359 u117 117),Z981,Z981⟩,⟨Z2131,(R (R Z5865 u117 117) u127 127),Z2131,Z2131⟩,⟨Z3583,(R Z7309 u88 88),Z3583,Z3583⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4942,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1316,(R Z5469 u117 117),Z1316,Z1316⟩,⟨Z2308,(R Z6818 u88 88),Z2308,Z2308⟩,⟨Z3801,(R Z7558 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z430 65),(R Z5110 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5631 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2735,Z6911,Z2735,Z2735⟩,⟨(R Z4131 u84 84),(R Z7719 u88 88),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5241 u86 86) u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1820,(R (R Z5746 u102 102) u127 127),Z1820,Z1820⟩,⟨Z3351,(R Z7084 u88 88),Z3351,Z3351⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4855 u12 12) u76 76) u102 102) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5380,Z1077,Z1077⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6730 u119 119),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3647,(R Z7357 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z295 u102 102),(R Z5005 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1370,(R Z5508 u127 127),Z1370,Z1370⟩,⟨Z2402,Z6840,Z2402,Z2402⟩,⟨Z3840,(R (R Z7587 u88 88) u119 119),Z3840,Z3840⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5141 u84 84) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1584,(R Z5661 u102 102),Z1584,Z1584⟩,⟨(R u121 Z2957 121),(R Z6952 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4291 u114 114),Z7755,(R Z4291 u114 114),(R Z4291 u114 114)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5270 u86 86),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨Z3388,(R Z7117 u119 119),Z3388,Z3388⟩,(R (R (R (R Z4783 u12 12) u76 76) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z5402 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2237 u99 99),(R Z6753 u88 88),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3691,Z7502,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5046 u114 114) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,(R Z5582 u117 117),Z1393,Z1393⟩,⟨(R Z2451 u127 127),Z6860,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R (R Z3976 u12 12) u76 76),(R (R Z7617 u99 99) u119 119),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨Z599,(R Z5173 u84 84),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5689 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z3046 121),(R Z6977 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4715 u117 117),(R Z7799 u99 99),(R Z4715 u117 117),(R Z4715 u117 117)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5294 u86 86) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5813 u117 117) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3449,Z7175,Z3449,Z3449⟩,(R (R Z4801 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4896 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),Z5433,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u12 12),(R Z6799 u99 99),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3738,(R Z7524 u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z341 7),(R Z5075 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1421,(R (R Z5607 u102 102) u127 127),Z1421,Z1421⟩,⟨(R (R Z2584 u52 52) u58 58),Z6887,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7669 u99 99),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5201 u86 86),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1735,(R (R Z5719 u102 102) u114 114),Z1735,Z1735⟩,⟨(R u64 Z3220 64),Z7012,(R u64 Z3220 64),(R u64 Z3220 64)⟩,⟨(R (R Z4749 u12 12) u76 76),(R Z7839 u119 119),(R (R Z4749 u12 12) u76 76),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨Z926,Z5325,Z926,Z926⟩,⟨Z2052,(R (R Z5839 u114 114) u117 117),Z2052,Z2052⟩,⟨Z3534,(R Z7227 u88 88),Z3534,Z3534⟩,(R (R Z4819 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4842 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z994 u52 52),(R Z5365 u102 102),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2151,Z6714,Z2151,Z2151⟩,⟨Z3595,Z7322,Z3595,Z3595⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4950,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5479,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6823,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3808,Z7568,Z3808,Z3808⟩⟩,⟨⟨Z450,(R Z5120 u84 84),Z450,Z450⟩,⟨(R Z1499 u125 125),Z5636,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2836,Z6919,Z2836,Z2836⟩,⟨(R Z4154 u84 84),Z7733,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5247 u86 86) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R Z5760 u127 127),Z1827,Z1827⟩,⟨Z3357,Z7089,Z3357,Z3357⟩,(R (R (R Z4770 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4860 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5385,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2196,Z6738,Z2196,Z2196⟩,⟨Z3658,Z7374,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z304 7),(R Z5017 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨Z2411,Z6844,Z2411,Z2411⟩,⟨Z3859,Z7591,Z3859,Z3859⟩⟩,⟨⟨(R Z492 u76 76),(R Z5148 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1600,Z5670,Z1600,Z1600⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6956,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4420 u127 127),(R (R Z7762 u104 104) u119 119),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5276 u86 86) u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1893,(R Z5788 u127 127),Z1893,Z1893⟩,⟨Z3415,(R Z7130 u99 99),Z3415,Z3415⟩,(R (R (R Z4788 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4881 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5407 u114 114) u127 127),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2242,(R Z6759 u104 104),Z2242,Z2242⟩,⟨Z3710,(R Z7507 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z327 71),(R Z5056 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1398,Z5588,Z1398,Z1398⟩,⟨Z2459,(R Z6865 u99 99),Z2459,Z2459⟩,⟨(R (R Z3988 u12 12) u76 76),(R Z7629 u119 119),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨Z625,(R (R (R Z5182 u84 84) u114 114) u127 127),Z625,Z625⟩,⟨(R u65 Z1694 65),(R (R Z5694 u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z3059 121),(R Z6984 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4735 u12 12) u76 76),(R Z7808 u104 104),(R (R Z4735 u12 12) u76 76),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨Z875,(R (R Z5301 u86 86) u114 114),Z875,Z875⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3489,Z7185,Z3489,Z3489⟩,(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),Z5441,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2273,Z6803,Z2273,Z2273⟩,⟨Z3763,Z7535,Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5084 u84 84) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5612,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2632,Z6891,Z2632,Z2632⟩,⟨(R (R (R Z4026 u12 12) u76 76) u114 114),(R Z7688 u88 88),(R (R (R Z4026 u12 12) u76 76) u114 114),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩,⟨⟨(R u80 Z680 80),(R Z5206 u86 86),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1760 u102 102),(R Z5727 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z7017 u99 99) u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,⟨(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z7847 u104 104) u119 119),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z958,Z5344,Z958,Z958⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨Z3548,(R (R Z7247 u88 88) u119 119),Z3548,Z3548⟩,(R (R (R Z4825 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4847 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R (R Z5369 u102 102) u117 117),Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),Z6719,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4960 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5492,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2336,(R Z6829 u88 88),Z2336,Z2336⟩,⟨Z3823,(R Z7573 u104 104),Z3823,Z3823⟩⟩,⟨⟨Z472,(R Z5128 u84 84),Z472,Z472⟩,⟨Z1560,(R (R Z5642 u114 114) u127 127),Z1560,Z1560⟩,⟨(R u57 Z2939 57),Z6926,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4187 u84 84) u127 127),Z7742,(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5258 u86 86) u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1836,(R Z5770 u117 117),Z1836,Z1836⟩,⟨Z3375,(R Z7096 u88 88),Z3375,Z3375⟩,(R (R (R Z4774 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,(R Z6743 u104 104),Z2210,Z2210⟩,⟨Z3670,Z7491,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z310 7),(R Z5030 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1384,(R Z5553 u114 114),Z1384,Z1384⟩,⟨Z2429,(R Z6849 u99 99),Z2429,Z2429⟩,⟨Z3866,(R Z7596 u119 119),Z3866,Z3866⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5153 u84 84) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1604 u127 127),(R Z5676 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z3021 57),Z6963,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4474,Z7772,Z4474,Z4474⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5281 u86 86) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5797,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3427,(R Z7147 u104 104),Z3427,Z3427⟩,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u56 56),(R (R Z5414 u117 117) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2247,Z6767,Z2247,Z2247⟩,⟨Z3716,(R Z7513 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5063 u84 84) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1405,(R Z5597 u127 127),Z1405,Z1405⟩,⟨(R u57 Z2509 57),Z6870,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z3996 u12 12) u76 76),(R Z7639 u88 88),(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨Z635,(R (R (R Z5189 u84 84) u117 117) u127 127),Z635,Z635⟩,⟨(R Z1706 u99 99),(R Z5703 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u64 Z3090 64),Z6993,(R u64 Z3090 64),(R u64 Z3090 64)⟩,⟨(R (R Z4739 u12 12) u76 76),(R Z7820 u99 99),(R (R Z4739 u12 12) u76 76),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨Z885,(R (R Z5308 u86 86) u117 117),Z885,Z885⟩,⟨(R u7 Z1992 7),(R Z5826 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3503,Z7205,Z3503,Z3503⟩,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4919 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1288,(R Z5448 u114 114),Z1288,Z1288⟩,⟨Z2280,Z6808,Z2280,Z2280⟩,⟨Z3780,Z7542,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z398 1),(R Z5095 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5617,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u116 Z2643 116),Z6895,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7693 u88 88),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5216 u86 86) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5734 u102 102) u117 117),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7023,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102)⟩,⟨⟨(R Z968 u84 84),(R Z5348 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5852 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3564,(R Z7265 u99 99),Z3564,Z3564⟩,(R (R Z4829 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4851 u12 12) u76 76) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),Z5375,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2177,(R Z6724 u99 99),Z2177,Z2177⟩,⟨Z3641,(R (R Z7346 u88 88) u99 99),Z3641,Z3641⟩⟩,⟨⟨Z269,(R Z4991 u102 102),Z269,Z269⟩,⟨Z1349,Z5501,Z1349,Z1349⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6834 u88 88) u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3833,(R (R Z7581 u88 88) u99 99),Z3833,Z3833⟩⟩,⟨⟨Z484,(R Z5136 u84 84),Z484,Z484⟩,⟨Z1577,(R Z5655 u102 102),Z1577,Z1577⟩,⟨(R u57 Z2947 57),(R Z6948 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4231 u86 86) u114 114),(R (R Z7749 u99 99) u104 104),(R (R Z4231 u86 86) u114 114),(R (R Z4231 u86 86) u114 114)⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5263 u86 86) u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1859,(R (R Z5775 u114 114) u117 117),Z1859,Z1859⟩,⟨Z3382,(R Z7106 u119 119),Z3382,Z3382⟩,(R (R (R (R Z4778 u12 12) u76 76) u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4869 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R Z5397 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2225,Z6748,Z2225,Z2225⟩,⟨Z3677,Z7495,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z318 71),Z5040,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z5566 u114 114),Z1389,Z1389⟩,⟨Z2440,(R Z6856 u99 99),Z2440,Z2440⟩,⟨Z3881,Z7609,Z3881,Z3881⟩⟩,⟨⟨(R Z540 u76 76),(R Z5167 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1627 u16 16) u30 30),Z5685,(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u57 Z3031 57),(R Z6970 u119 119),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4594,(R Z7787 u104 104),Z4594,Z4594⟩⟩,⟨⟨(R u65 Z847 65),(R Z5290 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,(R Z5805 u114 114),Z1928,Z1928⟩,⟨Z3443,(R (R Z7157 u99 99) u119 119),Z3443,Z3443⟩,(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),(R Z5425 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6794,Z2254,Z2254⟩,⟨Z3732,(R (R Z7517 u88 88) u104 104),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5069 u84 84) u86 86) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1415 u12 12),(R Z5601 u102 102),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u121 Z2548 121),Z6878,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7660 u99 99),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨Z650,(R (R Z5197 u86 86) u102 102),Z650,Z650⟩,⟨Z1726,(R (R Z5713 u102 102) u117 117),Z1726,Z1726⟩,⟨(R u116 Z3117 116),Z7005,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4743 u12 12) u76 76),(R Z7827 u99 99),(R (R Z4743 u12 12) u76 76),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z5317,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u7 Z1997 7),(R Z5833 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3517,(R Z7216 u88 88),Z3517,Z3517⟩,(R (R Z4814 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4932 u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5462 u102 102),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2292 u76 76),(R Z6813 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3786,(R Z7548 u99 99),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z422 65),(R Z5103 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5624 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6900 u119 119),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R Z7707 u88 88) u104 104),(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5234 u86 86) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R (R (R Z5739 u102 102) u114 114) u117 117),Z1790,Z1790⟩,⟨Z3322,Z7039,Z3322,Z3322⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩,⟨⟨Z973,Z5353,Z973,Z973⟩,⟨(R u121 Z2121 121),(R (R Z5858 u114 114) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3570,(R (R Z7273 u99 99) u104 104),Z3570,Z3570⟩,(R (R Z4833 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4839 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,Z5361,Z982,Z982⟩,⟨Z2136,(R Z5868 u127 127),Z2136,Z2136⟩,⟨Z3585,Z7314,Z3585,Z3585⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4943,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1317,(R Z5472 u127 127),Z1317,Z1317⟩,⟨Z2310,Z6819,Z2310,Z2310⟩,⟨Z3803,(R Z7563 u119 119),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z431 65),(R Z5113 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5632 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6912 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4132 u84 84),(R (R Z7723 u88 88) u104 104),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5243 u86 86) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1822,(R (R Z5748 u102 102) u117 117),Z1822,Z1822⟩,⟨Z3352,Z7085,Z3352,Z3352⟩,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4857 u12 12) u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R Z5381 u127 127),Z1079,Z1079⟩,⟨(R (R Z2188 u110 110) u122 122),Z6734,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3649,Z7367,Z3649,Z3649⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5006 u102 102) u114 114),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1372,Z5509,Z1372,Z1372⟩,⟨Z2404,(R Z6841 u99 99),Z2404,Z2404⟩,⟨Z3841,Z7588,Z3841,Z3841⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5142 u84 84) u102 102) u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1585,(R (R Z5662 u102 102) u127 127),Z1585,Z1585⟩,⟨(R u121 Z2961 121),Z6953,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4299 u117 117),Z7756,(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5272 u86 86),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1874,(R Z5782 u127 127),Z1874,Z1874⟩,⟨Z3390,(R Z7119 u88 88),Z3390,Z3390⟩,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4876 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),(R Z5403 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2239 u99 99),Z6754,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3696,Z7503,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z324 71),(R Z5050 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1394,(R (R Z5583 u117 117) u127 127),Z1394,Z1394⟩,⟨(R Z2452 u127 127),(R Z6862 u119 119),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),Z7619,(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z609,(R (R Z5174 u84 84) u117 117),Z609,Z609⟩,⟨(R u1 Z1666 1),Z5691,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z3047 121),Z6978,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4719 u117 117) u127 127),(R Z7800 u99 99),(R (R Z4719 u117 117) u127 127),(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5296 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5816 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3454,Z7176,Z3454,Z3454⟩,(R (R (R Z4802 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),Z5435,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,Z6800,Z2269,Z2269⟩,⟨Z3739,(R Z7526 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z344 7),(R Z5078 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1424,Z5608,Z1424,Z1424⟩,⟨(R (R Z2585 u54 54) u58 58),Z6888,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨(R (R Z4022 u12 12) u76 76),Z7674,(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5202 u86 86) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1740,(R Z5720 u102 102),Z1740,Z1740⟩,⟨Z3231,Z7013,Z3231,Z3231⟩,⟨(R (R (R Z4750 u12 12) u76 76) u127 127),(R Z7841 u119 119),(R (R (R Z4750 u12 12) u76 76) u127 127),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨Z938,(R Z5326 u127 127),Z938,Z938⟩,⟨(R Z2053 u56 56),(R Z5841 u114 114),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3545,(R (R Z7241 u88 88) u99 99),Z3545,Z3545⟩,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4843 u12 12) u76 76) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5366 u102 102),Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z6715,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3606,Z7326,Z3606,Z3606⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5480 u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6824 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3809,Z7570,Z3809,Z3809⟩⟩,⟨⟨Z459,(R Z5125 u84 84),Z459,Z459⟩,⟨Z1553,(R Z5637 u127 127),Z1553,Z1553⟩,⟨Z2838,Z6920,Z2838,Z2838⟩,⟨(R (R Z4167 u84 84) u114 114),(R Z7734 u99 99),(R (R Z4167 u84 84) u114 114),(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5251 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,(R Z5767 u127 127),Z1829,Z1829⟩,⟨Z3359,(R Z7090 u104 104),Z3359,Z3359⟩,(R (R (R Z4771 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4861 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5386 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,Z6739,Z2198,Z2198⟩,⟨Z3661,(R (R Z7378 u99 99) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z306 7),Z5019,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,Z5523,Z1376,Z1376⟩,⟨Z2413,Z6845,Z2413,Z2413⟩,⟨Z3861,(R Z7592 u104 104),Z3861,Z3861⟩⟩,⟨⟨Z493,(R Z5150 u84 84),Z493,Z493⟩,⟨(R Z1601 u127 127),(R Z5671 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z3018,(R Z6958 u119 119),Z3018,Z3018⟩,⟨(R Z4447 u114 114),(R Z7767 u119 119),(R Z4447 u114 114),(R Z4447 u114 114)⟩⟩,⟨⟨Z811,(R Z5277 u86 86),Z811,Z811⟩,⟨Z1894,(R Z5792 u117 117),Z1894,Z1894⟩,⟨Z3422,(R Z7132 u104 104),Z3422,Z3422⟩,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R Z5408 u117 117),Z1193,Z1193⟩,⟨Z2243,Z6760,Z2243,Z2243⟩,⟨Z3712,Z7508,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5058 u84 84) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1399,Z5589,Z1399,Z1399⟩,⟨(R u64 Z2462 64),(R Z6866 u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z7633 u88 88),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨Z626,(R Z5185 u84 84),Z626,Z626⟩,⟨(R u65 Z1695 65),(R Z5696 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z3060 121),(R Z6986 u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨(R (R Z4736 u12 12) u76 76),(R Z7809 u104 104),(R (R Z4736 u12 12) u76 76),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨Z877,(R (R (R Z5302 u86 86) u114 114) u127 127),Z877,Z877⟩,⟨(R u7 Z1986 7),(R Z5822 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3498,Z7202,Z3498,Z3498⟩,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4904 u84 84) u86 86),Z141,Z141⟩,⟨(R u121 Z1279 121),(R Z5443 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,(R Z6805 u119 119),Z2274,Z2274⟩,⟨Z3775,(R Z7539 u99 99),Z3775,Z3775⟩⟩,⟨⟨Z387,(R Z5086 u84 84),Z387,Z387⟩,⟨(R Z1443 u76 76),(R Z5613 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2634 u52 52),Z6892,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R (R (R Z4028 u12 12) u76 76) u114 114),(R Z7689 u88 88),(R (R (R Z4028 u12 12) u76 76) u114 114),(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5207 u86 86) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5731 u102 102) u127 127),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7018 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5345,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5846 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3550,Z7249,Z3550,Z3550⟩,(R (R Z4826 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5371 u102 102),Z1044,Z1044⟩,⟨Z2164,(R Z6720 u88 88),Z2164,Z2164⟩,⟨Z3615,(R Z7332 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z247,Z4961,Z247,Z247⟩,⟨Z1341,(R Z5493 u127 127),Z1341,Z1341⟩,⟨Z2339,(R Z6831 u88 88),Z2339,Z2339⟩,⟨Z3824,Z7574,Z3824,Z3824⟩⟩,⟨⟨Z473,(R Z5129 u84 84),Z473,Z473⟩,⟨Z1564,(R Z5648 u117 117),Z1564,Z1564⟩,⟨(R u57 Z2941 57),(R Z6931 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4188 u84 84) u127 127),(R Z7743 u104 104),(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5260 u86 86) u102 102),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1839 u52 52),Z5772,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z3376,Z7097,Z3376,Z3376⟩,(R (R (R Z4775 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z4866 u12 12) u76 76),Z35,Z35⟩,⟨(R u7 Z1137 7),(R Z5393 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z6744,Z2213,Z2213⟩,⟨Z3671,Z7492,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z313 7),(R Z5035 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1385,(R Z5558 u127 127),Z1385,Z1385⟩,⟨Z2431,(R Z6851 u104 104),Z2431,Z2431⟩,⟨Z3868,(R Z7605 u99 99),Z3868,Z3868⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5156 u84 84) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1605 u127 127),Z5678,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z3022 57),Z6965,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4494,(R (R Z7777 u99 99) u104 104),Z4494,Z4494⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5284 u86 86) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5801 u127 127),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3428,Z7148,Z3428,Z3428⟩,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4887 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1207 u56 56),(R Z5417 u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2248,Z6769,Z2248,Z2248⟩,⟨Z3722,(R Z7514 u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5064 u84 84) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1407,(R Z5598 u102 102),Z1407,Z1407⟩,⟨(R u57 Z2512 57),(R Z6874 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z3998 u12 12) u76 76),Z7644,(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨Z644,(R (R Z5192 u84 84) u127 127),Z644,Z644⟩,⟨Z1712,(R (R Z5704 u117 117) u127 127),Z1712,Z1712⟩,⟨(R (R Z3095 u52 52) u58 58),Z6995,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,⟨(R (R (R Z4740 u12 12) u76 76) u102 102),(R (R Z7823 u99 99) u104 104),(R (R (R Z4740 u12 12) u76 76) u102 102),(R (R (R Z4740 u12 12) u76 76) u102 102)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5312 u86 86) u127 127),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u7 Z1993 7),(R (R Z5827 u114 114) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3505,Z7206,Z3505,Z3505⟩,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4921 u86 86),Z164,Z164⟩,⟨Z1291,(R Z5453 u127 127),Z1291,Z1291⟩,⟨Z2282,Z6810,Z2282,Z2282⟩,⟨Z3782,Z7543,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5096 u84 84) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5619 u114 114),Z1447,Z1447⟩,⟨(R u116 Z2648 116),(R Z6896 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R (R Z4044 u12 12) u76 76),(R (R Z7696 u88 88) u119 119),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5220 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R Z5736 u102 102),Z1773,Z1773⟩,⟨Z3318,(R Z7026 u119 119),Z3318,Z3318⟩,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨Z969,Z5350,Z969,Z969⟩,⟨(R u121 Z2115 121),(R (R Z5853 u114 114) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3566,Z7266,Z3566,Z3566⟩,(R (R Z4830 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4852 u12 12) u76 76) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5376 u114 114),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6725,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3642,(R Z7350 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z270,Z4995,Z270,Z270⟩,⟨Z1358,(R Z5502 u127 127),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6835 u88 88),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3835,(R Z7582 u88 88),Z3835,Z3835⟩⟩,⟨⟨Z485,(R (R Z5137 u84 84) u127 127),Z485,Z485⟩,⟨Z1580,(R Z5656 u102 102),Z1580,Z1580⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6949,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4246 u86 86),(R Z7750 u99 99),(R Z4246 u86 86),(R Z4246 u86 86)⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z5264 u86 86) u102 102) u117 117),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u116 Z1860 116),(R Z5777 u114 114),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3384,(R Z7107 u88 88),Z3384,Z3384⟩,(R (R (R Z4779 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),Z5398,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2228,Z6750,Z2228,Z2228⟩,⟨Z3679,Z7497,Z3679,Z3679⟩⟩,⟨⟨(R u71 Z319 71),(R Z5041 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,(R Z5571 u127 127),Z1390,Z1390⟩,⟨(R Z2448 u127 127),Z6857,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3884,(R Z7612 u99 99),Z3884,Z3884⟩⟩,⟨⟨(R Z541 u76 76),(R Z5170 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u80 Z1638 80),(R Z5686 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z3032 57),Z6972,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4686 u114 114),(R Z7788 u104 104),(R Z4686 u114 114),(R Z4686 u114 114)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5291 u86 86) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,(R (R Z5806 u114 114) u127 127),Z1931,Z1931⟩,⟨Z3445,(R Z7158 u104 104),Z3445,Z3445⟩,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4892 u12 12) u76 76) u114 114),Z88,Z88⟩,⟨(R u57 Z1248 57),Z5429,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z6795 u88 88),Z2256,Z2256⟩,⟨Z3733,(R Z7518 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5071 u84 84) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1417 u12 12),(R (R Z5602 u102 102) u114 114),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6880 u119 119),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7662 u104 104),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨Z651,(R Z5198 u86 86),Z651,Z651⟩,⟨Z1729,(R Z5715 u102 102),Z1729,Z1729⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7009 u99 99),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,⟨(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R Z7829 u99 99) u119 119),(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z5318,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u71 Z2018 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3519,Z7217,Z3519,Z3519⟩,(R (R (R Z4815 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4935 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1312 u58 58),(R (R Z5463 u102 102) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2293 u76 76),Z6814,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3787,Z7553,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5104 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5626 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2700 116),Z6904,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R (R Z4123 u84 84) u86 86),(R Z7708 u88 88),(R (R Z4123 u84 84) u86 86),(R (R Z4123 u84 84) u86 86)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5237 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R (R Z5741 u102 102) u114 114),Z1791,Z1791⟩,⟨Z3326,Z7054,Z3326,Z3326⟩,(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114)⟩,⟨⟨Z975,Z5354,Z975,Z975⟩,⟨(R u121 Z2123 121),(R (R (R Z5859 u114 114) u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3574,(R Z7278 u104 104),Z3574,Z3574⟩,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4840 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z984,(R Z5362 u127 127),Z984,Z984⟩,⟨Z2140,(R (R Z5871 u117 117) u127 127),Z2140,Z2140⟩,⟨Z3589,Z7316,Z3589,Z3589⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1322,Z5474,Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z6821,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3805,(R Z7565 u119 119),Z3805,Z3805⟩⟩,⟨⟨Z436,(R (R Z5114 u84 84) u127 127),Z436,Z436⟩,⟨(R (R Z1497 u94 94) u125 125),Z5633,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6914,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4139 u84 84),(R (R Z7729 u88 88) u119 119),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5245 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R (R (R Z5749 u102 102) u117 117) u127 127),Z1823,Z1823⟩,⟨Z3353,Z7087,Z3353,Z3353⟩,(R (R (R Z4768 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4858 u12 12) u76 76) u102 102) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5382,Z1082,Z1082⟩,⟨Z2189,Z6735,Z2189,Z2189⟩,⟨Z3651,(R Z7370 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5010 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1373,Z5511,Z1373,Z1373⟩,⟨Z2407,Z6842,Z2407,Z2407⟩,⟨Z3854,Z7589,Z3854,Z3854⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5146 u84 84) u102 102),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1590,Z5667,Z1590,Z1590⟩,⟨(R u121 Z2962 121),(R Z6954 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4306,(R Z7759 u104 104),Z4306,Z4306⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5273 u86 86) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1879,(R Z5784 u117 117),Z1879,Z1879⟩,⟨Z3412,(R Z7122 u88 88),Z3412,Z3412⟩,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R (R Z5404 u114 114) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2240 u99 99),Z6756,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3707,Z7504,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z325 71),(R Z5052 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1395,(R Z5586 u127 127),Z1395,Z1395⟩,⟨(R Z2453 u127 127),(R Z6863 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7623 u104 104),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z620,(R (R Z5177 u84 84) u127 127),Z620,Z620⟩,⟨(R u1 Z1672 1),(R Z5692 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z3048 121),(R Z6982 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R Z7802 u99 99) u119 119),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨Z864,(R (R Z5297 u86 86) u127 127),Z864,Z864⟩,⟨Z1977,(R Z5817 u114 114),Z1977,Z1977⟩,⟨Z3456,(R Z7177 u88 88),Z3456,Z3456⟩,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5437 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2270,(R Z6801 u104 104),Z2270,Z2270⟩,⟨Z3756,Z7527,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z361 71),(R Z5081 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,Z5609,Z1427,Z1427⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6889,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨(R (R Z4023 u12 12) u76 76),(R Z7684 u119 119),(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5203 u86 86),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1753,(R Z5723 u102 102),Z1753,Z1753⟩,⟨(R Z3237 u61 61),(R Z7015 u119 119),(R Z3237 u61 61),(R Z3237 u61 61)⟩,⟨(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R Z7843 u104 104),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86)⟩⟩,⟨⟨Z940,(R Z5341 u102 102),Z940,Z940⟩,⟨(R Z2054 u56 56),(R (R Z5842 u114 114) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3546,(R Z7242 u88 88),Z3546,Z3546⟩,(R (R Z4821 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4844 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1027,(R (R Z5367 u102 102) u114 114),Z1027,Z1027⟩,⟨(R (R Z2159 u46 46) u58 58),Z6717,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3609,(R Z7327 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4954,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1338 u122 122),Z5481,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2332,Z6825,Z2332,Z2332⟩,⟨Z3818,(R Z7571 u99 99),Z3818,Z3818⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5126 u84 84) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1554,(R Z5638 u114 114),Z1554,Z1554⟩,⟨(R Z2848 u56 56),(R Z6921 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4183 u84 84),(R Z7736 u104 104),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5252 u86 86) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R Z5768 u114 114),Z1831,Z1831⟩,⟨Z3372,Z7091,Z3372,Z3372⟩,(R (R (R Z4772 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z5389 u127 127),Z1129,Z1129⟩,⟨Z2200,Z6740,Z2200,Z2200⟩,⟨Z3663,Z7489,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z308 7),(R Z5020 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1378,(R Z5531 u127 127),Z1378,Z1378⟩,⟨Z2426,(R Z6847 u119 119),Z2426,Z2426⟩,⟨Z3862,Z7593,Z3862,Z3862⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5151 u84 84) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1602 u127 127),(R Z5674 u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z3019 57),Z6959,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4467 u127 127),(R Z7769 u99 99),(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5278 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5795 u127 127),Z1897,Z1897⟩,⟨Z3424,Z7133,Z3424,Z3424⟩,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,(R Z5411 u127 127),Z1194,Z1194⟩,⟨Z2244,(R Z6763 u119 119),Z2244,Z2244⟩,⟨Z3713,Z7509,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5060 u84 84) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1401,(R Z5592 u114 114),Z1401,Z1401⟩,⟨(R u80 Z2487 80),(R (R Z6868 u99 99) u119 119),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7635 u88 88),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨Z628,(R (R Z5186 u84 84) u127 127),Z628,Z628⟩,⟨(R u65 Z1703 65),(R (R Z5697 u114 114) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z3069 u127 127),(R (R Z6987 u88 88) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨(R (R Z4737 u12 12) u76 76),(R Z7814 u119 119),(R (R Z4737 u12 12) u76 76),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨Z879,(R (R Z5303 u86 86) u117 117),Z879,Z879⟩,⟨(R u7 Z1987 7),(R Z5823 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3500,Z7203,Z3500,Z3500⟩,(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z160,(R Z4905 u84 84),Z160,Z160⟩,⟨(R u121 Z1280 121),Z5445,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,Z6806,Z2276,Z2276⟩,⟨Z3776,Z7540,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5087 u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5615,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2635 u52 52),Z6893,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7691 u88 88),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5209 u86 86),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1762 u114 114),(R (R Z5732 u102 102) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z7021 u99 99) u119 119),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5346 u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5848 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3551,(R Z7250 u99 99),Z3551,Z3551⟩,(R (R (R Z4827 u12 12) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4849 u12 12) u76 76) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1046,(R (R Z5372 u102 102) u127 127),Z1046,Z1046⟩,⟨Z2166,Z6721,Z2166,Z2166⟩,⟨Z3620,Z7334,Z3620,Z3620⟩⟩,⟨⟨Z267,(R Z4978 u127 127),Z267,Z267⟩,⟨Z1346,(R Z5497 u114 114),Z1346,Z1346⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6832 u88 88) u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3825,(R Z7578 u88 88),Z3825,Z3825⟩⟩,⟨⟨Z476,(R Z5131 u84 84),Z476,Z476⟩,⟨Z1566,(R (R Z5649 u117 117) u127 127),Z1566,Z1566⟩,⟨(R u57 Z2945 57),Z6946,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4191 u86 86),Z7744,(R Z4191 u86 86),(R Z4191 u86 86)⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5261 u86 86) u102 102),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1842 u52 52),(R Z5773 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3378,Z7098,Z3378,Z3378⟩,(R (R (R Z4776 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5395,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z6745,Z2219,Z2219⟩,⟨Z3674,Z7493,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z315 7),(R Z5036 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1386,Z5561,Z1386,Z1386⟩,⟨Z2432,Z6852,Z2432,Z2432⟩,⟨Z3875,(R Z7607 u104 104),Z3875,Z3875⟩⟩,⟨⟨Z519,(R Z5163 u84 84),Z519,Z519⟩,⟨Z1606,(R Z5679 u127 127),Z1606,Z1606⟩,⟨(R u57 Z3029 57),(R Z6966 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4510 u127 127),(R Z7778 u99 99),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5285 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u117 117),(R Z5802 u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3430,(R (R Z7153 u99 99) u104 104),Z3430,Z3430⟩,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z5419,Z1235,Z1235⟩,⟨Z2250,Z6770,Z2250,Z2250⟩,⟨Z3725,(R (R Z7515 u88 88) u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5065 u84 84) u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1409,(R Z5599 u102 102),Z1409,Z1409⟩,⟨(R u57 Z2518 57),(R Z6875 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7647 u104 104),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨Z646,(R Z5193 u86 86),Z646,Z646⟩,⟨Z1723,(R Z5707 u127 127),Z1723,Z1723⟩,⟨(R u116 Z3105 116),(R Z6996 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R Z4741 u12 12) u76 76),(R (R Z7824 u99 99) u104 104),(R (R Z4741 u12 12) u76 76),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z5314,(R (R (R Z912 u84 84) u86 86) u114 114),(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨(R u7 Z1995 7),(R Z5828 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3506,Z7207,Z3506,Z3506⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4928 u86 86),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1302,(R Z5457 u102 102),Z1302,Z1302⟩,⟨Z2285,(R Z6811 u99 99),Z2285,Z2285⟩,⟨Z3783,(R Z7545 u119 119),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z418 65),(R Z5100 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R Z5621 u117 117),Z1461,Z1461⟩,⟨(R (R Z2665 u99 99) u119 119),Z6897,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,⟨(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7701 u88 88),(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5221 u86 86) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R (R Z5737 u102 102) u127 127),Z1787,Z1787⟩,⟨Z3319,(R (R Z7030 u104 104) u119 119),Z3319,Z3319⟩,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩,⟨⟨Z971,(R Z5351 u127 127),Z971,Z971⟩,⟨(R u121 Z2117 121),(R Z5855 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3568,(R Z7267 u104 104),Z3568,Z3568⟩,(R (R Z4831 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4853 u12 12) u76 76) u102 102) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1073 u86 86) u117 117),Z5377,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6726 u104 104),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3644,Z7354,Z3644,Z3644⟩⟩,⟨⟨Z272,(R Z5001 u127 127),Z272,Z272⟩,⟨Z1363,(R Z5504 u117 117),Z1363,Z1363⟩,⟨(R Z2347 u125 125),(R (R Z6838 u88 88) u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3837,(R (R Z7583 u88 88) u104 104),Z3837,Z3837⟩⟩,⟨⟨Z486,(R (R Z5138 u84 84) u102 102),Z486,Z486⟩,⟨Z1581,(R Z5658 u102 102),Z1581,Z1581⟩,⟨(R u121 Z2955 121),Z6950,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4247 u86 86),(R Z7751 u99 99),(R Z4247 u86 86),(R Z4247 u86 86)⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5266 u86 86) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u116 Z1864 116),(R (R Z5778 u114 114) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3385,(R Z7111 u99 99),Z3385,Z3385⟩,(R (R (R (R Z4780 u12 12) u76 76) u86 86) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4871 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),(R Z5399 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2234,Z6751,Z2234,Z2234⟩,⟨Z3689,(R Z7500 u119 119),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z320 71),(R Z5042 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z5575 u114 114),Z1391,Z1391⟩,⟨Z2449,(R Z6858 u104 104),Z2449,Z2449⟩,⟨(R (R Z3895 u12 12) u76 76),(R (R Z7613 u99 99) u104 104),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z5171 u84 84) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5687 u114 114),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u57 Z3033 57),Z6974,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4687 u114 114),(R Z7797 u99 99),(R Z4687 u114 114),(R Z4687 u114 114)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5292 u86 86) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨Z3446,(R Z7163 u104 104),Z3446,Z3446⟩,(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z4893 u12 12) u76 76) u114 114) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),Z5431,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2259,Z6796,Z2259,Z2259⟩,⟨Z3735,Z7522,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5072 u84 84) u86 86) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1419 u12 12),(R Z5603 u102 102),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6884,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨(R (R Z4014 u12 12) u76 76),(R Z7666 u119 119),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨Z652,(R Z5199 u86 86),Z652,Z652⟩,⟨Z1732,(R (R Z5716 u102 102) u127 127),Z1732,Z1732⟩,⟨(R u64 Z3216 64),Z7010,(R u64 Z3216 64),(R u64 Z3216 64)⟩,⟨(R (R Z4746 u12 12) u76 76),(R (R Z7831 u99 99) u119 119),(R (R Z4746 u12 12) u76 76),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u114 114),(R Z5321 u114 114),(R (R (R Z916 u84 84) u86 86) u114 114),(R (R (R Z916 u84 84) u86 86) u114 114)⟩,⟨(R (R (R Z2024 u99 99) u104 104) u119 119),(R Z5837 u127 127),(R (R (R Z2024 u99 99) u104 104) u119 119),(R (R (R Z2024 u99 99) u104 104) u119 119)⟩,⟨Z3524,Z7219,Z3524,Z3524⟩,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4936 u86 86) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5464,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2294 u76 76),Z6815,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3789,Z7554,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z427 65),(R Z5106 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R Z5628 u117 117),Z1487,Z1487⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6907,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨(R (R Z4124 u84 84) u86 86),(R (R (R Z7713 u88 88) u99 99) u104 104),(R (R Z4124 u84 84) u86 86),(R (R Z4124 u84 84) u86 86)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5239 u86 86),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1818,(R (R (R Z5742 u102 102) u114 114) u127 127),Z1818,Z1818⟩,⟨Z3328,Z7082,Z3328,Z3328⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩,⟨⟨Z976,Z5356,Z976,Z976⟩,⟨(R u121 Z2125 121),(R (R Z5862 u114 114) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3579,(R Z7283 u104 104),Z3579,Z3579⟩,(R (R Z4836 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23919 ok23919)
