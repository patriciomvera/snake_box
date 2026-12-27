import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s19641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043600165833586163756) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 7453232280287582666764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7449731143) (lf 3359031)) (node (node (lf 1138699) (lf 98964503199796) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 828753601907441700) (lf 16040452263) (lf 16040452263)) (lf 15772475619) (lf 9060483083)) (node (node (lf 7674638256168252833928) (lf 131948912312392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115288719541) (lf 62129856929895) (lf 9328918600)) (node (node (lf 2214846487) (lf 828739306377019400) (lf 2214846487) (lf 2214846487)) (lf 15235342531) (lf 3187075) (lf 119854821228568))) (node (node (node (lf 1335429) (lf 981879285223211052) (lf 1335429) (lf 1335429)) (node (lf 101166882275492) (lf 7674737324360576057356) (lf 101166882275492) (lf 101166882275492)) (lf 53331750363153) (lf 3293511)) (node (node (lf 10537279629) (lf 1026920777310273590) (lf 10537279629) (lf 10537279629)) (node (lf 132503030833297) (lf 7674755355251759988778) (lf 132503030833297) (lf 132503030833297)) (lf 7449927751) (lf 1026906483658555403)) (node (node (lf 12147925139) (lf 131949851967560) (lf 12147925139) (lf 12147925139)) (lf 1581245) (lf 1080995317913796782) (lf 119855828107354)) (node (node (lf 12819095703) (lf 7674521149379438624776) (lf 12819095703) (lf 12819095703)) (lf 12027736546106405347334) (lf 3326217) (lf 8412526031313100505116))) (node (node (node (lf 4630585349) (lf 981883680853655604) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 828753600967917590) (lf 26941055131661) (lf 26941055131661)) (lf 135254830006422) (lf 3514795)) (node (node (lf 1695889) (lf 105559559307328) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 8191246189211708604484) (lf 1482805) (lf 1482805)) (lf 6913040457) (lf 1080958476085461003)) (node (node (lf 18143619768329) (lf 1053962168028708954) (lf 18143619768329) (lf 18143619768329)) (lf 12819292319) (lf 9445818464107209818288) (lf 1035953267681312868)) (node (node (lf 864779649745649808) (lf 828755799051681800) (lf 864779649745649808) (lf 864779649745649808)) (lf 12175256455500754599946) (lf 3277079) (lf 864776898818342940))) (node (node (node (lf 1105927) (lf 1053941275965521972) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 7674737332057157451802) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12913153249393756454942) (lf 3252619)) (node (node (lf 2214731785) (lf 105561572769856) (lf 2214731785) (lf 2214731785)) (lf 11437512784544503578662) (lf 1071986469458690250) (lf 1080962874132037643)) (node (node (lf 18143888236565) (lf 1035953266674679908) (lf 18143888236565) (lf 18143888236565)) (lf 106115288670369) (lf 8523800679) (lf 1026906483658555416)) (node (node (lf 55528894341157) (lf 8781532959386884407304) (lf 55528894341157) (lf 55528894341157)) (lf 14027366541) (lf 3195179) (lf 1053928081825988636)))) (node (node (node (node (lf 548869) (lf 981879282807144492) (lf 548869) (lf 548869)) (node (lf 15503646887) (lf 7305676342096147333132) (lf 15503646887) (lf 15503646887)) (lf 14966989007) (lf 3375425)) (node (node (lf 614411) (lf 100062001168438) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 855785095410728998) (lf 62126769446957) (lf 62126769446957)) (lf 15772442787) (lf 125353386082328)) (node (node (lf 10134659219) (lf 1053967664244621384) (lf 10134659219) (lf 10134659219)) (lf 105565532897460) (lf 69826438324327) (lf 126453166161992)) (node (node (lf 4228112411) (lf 828743704423596040) (lf 4228112411) (lf 4228112411)) (lf 1459205866317692932) (lf 3285391) (lf 1035953265466703896))) (node (node (node (lf 1335431) (lf 1080958476085887020) (lf 1335431) (lf 1335431)) (node (lf 101166882259080) (lf 828750302298767380) (lf 101166882259080) (lf 101166882259080)) (lf 101553901350691461298454544) (lf 3260747)) (node (node (lf 11610988677) (lf 100063611977782) (lf 11610988677) (lf 11610988677)) (node (lf 8855301943827497320592) (lf 7305766433879904206896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 131407143526567) (lf 1080949681804935196)) (node (node (lf 12147925125) (lf 1053962166686449754) (lf 12147925125) (lf 12147925125)) (lf 12953559221) (lf 1974385) (lf 125353386082400)) (node (node (lf 35736342732825) (lf 6125039683181291503624) (lf 35736342732825) (lf 35736342732825)) (lf 1035941177349128326) (lf 3326221) (lf 810733702887145500))) (node (node (node (lf 4630683653) (lf 1080962874132201524) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458380) (lf 882806692101259286) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 52232909840411) (lf 3457381)) (node (node (lf 1302663) (lf 105561169920064) (lf 1302663) (lf 1302663)) (lf 169328347742228) (lf 8121098341) (lf 864790088797028363)) (node (node (lf 10404098780955983101962) (lf 1035953265466703968) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 175926223028272) (lf 974899) (lf 125353386246244)) (node (node (lf 2886000675) (lf 7231916385199915925512) (lf 2886000675) (lf 2886000675)) (lf 15772278987) (lf 3490073) (lf 1035913683047874588))) (node (node (node (lf 581639) (lf 8486529193584326639668) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 7305658338692754096160) (lf 7449485359) (lf 7449485359)) (lf 122610177917086) (lf 3449251)) (node (node (lf 5436088337) (lf 1035933475868033088) (lf 5436088337) (lf 5436088337)) (lf 135802505339063) (lf 1071985919098699946) (lf 1026920777309929483)) (node (node (lf 88521223397525) (lf 1080989262948466788) (lf 88521223397525) (lf 88521223397525)) (lf 7121298999747529801888) (lf 2023607) (lf 981883680853491736)) (node (node (lf 125905692565667) (lf 7674755336560062316552) (lf 125905692565667) (lf 125905692565667)) (lf 114362766885004) (lf 3440941) (lf 8634103132980131954716)))) (node (node (node (node (lf 548875) (lf 1080958476085690412) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 855785093665898508) (lf 12416508069) (lf 12416508069)) (lf 16040714443) (lf 3547567)) (node (node (lf 1663115) (lf 100063611781174) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 936849888703545382) (lf 132503030849709) (lf 132503030849709)) (lf 1603336999258325028) (lf 9060728856)) (node (node (lf 12013723795) (lf 1053968763756265544) (lf 12013723795) (lf 12013723795)) (lf 12819259547) (lf 132507192090855) (lf 9060679752)) (node (node (lf 6375858207) (lf 8191020976244990836744) (lf 6375858207) (lf 6375858207)) (lf 15369543875) (lf 3514795) (lf 8456699928))) (node (node (node (lf 1597579) (lf 8043600170231632674868) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 855785094202769428) (lf 11611234467) (lf 11611234467)) (lf 1613973) (lf 3260753)) (node (node (lf 253963) (lf 1026920778652483638) (lf 253963) (lf 253963)) (node (lf 1482931) (lf 891820490707484740) (lf 1482931) (lf 1482931)) (lf 1108016365720846534) (lf 819749693805658123)) (node (node (lf 10256524826167014998022) (lf 8634103167064992415834) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12685058205) (lf 141303419363537) (lf 126450683084811)) (node (node (lf 87046200935750735069642768) (lf 7453205256490795139080) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 5436416071) (lf 3260687) (lf 8412535038512355262492))) (node (node (node (lf 13221568645) (lf 8412697181293080428596) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 7305793441184017317910) (lf 97318390292621) (lf 97318390292621)) (lf 122060489179290) (lf 3457387)) (node (node (lf 1695903) (lf 8486484164185122619456) (lf 1695903) (lf 1695903)) (lf 846777897163571364) (lf 1925227) (lf 981883680853491723)) (node (node (lf 10537361555) (lf 125352782102624) (lf 10537361555) (lf 10537361555)) (lf 106115691421873) (lf 2023651) (lf 1053968763756265483)) (node (node (lf 15235063971) (lf 891813890416492552) (lf 15235063971) (lf 15235063971)) (lf 129207314800843) (lf 3277083) (lf 85770363273244))) (node (node (node (lf 1630343) (lf 1026919679543509044) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 855785095008075808) (lf 7449468967) (lf 7449468967)) (lf 1585320401457250336) (lf 3219847)) (node (node (lf 11879456909) (lf 1026940568519524424) (lf 11879456909) (lf 11879456909)) (lf 105015642742935) (lf 15906726061) (lf 105562176553024)) (node (node (lf 103914654638229) (lf 1080990362460094566) (lf 103914654638229) (lf 103914654638229)) (lf 9445602263833815416992) (lf 1941693) (lf 105561572507672)) (node (node (lf 12148056197) (lf 6272586616372495335436) (lf 12148056197) (lf 12148056197)) (lf 5436465227) (lf 3244337) (lf 8855473069064303984668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486484153190006341676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 999900281742016524) (lf 11879620745) (lf 11879620745)) (lf 53331750412361) (lf 3162439)) (node (node (lf 9887652990688889487364) (lf 8634058111277509328950) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 7674737338654227218470) (lf 11879686289) (lf 11879686289)) (lf 125909249589412) (lf 85771235688476)) (node (node (lf 83417800140907063963435012) (lf 1080992560946430024) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104466222563482) (lf 132507192058031) (lf 1026940568519524363)) (node (node (lf 14966595743) (lf 828744803935240200) (lf 14966595743) (lf 14966595743)) (lf 15369543813) (lf 3211529) (lf 774704905868115996))) (node (node (node (lf 7158066364012550996100) (lf 864790090944610356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15771984035) (lf 8781541973183208931348) (lf 15771984035) (lf 15771984035)) (lf 1826967) (lf 3244383)) (node (node (lf 1187979) (lf 1053942376416755766) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1071965575314260038) (lf 12282388643) (lf 12282388643)) (lf 1108016365720617126) (lf 981879285827190828)) (node (node (lf 12282224791) (lf 8634112174264247173210) (lf 12282224791) (lf 12282224791)) (lf 12953575607) (lf 141303419117745) (lf 9060679776)) (node (node (lf 106113677893777) (lf 828753600028393480) (lf 106113677893777) (lf 106113677893777)) (lf 44535120437257) (lf 3227925) (lf 8043645193033766928412))) (node (node (node (lf 11074183301) (lf 981883682867068980) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 828753601236353050) (lf 103915460010125) (lf 103915460010125)) (lf 794653) (lf 3482023)) (node (node (lf 1140957193) (lf 981890280339488832) (lf 1140957193) (lf 1140957193)) (lf 846777897163456660) (lf 131407546245347) (lf 1026919677798285323)) (node (node (lf 14698143899) (lf 128651317035104) (lf 14698143899) (lf 14698143899)) (lf 141300197744817) (lf 2023543) (lf 126451891093515)) (node (node (lf 12013887651) (lf 7305766411889671651336) (lf 12013887651) (lf 12013887651)) (lf 14027415693) (lf 3326241) (lf 981870488727535644))) (node (node (node (lf 9740205138888510980100) (lf 8855491096656953032756) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 1071957877122252832) (lf 11745452199) (lf 11745452199)) (lf 15504023779) (lf 3408255)) (node (node (lf 14026940553) (lf 119855223881800) (lf 14026940553) (lf 14026940553)) (lf 9076653869361651925142) (lf 1941733) (lf 119856096297032)) (node (node (lf 846763051944411276) (lf 128651317149802) (lf 846763051944411276) (lf 846763051944411276)) (lf 13356277955) (lf 1720444884563640382) (lf 128649974579224)) (node (node (lf 125905692565637) (lf 6272613637970259607564) (lf 125905692565637) (lf 125905692565637)) (lf 5302214727) (lf 3424565) (lf 1053928083168247836))))) (node (node (node (node (node (lf 90117) (lf 819749696624312364) (lf 90117) (lf 90117)) (node (lf 11745419427) (lf 6494019602851450667020) (lf 11745419427) (lf 11745419427)) (lf 7449862223) (lf 3408183)) (node (node (lf 106507) (lf 8412580088802280210486) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 7674737337554715590692) (lf 16040583343) (lf 16040583343)) (lf 15504007363) (lf 9060286488)) (node (node (lf 1543675923) (lf 8053850184) (lf 1543675923) (lf 1543675923)) (lf 12416639157) (lf 69826572574827) (lf 125353386082376)) (node (node (lf 4228128799) (lf 7305541231908302716936) (lf 4228128799) (lf 4228128799)) (lf 15235375299) (lf 3195139) (lf 125351037239320))) (node (node (node (lf 1597573) (lf 1026915279752134700) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 8781541968785162420236) (lf 96768164659336) (lf 96768164659336)) (lf 12396644407632502259728) (lf 3162443)) (node (node (lf 11611021453) (lf 1035927976699232310) (lf 11611021453) (lf 11611021453)) (node (lf 12953460881) (lf 855785096081817648) (lf 12953460881) (lf 12953460881)) (lf 7449927719) (lf 1026906486276390940)) (node (node (lf 99516339626117) (lf 8456699976) (lf 99516339626117) (lf 99516339626117)) (lf 1548469) (lf 1080995317913600174) (lf 119854821228555)) (node (node (lf 14966579351) (lf 828747002958528520) (lf 14966579351) (lf 14966579351)) (lf 12027736546106338197510) (lf 3178765) (lf 8486313007608072929308))) (node (node (node (lf 1409392645) (lf 98962489540660) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 7305658333195195957270) (lf 24741897609229) (lf 24741897609229)) (lf 1794139) (lf 3375461)) (node (node (lf 1302667) (lf 1026926274868215872) (lf 1302667) (lf 1302667)) (node (lf 169328347856932) (lf 8781541999571487998020) (lf 169328347856932) (lf 169328347856932)) (lf 8121098343) (lf 94566053412875)) (node (node (lf 18143619751945) (lf 1080983765390327898) (lf 18143619751945) (lf 18143619751945)) (lf 864796144030826654) (lf 1153054011731607728) (lf 1035953265466703883)) (node (node (lf 105563922088080) (lf 7305676339897124077576) (lf 105563922088080) (lf 105563922088080)) (lf 12175328513094792527882) (lf 3293463) (lf 981870486714122268))) (node (node (node (lf 73735) (lf 1080962874132398132) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 7305649331493499338784) (lf 3288719403) (lf 3288719403)) (lf 12913288357932668928030) (lf 3375481)) (node (node (lf 3288473609) (lf 8486529200181396406336) (lf 3288473609) (lf 3288473609)) (lf 11437512784544503578646) (lf 1071986469458690218) (lf 98965107228724)) (node (node (lf 18143888236557) (lf 1035953267077333092) (lf 18143888236557) (lf 18143888236557)) (lf 141300197695665) (lf 8523800631) (lf 85769960259608)) (node (node (lf 11611185315) (lf 7453376393276635529224) (lf 11611185315) (lf 11611185315)) (lf 15906513037) (lf 3244331) (lf 85769960816668)))) (node (node (node (node (lf 548871) (lf 94564443029548) (lf 548871) (lf 548871)) (node (lf 127005875298467) (lf 7453250294686092181516) (lf 127005875298467) (lf 127005875298467)) (lf 16040730831) (lf 3408193)) (node (node (lf 1155211) (lf 1026920777310076982) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681342992) (lf 882806693175001126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8634112179769926238370) (lf 126452897726488)) (node (node (lf 10403094675) (lf 1080989262411497544) (lf 10403094675) (lf 10403094675)) (lf 12819341467) (lf 69826438324303) (lf 128651921014856)) (node (node (lf 6375596059) (lf 7305577260705321746440) (lf 6375596059) (lf 6375596059)) (lf 11953940559313576148996) (lf 3318163) (lf 1080989262411497496))) (node (node (node (lf 1597575) (lf 94566053838892) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 7305631310497920057364) (lf 1400875) (lf 1400875)) (lf 16174948559) (lf 3178833)) (node (node (lf 11611119757) (lf 100064014630966) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 7674737344151785357360) (lf 1466419) (lf 1466419)) (lf 127008828350631) (lf 85770967646236)) (node (node (lf 810733704834072708) (lf 119854821277786) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953559213) (lf 7584210993) (lf 125351037239307)) (node (node (lf 53328528777241) (lf 828750301493461000) (lf 53328528777241) (lf 53328528777241)) (lf 44535120453701) (lf 3162383) (lf 819740898920677404))) (node (node (node (lf 9463472261) (lf 98964100153396) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 891813891356016662) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122610245001371) (lf 3359083)) (node (node (lf 1433735) (lf 105561572573248) (lf 1433735) (lf 1433735)) (lf 99517816152213) (lf 7584129097) (lf 98965106786356)) (node (node (lf 85232590831888008332066826) (lf 1053967664244621408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 175926223028256) (lf 811091) (lf 125353654681700)) (node (node (lf 11208532131) (lf 7305703361494888349704) (lf 11208532131) (lf 11208532131)) (lf 14698504387) (lf 3162395) (lf 1053928081825792028))) (node (node (node (lf 1122439) (lf 8634103146174271488052) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 7305676353091263610912) (lf 3154468903) (lf 3154468903)) (lf 6510338081) (lf 3506553)) (node (node (lf 5436219409) (lf 1053947873974894656) (lf 5436219409) (lf 5436219409)) (lf 101717107859607) (lf 16175177963) (lf 1026920779927552054)) (node (node (lf 88521223397517) (lf 1080989263351119972) (lf 88521223397517) (lf 88521223397517)) (lf 9445602264933595545776) (lf 25233924214) (lf 1026919677798285336)) (node (node (lf 12148121765) (lf 7305577262904345001996) (lf 12148121765) (lf 12148121765)) (lf 129756332376204) (lf 3457325) (lf 8855464061865049227292)))) (node (node (node (node (lf 286739) (lf 94566053642284) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 891813890684928012) (lf 11208532105) (lf 11208532105)) (lf 16040714439) (lf 3195205)) (node (node (lf 1155085) (lf 100064014434358) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 999900283486847014) (lf 12953460911) (lf 12953460911)) (lf 125909316706469) (lf 774704900767711243)) (node (node (lf 801725406134829203) (lf 1080990361923141704) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819194011) (lf 132507192090831) (lf 9060728904)) (node (node (lf 10805829787) (lf 5682272789415183171592) (lf 10805829787) (lf 10805829787)) (lf 15369543875) (lf 3547567) (lf 6715389547731715719196))) (node (node (node (lf 1335443) (lf 819754094670823476) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 7305793440084505690132) (lf 15772000427) (lf 15772000427)) (lf 1605780) (lf 3293521)) (node (node (lf 385035) (lf 1026920779055136822) (lf 385035) (lf 385035)) (node (lf 12148170915) (lf 936856486981271620) (lf 12148170915) (lf 12148170915)) (lf 1108016365720846502) (lf 864785690750451723)) (node (node (lf 10256632915856606773254) (lf 8855464095949909688410) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12684992669) (lf 141303419363505) (lf 128651921014880)) (node (node (lf 87046201075363972919820304) (lf 7674566185375712411656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 44535120453641) (lf 3293455) (lf 8486322014807327686684))) (node (node (node (lf 10000375941) (lf 8486484157588052852788) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 7674737329858134196246) (lf 95119232770189) (lf 95119232770189)) (lf 14698496154) (lf 3539307)) (node (node (lf 1695919) (lf 8634058116775067467840) (lf 1695919) (lf 1695919)) (lf 846777897163571348) (lf 1630363545429098570) (lf 981883684142137396)) (node (node (lf 120407060603027) (lf 126451891093600) (lf 120407060603027) (lf 120407060603027)) (lf 106115691389089) (lf 2023603) (lf 1080990363466727526)) (node (node (lf 11476983971) (lf 909828288926007304) (lf 11476983971) (lf 11476983971)) (lf 129207314768067) (lf 3178785) (lf 8412697168098940895260))) (node (node (node (lf 1122313) (lf 8634112153373526245428) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 882806692772347936) (lf 11879702699) (lf 11879702699)) (lf 1859683) (lf 3416479)) (node (node (lf 14026940557) (lf 1035947767908483144) (lf 14026940557) (lf 14026940557)) (lf 135801968320663) (lf 16175177957) (lf 105557948629003)) (node (node (lf 720662262378037388) (lf 1080990362862747750) (lf 720662262378037388) (lf 720662262378037388)) (lf 4765294659) (lf 17181802684) (lf 6443040792)) (node (node (lf 15369412773) (lf 828747003226963980) (lf 15369412773) (lf 15369412773)) (lf 5436465223) (lf 3309873) (lf 1035913684256079900)))) (node (node (node (node (lf 1106053) (lf 8634058105779951190060) (lf 1106053) (lf 1106053)) (node (lf 12416491657) (lf 1071957875780075532) (lf 12416491657) (lf 12416491657)) (lf 62127843434569) (lf 3211591)) (node (node (lf 9887652997286160605194) (lf 8855419040162426601526) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16174686381) (lf 7305703380186586021930) (lf 16174686381) (lf 16174686381)) (lf 1062975421309026468) (lf 981870490002604060)) (node (node (lf 10182728842672787832836) (lf 128650914381896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 104466222497946) (lf 131407411994831) (lf 1026940571136852058)) (node (node (lf 10671579287) (lf 7231799291609604079624) (lf 10671579287) (lf 10671579287)) (lf 15369543813) (lf 3227913) (lf 810733699665920028))) (node (node (node (lf 872488965) (lf 8412580087702768582708) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 7453178242589612261398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 2023623) (lf 3318163)) (node (node (lf 1187975) (lf 1053942376819408950) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 7674737351848366751806) (lf 12282388627) (lf 12282388627)) (lf 9076870067985174806694) (lf 981879282806915083)) (node (node (lf 819742003734659206) (lf 1035947769116541018) (lf 819742003734659206) (lf 819742003734659206)) (lf 12953575599) (lf 1153054011731837136) (lf 8053850123)) (node (node (lf 864779649745649808) (lf 7231871349203642138632) (lf 864779649745649808) (lf 864779649745649808)) (lf 4899512329) (lf 3162391) (lf 864776896805077020))) (node (node (node (lf 13221666949) (lf 981883683269722164) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 7453250302382673575962) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1826911) (lf 3359091)) (node (node (lf 2214731789) (lf 1026926274868412480) (lf 2214731789) (lf 2214731789)) (lf 1499191) (lf 131407411962027) (lf 1035926877187244043)) (node (node (lf 14698111123) (lf 131949449314400) (lf 14698111123) (lf 14698111123)) (lf 141300197744801) (lf 8523817079) (lf 126453166309478)) (node (node (lf 15235113123) (lf 7674701293364533772296) (lf 15235113123) (lf 15235113123)) (lf 15906463941) (lf 3162407) (lf 981870489130188828))) (node (node (node (lf 9740205143287027277830) (lf 1053941276905127988) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12819226795) (lf 7305766425083811184672) (lf 12819226795) (lf 12819226795)) (lf 15772459235) (lf 3441023)) (node (node (lf 11879587985) (lf 125351037239368) (lf 11879587985) (lf 11879587985)) (lf 9076626847213796245654) (lf 15906676909) (lf 6443040775)) (node (node (lf 846764701413179532) (lf 131949852033136) (lf 846764701413179532) (lf 846764701413179532)) (lf 13624713411) (lf 1720444884563509310) (lf 131948912115736)) (node (node (lf 8412526040113556504708) (lf 7305631306099873546252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6375989323) (lf 3473717) (lf 1080949680529866780))))) (node (node (node (node (node (lf 155653) (lf 8043645201829859950636) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 828755799320117260) (lf 15503515811) (lf 15503515811)) (lf 14027448523) (lf 3522871)) (node (node (lf 221195) (lf 864791192066850870) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 828755801064947750) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 119855827861528)) (node (node (lf 1812111379) (lf 8456503368) (lf 1812111379) (lf 1812111379)) (lf 12953526455) (lf 69826572574823) (lf 125353654517832)) (node (node (lf 6375612447) (lf 5682263782215928414216) (lf 6375612447) (lf 6375612447)) (lf 1017924579749298371) (lf 3219847) (lf 8053850136))) (node (node (node (lf 1138823) (lf 1035922479141093420) (lf 1138823) (lf 1138823)) (node (lf 101166211170440) (lf 828744804740546580) (lf 101166211170440) (lf 101166211170440)) (lf 12396716465226540187664) (lf 3195211)) (node (node (lf 95118293049477) (lf 1053942375477149750) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817457) (lf 909828291610361904) (lf 16174817457) (lf 16174817457)) (lf 6912794663) (lf 1035913685262712860)) (node (node (lf 10537312389) (lf 1026940568519573594) (lf 10537312389) (lf 10537312389)) (lf 1548461) (lf 1080995317645164718) (lf 119856096542810)) (node (node (lf 14966841503) (lf 7305604282303086018568) (lf 14966841503) (lf 14966841503)) (lf 15503777987) (lf 3195149) (lf 8633886960198017777692))) (node (node (node (lf 2483134469) (lf 1026919677798449204) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 7453250300183650320406) (lf 26941055082509) (lf 26941055082509)) (lf 6376087635) (lf 3391845)) (node (node (lf 1433739) (lf 1035933474257174592) (lf 1433739) (lf 1433739)) (lf 169328347856916) (lf 7584145481) (lf 94567060717612)) (node (node (lf 1261025489527685140) (lf 1080983765792981082) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1581121) (lf 1153054011597390000) (lf 1080989262411497483)) (node (node (lf 105563922071696) (lf 7453250292487068925960) (lf 105563922071696) (lf 105563922071696)) (lf 13893198019) (lf 3408153) (lf 85768350007324))) (node (node (node (lf 188423) (lf 98964100350004) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8191093047033168429088) (lf 3288719399) (lf 3288719399)) (lf 14967070927) (lf 3408249)) (node (node (lf 5435957257) (lf 8855464081656258527296) (lf 5435957257) (lf 5435957257)) (lf 11437512780695877238806) (lf 1071986469458493610) (lf 864791188308672523)) (node (node (lf 15944730714125) (lf 8855491123045232099428) (lf 15944730714125) (lf 15944730714125)) (lf 141300197695649) (lf 2023655) (lf 85770362912792)) (node (node (lf 12148056227) (lf 7674737322161552801800) (lf 12148056227) (lf 12148056227)) (lf 15906414733) (lf 3375405) (lf 85770363469852)))) (node (node (node (node (lf 155659) (lf 1026915279751938092) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 7674611223571009454092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13893198023) (lf 3440961)) (node (node (lf 1269899) (lf 1035927976699035702) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 891813892429758502) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1876069) (lf 131950455947288)) (node (node (lf 12013707411) (lf 125352379449416) (lf 12013707411) (lf 12013707411)) (lf 12684976283) (lf 69826438291503) (lf 131950455947336)) (node (node (lf 4228112407) (lf 7453151213295266594824) (lf 4228112407) (lf 4228112407)) (lf 1459221259681832964) (lf 3350935) (lf 125352782102552))) (node (node (node (lf 1204363) (lf 94566456492076) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 828753600833699860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 16174948497) (lf 3211601)) (node (node (lf 6346382602072256233604) (lf 8486529194683838267446) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 909831590682116158) (lf 3691421747) (lf 3691421747)) (lf 135805726941383) (lf 85769960259595)) (node (node (lf 1237015) (lf 119855223930970) (lf 1237015) (lf 1237015)) (lf 12953559197) (lf 62129856716849) (lf 125353654517856)) (node (node (lf 53330676293661) (lf 7231844327605877866504) (lf 53330676293661) (lf 53330676293661)) (lf 4899528773) (lf 3211535) (lf 8043600157037493141532))) (node (node (node (lf 10000343173) (lf 98964502806580) (lf 10000343173) (lf 10000343173)) (node (lf 1351106279510409228) (lf 936849887629803542) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14899962058) (lf 3391851)) (node (node (lf 1695879) (lf 981890278326222912) (lf 1695879) (lf 1695879)) (lf 103916265447573) (lf 8121000009) (lf 98960878764043)) (node (node (lf 10671595675) (lf 1080989262411497568) (lf 10671595675) (lf 10671595675)) (lf 175926222913568) (lf 811059) (lf 125352782102539)) (node (node (lf 11476967587) (lf 855785093397463048) (lf 11476967587) (lf 11476967587)) (lf 15772246211) (lf 3195163) (lf 1080949679992668188))) (node (node (node (lf 1237127) (lf 8855464075059188760628) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 7453250305681208459296) (lf 4228243499) (lf 4228243499)) (lf 53332689952801) (lf 3539321)) (node (node (lf 9731940489) (lf 105561572966464) (lf 9731940489) (lf 9731940489)) (lf 105015642841239) (lf 15906726117) (lf 1080963973643681803)) (node (node (lf 86322065875085) (lf 125352782266468) (lf 86322065875085) (lf 86322065875085)) (lf 9445602264933595480224) (lf 2105581) (lf 1053941275965161496)) (node (node (lf 11611185285) (lf 6272568601973985820684) (lf 11611185285) (lf 11611185285)) (lf 129755929673868) (lf 3522861) (lf 1026906485001322524)))) (node (node (node (node (lf 548883) (lf 981879283209945132) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 909828289194442764) (lf 12416589991) (lf 12416589991)) (lf 16040845519) (lf 3227973)) (node (node (lf 80999653353768227677749252) (lf 981884780768084022) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686383) (lf 1071957877524906022) (lf 16174686383) (lf 16174686383)) (lf 129757741859012) (lf 810733698323546123)) (node (node (lf 1220629) (lf 126451891093576) (lf 1220629) (lf 1220629)) (lf 12013887643) (lf 132507192090799) (lf 119856096346202)) (node (node (lf 10805829783) (lf 5903633718300100444168) (lf 10805829783) (lf 10805829783)) (lf 1876165) (lf 3383707) (lf 774704902646890524))) (node (node (node (lf 1597587) (lf 8486322028001467220020) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 7453376399873705295892) (lf 11745452195) (lf 11745452195)) (lf 1827015) (lf 3342673)) (node (node (lf 647179) (lf 1035927977907241014) (lf 647179) (lf 647179)) (node (lf 12148170899) (lf 1071964475802632260) (lf 12148170899) (lf 12148170899)) (lf 1071983720075411622) (lf 94567060275244)) (node (node (lf 10671546515) (lf 1026940569861783642) (lf 10671546515) (lf 10671546515)) (lf 1564735) (lf 132507191877809) (lf 128649974775819)) (node (node (lf 87046201075363972919787536) (lf 828752500516749320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 4899528713) (lf 3326223) (lf 819740902141902876))) (node (node (node (lf 11074117765) (lf 8634058110177997701172) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 7305631313796454940698) (lf 97318390243469) (lf 97318390243469)) (lf 794715) (lf 3285391)) (node (node (lf 7600842271574581133446) (lf 8855419045659984740416) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 828761849185206420) (lf 1630363545429098538) (lf 98965375418420)) (node (node (lf 14698127515) (lf 126452293746784) (lf 14698127515) (lf 14698127515)) (lf 141300197744825) (lf 1859763) (lf 1080990363735162982)) (node (node (lf 12013854883) (lf 936849886690279432) (lf 12013854883) (lf 12013854883)) (lf 8634058124478159274122) (lf 3244321) (lf 8486484144393913319452))) (node (node (node (lf 9739988966106397196292) (lf 8855473082258443518004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 891813892027105312) (lf 12819243183) (lf 12819243183)) (lf 7181475939) (lf 3359103)) (node (node (lf 10805715081) (lf 1080983764853276744) (lf 10805715081) (lf 10805715081)) (lf 7010591510958326464662) (lf 1974509) (lf 1026926274868150283)) (node (node (lf 846764701413228692) (lf 126452293894246) (lf 846764701413228692) (lf 846764701413228692)) (lf 5033730115) (lf 69826438225983) (lf 125351037042712)) (node (node (lf 15369281669) (lf 7305604284502109274124) (lf 15369281669) (lf 15369281669)) (lf 6376005711) (lf 3375413) (lf 1035913684658733084)))) (node (node (node (node (lf 1138821) (lf 8855419034664868462636) (lf 1138821) (lf 1138821)) (node (lf 12416589961) (lf 7305793435686459179020) (lf 12416589961) (lf 12416589961)) (lf 62128917192783) (lf 3227975)) (node (node (lf 9731940485) (lf 981884782378696758) (lf 9731940485) (lf 9731940485)) (node (lf 106114751766673) (lf 7453376411968333201450) (lf 106114751766673) (lf 106114751766673)) (lf 129757741613220) (lf 85770967449628)) (node (node (lf 99516339626131) (lf 128651317035080) (lf 99516339626131) (lf 99516339626131)) (lf 103366039781530) (lf 131407411994799) (lf 1035947767908483083)) (node (node (lf 12819095707) (lf 7305586267904576503816) (lf 12819095707) (lf 12819095707)) (lf 12027628456416746422278) (lf 3260681) (lf 8043591149838238384156))) (node (node (node (lf 1409359877) (lf 8486367063997741006900) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 828750302432985110) (lf 1417261) (lf 1417261)) (lf 1630359) (lf 3440993)) (node (node (lf 1302673) (lf 100064014827574) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 7453376426261984362564) (lf 1466531) (lf 1466531)) (lf 7584145509) (lf 94564442800139)) (node (node (lf 18143619768341) (lf 1035947769519194202) (lf 18143619768341) (lf 18143619768341)) (lf 12953575583) (lf 1153054011731837104) (lf 9329115232)) (node (node (lf 88521290514576) (lf 7305658325498614562824) (lf 88521290514576) (lf 88521290514576)) (lf 5436416009) (lf 3211543) (lf 8412580074508629049372))) (node (node (node (lf 13221798021) (lf 1026919677798645812) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 7453277323980437848090) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 69825498701915) (lf 3391859)) (node (node (lf 3288473613) (lf 1035933474257371200) (lf 3288473613) (lf 3288473613)) (lf 30239992635415) (lf 131407411765419) (lf 1053941277911760948)) (node (node (lf 8043492070650799079562) (lf 8456700000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 106115557171377) (lf 8121147495) (lf 126452293746699)) (node (node (lf 8338730055520019054755) (lf 7305793433487435923464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13624713357) (lf 3309863) (lf 1026906483659112476))) (node (node (node (lf 9731907717) (lf 1053941277307781172) (lf 9731907717) (lf 9731907717)) (node (lf 16040452267) (lf 7305793446681575456800) (lf 16040452267) (lf 16040452267)) (lf 15369789635) (lf 3473791)) (node (node (lf 14027071633) (lf 126450683084872) (lf 14027071633) (lf 14027071633)) (lf 9076653869361651826838) (lf 1941677) (lf 9060483144)) (node (node (lf 1302559) (lf 5534653800828964536328) (lf 1302559) (lf 1302559)) (lf 15235326147) (lf 17248952513) (lf 8053653528)) (node (node (lf 1368103) (lf 828753600296828940) (lf 1368103) (lf 1368103)) (lf 7449731147) (lf 3506485) (lf 85770363666460))))) (node (node (node (node (node (lf 286725) (lf 864785692898099244) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 7010528436916257636364) (lf 15503581351) (lf 15503581351)) (lf 14027448519) (lf 3350935)) (node (node (lf 352267) (lf 981884780365283382) (lf 352267) (lf 352267)) (node (lf 35737416622125) (lf 828759099599880230) (lf 35737416622125) (lf 35737416622125)) (lf 15772442819) (lf 9060483096)) (node (node (lf 1812127763) (lf 1035953265466703944) (lf 1812127763) (lf 1812127763)) (lf 12953526453) (lf 62129856897071) (lf 126452897726536)) (node (node (lf 2080595991) (lf 6124985639985762959368) (lf 2080595991) (lf 2080595991)) (lf 1613893) (lf 3260675) (lf 8456503320))) (node (node (node (lf 1204359) (lf 1053936877919010860) (lf 1204359) (lf 1204359)) (node (lf 101166882275464) (lf 7305586274501646270484) (lf 101166882275464) (lf 101166882275464)) (lf 12396716473473078771728) (lf 3244363)) (node (node (lf 10537246853) (lf 1080963973644025910) (lf 10537246853) (lf 10537246853)) (node (lf 16174686353) (lf 1071957878195994672) (lf 16174686353) (lf 16174686353)) (lf 131407143526599) (lf 1035913683047514123)) (node (node (lf 12147990677) (lf 1035947767908532314) (lf 12147990677) (lf 12147990677)) (lf 1548445) (lf 1076488969238724782) (lf 125351037239303)) (node (node (lf 1318945) (lf 7453178234893030866952) (lf 1318945) (lf 1318945)) (lf 15503843527) (lf 3244301) (lf 8855247889082935050268))) (node (node (node (lf 4630618117) (lf 1035926877187407924) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458404) (lf 855785094336987158) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6107586635) (lf 3424613)) (node (node (lf 1695883) (lf 1080969471201968192) (lf 1695883) (lf 1695883)) (lf 1387137825643986964) (lf 8121016393) (lf 819754097288069172)) (node (node (lf 1261025489527668744) (lf 119855224127578) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 35738356162593) (lf 974947) (lf 1080989264223535204)) (node (node (lf 2617548835) (lf 828759097586614280) (lf 2617548835) (lf 2617548835)) (lf 14698537163) (lf 3424537) (lf 1026906483658915868))) (node (node (node (lf 319495) (lf 98964503003188) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 828753601639006240) (lf 4228259887) (lf 4228259887)) (lf 14967070879) (lf 3424633)) (node (node (lf 3288604689) (lf 1026926276613275712) (lf 3288604689) (lf 3288604689)) (lf 105015777091735) (lf 1062978719843958954) (lf 100064618414134)) (node (node (lf 18143888187405) (lf 1053967665184194660) (lf 18143888187405) (lf 18143888187405)) (lf 141300197630113) (lf 16577781943) (lf 981879282806915096)) (node (node (lf 15369281699) (lf 8781541966586139164680) (lf 15369281699) (lf 15369281699)) (lf 129756332376260) (lf 3391789) (lf 8486529180390187106332)))) (node (node (node (node (lf 286731) (lf 1035922479140896812) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 7305703363693911605260) (lf 11879637157) (lf 11879637157)) (lf 14966972619) (lf 3522881)) (node (node (lf 1400971) (lf 1080963973643829302) (lf 1400971) (lf 1400971)) (node (lf 106114751783085) (lf 909828290939273254) (lf 106114751783085) (lf 106114751783085)) (lf 6778560549) (lf 9060679704)) (node (node (lf 10403111059) (lf 125352782102600) (lf 10403111059) (lf 10403111059)) (lf 12819259563) (lf 110621361578709332567638062) (lf 131950724382792)) (node (node (lf 6375596055) (lf 7674512142180183867400) (lf 6375596055) (lf 6375596055)) (lf 1614019) (lf 3449251) (lf 1080990361923141656))) (node (node (node (lf 1335435) (lf 8855464070661142249516) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7305658332095684329492) (lf 11745468587) (lf 11745468587)) (lf 131955422773392) (lf 3244369)) (node (node (lf 139275) (lf 8855464076158700388406) (lf 139275) (lf 139275)) (node (lf 12282405043) (lf 1071961177267748926) (lf 12282405043) (lf 12282405043)) (lf 135805726941351) (lf 810742494416699403)) (node (node (lf 84022336846697872777953286) (lf 8486529214475047567450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685058221) (lf 7583965233) (lf 126452897726560)) (node (node (lf 53330676293657) (lf 7305631303900850290696) (lf 53330676293657) (lf 53330676293657)) (lf 40136939708425) (lf 3244303) (lf 819740900531290140))) (node (node (node (lf 11074084997) (lf 981883681256456244) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 1071957876451164182) (lf 97318390292645) (lf 97318390292645)) (lf 14899962010) (lf 3441003)) (node (node (lf 1433759) (lf 8412697187890150195264) (lf 1433759) (lf 1433759)) (lf 101716973625493) (lf 8121098313) (lf 981883683873701940)) (node (node (lf 120407194837147) (lf 125352379449440) (lf 120407194837147) (lf 120407194837147)) (lf 106115691421881) (lf 1666396739890462770) (lf 125353654730852)) (node (node (lf 12013838499) (lf 882806691161735176) (lf 12013838499) (lf 12013838499)) (lf 15772377291) (lf 3244315) (lf 85769960620060))) (node (node (node (lf 1368199) (lf 1026919679140855860) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 7305703374689027883040) (lf 4228243495) (lf 4228243495)) (lf 6510223393) (lf 3187075)) (node (node (lf 10805715085) (lf 119853210615880) (lf 10805715085) (lf 10805715085)) (lf 100617327796375) (lf 1941739) (lf 100064014286859)) (node (node (lf 88521223348365) (lf 1053968764695822438) (lf 88521223348365) (lf 88521223348365)) (lf 9445602264933327044768) (lf 2105533) (lf 100063611633688)) (node (node (lf 15369347237) (lf 7305586270103599759372) (lf 15369347237) (lf 15369347237)) (lf 129756332327052) (lf 3178801) (lf 1026906485403975708)))) (node (node (node (node (lf 548899) (lf 8412697176895033917484) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 936849886958714892) (lf 12416589989) (lf 12416589989)) (lf 1712209) (lf 3342661)) (node (node (lf 9887580933094851559428) (lf 8412697182392592056374) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953460909) (lf 7305793449980110340134) (lf 12953460909) (lf 12953460909)) (lf 129757741858980) (lf 85770967253020)) (node (node (lf 29139004497941) (lf 126452293746760) (lf 29139004497941) (lf 29139004497941)) (lf 104466222563498) (lf 132507192058063) (lf 1026940570868416602)) (node (node (lf 12819112095) (lf 6124994647185017716744) (lf 12819112095) (lf 12819112095)) (lf 1613957) (lf 3178761) (lf 8412490002516081475612))) (node (node (node (lf 1597603) (lf 8043645206227906461748) (lf 1597603) (lf 1597603)) (node (lf 15772016811) (lf 7674737328758622568468) (lf 15772016811) (lf 15772016811)) (lf 2023647) (lf 3162463)) (node (node (lf 81605370723245044590002182) (lf 1035927978309894198) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499315) (lf 936857586492899398) (lf 1499315) (lf 1499315)) (lf 1108012517094375590) (lf 94562832187403)) (node (node (lf 12282159251) (lf 1026940570264436826) (lf 12282159251) (lf 12282159251)) (lf 69823350956087) (lf 132507057660081) (lf 131950455947360)) (node (node (lf 106113677910173) (lf 7305649318299359805448) (lf 106113677910173) (lf 106113677910173)) (lf 5436416069) (lf 3195157) (lf 864776895194464284))) (node (node (node (lf 13221601413) (lf 8855419039062914973748) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 7453205266386399789082) (lf 130304007577741) (lf 130304007577741)) (lf 745501) (lf 3309935)) (node (node (lf 1187857) (lf 981890279936835648) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 1630361895557480490) (lf 1026919680147488820)) (node (node (lf 10671579283) (lf 128650914381920) (lf 10671579283) (lf 10671579283)) (lf 106115691323553) (lf 16510632114) (lf 126452897874022)) (node (node (lf 15235080355) (lf 1071957875511640072) (lf 15235080355) (lf 15235080355)) (lf 14027415749) (lf 3277089) (lf 8634058096983858167836))) (node (node (node (lf 79791760533807327459983364) (lf 1035926878798266420) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 909828290536620064) (lf 16040468655) (lf 16040468655)) (lf 7181492323) (lf 3383707)) (node (node (lf 11879456905) (lf 119854821228616) (lf 11879456905) (lf 11879456905)) (lf 9076653869361651925158) (lf 16175177901) (lf 1035933476472012864)) (node (node (lf 846764701413228684) (lf 1080992561483350122) (lf 846764701413228684) (lf 846764701413228684)) (lf 5033746499) (lf 1720444884563640414) (lf 126450682888216)) (node (node (lf 99517413499013) (lf 7453178237092054122508) (lf 99517413499013) (lf 99517413499013)) (lf 7449747535) (lf 3391797) (lf 1053928082765594652)))) (node (node (node (node (lf 1204357) (lf 981879284820557868) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 7453376395475658784780) (lf 828759099600830600) (lf 828759099600830600)) (lf 62128917192777) (lf 3260743)) (node (node (lf 95118293082253) (lf 981884782781349942) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607917) (lf 7674737340853250474026) (lf 132504104607917) (lf 132504104607917)) (lf 1892455) (lf 85771235885084)) (node (node (lf 10537312403) (lf 131949449314376) (lf 10537312403) (lf 10537312403)) (lf 104465551409306) (lf 1080995317913796814) (lf 1080983766665396314)) (node (node (lf 14966579355) (lf 7453160220494521352200) (lf 14966579355) (lf 14966579355)) (lf 98531217785703672605851654) (lf 3293449) (lf 810733701276532764))) (node (node (node (lf 2483101701) (lf 8633941016587685855284) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 7305631311597431685142) (lf 26941055131685) (lf 26941055131685)) (lf 14966907031) (lf 3490145)) (node (node (lf 1433745) (lf 981890277923422272) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 7674737355146901635140) (lf 1466515) (lf 1466515)) (lf 8121016421) (lf 1026915279751708683)) (node (node (lf 13745439023113) (lf 1053962167626055770) (lf 13745439023113) (lf 13745439023113)) (lf 12819292335) (lf 1085498367919390896) (lf 9060728928)) (node (node (lf 105563922088092) (lf 7674593206973476683784) (lf 105563922088092) (lf 105563922088092)) (lf 1663051) (lf 3227927) (lf 864776898415689756))) (node (node (node (lf 7231862348606289805445) (lf 1035926877187604532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 909828290133966874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 69825498701855) (lf 3424627)) (node (node (lf 5435957261) (lf 105561170116672) (lf 5435957261) (lf 5435957261)) (lf 34638307581975) (lf 129207851638955) (lf 1053941278180196404)) (node (node (lf 1286173) (lf 8855473108646722584676) (lf 1286173) (lf 1286173)) (lf 106115557105825) (lf 8121147447) (lf 85766739034136)) (node (node (lf 1351717) (lf 7674728314962298044424) (lf 1351717) (lf 1351717)) (lf 15906513093) (lf 3162411) (lf 1035913683048071196))) (node (node (node (lf 79174032212100) (lf 1080962874669400116) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 7674737335355692335136) (lf 12819226791) (lf 12819226791)) (lf 15369789603) (lf 3539327)) (node (node (lf 14027202705) (lf 128649974775880) (lf 14027202705) (lf 14027202705)) (lf 9076653868811560468630) (lf 1957999) (lf 6443040779)) (node (node (lf 2214846491) (lf 6272523563778688778248) (lf 2214846491) (lf 2214846491)) (lf 13624729795) (lf 17248944320) (lf 8456306712)) (node (node (lf 10846928735012479320070) (lf 7305658327697637818380) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6375989319) (lf 3522869) (lf 8043591158634331406380))))))
set_option maxRecDepth 524288 in
private def p19641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7a1c0c3810aad2e3e2dd816f04ae0d7c0df4b8d86620b421afc36706be15ca5c5c40707510d461a883590ae52e2615782d0970f0fd4311435d86ba15ca299c4f50a6615ca5c2c4ef09cd2e0e23d849496fb0d0c1938b7c97030a5c2c64b6780da2d9a29bc5390a6e15ca5bfc34316fb0adc18e4b7b867a03525bcc4f50ae52b8e0d28ae296ef14942918b758902139a5b9c3730739144e28980d48ce710543394ae385062b8a5abc47b09cd2d4e27584e69663129450f4613858617dc305834886ab0d542b9438b8b0e0e2a287c6130a1d2cb60e881fa963f166c03c46778a9e17d2339c2830a4919c6084813a8cdf00cc08882d303f519a62cd80748cc3178c03a45b7807a16dc03a45b989e2097208dc5b902350df61be85568cb7062c311465985060d0a32bc5a7012d0bf62b482f685eb0bd42a982fc8017022400545b380ce16ca32ac0eb16591606034858083ff0fd40ff418984de0622328c3fb1661192e0c08b528c8f020c5ab407980c601e203ac06300e901de0318076829302140a44099810602620a5c08502950e7e034839e812b020c04a43c381120f0a1cec06907390e8e03483a2874301a41d0413380ca04ca098c065026104be032812e878302241e040978106025a04dc0830135172633485c88b8f19a42e346418cd2191a2f3c6730bcd16e633085b88c4719bc58f46118cde188a307c6110c1d17fe30885fe8bdb18442f6463f8c8218fa324c6590ca118ee32c86488a9f19dc2a746358cee192a303c6070c69185e30386168c2718ec32b45d78caa175a2c1c6710b05161e33886128a9f196c2a740198b0e00622c1c58300312c060478b0084f3023c13c482f89f220ba57bc05915ed2dc607e8adc841b01bc106423b811e08ea1d4c071075104ee036813a815b022c056415d811a0572570c05115c12b160378ac496df121c01c45ef807a038c2f785b78b3219c42db811a8bd7092c2fd86590bd52db607185ee96d713f412d4b6989fa0f9a1b7c19903790da61b7856f06d1172e33785ca96cf065406a4ad780a22b5a2d8c27d0a4d08060338200816f16c405b4b658a5e10925b1c29501a92cb61d98b5a8b5702dc59685aa96c316142cb45ad816e18942d64b5f811602441f54b5d8c361896338862485430a8406a4619816e186409843d581220f525acc62b084506260c4808516b12d6e296842480270b7c0094b59820e0b7c59b4b57807602622f1c59b0bc52d5605b85ab0cde165c03c4b5380c605040984b4d88da2d32596c66f0c56109258fc5ab016d16ce2d982008cbb19cc32e854e8b3f018c2cf45f18b3617c22eec0e100f7018c03d459f807e01d20ffc46d0851004e031859f0c7617740ff8013000e2cb22cfc0630b3e170c58f4b21816e2c840da4b5184ee149a30ac6610c292d3e0e6825c95b702dc56d8422969b02dc2148adb95b616aa5a5cb4706992d262cd85a6845b021c11645db8c6a181c2d44255811603c412a85da968f199c306458b8b1618d2333c6690ccd2d1609e82c4962f2c5c1614b4388aa25625a0c5ff0c2219b45644b3d8ab62cf259fc2c3167b17fc308866d0ad52cee1b885bb81de16ea59cc41508d11636076858c85cf01b40d082e70275177e33785de8b3719842cd45ef80ce17ba59bc065016e18640994b358106091404c4b33809a2b822f7c03d00e9169633885a48bc317bc14645db80aa02b22e8c6710bc116d605b80970b5619bc2d1458d8116012c056458b816e16342da45818bb617742c0858b0b2e18842e845af8b5e02da2e8c5d100f11876330861c96630ddc1d14b2f81fa070a58fc075000a04ba314c091080a03522dfc6610b7d18662df86610b5d17ce2c585f28ba300241cf45cd872212522ddc08b02de2c7a2c4c66f0b75161633786188017052c2e685d10b0a16242d68629016e002c1e04b219642174a596c12f00ea2cae2dd866f0b2d2ca633885b695cb02445724b278b161772592c6790c9b19cc32645b38bba02dc2c585b296470a2c2f7c0b70bde2c8633785aa963f014c0564b1d872a1252302c1f315e5164e2c9860483ab07540eb855695ff0cb457f46758ab62c6c2cac5950ce9028605083ee9637156c2bd4b198ad60b1458bc6650bef19cc2fb458f8cce163c30683488b2b1654331856a962b0a141a44b13855e0b4a588c55b0ad52c3e0e88038961b158c2bd4b0b835e0d2a304c6090c0319dc30045f98bf20d2c2c7860c961319d433b85f48cbf0ab416245c98cbe153a2c8c5910b912c1e18c831b057a08ea582c6690bf12c0e019803509152c060ed827d04752bfe0dc80a102ed09e613c823a95fb13bc1e783e695f7158c19b82e0839f073c0e6831c95f30c6418e808f039a09ec11d4af7859604340954af5812210341bf83d495e70c1c578c32905a12bbe192831c95db030406881bc95d701c42b283a88b8319542e04ae986460ac41684ae7818e033401c41d1839e07442ab4ae5881e0f52417c4f509fa20ba03fc06b01fa01fa571c41501a92b8607a8adf80d601fa31bc66f0c6d071605d80c9038106fe0e280bd037d2b76204842e95b719bc3154ad9880e01c41bc83a895af01ac07c807e95ab0ccc2b94ad3865a15ca322c6730c892b4627e8572959f15e4566c663159719dc33a4ac98abe15aa563c56b0a920b0a562c1d304f20832123c289048d) (ReplayFast.packedGroup 6 0xcb4095463d8972108406680bb0b8e18f44f08c53085e316c636c4ff00e201bc25084b50d1606bc5ec86f698a7108425c806b1909278606680bb00d627842178c8493c301ac21885b313be316c16645b3875a2782166c0cd019601bc0358027003600a429a85310ae60b34095833318da15a411181fb0b66125423d85268c7b01ac25c83ad0862273a2e3c4710c7a199c2e381470d1e15ac26385590d1613346294c8b88f2125a3a0c4c7099a1d02643c06b0445321621889df875a277a560cba70b2d28e61378012897312e42108a3900e201b41dd83b5190e10c45608a51086e05042d98c84991314c42b94a39897210841da83bb1472321e06680bb00e210c455f8a7d16bb10bc62d8a3294730eec038806d086229440a0868f098e1a2a51ac57d188528ce6408c5d178112e61da84b8945f17dc16449eb86ee0fe406680c9093e11a42218b5d074512e621080cd017601c40368a37144e10bc62d83bb14660f5c1f08a3513d600ec06c84b9147214c42b98a2f0b6a31ec62e8a2b028232163478c83899a1a22517c4c1098e0e543a445b58eae13341ca874089730224038806d144e01bc517806109fe09c425183fd096a2f6464086f7145606b40c085b4896b12e42a884b49903032405d81c2949329240a08a7295630eec1da8ab098ff14dc1134421876201ac038842114ab0ef44e8411b82ce046a4fac9f514aa05944fd49f582ce05844fa4421877a108263ec07100da28fc09f8a2a98f715942d94c798ab615da63bc3cf09c111be2258468884301c41d8806b00de26f4036899d0832108406480bb08de26bc0de81c306a627640c682df04de06244d2816b02d2260c4c5808302062cda63ac4fd01560fba639c1c70b012d765ae83c098e30b34193812a98df0ddc1e04c6d859a0cb41844c6b8afa13d4621411b8236025a1cfc07100d60ec44e84007802e001c1cf4c6980e201b403583b1133928a6036806b1451319e15882d28b0b165c2c2839c97472e8c04b4613855a184a33bc6770585319619a82fe94532894514898900da01ac631c13d133128a60368a2500d626aa512ca290282050c5124a29945204fc51e4c61827e293262fcc5b0ae5317606480bb03860cb40de4c5b819a02ec27a842e8cff0d24307867e98b3006c01484f909fa07ea5f3c33317cd315e2fb82c498ab1bf434181af0de1314e2d9868898a30c8c2b945b380e201bc2cec479096d00262ce861f07660e7400480768b0309942d942018b020802627c23b056e31361928318963f108c58f862e8097012c0768ade8827104c1d44c4b81a203040e14c49818202fc2934c478e3a02b2622c0ef02d602b22a1c3830aad14fe29f856d0a852e761e38b9c97d30c845f44c43864215ca620c5690aad30fe0cb8bfe987b134c592857698770f3c1f64c3988f2125261bc2b502420b5a61ac33309fa02ac12e4c33866e0d2a5bac091011e2dd2618c9b915160ebc5464c2f8e7a307c22a8724985b02440468450985713cc2b944e989ce13a42758524985318ec2fd4c238656022c047829f1845309e156811705893096045808d02f12d065a082c4984713dc12e45938abe308a171c59305c5308e171856b0b27164c3364c21885e0faa60fc091011a114a60ec08b011a05da60dc1d903b6155a60cc56f057a305e2ab81db0639305622783d4982715842bc4c1181f6303e0cb80d4981b03ec0cc80d4958f0d2c305860d0bee199c5634c0b809e2b7a604c4cd0992244a603c4c3098e12fc4854c0588ea12425a3cb4715912e7e5cf839c96c30fcc1d98b610741300e22483c08237046c2d34c0189f212525ffc08f04f603525fec4ef09c5186603286188bc7178c1164bfb84822fe60e4822c97ef017401c4bf589062fce2b3855697e3028c12e4743881a1d0a5f7c2af06620b4a5f6c4d5066a08ac18b4beb960a18325f4c339056e0c5a5f3c0ab02f51d66281857885430a843ac4be584f60d0a3aec4eb0ae51d0e1bf83a88e63153424846db89e61512150c75d05421a9e3328b1085430a843a1864d0db61a9c398471d864e15ca353c45508b21c745e786a697c705542294be185620c72150c2a117b92f7e055815502f12f761ca843297b715a42204bd98afa0a9429e4bd7865207cc16c4bd5865215ca16ac2af05a9179631a85e4979f05543a8c3cf08a50a8615087510d4d2f1e1ca849a8ea3116439846db975a1d42150c1270db60a8438e81150112021c5e386650bee1934162854d02aa135c5e7845297a708cc5774bd188f613825e7c3cf0ea12f361e7844c979705542274bc988fe00e25e3cb110eb92f162be82a506e12f0e332856a978315f42b94bbb97760b125dfc12508652ef623f847d00712eee2a4856a85431154398429185220a825a3cb4706952ee609382d684930a241244bb7864a15ca5dac33506952ece11984e2976308cc18b4baf839a08ea5d6c089010e18825d5c6670c9d2ea614b836a964f199c2b5462188ea135a007c0670c42187459385af001e08025d3c08907fa188a5d2c08b01de03525d1c5a50c350e7e1cf8b6196c201e25d0c04101c60eec03c4b9f96c201da5cec46508992e6e27e83ec9733155c0e8803908fa07ea5cbc18d05be04ba5abc4ed16ad2e560ca835703852e4e055817696df12245b744ad894e12b42ab4b918916155a12bc5bb04ae)) (q (ReplayFast.packedGroup 6 0x6c514806b002601b40c4899907660584630418980d6006c007813f022a28a40b0818880c30ec4009401b80d6006c0308189873e2752030c06b0036004c2e3800f00d601b400d8999020601bc4dc8013019a02ec1f0898100860f5c4e983f906ee10bc03085bd172e06244e6818713460c2c63f4061810601bc03589b90196018401486250b4a160c2c083c3038e270426889b5047608f4127809901ba271a0c4c01b00d6003c03689990193040c098401b876a004a00cc35b1885004e038801900362ac400c800f00da01c400d8a4b027e004c01e80cd01760ef455b83df085e0f8450980d900ea16642d2809702be28d40e2401b801e006400981610192006c09f818906a632020c4c01b00e201bc1de8a9915562aec13280e313c1006e038806d0035058606680bb16b903261b08c80802700640078071002629d40648a6f02c201c401e89fb01b2062432b807113f6036408a8c7d04e1062603889fb01b201b451f806f14d2045463e803d13ea062453d818d14710626038831314d60624121821714c50626037807114d2072413580d90cc208b2064c00f00e201b40098a3f020601bc5348115003231f45b682650b2e177c2c48b9714f603240c489fb13ea0c4c5fd8a6a83130064009816180e20ef41dd8a7f07c229f2064c07100da28fc081811518fa01bc2f78a6880370ef4529401384b2004c0648019001e01b40388a530206050c07085b68027032400c800f0286038405d807100de01b400d815f02ce058412c8a9914a628845308181015a08f4009825504a22a0c54f859f038e09ac2f1401380da01c4529806f15322aac0c48b6d0026165c55d85df06262fe454f4259877a00620c4c07104ca09bc1358aa906262a6a08dc4210d39032606481810032003c03680710286038401e83bb14a201d41f0859913de169408c40c98032003c06680bb18b610bc064811b03120962138c03d0cd109660a180e1007a01c403085730a6e14c41dd80750b2e16642d28119141e288c50e826507ae2e9c50f4189819a02ec2178c5b07c20f640a180e1007a01c403085730a62062413883bb157a2b0403a411b803201c4007806f023627fc1f083bb152d046e036807100de290c081814301c200f408d40c981920064007814301c200f4038806d00ea165c2cc85890b4a04644f781030c9503262b780cd017610bc62d801b0192096462340c98ade02ec00d80c90536311a0c4c3bb158503260378c86803301ac038806d133a003c4e880c9135e0604081813d026216fc2ea85c30be617042de801913ca03a421081b102be059c4c180e900d601c4036899d0302040c09e81310b8617cc2e0806f137a02ec030801b015a08f414689c30312094420f841b13961a0413280b6851b01ac038806d133a0604081813d026216f42e8806f137a09ac5fc401980d601c44d780cd0176316c217852900320a34021804913060f844ee428d8b4a01ac038806d133a040c03789bd00c204644c183e113ba0f640c489e313860dd42c041898176006c056823d00de01c403589bd04a2272c13280e7051904660b3818880332ca42d2806b00e201b44ce89af027a040c03789bd022a032c030801b0052057c5f3841913060f841ec89dd13c601241ba81190b02022400c82c11386071c11d89b7170607ea2c0c0870392160a20cc0430313036c04b40c980e201ac036899d0206320462e83650192317c4f240c9990201ac038806d133a0d4c4ec818d00de26f41b089cb04ca0b7c06480eb08322cdc0c48083134a05ac4c144198832106c39b853589ea28ca166c4f5092d032606480bb0379009e2b482fe802f0f5c219400f819a02ec038806b059a009c3288689085e316c4c3800f131601ac0388a33135e01bc4de8017132214c44f384a300e201bc25a853d0e5e1a2c2be86f6802f14e44c8400f98b6033405d842f00e201bc036806b07fe0eb44dd899b1466063c25289ad001e272429a84b50b6631b4397400f894a0994073800f0746004400b8580930f1944013807100d6261a344c0270ca201c4035868913ba0edc4f249878b8e27424c2c07100de159425b46898762277a342c3ad133519461dd83b5004e01c432883bd157d19460388027076a01b452880cd017610bc62d8651028228cc53e46518d1e131c26784cd0d161a34344858b89e630e2013c431144e0b3434283b5004d0d761b1835c804f01ac1ff80cd019202ec0378061004e263c4c383df07ae0f84217898d06ee1294328861b0c4a0f042218449130a1a1c0ae8a3302f5109e2c58426944f0ec4342c07100d61a142188a37077a262a348c07100da154422046878192009c193815c8d0b0f7c166845b019a02ec21783d708621134038806d144e01ac4c58a3314560504342868708ba1a42629c553088127860c68012932331c42b9474182aa0adc18c45c7875a273a25cc6650bee197a166c2cd0e72131c266872f18f61ca2166c06b084212e4166898f0b8e264231ec61f0c3a17042d7800d0261171e0358bdd08660f5c4c6806b00de261c038898b13d612943a08756859b12e421080cd017601c4037806b0c7a171c4f289d1085e316c21889e118a60b3425a868b0def06bc37b4c71804e006c6384c5380d601c406680bb13ca10bc62d843100de01c403589bd059a128c4f349e1804e006c2be857317aa) (ReplayFast.packedGroup 6 0x13344214a39840a12140ee4995870e01823d4c86508b21ea24c9c44f135e2f2c1e383cb09ee0c940ac8091132a11642de8992932b0f1c1e584f7064a056404886fd132716d4148899513360af44c98316946f0adc19f8316946725744de89528a170cdc1568ac90e16164c33286630cda06042fb864d0c02183c4e084d315f60d2428580e718e528be19b8ac90e16198c2358acb161928ae2b3822c944f0174511c0590865288628489bd164a304a2f9c5f30475287e22e89f4943b13cc202869707a926fe2798af508f226fc24a841107220f52179c2f31379284e2698b2518f1184e19b8612878b024406980d1078a00e41a182bf062d27d64de8b2513e9283e4ab89ff88aa24fa4dac4f3136927ee2a984b08faf11543eb45f388fe17ca398c731058527d628485610aed27be156865d178526de10489b68b930cd42e482ab062d27ae14d8c3493d306b434349b58d2e26d41ea49e384760c5a4cfc2b7063a267c0ae49a182ba268418d4987854e15122ffc5f70c9a261c162424d8c1e17b42ff834d13c609324f3c49d092e0e645e449e5866a2c524f1c16705912786152836a93bf30a416449dd96a215124edc2b70ace0bea4ecc1e1132f265c56449d3855a2cfa4e8c0f10a7d272e0e48360939307241828360938f0a9c5b149c383c2270615682c2937f322c25a820f0a7d26f623b850909a526ee19082b706720c624dbc56706c126d620284110a75264e4c9853e93630ab44d84687866e1a1a4d9c383091526c60ef82c2935f056c22749ad8aca12c24d4c2b717e9264e04884110506264a4d2c1ef04b5268e12a849c934305745bf499f856e0d0418b46fd801e1bf24cdc32513352676148899503d2096a4cdc3d90a6e09724cbc2ad162d26561488039015209724c9c29117e203524c8c405085d263e0d681a90f0517be19585ee8cd319a42b549878a9a135a328c0ab046202440158987064a08bc57a861f18ea101421680d5029a19440bb461f81220dec218803902a205e2099c231130e08bc30f8132931b132426688489317132426687cc930f008c1cb80a913030f5420283ee826700ac57a89810265260e011839701520f5421583ee826704ac099498195ea00d415f865507aa31344bec0d1068504ce048843306f600e415f81130caa04cc626491583521c2a489c23101220e54219810b00720e0c24a49118992132c48d4757872e2efa3a9c00f0e211bc600786f08e170cdc5a34647801e1c2a2dac15b04620c942da803901460e5c1f7843301fe191a39bc0d307a91b2e15682c6805700ac3654735969615aa397c29b04c11bde34288648da3158c19b85788d9703341ea46bd98ea1014352c4950d3b0e0c1ea469787060dec24a45e58c920cd42f2468f85f21a2e0cd810f02b91a2607e842e8d0f17e432f468588aa21622e1c2970b851a063278b05059119be2818509122519a651786648cc300e415f85568caf11544294655826e2f6a328c651085a0fba328c22f01aa30fc0ca8c53189916ae07585aa8c8f0164130461f86562f022f9c1cd093517be14b826084d709ac48c44b989722b222f2c67d0af107e61cc81f90935178e26389488bbf003c36545d183de12722e5c7cf09921f322e3c29706d1170e0f782608b7b003c34b45b784fa14f22dac22f02b203522d9c27d0a4516560728b1e8b070424337400981ca00222c0c0e516c114d61fb8654817713c405d452181f62e5228fc045166912f625f8c0888df037c04b442184ea304220fc32717bd07fe07481fe83970fc40e541c5833e071200dc0f100350466021811888370cdc5864419860e2f5a1efc0d90c8d0c2e158830a87b713b45e843c189b62c021b2c3c10106021c35e872b06ca1cd21e0c6bd03c21caa10ec21d0a7d0e7e0f0824a86cb092c2f28bac86c30adc17b435388aa1b42185c323062d0bce5d5856a85df155425b420188f613b424b4007800e0802146c415034a11a213cc4cb098a133c4b0427184d6245c280891c84d71414281891084b31df42618776849f12f426584c91229090e4868c07120d08b62ab837d03a7121401c41cb86ea0f020e4c1d304f10716207846e82ff13bc24383cd09c10586048806d05e60bbc0ea8557070600e2099c1a10685046e0e5820c8207147c0698520817708cc12d401b84a2004e02b80ac801f01b4035801b0026003c1da899502c205fa007c013076a003c00d806d00d604cc4be8167034e040c0098115019a02ec0bd811b1342316c217806b00da01bc4cb80710ae614c425a84a50d4904ce035801b00da004c099817f98d22682099c06b00da0f84342410380260eb462e806d00d6006c009800f076a26544cd810313420f841eb897d133e010c0b383f906ee04642d185cb0c220f042218687132604140bf8148820731a400dc01b001e018608a84328037018400d8013001e01bc035822d039204fc0818133135212942da413380de01ac0b089bf094a1d5c26785350ea5040e09f810300e201bc035849f096a071412183df07b626cc4f483f906ee01bc03589bf19020d4c1d189db0c3e063416f85c10265071606680bb00d607144d98531085d090e09f857300e201b40358565088231744d983d713d626c2116c00f022a04f43478bdd1905072634783951905071e2ca8576838b0d9464041898896057200dc00f022a))) (q (q (ReplayFast.packedGroup 6 0xac3ab84bf0f3a0e0c1ee854687071d5c19384f500562bd404883bf07de10cc08f816d00720e0c3d484ff0a32134c2f28b068f5327ec39b479f95ea101429883d5070612fc4d6879d907a217c51788348f33216c22a88668ec70c9c27a802b056e1a5c39b81510ec51e56053839707dd1d8e048875700720dec1f7816d08651cde18e831904f608ea34bc40507aa0e0c62045c9864e31ac27a802b072a287434b85f30b920fbc1ea82b7014e0f1235ec85108aa21722e4c32709ea0e5450e86970be60fbc1ea831d014e0544573458f825a005c179c2f30f3e115c42742f388aa11643ce412d98d604b2105c8a108aa225a0b0c55b03c219a2096c12d002e1d8c1058161015613d44c1802b0b1e11542e4855b05e5163e05584f5130600ac2c785c98b921a9e2a3823113d5163e2ad858e82c305842ff8455099a22fa2ffc4cd118105860158af50d4e12fc35e845502c20e5c1bd83dd0a8e0f54266841114d223ca0b0caf5077e115439b855b09ea1c743ab85ff086608ac08a811f0f5228bc33483ef03c214c425a88010aca05842204737897e133447946bd897e00ac57a86bd072e0dec1ee854707aa13342088a6911f91af635384f5091a0d941df84bf0ab611d42ff8433045604543d4850b0cd20fbc0f08405104a200c4d483d48d4f29ac22a861e85e72bd42ae855f127a0bcc44f461f899a23e22c7caf50aba157c4aa88ab05e70adc4d4865518821d5c1ea848515cd082e1058455099a1f0a105c4cd0f8904b63b18017025a082c25d82f3119e115446d44bb8f7211543dd420b89ea04b44c183250056082c05582f30976115449b855b0b92151c11882bd186a0c5c2b58285066a163a25dc2f3015613d44c18325005602444a8855b0b920dec2a383d50462034c06884ba8b9313d41df8c75133608ac2ff42f389ea0e5435e420b877e082c22a87d30fb628744df855b05e61f52105c3bf0fba1f9450e89bf0ab60bcc3ef412d877e1e54193812d0416115446788d9143a26fc2ad82f311a1082e27a83bf11b623844668395143a26fc2f9855b11ba11dc4de89f51442193c22285c8825b00ac57a83bf025a115430f8395072e0dec1ee893707aa151c2ad84110ad628bc33288970c9a26f449784850ace082a30fc45509ea0efc30f822b0be624dc2ad85ff886604542b585ff0cc917ce34b87370be5187e22a861f0ab6115427a87a907de28bc2028a1d07aa225c1c18687856e310230fc4f5126e28744df83ef127a15743d4412d825a0dec1ee83d501a203041938431038605ea25dc24d0d0d082e10584ba8a8f0c9c30f424d80660af411683170ace0d0a096c3bf049a08ac219812d022a25442ff86a6849b1e6412685470a9a1efe2b584330cca1ed608a8c568f3313d41f787990ab61ea61938433022a05b42b5831d0cca0aac62b479992a204b62198115025909361df8405143a0f541b289510d0e127c4d4824c8f2b1a043e984550fb91d8e3b180170f291e5e19a831a8f2b115c22c84cd11dd1d8e00b87628f0b155418b4763877e115c22c892d124a156c1ca858b05e6249a343c949098e23ea340c4f5136a0e5450e86970ade0fbc1ea80d3018203442f980ad003e268200bcc6b002d05165828641058e26542484017828a2f2c3d48145002e0e54219811517960efc340858b08b21fcc27987fd137a193c58287848d030e5421981150b160efc343868114651a1e2798762828b005c3438395086604542c58bcb025a11643ca86650ad6156c0a2412d8b161e54332856b0ab604b23cac4f30bee1e16164876383be1272355c6fd08b216f2343c3950b162f2c11f84590f36131c3d145c588fe079c24b44d789e6056419285b5133908fe42f84c7108505162ae87f4825b15744aa40179796264c00b87a909ae04b45e583bf0f32078423a814509a608fc3274145979602443fe8bcb0a121fcc3f1879903c21aac3df89af14c6182c0df87630aca06bc1a58c330aea1ed453282b7144e2e62096c993002e2f2c3d484d708b220ac46f81e108ea0efc11f864f09a611644ae850912a6078422c8a630b8a182c3c28565022e06a40a28687069604b44548335056e294a26bcbcb069b1fb422c894e847f2c143208a60802f2f2c00b823f0f7a13343db423f932629445e58017047e0d34332856b099a156c3e8434d94c607842668794847f2f2c3ee8bcb047e15ac2ad87ee847f2f2c3cb85bd079626bc04883bf0cca19b42fb864d0c1e29bc11f84730a9a11dc16287e7022a10cc3f78397145e00e43d882bd17e508fe26b823f069a06bc3b04a6f8c9a17dc4d78bcb01220efc16489c1058604543d882ab08660e5c3f789bd14561f9a00bc459002e29f446d401788b2264c5288a6f002d29f64c98a6f14a129ee2b2855694df208c0f08a630cca15ac2ad8a6b899a2412411c4cd1015005e4c9801714a1093628588a0802f11641b28823002e09342a3854d0ad619942fb82c5022e1e0a126c8fb077e131c4a489510ab6142c2b588a10cca19b415b85670412193430784d309ae13fc11f84b5069210f46324017802e151c2a68b3e802f11641df89510ab615ac332866d0bee193412682c909a60a1408a84ff002e14fa534c2050969277e4ef8c0494c719142fb8a61980a26541644a5384120bfa528ca5117961e6c26687a094a31164521c85d147f) (ReplayFast.packedGroup 6 0x15ec3dc83270fd21e442a485691252055442c881f127e1c8446b878103c206bc0a3811508660e1c6028643159618d423b893b0eae28aa0a3c9df059217f42c88147077623da41ec1450cf5194602e84328a931e442bd854902aa216440f88d70f0217b40f081af107915261938319063a23bc3f08929066a08ac32881150aca2f2c49d8859127e14242a44791864e1e442b488bd12511e463c888bd0fc119f6156867c8f2315ec4408327022a1e4445ec155128d1e4618c833511da22f44a587909227119c477457b864e049c169830708aa27244f3855b064e049c16b8af902aa05340ef82d30f7215ac332864503ca07c4181891308660e1c1be8c050aca15ea4f3c45513920c9c09382d306060c9c09382d715f2055444f855f1282272e19381270ad6199432282d703be30141c3843293931154193812705ae2be40aa87b90fd21c844dfc9b5137b0e3c21949b583ca07c401c48b19162259c5e5845b0aee26744b44029864e055418e81db06320cf45e5846515fe00a24d6c4f507dd268e2418a7a9343140c2bb8b2509a926762be899c8bb7176c21146118c22168a4cfc55f13dd267627a871c9273055449c84530eae259232bc2b70cae0d8233bc2ad0ced1ee619380330f71266e41988670aee218a4cac2bf0e6d264e3228983870e1242455c151011a0ac4093822d08651e5e20d8b09138119f60f088aa8c930c9c0ba8797019e065c58345498a9211d426a45498c9e1924582867d0a920b124a5c2ad1295260622a885492cb0f2c3cc495588aa24ca4a5cb0b17d60b1249cc3271253305c39b492782aa1f8248ccacf0ad5244e19382b10fd200e43f180cb06860c2a47fc05702f123be18e8be5063123762b683708aef140c2b1857691b30d0c58348d3840a12da468c47909312306279849c9177014411148b783ea1272455c5eb058515262a48578907b0d2c30585f71382227422a88a88ca3030c328440988120f1c1f348258116024405c80c718411fe600786828feb023401287d68fdb1e6418b40298052077411a80d48fc71f8c3dd47e9811a00bc39b40a181fa02823ecc55b0abe157445b4697872a1a5a352c1af0e151a5e19387d91796055421b86970d491f8e065823a8fc30c9c3cb8319032e05d23efc4cf108d1f6619384f90866125424e855508fa2be40b687628faf0c6418d808f0f311f56046808f06351f2e05c80c3038630723ddc3270f3200e43dcc1510e6d1ea622a881e8f330af415f80388f2f05d40bc80ef03851d8e4c083ec8e630a241a4427384e608ea37bc7530d4f0f2c01c46a58e6e15546004697857a11fc2ab447788ee14245f68c128d03159c1048479096519fe33f85788ca3033c0d28b068c8f08ac3cb45f389f20e5424e45e589f20e5461c45c986722fa42b489c882c32fa419c89ca826704cc26484cf121104ce4b284cd123100ae2ad855f1175005e0b080170266058401580170c8e058401580170bc900ae01580ab09ea05842f9402b8056005c0b085c90bca191e22c87d68bcb24a422b87e08b9317245a189408b93283c2ad83c508aa24c422a8c6b11a628bc44c82b70ec61e7c2bdc4bf12710f16413894b03c215ec2b581150cca10cc32285f7070e1cc2099c85508aa2182015c4f502c228741ca83ef18d600ac2e48325130631d44d181330866096c2f281e9078a1a922e4c39509ea31ac34085470b9116d622c886089af13dc5db416182c2005c5e5844f078e0f2c4d7809109ae1a5c4ab894b099a23fa26bc64709ea0e5426b858b08660fbc02980ad017e03c4293853e8af7255c334886082c30f5c00b8bcb089e02441e589af0af619441eb8433022a191c04883c707b20f2c27a812b144e16d40b0869788b21fa43fb84cd0f9505864ab88611296058441345b5864a16d412f46518ff211644ac457b88662f2c32384f5135e04ac51389e6825b05b45be4017825a005c37b87990af602ac27a80170be7260c01585f30d4e31d22f9c4f50ca115ee3cc812d002e15ea2f6c89d11ae0cdc4a3457b98d617b42f9879d08ea1a5c22a88df10562574454833703c20ab42b18145138219ec2fa857b088a153a34bc89d103e24ac46b8947055a158c0f08337028a183433d8c3308d615ea2f9ca1d0b920af42f945ed89ea0efc15b87630d2e00dc1ea80d30be61e7c3d48327077e17b41c387b9066a0c5c11586210c9e190460281e1103e115441547b98f7211544ae8a2112a517b61938091077e10cc1f7809302da0c74583822b066a188432985ed0f7211541cf882a8f7324ec51089468f5324d44b6894f143e25823cfc567090a155a2f9c32709ea0e542f9843307de05b418e479d926a11544a74799825a005c126458f80a60e0e07880ac849b093449584570fc5093622a84590fb104ce27a89830056244c099412d98d6005c1c18033006e0f5406980d1025a0c9411889eb134104b600b8383025a09342c7465783920c5a126c327006e0f54208842b01a2034c0108c6b09ea00ac57a80910f321af43ce84bf0cae09340e484b48f3b1c741f78327006e0f5406880d3012210cc0b684bf160e30641a185670caf195c42f479989ea17122a3c47f09290e0e00b84f500560e0c4c1858f0156151c1f786518ca2266a2f2c2b7133e042c18e4383825a005c2c785c90d7a1e6463584f50e3a1d8c3cf855b08ea)) (q (ReplayFast.packedGroup 6 0xccc04f829d04b911de2b284b2878b1d5c0aa83c4888f003c35a4445817e02f41a143c5983e2594229421f83be087a1b2cadf04450b4643f84cb10950b1e23a84d28417089c6058220828f13044b84145860e2f12065c9b505a100ae19b83488053051434b80290e521cb44a7802b05560ac415b885d058e2282015c1450d2e00a44a787290e5a1ee43ab88fb098e18d44a44029828a1a5c065845512621a5c0a280cb12ce0c9c0aa84530c82049c435802b0052187a065c45501960adc15882ab028e051434b83c50d7a0d9410542c78eae157c16343c585620adc155832702aa307c2298641022a04941e2855b16321b5c4b243c590e22d0445940cb828a1a5c065802908aa31ac4998147099e23c2065c147028a1a5c22280cb078911160a381450d2e0c9c3f484550c3e233c49b87170eae156c517856b112e1994331864d159611dc440892e878b0adc15882ab0d7a082c22a83658eae157c38d8717058f1e641c787be828f1a5c0a2814710de0b1c1b282ab056e1e740a2869712da0c9c0aa88b108a619e43da864086cb0b1c0a2869700521e72163c697028a1e7434b81450e921d2c321861e828f051434b82b1064e049c16b8af902aa1e720a2c3c505620adc0a3814510c2255c41389d9114905161638145028e0f1415b8697088a0d942a484c918d620a21b2c47506ca15344018815105a201c4cf8337088e28842854445858e05140a383c5056e0aac19381551796114c22d83bf0c421642163c14508ea051c1e282b705620aac41988670abe0b1c42784910ad61994331865d15961114635899a892320cc2af88390ad60cdc33286630cba2b2c2228b1a858f051c1e282b1028a0adc419855f10ce0c9c0aa8bcb08a6116c1df8684828b051c1e282b110ca20ac155847503c2051433d82b711521ce439e82bf057a25742b185fb12561d5c01c838f0866045416385f50922153c46f8445083517ee0a383c5056e22a4155847505622194415895d0ac607840a2864f0e721cf419381551796114c22d83bf0c8230f451984ff0c911646401882d0abe1a120a3c147078a0adc2c885fb0056115444c89d9103500ae15b82ab064e05542298641022a00ac58c45fb828e17ec4ff4591828e0f141588981078a0ac40a386dd0dbe0afc15e832702aa114c32081250d4d051e1e282b7028e164432386c50cee115435c46c5878a0ac42c8864708aa31ac42b84cb1081191e0a383c5056e0afc15e82ab064e05542298641024a191c0aa8453077e2f2c22d83270c421b3c60f86c50d4d188623a81e1028a265c327867b0c4208ac18d84cd066a2c6c4494647864e2f2c0aa84530c8204941df845b183e11d415882bf057a1b8c50989f50c8e13fc56482b705621b1c32488348dc7307c37186a68d9f156c342c56b0c8f1994331864d159618843238b1a8b23051c1e282b70556032c34284550b2207844ec82c3167a227a35cc4cd10111a1615b82b108aa20dc3c8885a8cef11543b34591900220145178820828f17ec0a384550b21192615f82bd0aaa154c09280390c770e9425845fb878a0afc15e832702aa114c3208125183e1bda0a3c3c50556032c324814703c21ea20a3c2c30bf618ec60283870866045422a88d70f0206bc0a34649878a032c158868481970c9c3e582b7057e0af45e5815508a6119c32488d9024a032c35346438aa624e2320c43307ba05e22a6c9d9099a22222a4c9d9099231ac453449183c224ac23a82ad0cee20f42228c6b0aee256a1e2c4910582152434b854d12ae0f142ad89588a9b15342a488230a9a12442a489d9097e133444483270fd21d5c37e888111f9153624885491056078439c87b9064e1fa42a6864f0cf61d5c4ae847712a618d62b2855703a7120c0e9457b890a234a248c5490f720c9c3f4849110c20c9c09382d70e6626fa248c57b0a9228fc248461f864e055449485690c8115ee248857b0ab6272a2e4c155063115ee2a488670a921ee419387e9024e0b5c39f89be892315244328327024e0b5c57c854912ba255c193812705ae077c23a873908660e1c02e84910c862b2c31a847712a61594455454988aa15ec30f80290a921ae440d894103c2156c4e985c911311ae630f85c90af6187c01483270a921fa4367876710021ae456486650cc6193456584770f3e2062367c767104115ee30f85c90af6187c0148855064e216c36785490fd220c456486650cc61934565847710a61e7e2b28557090a120c3ab87ba8caf0c1419c86568ed30c14390476793b21324635889a8e4315f44f0467788ea19da30fc5490af60c9c3f487210ad224a40aa87690c3e156c3f1881b100a1d9c2b586650cc619b43268acb0c1e1d5c23b8b0b0f3e20623f1c55b188211cc0f086690ad6045433289930865187e19387210ad224a40aa861f0a911da61938569125205543f4883710aa1da40d7885b0ab615ac3ab86650cc619b43268acb0c1e11dc1a588530f3f0cd45fa879f0fc60c5a440cbf50f3e1eea390c5490e42220432088bd099a276444348bd900a28bc40048818e4215242bd8641106e1e4651788308e4315243908641104219044ec889e8e4315ec42d8641864e2f2c0aa89128a9b190458282c9058604542a685fd930610ca2a4c4550a9200a42c8c99d1286132c47b4029864e1fa40aa8af90e6e0c740e480288a93) (q (ReplayFast.packedGroup 6 0x7ac453437b86f60f52510c035004604aa1b5c56d0ae20daa3a4c1930e91287e14f836a943b121c620487390e6130c43c474b855a1d2a509c331177105ce1998151063a094c0b94a0f89e208cc27349ff8f720e3c4fdc039091208e44f8c3cf170907de0fb812905ad27be4de803893d713bc27e802893cf15b44f0c3e713bf0fb407980ac93bb15542a882f6939713ec0f78c8a8c470fd40c8862293930a0c60744bd81d22e1a180c3290601090e12184bd049e247a433c1030a4a1044273459f8562219a097c12f1656167a49fc5a1117b181c5b2446388da118a24fc49f074122ce31784228e1301041dc870890ab0ecc38444af88f6126a254c4a9095d1cfe0c2873e873b18f41ce475587562dca3a3c0e510510fc61f88375078516ae29685aa8e7f0fd45a6471b8306099c311471586fa2fda01fc03f0e13039403c470189ee0a6c49f46f98876155a08dc11b04511b5656488b28d3f0c9434f46d39492273a354c9cb04bd1a8e28888548c33186431e801507391a7e577819d062d1a6e2348c1f01a91a6607c8780823b082411340258e121a64012808b006200740178c1f0d521a8c08e869b08aa1a7a351c6d308aa1b5234cc6990d46307c37c46a388aa1c0234cc69905821c24617808b005a007404684cd0d46307c09588bd0e7e1c6a351c08b011a05cc4e486a309e61cfa354c45908ae1c5234cc709185e1aa426787470d32022c04687548d331a644e4c45708b2307c38a4755917a1cfe1ca873e8e1f077c64546a98e12307c38f808b011a115c35488bd02e610c439f4709985e272438489dd0e1e131c2f2875493bb27243a3c709185e1d1c266870e8e1330bc26484cf09861c142f287088b8713ec2e149c9818602e40e1899d037913a6611808f139200a42aa86c509d1272e00e802f1395274e19881271849272e14d81fa93930c8435c49bf89e22dd24cdcb7709c9264e09f8a3093130adc35c498389f2322a177c55305dd1c6e39684550e3525b62be8bd489d3031c0628091011e13a24b2c32b175124b6190831a919b023c046832317c117f63a18b8b07d5152e2a585fc84a30c941288275063a067406a47db8fb6116449644bb8976116422b88cc92b30c944a782310fd9253e01c815b0fad252e1c783cb1735221e0aa83c5110e006418c4941811e02445ab469d872a31d43f4840512821a7446c4941872a31d40558325179605540bb8199165e20cc5b8493f865e07ac12d49398506138a498c0f51815037e06f8ba3104d1e7e072879e9233146429e49138ace0bfa470c10d0071237e1188aee91b307bc469c4fb092d1d2607a81bc8d2f10543a4419f833e1a5a0d9c46d036502de03180e304c602da45ec57102ed22de22e8c7889ab140c26a46c589021b12415c3f7105522c627c849c9157042c22748a786062e222bdc5650af612dc01c48a581b201e244cc0330255041e083813091270434095414b820e052a443c32d02ed17662ec860708451f061338b20800f12940034787807601da3b8c087010a27c23b2c0f5038506ae3b288e10ee206ac3e047658eca1f940d487868ecb06bc0d68764910313cc5ec482389da208a172c06500ce0b92064c5bf019121de140811a90df01740fd486786460b5a25bc483074a12da42ac481096520de1948836909f0c1c41ec1eb15d120e6562822086030c04589483786022e2241ac0eb07ea2c8a419c4f7146920c603687d7021e00e2416c237045e00a2415c0eb16b520a60318b54904f0fe41bb839c8b6713742d9482388f6138a10fc285043d208624087f48f7f1efc17f481b864e0c623aec57d0eb91efe19a86748ab31d4c2b2800f0e0e15a42ef800f0ab21b9c15687bf1033003c1ca84bf0e0520562be8b78901301bc03688078aaa154417d480589ee15f414f853c90030c945d847f589e22eca2e1c32b0b8500261f980088f5304f43d446c589d61b123f4c0ab17350516194814483f313f40fc47e389f617423ddc4f9178d02ee19280ba8a3f037428f47b989de30ea0f4c4fb03d11ed61918c668c7b019431e47a9830203223cfc3b9008201da002c14100120ecc2e0864b002a00145cf4791809e2c3a3c0c04d15bd1d9e1998ad08e97045c58c474984ee303229dc9dd0a751bde27986f7066602ac0f7872e8e7f022c04883ec8e7b1d0c5c583e68e7315bc2a24733826e0bea394c2f904220bfa38bc2950a2a14fa37bc4f3005211ec58e46e3864e023404780c3018a2df43fa45cd88fa173236fc4f307370e6c45b44af895e155a36ec567096d190e3cc86428daf177c3a9800f132e1b9a321c643007107a623f81e9092d1af601c81510fad0476198817b02ee047435e46cf944a26ac63189888d8f21dc263884c8d8b144427146bd811a00e235cc08d011e0c7235ac56f02f5192604886488d4f11a40e28697834a0c62342c54f188119de0a9844e8cbb017424a446f808e11ba0cdc19b021e04ea324c37b007117e62fc82c28a4f0a0c293464787960f9a0a7c14f089d190e08f81510fc10b8e2ad82e3162119062b3854f0aad18861d88a548c3f10dc0e845fb823a00e22c8c2b3056a00e22a7c2b9057600e22a6c55b1231071e2ad81c6834715a415d8556804f0a3423481a3004d152609c8bda821b04342ab450b813e05da269c4f104660ccc05581ef04bd124619d8b7a853b) (ReplayFast.packedGroup 6 0x1c2484591800e16422a7c0070a9d0f1600383c48e83001c4da4713800e1e62116c00704591c360038c3e8e07001c60646fd800e2ffa210c00708410a4600382908dcf001c5d246d7800e2b8a06ac00701a900e600380388d57115447d468d911e13244484683918e13244644673815605e21ccc007079e11ec5c282390ea21074223830d07320e444a74619864a25da2fdc38f0bbf0e5c16e4447800e1d440ac8bcd079e13ac57e842d0c32144c11b84e4883b001c3a8815b179a0f3c275831314c61394571842d013b02741f5436784661e145074351800e27fc1cb87b885eb0bd4189875085eb13bc1e789f109ca120433942dd800e1d440ad89fa84df04bc2ab421f857e0ac4095412f800e2dba066c1a90ee5032e00380ca80e3027c55d406f89e215ca036c19302d206ea035c0e3025d003e00381230bf5001e3a9821f0dae0a5c0038307060a0d7400784470bbe1b9c4ec8702800f1d4c36b821f054a001c34684cf0d05001e00786d7043e1aac037806b000e0d5c1a88a29024e316411240078ea61aac037806d00d60bd4373855f000e291c54489cd13260b7409f81271632177a003c06d00de1b5c10f82a50e1a033428286fd00e201ac1b38a4b14822664526826f01ca1074003436780da01bc17a86e70dae087c355806b05be29fc1b384b08de30dcc1c446d78de2087c037806b0446089c0ef83050dad1c462be86da8e0f077c33346f1843e01bc0358307044d1a4627a896c8b7b0c9c3a045598112021451d421f843e003c37887f90ab20c0c37387110d2216f40d4870b0e251a4600785590d221c1c09388188e0713e438145598d22003c3838559022a20660078711103210ca2acc21f001e1a4438387110de215742b5866d0c1e19942fb83090bbe1fe4037806d058a0aac37e855918ca2c2a348c6910ea526160f58a128d23003c038806f096a13fc4c2869108b6071c38948098536199a367c2850ccf0ccc05584fd04c1087e378806f00da01ac00787530d9e0e1c640821f0da616f43fc81a914fe28f433386e705be2d1a10fc6f10bbe1d4c0078c550cce087c37346d3824e10ca333c06f00da0bd44048335001e01c4037834b0c1a199c36e856b0aba1c1a367cc810d9e1fe4218806d00d61b4a367c06d00d61b3c3fc421f8abe15ac33285f700de01ac15682c3043e1cd2285c1b90a1527de11c831c91ff016c47f497784662f4c18d8555056e069432c87f492cf0c542ab49119206132c4ad4619885610b434d41338266259c4888976873b1864008839c8803020c04489f6874310041d04abd864a0c5a1c5c38b0c3510a61fb852d0851264e4c989cc95770c9411985b89563056c089465b810a196a555c0bd01a210ba554cac9159a1b42470c06b009a23822d5c3f70b552a7e3cc88ee8df3120437c4075807a03840a180749537021c13185ae8a0b03fc21745018a0a1402537c0870106282250fc233104528761818bee8967154c2aa84b280270fac00983e6931b02ac27e876285c30b841a5485f88b2217a4c5c54f007212246204981826e044a45fc8bf099a233a452c1e303da00e243ec7d1099a1fba43dc34b0c1618342fb8667177521e608981d290e7045451242d1931a0b42136c26f04da2a123afc75f0f6e06bc3e2486b83de2302430c98b0fd512c653784b085f30aec17c40b7810e02da03dc0e300f520fe0cc81c287f30fe4637403f877a00fa3aac3f30ea918ee2b2863a83ef0cbc0fb4805832a2cba3c3c0d90f0d1b8e01d88a4896f159425b45b3882216ca018c0310dc509e60b482788fc713b45c1477181061dc23c8c06b0f211a9e20786a68d7b0c9c35e4027882a009a2c1c01f0b051b8e00e86e28faf0c843eb411b8236089a0c3c059161d041e0c3810684f701b404781cd0212016401c827b03422ebc1878a1d0ce11e962258ae48edb09f426e8bae8cd7049408f81d28c7f005c22645b589ee2b52258c767005111c61ca87e2881721ec43084710b6a1e945e58980853f2014205829e88e3116c43e855b0eda12c4238857d10c211645bc832d0f4911c6258886110fa20fc43d81af143e06bc58881c70cd613fc31f853f082e11c2258c87910d621ec4398565086a11e42ce84b105022a6a43cc879099221ea54dc4150a45287e1428734934b28844de458b872a162a4bdc4fb06560a5c4d24979865615f450f450994fa2b1418b45058a0a25c428489768a0b140c282896e8a0325d44bd850112f12a6653c8a4f0282275a4e4c2fd0275053e233814e8e430c94130440b88160cac3908bc501fa272254bc4e709c209f42924a8381f6070a53fca67148205044dc4a7d84fe0832304c19d06850b8630482e094df13bc38e44af89da12ba534c3f3084929962ad866894c72dbc5a94a6189961324491400587e6001252ac1810361294e510848b16060084095437b881e0dea42ac3fb1805161642a83f30b0929460bb805302e9015602c805502f116c62d88527062d25a6085815c84f3042c0c9815c84870c1c3da4147848609e40a384cd098e257a0a3c279028e25a2524c4ef18ed051e2468279028d28fe24489f0946713c41198a31864a097a397c4f703da1cba17cc3391376043c18282f894571444410429f8afa13dc14f85448a27145428942d7893212742aa857105ad28961cb84328c77120c31d43d5865e))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc08f81250f0a1a1a08bc1170a9b19a40ef88b08a4712640d5878f098e1dea24cc1ab0346009a1b2c1f3114d0d562b4802509da08043f1854d0b8a0adc38a41a38ad2009423c82090d02167425b83a703460d5424c84ed06ca148a24cc1f503ce00e21b2c27711a21f1c1b24355804a322c2e281f500710b5e012849905ae11f423f811c869f0d3c1aa45718b9a009424a85510d19153623d81a28a9324143e841ab8a92009c37b84f3004a17341ca8bdd0ad222c424a87e30e7a016457b81df08fe1e1408e81370caa116c2b88729066a19d40d5854d158e1b1a2b8c1370ad21ca44408c490dad10ae216842b01a9153647484c711950a9615287108a93162c013429f899a178a14ecb030345009e14f8027098e0a7447d44b3910e088a14ec0270aba131c14f829d09661dd42b5866d0c1e115458586dd11e112ce01384c7053e273214ec027098e0a7c14e88c289570a6c05d443f88b21e82013c29f004e258c4a48789053a009c4718b110cda183c5858455066a24bc2de84590fcd0bbe14d823318690a7e01384bf099a0a7446288fd122e1ddc0d7845916221f2433682b7064e183c22a88f3176a172214ec57704430c8419c8768838f15c439c41a9867e0d0406a411d82521912065c4ab0881009e2b38577004a082425b8027060a0a9414e829f044204740278b2c804f15dc10485670d46009c0658a4305de13fc3c681c708b606a2177c5770196009c521856704121a8c25984b5035210fc3c641a98c7e115442884cd1081009e16080270b9615dc2b382090d4617fc0d484b3096a10fc21e82ff066a19d422e863f117d06a62ff85771622198c56584ff038e22dc22d880d117d009e2bb82c10ace08242948025004e11dc25984b5090a0bbc588866d0c1e10f417f83350cea15341a583490806061414280e704d2152458581a90cd613343e286ff0df615ea335c285090a14a4012872b0e4e1f742bdc5e10cd608f4219886f00f915262bd85490ee515ee588866d0c1e0d2c2358674887f116c21f87be8a9313343c142ef8ece15dc39a81af0412009c25a84b30ace1a8c21e82ff066a2b1c43d81df022a045c219887d00fa0a6c014407d8a7e2b5c11140278aee082425b8567004a13fc28b8519004e15340e3833508b60bbc489813702720354443863500fa088c0c3897685df156c10484b7004a0aac2a788731631009e104854905de009c2bd8439122515ee3b38735035e0cd443d8115022e249c43e42ef841210d417745498aee0adc28c8517041212dc2b38025095a19542a4857b01aa221c03e87c70d1a088a406c2090ace1a8c31f47c780ba22ea3c6c84d099a21c22ffc5ff11b51d9e53589508e6b1e34266877e8b97232c26688e68aef051c2a587350aee1324266890108b2172a39ac5770992133448088c70aee133448784c9162219b4307877b1616115419a85bd11e91c1e22c88608d1f0adc19c868f13751c1609b8c648c8b048401c45778836051c2a586450aee23943c5896b162219b43078455161624cc36ec3350b791b2e08f80388d1b061c21946458aee1a3419c85bd0986152c322468d899e230c2bf84cf0aee243c3ba855b035e1cd414487671019191622a892e8b0714ac1a4457785f6106a2a5c339060a26da17dc2fb08b21faa180c2670c45032e18180ca85f7133c4e640cb95d207c41ea8323056e00942b3820905f6160c06581d307021b7214ec2af06020a74248c10905f5106e47d82d1899e253214ec741106d04ce3468491083615dc16884c90266276440841338d1a124420d857705a2132448089c7052e051c14e813308ea2b244cf86650c8a17dc2a581150e0e1b2a2a5c7070a9515de26483070f6a15dc4804683860e1ed41588af303e227ba2bbc459024e1f3228ec3cd13cd146e22c88fc853b26fc14e44919112106c487888b09221a0c01444919112242c28d8b10853b13c41198821053a124228dc6630a362b2c48485030aee116c28e468391f611545e788f08a3b23ec45b8bcb11e1146e38284f104660a7426189071042124628d851d092203540a6892c8487049c121441b921e106c34687c70b96132422c890088371a344878a2909921a0c52588f508362c42525c4c908aa240220dc6631596106c22d8bca947b00a451dc48114f528a6487868d11860cdc35588f11796116c33a49158a222f62482c45912091f1e3e388c3122a1dd250ec33317251a36346888a921f243c530892093ff146c28e80d493f71a2c17f49f188aa1f123dbc4590f6d27be0908634939b11643e349c788b21f32444c7c708b223ea3d5c7ab08b22222089c113144a00e21b2c0bf05020d92367c9970abe077c3678734930b0ac44c249b588aa23da4ccc225131608824c9c225044201444c5c0f715bd25de21981d106fa1c5432a84ad082525b60938a1c90f311643e74007800e21e24acc0071315061e0038186914b001c45247d7800e1f5a4a7c007153d19ae003866a853f001c14f4887800e271a40cc00714c5074e00381d28c6b001c31a4513800e144a314c0070c511c5600387148ff3001c4f74251800e09423f6c00712b1190600386408f73001c4a74799800e221a3c2c00717791a6e003869a8cc3001c330457b800e15ea3a9c0070fd91a5e00386968d7b001c35e4643800e190a324c0070c911a1600386848923) (ReplayFast.packedGroup 6 0x51a08dc0cd15d2013c46681e505960ca434c82d306fa150c08d40cd84860ca440a8549019a0ca41b2814682370f9c1f4856d09fa0e0c59d40cd819a0c1c19488cd0c8a10ec2198121044a046c0c382cb0701046e1838af10566046c149820c844b0e9415a40cd8d220c1c19488cd0c8a10cc0908549044a07ac0f2874102360a4c1518255019a2aac56e813b0c5211042a88384819b0fa41e683cb019908961838ae8841b2bc411282b304190ad631d8a7b056a0acc24a42d992620b621adc26b153109c64e9812706b5033615883290e6e03344b4411b844e046c53e82708cdf13bc1f645918cde26e2138c66106d109ae138826a85a7164416944a58e8e20a406c8a168943128425184a51571128654684a1152919be54683b3152119ae43384e28cd3138c2728091025d0b6659982d88cc302fc06781bc8c43101c282427184e218820dac0e103690e0e1c183e88bff17fc1de83b7139d19666058adf02520b62322c43106b70e3c1ad4641919a0ac42ab863b8aaa120c24282d3823a0b4a310c66f1241182604883e88bff27541dd8ab284d709ac48e45f3910e1b6a2f1cbf503a619020f4c4f7053608240f445d18f5e115c44a45cd88b21e9a12fc08f0116097a2e5c4f7011e022c354825c86b70d6c16945c995ca005a2dec125023e1e122d5c9cb03de13ec41c825a8b3b07ac404458b84ce20d22a6c3730af5142e0f281f10a9910a6195850a81d703ac214446387ea118a0d9c0e903650016070800486cf0c941b340fd81fa20fa200c0850801161613485aa84a3022c128457b876616122bbc0e70e3512f60c284bc88c706142314351983e0d422b8cc1f0f7106ce0c281b28abb1f543a9454d82a21fe202fc0a700bd152646686828a37233415889ef0f69135e3ed845508ae1f921bdcaf506f6110224cc4590fa5125608e874105b10ed63c9845910050d6e159811d144a1642102c20506b50e6e2b6856f04b50d6e11881dc867b11643d84333833a1962185c7a506150cc619980a50e5d0cbe0ac84528617067c477429f82b62652091c2bf1561003e09181f103ca003a091c331171a0b640918590801f0cc4007859105a50966158832315d209643048af884b30ac41918ae9175e0c5a09ac05900710336067823b067a0c2a065c1350196051c06681a383e617ca09ac0cd0196096401480cd026a0e6c06680cb04b200a40d14259804e07de19784f70e0207ac14d8ac503d30ed413041a3898e133406680cb03d204d627a839517ba23040908570813f0ccc0a886bd02f22bbc0ba809f06b6312c38640cd84b207dc0138133083607dc0658259026a15dc066855f0e96068a12cc0cb04b207dc42384bf108a1bdc12c81f70f36116442142598196096414f8333053620cc01380250156199c61a872f03c62b14321838f18ea0c24216820a853f00a412cc29f04b207dc1cdc0cb111212fc28d87c8853f12541cd855d053d12561cd84bf03ee22221cdc027019607dc1cd82d711190e6e407888d13b2241a0fbc0cb099a131c0fb857710d21bdc263885f0f4507de26384cf099a032c1cd895f03ee106e1ca84988737032c0fb839b098e133401386f7115a157c2b586650bee131c2668027115a0a6c4d88666873700a40fb425989ee0e542e841f783ee032c12c82d78abe0a7e1ca8bdd022a153212cc4c7004e1ecc22c88a283ef032c26684c703d31f9c22c829e82e707bc33341358f92130c3e640cd804e2234261888e8197032c06682b103ee0cbc01281eb186e18d2065c259004e033409a817303d204cc14d84d709ee0ccc01280ab0cce1cbc0f18643071e0fbc29880ca83d3009427d81e9073617343214173826a033412c8027004a20cc099847909f607a41cd88d30b9a125435e80390e2600642188172826b03344e580cd04b2009c09988330536009c2b280cb0b1607440f68309134a04d2066c259004e03342f28132819b179412c8027005231ac16b841b0a921c2c51780cd0ebd106e3db85fe85af00a43d542598bca096426784cd004e22bc20d82d70af623943c581af0b3a21b44c287068b3b116436787ea8af7096426784cd065608f401388af0abe1e2c427886d0e961fac41780ab0f32255216bc259099a106c267845900521faa12cc2d704b207ac16b8259065e009461b82b103ee18d21dac04b0445096616b857b0b16032c16b81ed03c60c9414d84f7004e0c2409a83a5096e084c644862113aa0ed455b41358aca0c940128713095212b410580bd088a1fb44188b390881032e2b2858b03da078c192829b004e009431d853f114a1c4c330830904b21594012842d0856082c09a819f0195162e192829b09ee009c1308309009608a22bdc83305af17940148c6b099a009c16b85178af6145c4c7870b08b21d9a2bdc7bd0ec21f7435287ee8a2f116446d42d78f62116445042d58e82167a12cc0bf040e082a0d5c517074e12d208bc47d022d068e12c877a822f0e446004027822e06ac01382d5034615da16ac30303e60b5421882d68aef15dc26187de8aef2124263887485af07cc16b4117822e133c26181ab004e068c48b8395004e10cc458811503be2992291c3950fc5126627c8bdd1162047c2b841178a46009c24c84c70aba0e540d58027004a045c2bb87cc8933009c1ca8523035612644b9855b004e009408b87f10aef)) (q (ReplayFast.packedGroup 6 0xca64c4832887ab009c13f4307839a024c0fd428397a6155450741f9864a11ec50f823303f2046c2ae871305060c1a1d5c32504c214dc2824383875629a20bdc17b070605e21e0ca210256153c248418d831a20a21dac56f0d6a05e40c9876480bf049402f4173852e05ca1d7ca8d07fe2a4a1ccc2830a790e4e1c28441081e11a21c1c19315050b2e2b482ca87030aec4c0437189e6171436f811700710d9623d866a86c30c844ac4299907606bc3b5421783f621bc51140a5885626b2038c2b710022f4c19f80a5042e0a6403840a5890e054409788a5014a28ca165c2bb0e65054e09288ff0865051627782cb0ea2054c0a243518eae190a1a1c2b71001017e1cb805e86530adc2f142f58a6e0faa045c08f0116097216cc11b071e0f3412983ec85ab0ce41b042298a7208a213fc1fd05a600c4193809305b20bd421680cb061212c429b853104161d5c0bf82b504fe0b52191c32709de1e5419082b485eb07f416980cb064213bc3ca82f505b10c86277838f079a0f9a185c48917f90bd638b82d5864e00c438981f105a90bce1e6803885c32d2437142d9899a123409942cb89de0b2a15ac2f50d7908760cd813b057e206a079cc1f18d62f343a882d902b62b74079835083fb024c266848d0266032c10e851114560b4c06584811492133423b81fd09760ad42af82f30616135c156833715f60b8430181ad0bee270c405430b93e21f0a10ec2d3043a12fc2668917111a28bc47e421d897e133446240bb864a08cc05d8a330236022c05487130aba09c410e42b194660ac40548712860f08cc16a43038bbe111a17ac2390ab90b662fd8afc85a712342668c6b02650b3e60f8225879e08941b342b58ba2116422a87ac8567082424542b19002279405d42a990ba1e0c3ee8c2711410a76275891484b32384028843284a325041cc4205890a081211bc4d30d39044e4de811281d303a439f4205857a0812112c41d05ea2f3210ec0f104a1085e27882330fea1a7c4ff866a840f16f421941f780720e9422041f38642195a04fc713007210c404f41f18472190a0f5c0f704c107964fd8c4c8393080406541c786fa048a0d1c7850aad068621581c682531d0c20984e4824707445c840078aaa001a056c7e30195024e15a809312da23341918093114e07c40f282b1188215a41b283d5015a0a744d9871513ce15cc27a8146815b024c19183d5114e079418180ad1625034e154822281a3081c3fd40cf80720f4c40c40ad86462334094811d09de0892049c093034607240fb40938126003c15888cd1426049c28587e08127072400780ad01260ac419185b101a2034c2088415006607ca049c093001e068c056851506460ac416a84eb09ba08e40e48ac50ae614cc29880cf07ce004c0f8838f088a15c41264093801e068c275832303921f642b58663159619942f380ad0562145416a84dd04722b1411584ff0ae614cc29880cf07ce0fac00981df03e20e3c04984450ae212ec26b824b0da20ed2067c2230b1a0faa056c0ad001e07ac19182b10342033c16781e5137a0acc0918258819f02b400781eb0346085c0e482b1064623342cf80cf043a088c2c784310a6e26b210ecac505b1033e28480d3019e12ca10bc21b043a1a642cf41eb834613ac00780ad06460ac40d088cd03d60b3c0f281f1042e14fc21983d709c21394243812f046e044c0ab842a83d7068c275859f0646233461b81290cd204bc11c84e1079a04720e4c1a3039216740e48307005107260d182b103920b4c0f5829b09ee1c8402584a904450b4e00782b10646068c0e4851905aa0f0453d41c9860e032c0d18323119a07240f5829b09ee1c04130853f045e0f64215832f0499033e067823b05a5072600782b1060e0c8c0e4830b001e0ac41838323039212d40658435089a0932185c4b5060e003c19182b115ea11dc1bf8485061626bc1594307856228ea165cb9d079e2a5a0d1c1a305950b6610182d48343066c47781a10631081e22c895a83e711340f941c9840e072416ac31706860b4e18b819d0639034e069827113c50b2e0a382b585620ad44c28a3c856b0ac419188cd14f628ec242848301960474159859f03d62be40ad824c8567233408e82d48553014456b898715bd05162448144815b0c8c05642a393220fb20a2c12f028a023c334412193560484539429382aa0f4c229427181a625f2056c0ad04e21b4c0564145820604bc26d84d9018a051212cc0cb0499090e4a9820d88b21fca090c3af14e902b6466883d041a02b400782b104b22ba405f8659052a07941218509044d02b6106800f05622ba43da825903ca07c4090811d017e033c06980ad03e610bc21883cb07d1090e2b28640841b20f457481f103ca0b4c10684eb044b0e3c28e8572841b003c57481e503e20b4c01a82b1041a196402580bd044908360078ae903ca07c415887b50a360b4c2848035044e163c106822586a207ca106c0cf017a0aa20f9c15d11dd046e243811a828b121c3348ae70a49046e1e68b84819b05bc1f6402388aa24ea007c307028a046c466800f004600d40a280cd0652012c16c8adf017e0a8c1b883690ada2ba40bb81eb00521524189812f0cd505160a280cd06520b6208dc11b019a0ca4466860503e610642a9855505662384599804d15be0e4c15188dd0935046e3da811b0aca) (q (ReplayFast.packedGroup 6 0x299c23680ed01ae290453f8a550baa166c0834113800615542a98241023100260c6818300122a2c07689fd008e03e454887550c3618942d28112831b002454580f9152226e421a8a8d00821532004c0f9152200241f98183886a2a3208cc9671509041e4dc83650bb9002600180f91522046421a8439151a29040c1818d137200242e08107062229620c6c183151a000c1b280d701ee03d45438a6703020e741318189861e2a120c1c13501ea06245334135937204fc17c4119951202e406080bf0232299c3818a8704ce04d44fe80f5137200ec041836501ae10e40c68a4082332a241b280d7030604644dc80f7150e099c21a8439151a29041ce8189827a0be208cc0f9152210d40e58a8c822703b44fe80f514ce046451680d7017a025c0c4815f02c6110c03dc96914b1000e07c8a9101ae01ec546824501ee2a1c0018a8b0a5e0e0c317861d0ea9000e12280f7150e07fc4fe80f9152201ec54683f306ca035c0018a810a3e22f42d44003848a000c06080bd017210dc21c861f06fa1e44218811302b611a2122c1ff13fa01ec54689b901f22a441f9836501ae1b8c01d85990b421694303809708b2108a0c4c0d7017a046404b83f9031107fe001813586ca03b407789b914ce0cac2ee80f9152201ec54683f306ca035c2d08607026a10920e5c439000a290209ac0f1150e03e42978a9081d70cd41a3857706d21bca03dc435000703e454880c1017a02fc54983f5000611b453380f50dce03ec4dc89fd150e0d9407c8a9101ae24fc371405d8df21d0a01fca93007e2a3c05e80bf018203e4548846d14ce1b9c4fe808301ea26e403180fb150e0fd41b2805d047a09141208a81150a1db45d78a9509a209a429685850a6a117c287863280bb02f405f80c101f22a442368a670dce27f407a89b906ca0b841ef403f81f22a442368a6701f62a1c05e80bf01821b9c4fe80f513720fd41b28377007e0f7c2d3861d104d00fe1b280bf047a09141208a81150a2ebc26883c300ea189a001ca9300062a3401f89fd00ba299c032c0f507890176041806901f22a441fa836501ae01ec03280f915220fd407489b901ee2a1c133826315122a1420e862d0c4a169402e8a8f06ee215419d405d81ae02fc26e851f15022ebc11e831300ba026a074c0f915220fd41b280d711660d9407c8a910c3a166c3c38143145a1d542188a8a80cb2a540328a8701f6299c034836501f22a44074813503fe18bc31580eb0c6e1434231413581f22a441fa836501ae141c45980eb86ca18741d040e994ce020c07c8a9107ea0d9406b807b897a2d62032c08300d203e454883f506ca035c134852d01d603a4316862b14ce1694311865b01ea2a2452c89b900760bf201fc0f101da089a001c0f915222a4c1fa8003007e2a3c03d89fd01da26e420e862f0b360f74032407b952603e454883f500f616a4303841c80f72a4c001803f151e0dfc05c83bd137203dc07a8a8714ce09a41318a95150a137457a851f02322a0451688ab039a04d203ac59b0dc501760b18a58807f03e454883f506ca1074317862d0b3618942d2803f150e03c407d80f713fa26e42138786807f0d9407c8a9104ce09a41318a89152a2a1401f89fd0a3e2a040e6807b1516017437189b901ea01d417b8a6680f7072c224833a80eb030405c837900720ea457584a7021900fe542836501f22a4407680ef1372299c03d803f00ea29fc5408a2d04a609ea032c7091515000e07c8a9115260fd403289fd01da03bc20e89b914ce03e4548836501ae000c213c43d14fd10761b280f91522035c211400380c618bc315859b097a000c03b406581f22a4454983f506ca035c041843d148201940c78ada878b26e41dec03b01f22a441fa83650b2906265168189151d0d9607c8a9101820d941de83b713722a2c07b80ed01ea0de421a8a8713fa299c1d4843d152614bc2368185148201941e2826704d2098c5448a95150a0c3c25643c581f22a441fa808301ae109a1b2c0f915220ec4546418982be058c52c810b031103e607f80f9044d0cee1898a58865710e453f42fd813209041898a8485f310c451642f7823228b2146ca67137229fc0a18671145907ce0aa81f285172f3c014424383be0722110c2890c25068644381a0841b153c17e40238046090a0f9c6191795051614686a709c9008e011895308aa2f3c49d40238052008c4a983270eb602ac22a893b02aa0f144a5831d04620d42011cc6b004503762be85b481ab08bc12e4023848603740a280d512a608bc195831b02aa008a06ac145065603540a681b7172503560a2875b12a6115449d815508522f2c23280d481bb25c40a280dd116a0cd419d89750ac607cc4b0820d12de1d6433c864d044208ac26a847311b108864bd8144841b13ec119836483e712340a340cf82b6033a0a2c24312a6115449d899d00521d5c0a240dd8ad22fa40f98231047a0d5411082f9056e26ec19c83450eb60c1417b850102062abc4b282970ada0da4553895304ce08342f78a1b0e2a084c06e8ab513ae0a2c2f88ba0841b05ac10641f386aa07ca20cc37510aa184404b4413804222621aac54b04420d540a341b98372035216ac56905a90ffe48f80270266032c10081df111e157c2b586650bee27041ff440f846e00a21ffc09310910ece4bf8a09076628321f4c713063d) (ReplayFast.packedGroup 6 0x26e2004c00900061a6421889b9151601040058019151a30c437886170b421e1c03b89fd01c62e3c5434019880e1a245bc817118d606fa005ca8b0d3226e40058a66801300245338699086226e4545800b87760384020800300ee165c2cc85890b0e1bc41c48a8d002a10f43258a40801310c434c856f0ada002463f8688801310140668aec800700245338001007a2a4400181bd037e31ac555400382be0024533803d1522006401f816902e229642188a8b18fe002c4fe8019137200ec06c803d1522000456e842f15261014001403f8012299c01e8a91003226e4516813f148220141968019137228b409f8a41001605e416a819a803300f45488ad70d3210ca005c03d15220024533803f014e002c03f89b8801700f454883d9151e0f8c0048a67007e05ac52c816f145a04140af813f14822014024843900320d7c5498a89150e0fec224826701c6002a01fc00914ce00040de804b1372018c01e8a9107c22a2c0048a6702fa064c0cc8197032a29645498a891482021409f8a2d171e2a1c1ec80e304ce2a3c1ba83fb0b5a215201ec03d00862a34034803f0012299c00081bd037e05f40c98199032e0d1452c8a9315120214022858d170208f42c58a86808b010c546800914ce000401e81bd032a29040c98a59010a065c544817d15da06fc33083f300d200fc20b89b90b22039409f8a2d0b76095c4bc8a870b0a099c54a85af0a4a187424f403d80862a341f9803f082e0024533800102de05ac5168a59008a26e42c8813f007a29040ca81c30092011c5458373007a15ea024c18b08722a4a023c9b9010a0f9400c835f15122a1c1338746808b012c01f4043807e012c01f84170012299c00089b9008a010c516816f00a60dbc023837f0e8610342b281bd032630540df8481001e224a023cb690b75010e02189b8808b10c45168043827e041a01fc03f1516010c5208135007e2a2c0048ae114cd010e02180450012299c0ca819b027600d400f8001008e08743eb81ba808f065409d802d06ae09c42104043808a0024533852113fa00fc5458045008e01240af8a2d00860b2c0048a67032a272415c843d004a000454683b101be2a3c324805113721604250827708222d9a024c00914ce065400082d50375011e01f8a8b008a00245338001004a0e3c02d82cb0ad2065401c820d04ea0d5c0dd806d18362df2022c03f151600245338ae1044d00fe1db89fd070e105c01f80490c1226e4023800914ce011438485950b32169422c846e809300fc4dc8a8713fa01d42d386270c5e0f7c28f882b047a09045408a95150a07343b6827d04762a3c26883f0807f27f4024804f009a2a04516848f008e00fc0048a670b4e11bc0af81650e922962024c00115bd01161fb83f5152a1a5c549403f8c2a0e32004c009148204f401f8a2c801300244dc803f145a00040228c0b150210e4545848f009210f454683af06e60eb41c58b72808b01444cc8219041500fe00489b900021e02004c1a700e629fc21e8143145a01cc2188a8b18622a3402080e10012166403c40098b0e1bc2001c419151d000605c80bd0006154c01f8a67000227f407689b9008a057c0048143051a28b415780530781002600089fd01da26e40788a8700122a4c01f8a6701f22a441b280d700f60194542407b80c606141fa8a9b0b361772032c00113fa03b44dc806301e22a1c0048a93007e299c0c280f9152211b41fa80030aaa154c06b8967061e29645448085068e1f02022c00101d627f2000c009152600fc53380f9152211b41fa836501ae020c211862d0c5618c42d285d700ca06cc04b8001008a00ec25e8a81137208645438287013501960328a2d007e299c04a80bd02be058c03d406581f22a440048a93007e299c23683f506ca035c02181670bb6025a01fc0091526030405e80bf0dce03ec4fe8a87016e28b401f85cf00ca044c52c818b02ca04140a44065807e169c05e80bf01821b9c4fe80f5137200ec06b8098807f02dc51680bd017e030437389fd01ea26e40048a9306ca166c3c3813f148210f4546803f00c902de04a8009152609e452c818b000602f405f80c10dce27f404180f5137200ec07d8a8701f22a440048a9307ea0d94252826704c6062454440958012110c22780f91522002454983f5000602f41888a89062a0adc0c88a85012a27f407680f101de26e45438a67016e11b41a385d7051a06d204ac003012a057c18a8a85010e0c44544826d00122a4c0c880e9137203d45338167145a013410f40e981f22a440048a9307ea0d9401d8746812b03e4548800915260d9406b80eb13fa020c0748a6701ea03ec4dc8a8700c600ec07b803f151a044421e8a410306052c52c81130232025454483010b45060e03a85ce82330c440014111801200fc5468a93031e041e21e8a4081ef03a453380eb13fa00240328a9281d303ac4fe80f91522002454983f500060d9406b80bd08da06140748a890222290407b8a8b08c218e42df87a905f103de2ed846e81d30024549818501f22a4423681a701d627f406b8107036206cc1a38a8701ee26e453f843d01d22a32083c009152603e4548846d07ea0d9406b85d881d703e4548800915260fd40018365017a03b407880ef13722a1c5338063020e04445448347036603ac2e9411182220bb409d410781f22a440048a9301de)))) (q (q (ReplayFast.packedGroup 6 0xc4c17f4013800611c415b80150ad20c9427e89bd18822b442458c1b03ae096c03f835d06b22772001c4fd00060c9402985730e5e010c2bf400388e20adc00a85691882006400181d50565000e00c82b718820c94025843108e200540018013091607a415b8c41002a11c424583a7064a097c01c810b007e0f9c21a8c14807f1884111401380060adc62080190862121439e4003802615a415b82ff1882201c00c832508e2005422081a50ae60d3c2bf803f0066306c518839b04ea04b4001403f83d2122a00cc2b70ad2150c21880930fd22882009c431056e310400c8137064a097c238801500262e24209812b14a6014c518822f064a098409c825f002a15a42b98439007e25a43478c4f0afe0bc40d58290807f113c18989b680270adc620813708e200542b482eb05ce004c55e8045183610f42a189b3023a00fc2d984b4803304943f480ab026e11c400a832514621a1c19482311365005604980190aaa0ae415d801500b201b204ac3690afd01b6278805b09ce023c01c8a21071e1fa202dc09105e5016600a84f100b6016402983ed07de0f241d54015944a006415c82bb064a13c400a825f0ff1012e02581eb15bd005600c8555012601b44a0801480db006415c82bb00da00e200cc4f1064a310451d8489090e006404b86b904660d0c09486510072025432a409786aa0c9403784ab0afd00662b480931882121c27883250d722f4c119810b0032061c518409589e20c9411982cf028901fe14d857e80fb054408d812f09de157419984e280f7024c1844079960a090c4e0407380e61de403c8523009d01e61ea877c80ef077c3dd407380e61df203ac41f051501ce26880ca80db13f416c406983c6081200ec01d10fd01962b281f680c7023c0f840558bce208c115824680a3090c3094025809e0e540278523058213e402a847d004a1bdc45886df007e21ac028825507d901464f384f913be1b6a012c04f00a2015427c8547093a11e4291810304d611f42a882b703de07d40318065154e009410782cb007101961828211004a009c01c89231192008c2b087050cfd018e1ff8065060a018a032c16100c7009c464828910250156600804e80a3013c20d87aa809f013c00486ab11e1013e02781331219013e013890c809b2194024c23f0bca290a021c29713760ce4182836b06d217bc077816b032606f201fc0090b9100f61aa82d28043024c425401f8cba125a009c2b703c90026049803f056e002460f8013088e10cc2b7801f09ea18fc01e802100a61cdc22583ec807f024c0048013086615f401e8053009a289c4d68309045100f660f8013088e007c14584f5007a2782009c01f001215bc60f838f0606010c1cb87130c6a002460f838f06060e5c049803d0e2615bc31f819f003e010c01c80130a6214e421582030c3e01f2009c01f051613d40098c49007d010e019829e807b00242be856f003e005c60f803c807f13d421689d107d500f623383cf07961e9438989290ad223ba004c009003e00f40218251144e0c1a01ec03f003e00f400484f518a2187c10b403f89ea314431f403d807a30b44d78370807b13d400f800903ce00fc08b800903ea30ac27a8c1f0e260dc40ad8453063e0f1c0d2888707320682004c01f09ea002412882cd11621b7c2aa855108fe00fc60f81a302b626bc229831f078e0f5c0d285f2801300f40218008808b10e4226404389ea0f3c60f8751147e139406781590a2a144c215809c8013002400f84f50052307c02182a7052a004c197842a8087007c27a80290012307c29e8545065e10ac14082230b1a034c1f64009807a13d46288091078e0f2c00b844b0e3a01140218021057a28e41f4855700120694443854107ae011e5298432808b10dc00b404389ea314400b8573078e0244021846709ea06844438918808726cc27a8c51002e0f2c048871d146a155c15b87131366032c011845b07960f1c04883bf09ea14ec1ec85fd019628941cb8259037e0c2408a804313ea1fdc20588eb12ae27a445c40439246010c090403d803e00f41e784f5007e0f1c022853b03b6076453d4045803e00f41e784f5008a00fc11a808f08ce10aa022cc51002d00fe11d82730b6d00f627a8573061a114a00fc093064a010400f8c1f007e0cbc01e829116d6114c0ad88a50156269201ec29b0079010e476895d035a1ff201ec4f5064a307c00f8453007a01045b5840902b60e3c4524041803e307c01f80a908a6056c19784f5046208bc01c842b071e191a00fc32509ea15cc14d801f0796024427a88a5064a09841cd80a9046200e200fc041079e00f41e583c70896024419284f50066007c15f8571033e0c7437e8291045e028c2168261014a2de42be894f00861a142b481370202124c091821b0426276a021c57d037d010601e83cb078e112c0488325083e2e4c0cc82910cce073c02a86ca807b30b401e844c807f0c9419784f507d60bd406a842a807b08940498016805f140c16383bf17c5007600e802e80770e54056402f8b9a218a00ec027083609fc436401980a6042c0b6812a802b00bc047801d012207ec27884e680170cdc33f4009882a149a001c093025500060048a9108622a2c005800300021dcc3c089b900821e7c2cb85990b12161c3788389151a005421a877f087a2a4c22f81311481002e00083b90f02) (ReplayFast.packedGroup 6 0x6639584590d41001637b8005000e00941ea80068023001c13f8056800b024c00880050bce007404180870d5e09243708013800e01241ea80130dee1b62008c005008e00741a28093009a004c0f98352801b01143584005800e17dc00281df138200341ca801a801b17dc00281df00c20b22002c04709de006400e8345000a0e5c2578011079e003438e8125014e0ed402f400d8bce020c043800c80230e5c023866f00a610ca006c00d073e1aec22b8692801b1c6422b86a0800b02042fb802d008e001401a83cd090e0e3c1c2843b04dd00162fb80070032001415680370102011c008823900720ab400680b1010a022408a811f02160424164803f0b7616342c7804314ae15644d38a5d028201aa021c047000e137c3dd801a807f020402382390072042c00e8345010a020c20089f309be1a1c03d4011855a011c040803f00b2010c3b8810b025e1eec0084059808e02040428089010e296c5c2810b025d010e02383dd095e00460258011000d00fe1568007006f2f7400dc04b002309fc37440058bee007400382c5022a2f740408019008e0d142198005047200e400883dd0036009c03d401b803a02140448a5f188a0c4c0a8801b0085004604080470bee001c01680850112020c0088a1513e6137426f83131436155c5088437143215d4343827f0e9900460038027003a0d1403d40058bee00741628115086602040168019008e0d140418087000a28143b88011064e054403e82b505d209ba008c047010602240438a0b0bee0074162811508660204016805d05ba0f5c3b88a05002204bc01c815d03ba06740c98215140e27e41a38a028023021c04187710d1627b4537801d0bee0b141a28157002227e40e080f5076625fc09f8072802317dc5a28007015e004405a80b1016618f41ce84c70745001602384ef01020214044808707ba0f8452d8b8515423114240812f14da04a40a8810f153a16345228005138900b615582c5022a26f4512871280330074336860f0bee011c040823302360ac4023801d000e0d140ef82c9058604541558801066a0d241428abb08660f740138018804b2c443a6401d807e31ac00e8007007e00943a2802705a5009600e802d01261b84003802703921bb40ef81ef004a1b02016c03f000e0a94440802d0196009c056829d07ae2b641f082a110ee00da016c1c9000d007600380270a52133c00e8132804b020c043802c803b00fc2948007004e0b4c26784c30542024c00e80cb0106021c10081df1396009402c86b6803b001c00e84cf0d99016603c85e90495015e37489c10db101160418087049500fe0038027007e1b9400380cb0106021c02b86b3008a1bd423d80790bd201dc1254057800e032c040805703f21bd202bc27f000d012e0138006808f032c00340458106021c33e402d8bd62702003c007005a1ab2003c73b0102011436184550e4602ac20f894b02aa049408f8006808b08f439d802908aa2f3c3914043955a29dc1a38aa480830554149832702a6053c4a7403f81261b2201bc08901062cc4500402d88b21cea00cc23309e20d9c141833309c9005e416842a802b15f42758ad28027116434a4003811e024406280c71335000619280010ce600041928153023e049c218800301ba1bdc2e58007006e287463a87e901fa005a001c431000213f450e80a1015600b2000c001011a0054092811f03a6000c53d808d024a047c0e98565033605540a68713074a10c41c940018032000400a812500060c94009898b0b56051a009c03f008200640098001002a05a4001819b008a010a020c019000200540b4816d064a010461a8ad106260252022c03f003217fa021c10306b601ca020c0ff09fa0a8a01fc43100290066001807b052e30d4001807b002a05b42e18297000205a408f808d064a0c4c1b6856d0bde22941088018805b0a8c63a4019896e051a009c001002a049c0b6811f024a023419284f100de04bc2bf801906c6004c0364019802a047c0468125025e0c9403784f1000205b4001819b0afe00642dc84e7146219a414781c510ce15940e8806480330c9403780010afe00540b483130b8d000614d8015023e13dc093816d024a0c940098001038a005e02d80168003005427b816d064a004c12e8833000608f4119807b0626049408f808d007205a40b6819b062a268c2848001003231241054019819601ec2948019007e293c53c82df005900fe06584a3004500b6442876f035e22a200cc067148e28445568aa314e22abc0c0808301b609941fe85e0802b0054046832502a213f43ab80ab17ce1fe41af8012802b02344de832509fa02ac1a8817b00272d3c130400780721c4c46f40038026001c0018471056e00542b48c4103a2071c4d987e88027001c0018471056e00542b48c41038e024c0234007800607b41048013000e10c42b482b7026e0bfc27e82cb069e000c1928ad117ea00542bf801904a601043b1401982162bba003c2b7188215a41928ad10026082409b82ff09fa0b2c1a7802d002a10cc003801902b6067409b802d09fa15a4192837b146e15fc21583eb014606ac0d44013864a13f415b863516be022c29b88248007000c219803f002608241828992807f13f40018433064a097c00982b7000615a401f825b04c2015c1168209003100fe192807f0ae500662b481370702)) (q (ReplayFast.packedGroup 5 0x24c011801703be13244678007002e156c01384c9112e214419b801d1381002e01180170016009446a400b802e002c01f80271135002e00382db002e13b423d801f006e024c01183370016215c03c860d0cf60d2c36881a709fe0f6c193899703be12bc00683dd02ed002e19b80170abe00dc11b8093098600d402887ff10a61cc400589830c1613fc0ef8054806b005c01b823701260a243ff80790cf614ac3684023806a008c00b8037065a010c01e892f09861d7449940438196005a01ac0170196005c2a582d300460a7401289328047005c01b8093006a1bdc0118856806b00d401fc025002d00d600b80370dee00fc1aa8034807f00dc0b980288047024c26185e510a5005e00380370086250c27a899d0e4a1bdc49a803f05de207c049885903c2011415b801706820cfc21583210f2a018c36280230982004a022c85911ae011c495403f806e001c02189430dee24d4014899d11ae24ac01f8725002613040118093066201a414d88590cce077c02289a9008f22742f682ad0f2e11ac2fc4045813e2632021c043126a0e5401b8043126a1c941038043180224d2021c4cb002500fe2588037849a00ec01381fd0932249201ac2d7113500be16d81fd0a2d00962678012804302ec065401d8bea17dc565860b0b0615e200dc3d51291006626284cf0045004e00c804f002609fc0138012802f0c9c18c83170646053400b40198076004e010801b0f9e0064464801307fe248c00e804f004a00d40aa81f3083e287448d8115034e00bc3278653160a183c32f834b0dba224201ac8f708aa240a012c01d00361f3c014881300322324491801307fe013c0f0822111220adc0a385670902155a00ec01b08361f3a00dc45912050066481887900260ffc4818019009e248c00d891b005211d41278297186a08ac00e854b1342224200ec45b08ba2f2c47b401b8036240a00cc9030032246c00dcbcf13690066268840e8027240c00489b480230af44fb400d811a0544097832709da126c03e839104720c4c35e4005800a16ba003c8f9128e024c42d84cf004e032c26384cd128a227c275893d126e1c3c4cb4005800e009c00680050cca001c58886ee801b00143328ac9000d00160498007004e00340ef8005008e00741a280ba801b003402580050bee011c00e8345000e02040fc81fd00ad00360258047000a17dc2698010800b024c00980050bce001c00680190d82132435f4019803a020c04382490dc207843a2400d8bce0032009c5e7008e11ec3dd81df0126003602285f7000e1abc4e080270d61001602380050126001c1ea801908f61eec0ef85f70bce004c4e080270019) (q (ReplayFast.packedGroup 4 0x1a007c3d3000d002e0aa80068013004c004800b0036179400c4009802a00140048013002e132c22c800e8017002400a4005800a002a00dc00501a1005e0028910802b0014126400f800a1fea006c677000d002e1a6800100522f3c3ce4005804e00ec13f800d01260014441883b005e157c15688db1632045403a800a800b003400a80050e9e00bc065800f12a1001600a800d01260cdc00b82ad003a1c2c25c85930cc619b409e86010009005e02682990e15005600680cb11420cf445086eb001f0104005400589720ab42af82e50c1e1c2c55483370cea0b8c015840304d2061407380c90009003600782d3001a005400b8007003a19942fb84550e5a0aa4014899d129a00b451d84c30035007658886d4802f03cc065401585a6004c00a8c6b05a1005600a82d310660bea00ac0ab052e2aec065400d85a6003c009800d099e21b2006c00f05a620cc026800d08b200a43d0400d802a10fa005c455000f001c01b800b0dee007449280370016005c011800d0dee00744678a2f112d007600b827f001b009c00b400b802e032c00b8093001600344998857003a207401389d911350076006871f006e01c4006800b126609fc00b400d802e002c01180270992233c44b80070abe0cdc00688170e622c9c306400d802e009c01180210016) (ReplayFast.packedGroup 3 0x12106c00284b113d615fc000800300521d5c003853100160c841b0803306a1001e3ab817f06a2018c1854005800a26744f5800708aa005a005c3270f2a0c84321806300fa0042003c00b000d000e01884e9000600a2003c00d012202e406180c5018e1a6c003400d800200a4007800d00260052007c327105a0c7418d8555127100360008029001e0c9c008801902ea29443898039063a003400a84df086e043200cc001005200640db81b8801f003c00a4019864e1f2c00580150022054c0078642800f002c2288006802b114c003401387a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19641 : (runProg 6 (evenMask 217) (s19641,get4 s19641 0) p19641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h102 h106 h107 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5214,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z940 u20 20),Z6965,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1996 7),Z3572⟩,⟨⟨Z194,(R (R Z5417 u124 124) u127 127),Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z7491 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2544 121),(R Z3947 u112 112)⟩,⟨⟨Z386,(R (R Z5690 u100 100) u112 112),Z386,Z386⟩,Z1421,Z2826,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z6721 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1701 65),Z3318,(R (R Z4881 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z5291 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7017,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2048,Z3649⟩,⟨⟨(R u102 Z288 102),(R Z5488 u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1224,Z7673,Z1224,Z1224⟩,(R u52 Z2619 52),Z4099⟩,⟨⟨(R u106 Z476 106),(R (R Z5706 u100 100) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,(R u126 (R u93 Z1530 93) 126),(R Z2873 u127 127),(R Z4642 u124 124)⟩,⟨⟨(R u71 Z748 71),Z6759,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1790 u43 43),Z3359,Z4946⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5355 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R Z7217 u28 28),Z1079,Z1079⟩,(R u107 (R Z2241 u105 105) 107),Z3763⟩,⟨⟨(R u71 Z322 71),(R (R Z5591 u100 100) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z7800,Z1288,Z1288⟩,(R u52 Z2669 52),Z4243⟩,⟨⟨Z551,(R Z5834 u127 127),Z551,Z551⟩,(R u93 Z1591 93),Z2928,Z4674⟩,⟨⟨(R Z808 u112 112),(R Z6819 u28 28),(R Z808 u112 112),(R Z808 u112 112)⟩,(R Z1893 u38 38),Z3427,(R Z4990 u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5399 u112 112),Z88,Z88⟩,⟨Z1128,Z7378,Z1128,Z1128⟩,(R Z2423 u43 43),Z3854⟩,⟨⟨(R u7 Z339 7),(R (R Z5637 u112 112) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1363 u28 28),(R Z2766 u125 125),Z4303⟩,⟨⟨Z653,(R Z5855 u124 124),Z653,Z653⟩,Z1649,(R u57 Z3029 57),(R Z4745 u76 76)⟩,⟨⟨Z882,Z6862,Z882,Z882⟩,(R u102 Z1963 102),Z3519,(R Z5038 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5250 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),Z6975,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2012 71),Z3614⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5447 u100 100) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z7588 u28 28),Z1197,Z1197⟩,(R u121 Z2551 121),(R Z4026 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5694 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1443 u76 76) u124 124),Z2836,(R Z4496 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6738 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1734 u38 38) u42 42),Z3324,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5295 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z7072 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2055,Z3666⟩,⟨⟨(R u102 Z292 102),(R (R Z5492 u112 112) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1232,Z7698,Z1232,Z1232⟩,Z2652,Z4112⟩,⟨⟨(R u106 Z486 106),(R Z5819 u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,(R u126 Z1539 126),Z2878,(R Z4650 u112 112)⟩,⟨⟨Z770,Z6780,Z770,Z770⟩,(R Z1814 u100 100),Z3380,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5360 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7249 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2310,Z3780⟩,⟨⟨(R u71 Z327 71),(R (R Z5596 u100 100) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u52 Z2677 52),Z4263⟩,⟨⟨(R Z620 u29 29),(R Z5838 u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2941 57),(R Z4686 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6831,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u102 Z1900 102),Z3437,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5403,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z7416,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2451 u112 112) u127 127),Z3861⟩,⟨⟨(R u7 Z343 7),(R Z5646 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1374,(R Z2771 u125 125),Z4347⟩,⟨⟨Z679,(R Z5860 u124 124),Z679,Z679⟩,Z1653,(R u121 (R u107 Z3060 107) 121),(R Z4791 u76 76)⟩,⟨⟨Z897,Z6869,Z897,Z897⟩,(R (R u102 Z1972 102) u110 110),Z3530,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5255 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),(R Z6992 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2019 71),Z3620⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5452 u100 100) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R Z7592 u28 28),Z1212,Z1212⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z5698 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u93 Z1485 93),Z2852,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u7 Z725 7),Z6745,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u102 Z1744 102),Z3337,(R (R (R Z4903 u76 76) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5319,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1054 93),(R Z7128 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u108 (R u106 Z2177 106) 108),Z3692⟩,⟨⟨(R u7 Z308 7),(R Z5497 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z7741 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R Z2660 u116 116),Z4195⟩,⟨⟨(R Z515 u43 43),Z5824,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u126 Z1545 126),Z2912,(R Z4655 u112 112)⟩,⟨⟨Z780,Z6787,Z780,Z780⟩,(R u52 Z1824 52),Z3386,Z4960⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5391,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z7265,Z1105,Z1105⟩,(R (R Z2345 u110 110) u125 125),Z3806⟩,⟨⟨(R u71 Z331 71),Z5627,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1336 u122 122),Z2719,Z4283⟩,⟨⟨(R u93 Z631 93),(R (R Z5842 u112 112) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1634,(R u121 Z2955 121),Z4695⟩,⟨⟨(R u65 Z847 65),(R Z6841 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1911,Z3446,(R (R Z5001 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5407 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z7444 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2479 u44 44) u64 64),Z3868⟩,⟨⟨(R u71 Z363 71),(R Z5681 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1384,(R u126 Z2807 126),(R Z4422 u100 100)⟩,⟨⟨Z690,(R Z5866 u124 124),Z690,Z690⟩,Z1658,(R u126 Z3208 126),(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R u84 Z904 84),Z6920,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1981 7),Z3547,Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5287,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z6998 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2035,Z3642⟩,⟨⟨(R Z270 u38 38),Z5484,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1220 84),Z7613,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R (R Z2610 u116 116) u122 122),(R Z4076 u100 100)⟩,⟨⟨Z461,(R Z5702 u100 100),Z461,Z461⟩,(R (R u93 Z1496 93) u125 125),Z2858,Z4627⟩,⟨⟨(R u71 Z740 71),(R Z6754 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u102 Z1757 102),Z3352,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5345 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1067 93),Z7157,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u108 (R u107 Z2222 107) 108),Z3753⟩,⟨⟨(R u71 Z318 71),(R Z5504 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z7753 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2664 u116 116),Z4222⟩,⟨⟨(R u107 Z538 107),Z5828,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u93 Z1580 93),Z2924,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z798,(R Z6808 u28 28),Z798,Z798⟩,Z1831,Z3415,Z4983⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5395 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R Z7322 u28 28),Z1119,Z1119⟩,(R u62 (R u46 Z2364 46) 62),Z3830⟩,⟨⟨(R u7 Z335 7),(R Z5631 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1340 u122 122),Z2746,Z4291⟩,⟨⟨(R u93 Z641 93),(R (R Z5849 u112 112) u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,Z1641,Z3018,(R Z4703 u124 124)⟩,⟨⟨(R u65 Z854 65),Z6849,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 Z1954 102),Z3475,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5412,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),(R Z7452 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2535 121),Z3882⟩,⟨⟨(R u71 Z367 71),(R (R Z5686 u100 100) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1390,(R u126 (R u102 Z2815 102) 126),(R Z4484 u100 100)⟩,⟨⟨(R Z703 u110 110),(R (R Z5871 u124 124) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u65 Z1689 65),(R (R Z3233 u61 61) u64 64),(R (R Z4845 u76 76) u100 100)⟩,⟨⟨Z909,Z6934,Z909,Z909⟩,(R u7 Z1990 7),Z3566,(R Z5053 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5215 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z944 84),Z6971,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u7 Z1997 7),Z3574⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5437,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z7547,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2547 121),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1422 84),Z2827,(R Z4490 u100 100)⟩,⟨⟨(R u7 Z713 7),Z6724,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1704 65),Z3319,(R (R Z4883 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5292 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7021,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R Z2052 u38 38),Z3661⟩,⟨⟨(R u102 Z289 102),(R Z5489 u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1225 84),(R Z7688 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u52 Z2620 52),Z4100⟩,⟨⟨Z483,(R (R (R Z5707 u100 100) u124 124) u127 127),Z483,Z483⟩,(R u126 (R u93 Z1533 93) 126),(R Z2875 u127 127),(R Z4643 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z6769 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1791 u43 43),Z3372,Z4947⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5356 u100 100) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z7220,Z1082,Z1082⟩,Z2295,Z3775⟩,⟨⟨(R u71 Z324 71),(R Z5592 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7802,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u52 Z2671 52),(R Z4247 u124 124)⟩,⟨⟨Z557,(R Z5835 u124 124),Z557,Z557⟩,(R Z1604 u127 127),(R Z2929 u116 116),Z4675⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z6822,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R Z1894 u38 38),Z3428,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5400 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z7404,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2426 u43 43),Z3858⟩,⟨⟨(R u7 Z340 7),Z5638,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1364 u28 28),(R Z2767 u125 125),(R Z4310 u127 127)⟩,⟨⟨Z654,(R Z5856 u127 127),Z654,Z654⟩,Z1650,(R u57 Z3031 57),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u84 Z891 84),Z6863,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u102 Z1966 102),Z3521,(R (R Z5040 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5251 u100 100) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z958,Z6976,Z958,Z958⟩,(R u71 Z2013 71),Z3615⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5448 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1203 u20 20),(R Z7589 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2556,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5695 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u93 Z1476 93),Z2839,(R Z4498 u100 100)⟩,⟨⟨(R u7 Z720 7),Z6741,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1736 u42 42),Z3326,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5296 u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z7075,Z1023,Z1023⟩,(R u102 Z2059 102),Z3689⟩,⟨⟨(R u102 Z293 102),(R (R Z5493 u112 112) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,Z7713,Z1235,Z1235⟩,Z2655,(R Z4114 u124 124)⟩,⟨⟨(R Z487 u76 76),(R (R Z5821 u112 112) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,(R u126 Z1541 126),(R u52 Z2885 52),(R Z4651 u112 112)⟩,⟨⟨Z771,(R Z6783 u28 28),Z771,Z771⟩,Z1819,Z3382,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5361 u100 100) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7250 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2336,Z3801⟩,⟨⟨(R u71 Z328 71),(R (R Z5597 u100 100) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1322,(R u52 Z2678 52),(R Z4266 u100 100)⟩,⟨⟨Z621,(R Z5839 u112 112),Z621,Z621⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2945 57),(R Z4688 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6832,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u102 Z1902 102),Z3441,(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5404,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z7427,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u46 Z2458 46),Z3863⟩,⟨⟨(R u7 Z344 7),(R Z5648 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1375,(R u126 Z2800 126),Z4348⟩,⟨⟨Z680,(R Z5861 u127 127),Z680,Z680⟩,Z1654,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4793 u76 76)⟩,⟨⟨(R u84 Z901 84),Z6894,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R u102 Z1974 102) u110 110),Z3531,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5256 u100 100) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),(R Z6994 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2022 71),Z3633⟩,⟨⟨Z247,(R (R Z5453 u100 100) u127 127),Z247,Z247⟩,⟨(R u84 Z1213 84),(R Z7594 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2596,Z4055⟩,⟨⟨(R Z436 u105 105),(R Z5699 u100 100),(R Z436 u105 105),(R Z436 u105 105)⟩,(R u93 Z1487 93),Z2854,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u71 Z733 71),Z6748,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u106 Z1746 106),Z3339,Z4922⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5320 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1058 93),Z7145,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3694⟩,⟨⟨(R u7 Z309 7),(R Z5498 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1270 121),(R Z7743 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2661 u116 116),Z4203⟩,⟨⟨(R Z519 u43 43),Z5825,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u126 Z1546 126),Z2913,(R Z4658 u112 112)⟩,⟨⟨Z782,Z6788,Z782,Z782⟩,Z1825,Z3388,Z4961⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5392,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z7273,Z1108,Z1108⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3809⟩,⟨⟨(R u71 Z332 71),Z5628,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1337 u122 122),(R (R Z2740 u54 54) u61 61),Z4284⟩,⟨⟨Z632,(R (R Z5845 u112 112) u124 124),Z632,Z632⟩,Z1638,(R u121 Z2957 121),Z4698⟩,⟨⟨(R u65 Z849 65),(R Z6842 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1914,Z3469,Z5030⟩⟩,⟨⟨⟨Z141,Z5408,Z141,Z141⟩,⟨(R u71 Z1158 71),(R Z7445 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2507,Z3875⟩,⟨⟨(R u71 Z364 71),(R Z5682 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1387,(R u126 Z2809 126),(R Z4423 u100 100)⟩,⟨⟨(R Z700 u110 110),(R Z5867 u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u1 Z1663 1),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R u84 Z905 84),(R Z6922 u28 28),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1984 7),Z3550,(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5288,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),(R Z7000 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2036,Z3644⟩,⟨⟨(R Z271 u38 38),Z5485,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1221 84),Z7636,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2611 u122 122),Z4092⟩,⟨⟨(R Z462 u42 42),(R (R Z5703 u100 100) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,(R (R u93 Z1497 93) u125 125),Z2863,Z4628⟩,⟨⟨(R u71 Z742 71),Z6756,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u106 Z1758 106),Z3353,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5346,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,Z7182,Z1072,Z1072⟩,(R u108 (R u107 Z2223 107) 108),Z3756⟩,⟨⟨(R u71 Z319 71),(R Z5505 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),Z7777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2665,Z4223⟩,⟨⟨(R Z540 u76 76),(R Z5830 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u93 Z1581 93),(R Z2925 u116 116),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R Z805 u76 76),Z6810,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u52 Z1834 52),Z3422,(R Z4984 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5396 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z7337,Z1124,Z1124⟩,Z2401,Z3833⟩,⟨⟨(R u7 Z336 7),(R Z5632 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1341,Z2758,Z4295⟩,⟨⟨(R u93 Z644 93),(R (R Z5850 u112 112) u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1642,(R u57 Z3019 57),(R Z4704 u124 124)⟩,⟨⟨(R u65 Z856 65),Z6851,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u102 Z1956 102),Z3498,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5413 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1169 71),Z7454,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2538 121),Z3883⟩,⟨⟨(R u71 Z368 71),(R (R Z5687 u100 100) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1391,(R u126 Z2816 126),(R (R Z4485 u100 100) u112 112)⟩,⟨⟨(R Z704 u110 110),(R (R Z5872 u124 124) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,(R u65 Z1692 65),(R (R Z3234 u61 61) u64 64),(R (R Z4846 u76 76) u100 100)⟩,⟨⟨Z915,Z6939,Z915,Z915⟩,(R u7 Z1992 7),Z3568,(R Z5054 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5239,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R Z6972 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2007 71),Z3579⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5441 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z7568 u28 28),Z1182,Z1182⟩,(R u121 Z2548 121),(R Z4018 u76 76)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1425 84),Z2830,(R Z4492 u100 100)⟩,⟨⟨(R u7 Z714 7),Z6732,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1706 u105 105),Z3320,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5293 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7043 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z2053 u38 38),Z3663⟩,⟨⟨Z290,(R Z5490 u112 112),Z290,Z290⟩,⟨(R u84 Z1226 84),(R Z7691 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u52 Z2623 52),Z4102⟩,⟨⟨(R u106 Z484 106),(R Z5817 u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,(R u126 (R u93 Z1535 93) 126),(R Z2876 u127 127),(R Z4644 u124 124)⟩,⟨⟨(R u71 Z751 71),Z6772,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u107 Z1805 107),Z3373,Z4948⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5357 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,Z7232,Z1088,Z1088⟩,(R u46 Z2296 46),Z3776⟩,⟨⟨(R u71 Z325 71),(R Z5593 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u52 Z2672 52),(R Z4250 u127 127)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5836 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1606,(R Z2930 u116 116),Z4683⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6823,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u102 Z1898 102),Z3433,(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5401 u112 112) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z7408,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2438 107),Z3859⟩,⟨⟨(R u7 Z341 7),Z5640,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1365 u28 28),(R Z2769 u125 125),Z4319⟩,⟨⟨Z657,Z5857,Z657,Z657⟩,Z1651,(R u121 (R u107 Z3058 107) 121),(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6864,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u102 Z1969 102),Z3527,(R (R Z5041 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5252 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z6977,Z969,Z969⟩,(R u71 Z2016 71),Z3616⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5449 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),(R Z7590 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2560,(R Z4038 u76 76)⟩,⟨⟨(R u65 Z421 65),(R (R Z5696 u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u93 Z1481 93),Z2843,(R Z4502 u100 100)⟩,⟨⟨(R u7 Z722 7),Z6742,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1738 u38 38) u42 42),Z3328,(R (R Z4893 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5297 u112 112) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u29 29),(R Z7097 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u102 Z2072 102),Z3690⟩,⟨⟨Z294,Z5494,Z294,Z294⟩,⟨(R u57 Z1239 57),(R Z7735 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2656,(R Z4115 u124 124)⟩,⟨⟨Z493,(R (R Z5822 u112 112) u127 127),Z493,Z493⟩,(R u126 Z1542 126),Z2888,(R Z4652 u112 112)⟩,⟨⟨Z774,Z6785,Z774,Z774⟩,(R u52 Z1821 52),Z3384,Z4958⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5362 u100 100) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7252 u28 28),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3803⟩,⟨⟨(R u71 Z329 71),(R Z5625 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1326,(R u52 Z2680 52),(R Z4267 u100 100)⟩,⟨⟨(R u93 Z628 93),(R Z5840 u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2946 57),(R Z4691 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z6839 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u102 Z1903 102),Z3443,(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5405,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z7428,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2463,Z3864⟩,⟨⟨(R u71 Z361 71),(R (R Z5652 u124 124) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1379,(R u126 Z2803 126),Z4359⟩,⟨⟨Z683,(R (R Z5862 u124 124) u127 127),Z683,Z683⟩,Z1656,(R u126 Z3201 126),(R Z4795 u76 76)⟩,⟨⟨(R u84 Z902 84),Z6905,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R u102 Z1975 102) u110 110),Z3534,(R Z5045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5285 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),(R Z6995 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2023 71),Z3635⟩,⟨⟨Z268,(R Z5481 u112 112),Z268,Z268⟩,⟨(R u84 Z1215 84),(R Z7596 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2607 u116 116) u122 122),Z4059⟩,⟨⟨Z440,(R (R Z5700 u100 100) u124 124),Z440,Z440⟩,(R u93 Z1490 93),Z2855,(R Z4624 u112 112)⟩,⟨⟨(R u71 Z736 71),Z6749,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u106 (R u102 Z1755 102) 106),Z3341,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1060 93),Z7152,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u108 (R u107 Z2220 107) 108),Z3696⟩,⟨⟨(R u7 Z310 7),(R Z5501 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1271 121),(R Z7747 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2662 u116 116),(R Z4206 u100 100)⟩,⟨⟨(R u107 Z532 107),(R Z5826 u124 124),(R u107 Z532 107),(R u107 Z532 107)⟩,Z1553,Z2914,(R Z4659 u112 112)⟩,⟨⟨Z783,(R Z6796 u28 28),Z783,Z783⟩,(R u52 Z1828 52),Z3390,(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5393,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z7300,Z1114,Z1114⟩,(R u62 (R u46 Z2351 46) 62),Z3823⟩,⟨⟨(R u71 Z333 71),Z5629,(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1338 u122 122),(R (R Z2741 u54 54) u61 61),(R Z4288 u112 112)⟩,⟨⟨(R u93 Z635 93),(R (R Z5846 u112 112) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1639,(R u121 Z2962 121),Z4700⟩,⟨⟨(R u65 Z851 65),(R Z6843 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1923,Z3471,Z5031⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5409,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1163 71),(R Z7446 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2512 57),Z3880⟩,⟨⟨(R u71 Z365 71),(R Z5684 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1388,(R u126 (R u102 Z2812 102) 126),Z4447⟩,⟨⟨(R Z701 u110 110),(R (R Z5868 u124 124) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u1 Z1666 1),Z3231,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u84 Z906 84),Z6925,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1986 7),Z3563,(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5289,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1013 84),Z7009,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2038,Z3645⟩,⟨⟨(R u102 Z286 102),(R Z5486 u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1222,Z7667,Z1222,Z1222⟩,(R (R Z2612 u116 116) u122 122),(R Z4094 u112 112)⟩,⟨⟨Z472,(R (R Z5704 u100 100) u127 127),Z472,Z472⟩,(R (R u93 Z1498 93) u125 125),Z2864,Z4631⟩,⟨⟨(R u71 Z745 71),Z6757,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1787 u43 43),Z3355,Z4944⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5347,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z7192 u28 28),Z1076,Z1076⟩,(R u108 (R u107 Z2224 107) 108),Z3760⟩,⟨⟨(R u71 Z320 71),(R (R Z5508 u124 124) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7797,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u52 Z2667 52),(R Z4227 u112 112)⟩,⟨⟨Z547,(R Z5831 u127 127),Z547,Z547⟩,(R u93 Z1582 93),(R Z2926 u116 116),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6811,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u52 Z1837 52),Z3424,Z4985⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5397 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z7347,Z1126,Z1126⟩,Z2404,Z3835⟩,⟨⟨(R u7 Z337 7),(R Z5633 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1355,Z2761,Z4298⟩,⟨⟨Z647,(R (R (R Z5852 u112 112) u124 124) u127 127),Z647,Z647⟩,Z1643,(R u57 Z3020 57),(R Z4707 u127 127)⟩,⟨⟨Z859,Z6856,Z859,Z859⟩,(R u102 Z1957 102),Z3505,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5414 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1171 71),Z7461,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2541 121),Z3884⟩,⟨⟨(R u71 Z369 71),(R (R Z5688 u100 100) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1392,(R u126 (R u102 Z2818 102) 126),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z705,Z6714,Z705,Z705⟩,(R u65 Z1695 65),(R u126 Z3305 126),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨Z917,(R Z6961 u28 28),Z917,Z917⟩,(R u7 Z1993 7),Z3569,(R (R Z5056 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5240 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),Z6973,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2010 71),Z3613⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5446 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1184,(R Z7578 u28 28),Z1184,Z1184⟩,(R u121 Z2550 121),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z5693 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1431 84),Z2832,(R Z4494 u100 100)⟩,⟨⟨(R u7 Z716 7),Z6735,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1712,Z3323,(R (R (R Z4888 u76 76) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5294 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z7046,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R Z2054 u38 38),Z3665⟩,⟨⟨(R u102 Z291 102),(R Z5491 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u84 Z1227 84),(R Z7696 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2651,Z4103⟩,⟨⟨(R u106 Z485 106),(R Z5818 u112 112),(R u106 Z485 106),(R u106 Z485 106)⟩,(R u126 (R u93 Z1536 93) 126),(R Z2877 u127 127),(R Z4649 u112 112)⟩,⟨⟨Z758,Z6773,Z758,Z758⟩,(R u107 Z1808 107),Z3375,Z4949⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5358 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7248 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u46 Z2300 46),Z3778⟩,⟨⟨(R u71 Z326 71),(R Z5595 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1312 u28 28) u58 58),(R u52 Z2674 52),Z4254⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5837 u124 124) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1614,(R u57 Z2939 57),Z4684⟩,⟨⟨(R u1 Z814 1),(R Z6829 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u102 Z1899 102),Z3434,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5402 u112 112) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z7413 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2440 107),Z3860⟩,⟨⟨(R u7 Z342 7),(R Z5642 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1373,(R Z2770 u125 125),(R Z4322 u100 100)⟩,⟨⟨Z663,(R Z5858 u124 124),Z663,Z663⟩,Z1652,(R u121 Z3059 121),(R Z4776 u76 76)⟩,⟨⟨(R u84 Z894 84),Z6868,(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R u102 Z1971 102) u110 110),Z3528,Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5253 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z6985,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2018 71),Z3619⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5451 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1210,(R Z7591 u28 28),Z1210,Z1210⟩,(R u52 Z2576 52),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z5697 u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u93 Z1484 93),Z2849,(R Z4504 u100 100)⟩,⟨⟨(R u7 Z723 7),Z6743,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u106 (R u102 Z1743 102) 106),Z3333,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5300,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1051 93),Z7100,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R Z2081 u100 100) u112 112),Z3691⟩,⟨⟨(R u7 Z302 7),Z5496,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1265 121),(R Z7740 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2657,Z4191⟩,⟨⟨Z514,Z5823,Z514,Z514⟩,(R u126 Z1544 126),(R u52 Z2897 52),(R Z4654 u112 112)⟩,⟨⟨Z777,Z6786,Z777,Z777⟩,Z1822,Z3385,(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5390 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R Z7256 u28 28),Z1103,Z1103⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3805⟩,⟨⟨(R u71 Z330 71),Z5626,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1328,(R u52 Z2683 52),Z4282⟩,⟨⟨Z629,(R (R Z5841 u112 112) u124 124),Z629,Z629⟩,Z1633,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4692 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z6840 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u102 Z1905 102),Z3445,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5406 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z7437,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u46 Z2469 46),Z3866⟩,⟨⟨(R u71 Z362 71),(R (R Z5680 u100 100) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1381,(R u126 (R u102 Z2806 102) 126),(R Z4367 u127 127)⟩,⟨⟨Z689,(R Z5864 u124 124),Z689,Z689⟩,Z1657,(R u126 Z3203 126),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨(R u84 Z903 84),Z6910,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R u102 Z1976 102) u110 110),Z3545,(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5286,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),(R Z6996 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2030,Z3641⟩,⟨⟨(R Z269 u38 38),Z5482,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1219 84),Z7605,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2608 u116 116) u122 122),(R Z4074 u100 100)⟩,⟨⟨Z452,(R (R Z5701 u100 100) u127 127),Z452,Z452⟩,(R (R u93 Z1495 93) u125 125),Z2857,Z4626⟩,⟨⟨(R u71 Z739 71),Z6751,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u106 (R u102 Z1756 102) 106),Z3351,Z4931⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5344,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1064 93),Z7153,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u108 (R u107 Z2221 107) 108),Z3750⟩,⟨⟨(R u7 Z317 7),(R Z5502 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7749 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2663 u116 116),(R Z4207 u100 100)⟩,⟨⟨(R u107 Z535 107),(R Z5827 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1560,Z2920,(R Z4662 u112 112)⟩,⟨⟨Z787,Z6799,Z787,Z787⟩,(R u52 Z1830 52),Z3413,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5394,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z7301,Z1118,Z1118⟩,(R u62 (R u46 Z2358 46) 62),Z3824⟩,⟨⟨Z334,(R Z5630 u124 124),Z334,Z334⟩,(R Z1339 u122 122),(R (R Z2744 u54 54) u61 61),Z4290⟩,⟨⟨(R u93 Z637 93),(R (R Z5848 u112 112) u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,Z1640,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4702 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z6847 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u102 Z1951 102),Z3472,Z5032⟩⟩,⟨⟨⟨Z163,(R Z5411 u127 127),Z163,Z163⟩,⟨(R u71 Z1165 71),(R Z7447 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u57 Z2518 57),Z3881⟩,⟨⟨(R u71 Z366 71),(R (R Z5685 u100 100) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1389,(R u126 Z2813 126),Z4450⟩,⟨⟨(R Z702 u110 110),(R Z5869 u124 124),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u1 Z1672 1),(R (R Z3232 u61 61) u64 64),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z907,Z6926,Z907,Z907⟩,(R u7 Z1987 7),Z3564,(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5290 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),Z7016,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2047,Z3647⟩,⟨⟨Z287,(R Z5487 u127 127),Z287,Z287⟩,⟨Z1223,Z7668,Z1223,Z1223⟩,Z2613,(R Z4096 u112 112)⟩,⟨⟨(R u106 Z473 106),(R (R Z5705 u100 100) u124 124),(R u106 Z473 106),(R u106 Z473 106)⟩,(R (R u93 Z1499 93) u125 125),(R Z2872 u127 127),Z4640⟩,⟨⟨(R u71 Z746 71),Z6758,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1788,Z3357,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5348,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z7195,Z1077,Z1077⟩,(R u107 Z2233 107),Z3762⟩,⟨⟨(R u71 Z321 71),(R Z5590 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7798,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u52 Z2668 52),Z4231⟩,⟨⟨Z548,(R Z5833 u124 124),Z548,Z548⟩,(R u93 Z1590 93),(R Z2927 u116 116),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z6813,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,Z1871,Z3425,(R Z4989 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5398 u112 112),Z87,Z87⟩,⟨Z1127,(R Z7356 u28 28),Z1127,Z1127⟩,Z2411,Z3837⟩,⟨⟨(R u7 Z338 7),(R (R Z5636 u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1358,Z2764,Z4300⟩,⟨⟨Z652,Z5854,Z652,Z652⟩,Z1646,(R u57 Z3022 57),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z864,Z6858,Z864,Z864⟩,(R u102 Z1962 102),Z3517,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5415 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1172 71),Z7469,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2542 121),Z3886⟩,⟨⟨(R u71 Z370 71),(R (R Z5689 u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1393,Z2825,(R (R Z4487 u100 100) u112 112)⟩,⟨⟨(R u7 Z707 7),Z6719,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1698 65),(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R (R Z4848 u76 76) u100 100) u127 127)⟩,⟨⟨(R Z938 u20 20),Z6964,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1995 7),Z3570,Z5200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19641 ok19641)
