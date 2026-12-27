import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s37685 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 7969822179145682452492) (lf 90117)) (node (lf 10805829783) (lf 112160655638556) (lf 8191246182614638837816) (lf 10805829783)) (node (lf 106115691405495) (lf 9150422829054728552500) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 9150666044325327929434) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3457381) (lf 6789140491931134230550) (lf 1269899)) (node (lf 1035923583015338118) (lf 8486421093999130017820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 1116992771199664182) (lf 117111747289221) (lf 117111747289221)) (node (lf 1044962122311188646) (lf 16442933274) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1812127763) (lf 14362435670) (lf 7969786161343779700768) (lf 1812127763)) (node (lf 7449600047) (lf 117659958689846) (lf 7449600047) (lf 7449600047)) (node (lf 182524098150412) (lf 7896161332227578953792) (lf 182524098150412) (lf 182524098150412)) (node (lf 974947) (lf 6124949611188743929864) (lf 974947) (lf 974947))) (node (node (lf 14564139157) (lf 1116998270033264704) (lf 107763280150566) (lf 14564139157)) (node (lf 101717107859607) (lf 15301640288) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 136347495694408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991345) (lf 127552476479496) (lf 991345) (lf 991345)))) (node (node (node (lf 1204363) (lf 3178809) (lf 82473304375316) (lf 1204363)) (node (lf 10625756967207516225552) (lf 9150359765465805717532) (lf 7969885257028256448574) (lf 10625756967207516225552)) (node (lf 1581121) (lf 1026919677798449204) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1103458883646619656) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 3359091) (lf 8560117995003019984918) (lf 112711552868493)) (node (lf 129204227498147) (lf 981870487116922908) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217821735768226848774) (lf 1035927976699232310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 1103478676869480486) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182836931262867980292) (lf 819749699509993516) (lf 10738319392) (lf 10182836931262867980292)) (node (lf 132504104607917) (lf 112163071557696) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731147) (lf 8634058116775067467840) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 82472499068936) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 1053954470104891403) (lf 8560081977201117233194) (lf 102815008792731)) (node (lf 66524816023605) (lf 8633886968994110799916) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804653068439) (lf 8043744298613848326220) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 5903651734897633214476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7305631310497920057364) (lf 4630683653)) (node (lf 15235063971) (lf 819740900531290140) (lf 118760544075846) (lf 15235063971)) (node (lf 106115288670369) (lf 9150566944242804670516) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603338648727339044) (lf 1103472078054785036) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81605370723245044590002182) (lf 10469212171) (lf 6272613645666841002010) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 9150666010240467468316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57729259986953) (lf 954865381221662778) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900137643) (lf 1103486374658949176) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 117108525670533) (lf 981883680853491723) (lf 8560081973902582349860) (lf 117108525670533)) (node (lf 12148170899) (lf 15435874376) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 9150639008433912496192) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 90169080578056) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 981902372551442443) (lf 127554758180906) (lf 18143888187405)) (node (lf 34638576050203) (lf 8486367059599694495788) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 9150548947436481200212) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277077) (lf 7231844329804901122060) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122439) (lf 3539285) (lf 107762072190996) (lf 1122439)) (node (lf 125905692565637) (lf 8412580074508629049372) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 8855274924974350483510) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 16442884116) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 11543863340) (lf 107762474844186) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 105565196386356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206375243971) (lf 981890277923422272) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 1103500669249847366) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026205551422750854) (lf 102263910301754) (lf 118758262374436) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 125358553464916) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 1080980466318344264) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 7305703361494888349704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6936696433977169445004) (lf 131950724382816) (lf 111062486171696) (lf 6936696433977169445004)) (node (lf 846779546229620890) (lf 8634031084182186917932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733373595) (lf 1026938369496318038) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 6789167508031340363788) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 107761535320076) (lf 548875)) (node (lf 12819095707) (lf 10469769244) (lf 8560199078488010473528) (lf 12819095707)) (node (lf 106115691372719) (lf 7896071253637961613364) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070935) (lf 1117018059967332448) (lf 14967070935) (lf 14967070935))) (node (node (lf 42333143965709) (lf 3457383) (lf 7969741119849947774998) (lf 42333143965709)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 954875284410613892) (lf 9150503894947532996662) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1908841) (lf 1103483074513403936) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 15301640203) (lf 7969822190140798730272) (lf 14161191059)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 8486457142587358347328) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 7231754255613330292744) (lf 811059) (lf 811059))) (node (node (lf 14564139145) (lf 9060483144) (lf 108862791794726) (lf 14564139145)) (node (lf 105015642742935) (lf 16643981408) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 1117018059967332424) (lf 119311441748167) (lf 119311441748167)) (node (lf 925761) (lf 6272559594774731063308) (lf 925761) (lf 925761)))) (node (node (node (lf 1597587) (lf 3391803) (lf 6272586620770541846548) (lf 1597587)) (node (lf 10805813393) (lf 7822230220953321111580) (lf 108864805060676) (lf 10805813393)) (node (lf 4362592289) (lf 1116991671688036404) (lf 4362592289) (lf 4362592289)) (node (lf 15369789635) (lf 1103472077786349576) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 3506547) (lf 107762206408726) (lf 112711552966797)) (node (lf 6862972516324592599178) (lf 1026906483659112476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 8486529194683838267446) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664621465828) (lf 16443031590) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10537312403) (lf 94567328907308) (lf 6789149506826970382372) (lf 10537312403)) (node (lf 1080969475564880044) (lf 12885688384) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13893198023) (lf 1035933474257371200) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 6051225685288554807304) (lf 2007253) (lf 2007253))) (node (node (lf 120409073885339) (lf 963886877550231636) (lf 855777395071238186) (lf 120409073885339)) (node (lf 106115288719541) (lf 7896026213243641315372) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 9150566957436944203852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 6789095450437302304780) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3162443) (lf 91269397528596) (lf 11074084997)) (node (lf 12013887651) (lf 9150404801462079504412) (lf 972886378545872966) (lf 12013887651)) (node (lf 869299194036617376) (lf 1080962874132398132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474425509) (lf 16442818572) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433745) (lf 837755296490422279) (lf 7305631313796454940698) (lf 1433745)) (node (lf 97318390292621) (lf 11543314476) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745161) (lf 1026922976333332538) (lf 57730333745161) (lf 57730333745161)) (node (lf 129758144315562) (lf 1103500668310323256) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 47832446984211) (lf 1116991672695062580) (lf 101166076067876) (lf 47832446984211)) (node (lf 12550824099) (lf 116561923440716) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 981896874993221704) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 6789149491433807593480) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397525) (lf 117657073090646) (lf 101166881374256) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 954857684640268332) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14564384981) (lf 1035944469373648980) (lf 14564384981) (lf 14564384981)) (node (lf 3277079) (lf 8560009903114404757516) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3490135) (lf 118757188632596) (lf 1122313)) (node (lf 1026915284114751620) (lf 9150449837458353291292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 65428391780423) (lf 1103472078725873686) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 3288473609) (lf 12214951990) (lf 7969885237237047148570) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 119858847760436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129207314800843) (lf 1053947873035092032) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 16443441240) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14563860629) (lf 1116994970222805003) (lf 972867686848200740) (lf 14563860629)) (node (lf 9002839869819446395028) (lf 136353669906516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 1053959967663112264) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 101164197019656) (lf 2007261) (lf 2007261))) (node (node (lf 8117414155484147122316) (lf 1053967664244621323) (lf 8560262124484747264048) (lf 8117414155484147122316)) (node (lf 12685107373) (lf 981879283209945132) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 1117010363385905238) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195173) (lf 93467883945996) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 7969885229540465754124) (lf 1106053)) (node (lf 14966841503) (lf 131951865233436) (lf 12348932152) (lf 14966841503)) (node (lf 12953575583) (lf 8633941016587685855284) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 1080992560946430048) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217805837) (lf 3457387) (lf 765694407407386646) (lf 42334217805837)) (node (lf 58827831894059) (lf 8634031075386093895708) (lf 58827831894059) (lf 58827831894059)) (node (lf 1026937276964839556) (lf 8634031089679745056822) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642343) (lf 1103500666699710496) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013756563) (lf 15436177510) (lf 107762877497376) (lf 12013756563)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 8043744292016778559552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 5682263782215928414216) (lf 2007267) (lf 2007267))) (node (node (lf 972878684649324680) (lf 131948912115723) (lf 127554489745446) (lf 972878684649324680)) (node (lf 9076653869361651925142) (lf 128658296356966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 1080992560946430024) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 81373255860236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3522875) (lf 7305604288900155785236) (lf 872488965)) (node (lf 864779649745649808) (lf 8412526031313100505116) (lf 118760409858116) (lf 864779649745649808)) (node (lf 106115691421881) (lf 7896161325630509187124) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 1103483072902791176) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 111060741341206) (lf 7527046286980976582794)) (node (lf 8633913991695749628042) (lf 1116978477548699676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1035945575395639430) (lf 9150666024534118629430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880548) (lf 1103489672254357546) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 117110136283283) (lf 1116987273641295883) (lf 6789167521225479897124) (lf 117110136283283)) (node (lf 1466419) (lf 131954281152576) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8486529200181396406336) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7969687068957837836296) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043492070650799079562) (lf 116557293027412) (lf 7969876238833885413418) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 8855274919476792344620) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 1080976068271931468) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7453178237092054122508) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 7305703368091958116372) (lf 13221601413)) (node (lf 55528894341157) (lf 837755299040804892) (lf 122060286967896) (lf 55528894341157)) (node (lf 5033730115) (lf 9150611980239078457396) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 1103469879568367636) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1695883) (lf 954848892238331932) (lf 738675008666370074) (lf 1695883)) (node (lf 130303739125925) (lf 119858310889516) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 7896161328929044070458) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726117) (lf 1103500668712976446) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256777044239291965446) (lf 954863185889493046) (lf 7453367401470543560740) (lf 10256777044239291965446)) (node (lf 31339638464533) (lf 125358016593996) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1080976068271767624) (lf 1744981) (lf 1744981)) (node (lf 8121032793) (lf 747672312316477448) (lf 8121032793) (lf 8121032793))) (node (node (lf 103914386186389) (lf 119856096346202) (lf 7969849220534656024624) (lf 103914386186389)) (node (lf 103916399583387) (lf 918828888426643500) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 8634103163766457532500) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 7305649320498383061004) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188989885118226438) (lf 3490139) (lf 972858890755178516) (lf 1188989885118226438)) (node (lf 1368103) (lf 1053928081825792028) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 8855301946572114755638) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 1103486372377247766) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 12886040640) (lf 127553684439066) (lf 11879456909)) (node (lf 3288719399) (lf 128654940913716) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226456714) (lf 7896125303430559924288) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913457) (lf 1103509466550960216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416376969) (lf 954868683447631936) (lf 7453313359374526644262) (lf 12416376969)) (node (lf 34638441930791) (lf 131955757547606) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 1026940568519524424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1810621) (lf 104462731952136) (lf 1810621) (lf 1810621))) (node (node (lf 2214846487) (lf 1117021358502264843) (lf 7969849224932702535736) (lf 2214846487)) (node (lf 12953559197) (lf 1116987273641721900) (lf 12953559197) (lf 12953559197)) (node (lf 999919527894007962) (lf 9150666042126304673878) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 7010555458514021908492) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 122055186694156) (lf 1597573)) (node (lf 53328528777233) (lf 7084324429206577840156) (lf 1044936276002537528) (lf 53328528777233)) (node (lf 12819325087) (lf 954862082686779444) (lf 12819325087) (lf 12819325087)) (node (lf 6510338081) (lf 9150639028225121796196) (lf 6510338081) (lf 6510338081))) (node (node (lf 95117487743109) (lf 3244399) (lf 792716005171658774) (lf 95117487743109)) (node (lf 96218878664867) (lf 963856088607408156) (lf 96218878664867) (lf 96218878664867)) (node (lf 56630687899719) (lf 9150548930943806783542) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 1103489671851704356) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 29139004465171) (lf 16644104312) (lf 111061412429856) (lf 29139004465171)) (node (lf 106114751783085) (lf 12483035194) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097415308) (lf 9150548936441364922432) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023635) (lf 6051207670890045292552) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 981896874993221643) (lf 7010555475006696325162) (lf 50031738724379)) (node (lf 1515577) (lf 136355146301546) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 954875277631717452) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 7231799293808627335180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 6272613642368306118676) (lf 1409392645)) (node (lf 2886000675) (lf 819740898920677404) (lf 1044942873072304196) (lf 2886000675)) (node (lf 106115691389089) (lf 8412679166894570913844) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1103500665089097736) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3187075) (lf 10067230742) (lf 647185)) (node (lf 24741897609229) (lf 8634112140179386712092) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 8412580091001303466042) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098570) (lf 1103489672657010736) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12147925125) (lf 98960878764043) (lf 8560054952304818077732) (lf 12147925125)) (node (lf 3691405347) (lf 14362001480) (lf 3691405347) (lf 3691405347)) (node (lf 6107586627) (lf 8634112159970596012096) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 6493992579054663139336) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1080980468130512980) (lf 891806192090267690) (lf 1286173)) (node (lf 16711622837) (lf 7896071249239915102252) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 9150639015030982262860) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 6125039685380314759180) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3391829) (lf 792714905660030996) (lf 73735)) (node (lf 125905692565667) (lf 864776895194464284) (lf 14899069022) (lf 125905692565667)) (node (lf 14161584323) (lf 7084387493895012302902) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1103483073708097556) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1695903) (lf 85771235885084) (lf 101165404979226) (lf 1695903)) (node (lf 103915728511117) (lf 128654404042796) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291179273090748661770) (lf 1116994970223116346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 1103503967650562116) (lf 16175177933) (lf 16175177933))) (node (node (lf 12282224791) (lf 102259413696523) (lf 7969885242734605287460) (lf 12282224791)) (node (lf 1387139475112755220) (lf 136353133035596) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 116554675683400) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905775456473) (lf 93467615510536) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506840682645) (lf 125353654517856) (lf 8560172052492199690288) (lf 121506840682645)) (node (lf 102816351084699) (lf 8043735273822407524396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224209946) (lf 9150639019429028773972) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 738667312084975628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 221195) (lf 3514795) (lf 8191048005539336503318) (lf 221195)) (node (lf 88859811120685952352403462) (lf 7896125283639350624284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 100062001168438) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1103469879971020826) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 792721505079361672) (lf 13691347020) (lf 765699904965525536) (lf 792721505079361672)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 8486421113790339317824) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506990739632) (lf 5534653800828964536328) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12416458901) (lf 1026926277485690944) (lf 828753598283710502) (lf 12416458901)) (node (lf 93696104730989123407855654) (lf 126458467762266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 125351037239368) (lf 52232775721031) (lf 52232775721031)) (node (lf 2015422) (lf 882780301137838088) (lf 2015422) (lf 2015422))) (node (node (lf 4228112411) (lf 100066027552796) (lf 8560172056890246201400) (lf 4228112411)) (node (lf 7084401006900703232156) (lf 819754094670823476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14832804045) (lf 1117012562409160794) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 8560081960708442816524) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 8560117989505461846028) (lf 155653)) (node (lf 12819112095) (lf 116558702215196) (lf 8560181064089500958776) (lf 12819112095)) (node (lf 106115691405487) (lf 864790089333997620) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332690034775) (lf 1035953265466703968) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 3506533) (lf 7010501420816051503126) (lf 1400971)) (node (lf 1035927981061849222) (lf 8633995046589074866204) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311429) (lf 7822338321638029361206) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076843046387410583718) (lf 1103500666297057306) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 1106016) (lf 8560081971703559094304) (lf 10134659219)) (node (lf 11879702699) (lf 119858981978166) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 8043735284817523802176) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 6272523563778688778248) (lf 974931) (lf 974931))) (node (node (lf 12416458889) (lf 116557561364552) (lf 7969876236634862157862) (lf 12416458889)) (node (lf 105015642841255) (lf 15435874400) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 1035953265466703944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991329) (lf 9127706632) (lf 991329) (lf 991329)))) (node (node (node (lf 1335435) (lf 3211577) (lf 5903651739295679725588) (lf 1335435)) (node (lf 10805829789) (lf 7084360458003596869660) (lf 7969903271426765963326) (lf 10805829789)) (node (lf 35738356228145) (lf 1035926877187407924) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181492323) (lf 1103463281693196296) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 3391859) (lf 104463671476246) (lf 95118293049477)) (node (lf 129205167038635) (lf 8486484144393913319452) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217821735768159698950) (lf 1053942375477149750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 1103483074916057126) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981046450943836164) (lf 918828887084204043) (lf 8560262115688654241824) (lf 10182981046450943836164)) (node (lf 132503030833297) (lf 116561118134336) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 8855419045659984740416) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 7969669054559328321544) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407194837147) (lf 1080976068271767563) (lf 101166478721066) (lf 120407194837147)) (node (lf 1405158271937331252) (lf 8855247897879028072492) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116066455) (lf 963882476886474828) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 87970862596116) (lf 4630814725)) (node (lf 11476983971) (lf 8486322014807327686684) (lf 122059079008326) (lf 11476983971)) (node (lf 869299194305118384) (lf 1026919677798645812) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1603336999258325028) (lf 1103473177566429196) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187979) (lf 10470121500) (lf 6789122479731647971354) (lf 1187979)) (node (lf 1351106279510409228) (lf 100067101294636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57730333745221) (lf 963872580610621498) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207851638955) (lf 1103489673193881656) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136348821) (lf 98965375418420) (lf 7010591500505180471332) (lf 117110136348821)) (node (lf 12550856883) (lf 15704342600) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 9150666030031676768320) (lf 14295916691) (lf 14295916691)) (node (lf 2023655) (lf 7969732104954111623176) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305635348) (lf 981902375839809622) (lf 11409408042) (lf 1279039888305635348)) (node (lf 32439015923739) (lf 8633941012189639344172) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 981901273442500692) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162391) (lf 7305631306099873546252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3359063) (lf 108861583835156) (lf 1237127)) (node (lf 125906229436549) (lf 8486367050803601473564) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161633475) (lf 9150422830154240180278) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1103500665894404116) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731789) (lf 12080021515) (lf 7969876230037792391194) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 12080185396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314784459) (lf 105559559307328) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 1103509465343000646) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10805764245) (lf 1026922976333217803) (lf 127554355527716) (lf 10805764245)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 1117009263874179144) (lf 121510330785941) (lf 121510330785941)) (node (lf 9187586568371679461560) (lf 96766150443016) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8117288054694580748428) (lf 136348502524000) (lf 118759067680816) (lf 8117288054694580748428)) (node (lf 855786745484361882) (lf 9150539918246993887276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 1035945568885276758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 7231889365801174908940) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 7969876222341210996748) (lf 286739)) (node (lf 14966579355) (lf 125354795368476) (lf 118759604551736) (lf 14966579355)) (node (lf 106115691372703) (lf 8043645206227906461748) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 1053968763756265568) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217707533) (lf 3359083) (lf 8560036930209727168534) (lf 42334217707533)) (node (lf 32438747504683) (lf 954848889352650780) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026932878448541828) (lf 7896161326730020814902) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243941) (lf 1103486373048336416) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 15301959780) (lf 8560118000500578123808) (lf 10403111059)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (node (lf 121509793800333) (lf 8634031095177303195712) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987))) (node (node (lf 828750302433935496) (lf 6443040779) (lf 8560199068592405823526) (lf 828750302433935496)) (node (lf 135802505322647) (lf 126459138850916) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748119) (lf 1053968763756265544) (lf 119311441748119) (lf 119311441748119)) (node (lf 794689) (lf 6789068428839538032652) (lf 794689) (lf 794689)))) (node (node (node (lf 1597603) (lf 3440955) (lf 6789095454835348815892) (lf 1597603)) (node (lf 12953329821) (lf 7896017197248293535772) (lf 8560181070686570725444) (lf 12953329821)) (node (lf 35737953509409) (lf 918833286473154612) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789603) (lf 1103473177297993736) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3539315) (lf 7969876227838769135638) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 1035913683048071196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023109831) (lf 9150611981338590085174) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957033582820) (lf 1103500667102363686) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12147925139) (lf 1053936877918584843) (lf 7010510435711887654948) (lf 12147925139)) (node (lf 1080961229026328720) (lf 125357211287616) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14966972619) (lf 1053947873035288640) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 6272586614173472079880) (lf 2007221) (lf 2007221))) (node (node (lf 120409073901723) (lf 963886874261880843) (lf 7305793452179133595690) (lf 120409073901723)) (node (lf 12416639157) (lf 819749696624312364) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 1026932871938179148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 7010456379322219577356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 6494019607249497178132) (lf 13221568645)) (node (lf 15235113123) (lf 7084387479601361141788) (lf 127556905664586) (lf 15235113123)) (node (lf 869298094524989600) (lf 1116991671688233012) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 130307497681093) (lf 1103500665357533196) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1695889) (lf 864776894657298439) (lf 7453205266386399789082) (lf 1695889)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101532535098123534404) (lf 1035930175722291258) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1062978719843958954) (lf 1103503966845255736) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10256632915856606773254) (lf 1116991671687872523) (lf 8560118002699601379364) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 117661435084876) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 112156629106760) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 7453232278088559411208) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 1117010364392734806) (lf 7969822198936891752496) (lf 88521223397517)) (node (lf 105016045559987) (lf 94564443029548) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885015) (lf 1053958868151566420) (lf 16711885015) (lf 16711885015)) (node (lf 3293463) (lf 6125057699778824273932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188959098322862084) (lf 3359067) (lf 122055723565076) (lf 1188959098322862084)) (node (lf 1026919682161262724) (lf 963856087936204828) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336097181763) (lf 8043645207327418089526) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808136231) (lf 1103473178237517846) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 12483387450) (lf 111061009776666) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 12080382004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129207314768067) (lf 1080969471201968192) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143666798638) (lf 16443490398) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805764233) (lf 1116994971498381370) (lf 6789167522324991524902) (lf 10805764233)) (node (lf 9002857884217955877012) (lf 119861129461846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1080981565829988424) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 7969822176946659196936) (lf 2007229) (lf 2007229))) (node (node (lf 8117414157133615890572) (lf 1080989262411497483) (lf 972874283917967408) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 9150566939844758159404) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 9150611998930776129622) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260709) (lf 7969759128750899150860) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 891789699415851020) (lf 1138821)) (node (lf 1318945) (lf 136349911810076) (lf 8560262128882793775160) (lf 1318945)) (node (lf 105015911309471) (lf 8855301945472603127860) (lf 105015911309471) (lf 105015911309471)) (node (lf 1004422578034032798) (lf 1117021358502264928) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 80999653353768227677749252) (lf 3506539) (lf 7305703369191469744150) (lf 80999653353768227677749252)) (node (lf 58827831861283) (lf 8855392004271011168284) (lf 58827831861283) (lf 58827831861283)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 1103509462792863776) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161240211) (lf 15704612970) (lf 108862389141536) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 12482838586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062962225558880396) (lf 963875879816708160) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 5903624711100845686792) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320429704) (lf 136348770959432) (lf 11140972582) (lf 972878685320429704)) (node (lf 9076626847213796245654) (lf 131956831289446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 1117021358502264904) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 7969660049559096819724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 84672327663636) (lf 1409359877)) (node (lf 1335331) (lf 8633886960198017777692) (lf 127556503011396) (lf 1335331)) (node (lf 106115691421873) (lf 954862083492184116) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442819) (lf 1103486371437723656) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 118757322850326) (lf 7527046286980775231620)) (node (lf 1417261) (lf 8634103132980131954716) (lf 1417261) (lf 1417261)) (node (lf 1035945575865442438) (lf 864793387868880954) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 16443064362) (lf 1925227) (lf 1925227))) (node (node (lf 10537312389) (lf 1116987274916986924) (lf 7305676355290286866468) (lf 10537312389)) (node (lf 3691421747) (lf 136352327729216) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 8634103152771341254720) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 6789122469836043321352) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539944263818) (lf 116557561462868) (lf 8560172049193664806954) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 864785691287486508) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 1117004865827766348) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 84671790792716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3490125) (lf 96766955749396) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 8412553052910864777244) (lf 127557845188696) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 8634112153373526245428) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 1103472078591655956) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302663) (lf 963856091224653852) (lf 7969741122048971030554) (lf 1302663)) (node (lf 103915728511141) (lf 11543511084) (lf 103915728511141) (lf 103915728511141)) (node (lf 50032947060803) (lf 954865382027067450) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726093) (lf 1103490773510832196) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546515) (lf 981884783653765174) (lf 107763145932836) (lf 10671546515)) (node (lf 1387139475112869924) (lf 126457528238156) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48933972369477) (lf 1117004865827602504) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121032761) (lf 6494019600652427411464) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506572230805) (lf 1026940568519524363) (lf 7305793455477668479024) (lf 121506572230805)) (node (lf 105015911276715) (lf 8633995055385167888428) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 9150611997831264501844) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 90169349013516) (lf 3244315) (lf 3244315)))) (node (node (node (lf 79174032212100) (lf 3539291) (lf 6125012669280108625942) (lf 79174032212100)) (node (lf 10846928735012479320070) (lf 1080949679992668188) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042054213) (lf 9150449851752004452406) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1103489670912180246) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10805715081) (lf 1105992) (lf 8560262112390119358490) (lf 10805715081)) (node (lf 4228259887) (lf 131953475846196) (lf 4228259887) (lf 4228259887)) (node (lf 8634058123378647646346) (lf 8043699256020504772672) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210993) (lf 134704670818392) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563860617) (lf 981890281211904064) (lf 101166210285606) (lf 14563860617)) (node (lf 34638441930775) (lf 136353804124246) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002017000365523092) (lf 1035947767908483144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134156258083004) (lf 7969849198544423469064) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 4228128799) (lf 1117021359777448042) (lf 8560145035292481929272) (lf 4228128799)) (node (lf 12685058221) (lf 9150611975841031946284) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 1026940568519573594) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 7305703363693911605260) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 127552744914956) (lf 1204359)) (node (lf 53330676293661) (lf 7822194192156302082076) (lf 107764890763326) (lf 53330676293661)) (node (lf 12819292335) (lf 963869282075738164) (lf 12819292335) (lf 12819292335)) (node (lf 6510288929) (lf 9150666049822886068324) (lf 6510288929) (lf 6510288929))) (node (node (lf 112709673787525) (lf 3285391) (lf 7305739397988488773654) (lf 112709673787525)) (node (lf 102816082665643) (lf 8634040082585348653084) (lf 102816082665643) (lf 102816082665643)) (node (lf 98530627489893313900199942) (lf 981884780768084022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 16443015204) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465157) (lf 16643981323) (lf 118757993938976) (lf 29139004465157)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 981890278326222912) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 6272568599774962565128) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 112156629106699) (lf 7305703380186586021930) (lf 85231410240267290920763402)) (node (lf 35737953558581) (lf 136355548954736) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 8634031101774372962380) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 6789122476433113088020) (lf 2483134469)) (node (lf 11208532131) (lf 7527091322972686172188) (lf 111063962566726) (lf 11208532131)) (node (lf 106115691323553) (lf 8855401024664405458996) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264581) (lf 1103509461182251016) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 385031) (lf 3219847) (lf 8560262110191096102934) (lf 385031)) (node (lf 26941055082509) (lf 8855473069064303984668) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 8855301948771138011194) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 16443113520) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14295408773) (lf 954862082686615563) (lf 7305703376888051138596) (lf 14295408773)) (node (lf 12282405043) (lf 14630469704) (lf 12282405043) (lf 12282405043)) (node (lf 6107586579) (lf 8855473088855513284672) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 7231862342004387381256) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 1117009264881107028) (lf 111062083518506) (lf 18143888236565)) (node (lf 16711688377) (lf 8043645201829859950636) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769431) (lf 9150666036628746534988) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178773) (lf 6272613637970259607564) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3424597) (lf 101165002326036) (lf 188423)) (node (lf 125906229436579) (lf 7527136358968959959068) (lf 15570157672) (lf 125906229436579)) (node (lf 15235326147) (lf 837769591081353270) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 1103486372243030036) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695919) (lf 1116978477548142603) (lf 7969822186842263846938) (lf 1695919)) (node (lf 130304007577741) (lf 131952938975276) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416455883) (lf 918839882200711232) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177901) (lf 1103509465208782916) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429708439) (lf 954865381221548043) (lf 8560181053094384680996) (lf 14429708439)) (node (lf 101716973740197) (lf 117661971955796) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531270608053633044) (lf 1026937269984591944) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136904835801273) (lf 7969759126551875895304) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914654638221) (lf 128649974775819) (lf 108863462883376) (lf 103914654638221)) (node (lf 855787295844221098) (lf 954857685445673004) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558295504352788506) (lf 9150666041026793046100) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 7231871351402665394188) (lf 3440925) (lf 3440925)))) (node (node (node (lf 352267) (lf 3375461) (lf 6125039690877872898070) (lf 352267)) (node (lf 127005875298467) (lf 8043699236229295472668) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 1026920777310076982) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1103475377529241626) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 14227767307) (lf 7010555469509138186272) (lf 1204243)) (node (lf 7449468971) (lf 12214403126) (lf 7449468971) (lf 7449468971)) (node (lf 182524098199620) (lf 8633995066380284166208) (lf 182524098199620) (lf 182524098199620)) (node (lf 16175169712) (lf 5682227753418909384712) (lf 16175169712) (lf 16175169712))) (node (node (lf 14563942549) (lf 1053947875249963072) (lf 7305766428382346068006) (lf 14563942549)) (node (lf 93696104730989123407855638) (lf 128657491050586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 126450683084872) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510599358) (lf 108860778528776) (lf 16510599358) (lf 16510599358))) (node (node (lf 4228112407) (lf 102265050841116) (lf 7453376419664914595896) (lf 4228112407)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 9150612001129799385178) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 792710507613519884) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 7305793435686459179020) (lf 286725)) (node (lf 14966595743) (lf 117658213859356) (lf 891813888671662136) (lf 14966595743)) (node (lf 106115691405471) (lf 7527136372163099492404) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393488019486) (lf 1053967664244621408) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1663115) (lf 3539301) (lf 90170020102166) (lf 1663115)) (node (lf 1035927981531652230) (lf 9150503880653881835548) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182341) (lf 918834385984782390) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108013067185733798) (lf 1103472079396962336) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10403094675) (lf 786443) (lf 792721502729797664) (lf 10403094675)) (node (lf 11879702695) (lf 12214599734) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 954868680561950784) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 6493884492663606050824) (lf 974899) (lf 974899))) (node (node (lf 14563942537) (lf 117657073008712) (lf 8560172046994641551398) (lf 14563942537)) (node (lf 105015642841239) (lf 15704342624) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511405016791359471638) (lf 1053967664244621384) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991297) (lf 8560262102494514708488) (lf 991297) (lf 991297)))) (node (node (node (lf 1597579) (lf 3277113) (lf 6051225691885624573972) (lf 1597579)) (node (lf 106113677910173) (lf 810733699665920028) (lf 12751585342) (lf 106113677910173)) (node (lf 35738356228129) (lf 1053941275965325364) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504023779) (lf 1103464381204840456) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 3424627) (lf 7969849206241004863510) (lf 112710479093893)) (node (lf 129205167055019) (lf 8634058096983858167836) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211393151171) (lf 1080963973644025910) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803301) (lf 1103486373450989606) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10182981059645083369476) (lf 963864887586111532) (lf 972865487824945184) (lf 10182981059645083369476)) (node (lf 132504104607889) (lf 117660629778496) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449731143) (lf 9150566950839874437184) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 675614718278418440) (lf 2040053) (lf 2040053))) (node (node (lf 102814874558611) (lf 1117004865827602443) (lf 7969822195638356869162) (lf 102814874558611)) (node (lf 11511308769138242404404) (lf 9150395803058917769260) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9076798002144061571270) (lf 981896875395989580) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 7969714097152671875092) (lf 9463472261)) (node (lf 12013854883) (lf 8633895967397272535068) (lf 127556637229126) (lf 12013854883)) (node (lf 869299194305118368) (lf 1035926877187604532) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1603338648727093284) (lf 1103478675124649996) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1187975) (lf 819740897712504839) (lf 7010483408616565243930) (lf 1187975)) (node (lf 97318390292645) (lf 102266124582956) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 981886979388538938) (lf 48933166948361) (lf 48933166948361)) (node (lf 129758144512202) (lf 1103490772705525816) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 7822230220957683957892) (lf 1026919677798285323) (lf 7305739405685070168100) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 16107044936) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 954875276826345544) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 738665113061720072) (lf 2023639) (lf 2023639))) (node (node (lf 1279039888305635340) (lf 117656804655190) (lf 8560262121186212380714) (lf 1279039888305635340)) (node (lf 1414164371814629418) (lf 8855301941074556616748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769417) (lf 9150566961834990714964) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 87970325725196) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3408215) (lf 7969885233938512265236) (lf 1368199)) (node (lf 810742502000967812) (lf 8633941003393546321948) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1103466581167652886) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473613) (lf 12080734260) (lf 8560172040397571784730) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 116560312827956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416439491) (lf 1026926274868215872) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929839) (lf 16443326538) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10134659209) (lf 1053944576715079738) (lf 11006754852) (lf 10134659209)) (node (lf 9002857885867424759972) (lf 128657088397396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 117654187327560) (lf 117112149942421) (lf 117112149942421)) (node (lf 1121530463204868280) (lf 7969786148149640167432) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8117414157133615939732) (lf 136347495694347) (lf 127555160834096) (lf 8117414157133615939732)) (node (lf 12953559227) (lf 963864884700430380) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 1053959967663194198) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 7305676342096147333132) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548899) (lf 3244337) (lf 882782500161093644) (lf 548899)) (node (lf 12819095703) (lf 126454307012636) (lf 122058139484216) (lf 12819095703)) (node (lf 12953575607) (lf 864790090944610356) (lf 12953575607) (lf 12953575607)) (node (lf 14967070879) (lf 1080990361923141728) (lf 14967070879) (lf 14967070879))) (node (node (lf 42333143932933) (lf 3391851) (lf 6494019608349008805910) (lf 42333143932933)) (node (lf 32438613270563) (lf 8412670146501176623132) (lf 32438613270563) (lf 32438613270563)) (node (lf 1026937276495052932) (lf 8043735279319965663286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 1103489671583268896) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 15436144742) (lf 104464342564896) (lf 12013723795)) (node (lf 12819226791) (lf 131953610063926) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 8855392024062220468288) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 76974940848136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 972865490509791368) (lf 9328918600) (lf 909818391576526886) (lf 972865490509791368)) (node (lf 7010591510958326464662) (lf 131956697071716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 1080990361923141704) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 7010456383720266088468) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 8043591149838238384156) (lf 111063828348996) (lf 106113677893777)) (node (lf 4362543153) (lf 8633995059783214399540) (lf 4362543153) (lf 4362543153)) (node (lf 15772475619) (lf 1103475376321282056) (lf 15772475619) (lf 15772475619))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 108861718052886) (lf 7526974222789667537028)) (node (lf 8633913991695816810634) (lf 1053928081825988636) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 963883583311200390) (lf 9150620988537844842550) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 1103509463195516966) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14295408787) (lf 1053936880133685292) (lf 91270471270436) (lf 14295408787)) (node (lf 1080969475564880016) (lf 126456722931776) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14966972615) (lf 1080969471202164800) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 6789095448238279049224) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 963886877818667092) (lf 7453367404769078444074) (lf 120409073868947)) (node (lf 136901614297269) (lf 9150404810258172526636) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061472918) (lf 1035940071327137868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 7231817308207136849932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 765693307895758868) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7822257242551085383708) (lf 13556891722) (lf 8338730055520019054755)) (node (lf 1597507) (lf 8486529193584326639668) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1103464382010146836) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302667) (lf 864776899690758172) (lf 87971265249306) (lf 1302667)) (node (lf 103915460059301) (lf 116559775957036) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532535098123517960) (lf 1080966172667084858) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 129207784521898) (lf 1103509464403476536) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10256777031044682629126) (lf 1116991672963498036) (lf 828752498772082724) (lf 10256777031044682629126)) (node (lf 6863008549520194945170) (lf 119860458373196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1026932871938015304) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 91268592222216) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506840682651) (lf 1117010363385823243) (lf 8560118009296671146032) (lf 121506840682651)) (node (lf 105016045559979) (lf 1080958476085690412) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885013) (lf 1080980466318442580) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 6272631652368769122316) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 127553281785876) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 85768350007324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021443) (lf 864791190456238134) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798918) (lf 1103475377260806166) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731940489) (lf 12886007872) (lf 7969903251635556663322) (lf 9731940489)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 1116998268757803072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 16443572328) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12416458903) (lf 918839886428602432) (lf 96768163708966) (lf 12416458903)) (node (lf 9002857885867424645268) (lf 14362083414) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 1117010363385823304) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 8560117987306438590472) (lf 1941725) (lf 1941725))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 7305766438277950718008) (lf 1302559)) (node (lf 12953559221) (lf 1053936877919010860) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253801626) (lf 9150621006130030886998) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162407) (lf 8560054939110678544396) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 111060070252556) (lf 1204357)) (node (lf 35736342749213) (lf 6715389547731715719196) (lf 972878681964478520) (lf 35736342749213)) (node (lf 12819325111) (lf 9150449850652492824628) (lf 12819325111) (lf 12819325111)) (node (lf 6510338137) (lf 1117024657037197408) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000833945388945089052676) (lf 3539307) (lf 96767089967126) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 9150539909450900865052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 47833655337027) (lf 963870382258569270) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500755017) (lf 1103483074781839396) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7748434236364146507923) (lf 16107044875) (lf 7969885240535582031904) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 116560715481146) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1062970472097464460) (lf 8412679173491640680512) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 6789068426640514777096) (lf 2007219) (lf 2007219))) (node (node (lf 972878685320413320) (lf 954875280517398604) (lf 8560262118987189125158) (lf 972878685320413320)) (node (lf 9076653869361651826838) (lf 136354877866086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 1117024657037197384) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 5903633720499123699724) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7969687075554907602964) (lf 2483101701)) (node (lf 2617548835) (lf 9150395794262824747036) (lf 13154238532) (lf 2617548835)) (node (lf 106115691421857) (lf 9150539922645040398388) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442787) (lf 1103489669972656136) (lf 15772442787) (lf 15772442787))) (node (node (lf 253969) (lf 3506553) (lf 122055857782806) (lf 253969)) (node (lf 26941055131685) (lf 8855464061865049227292) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466157489704943750) (lf 7822284280641524072506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 1103500667370799146) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147990677) (lf 819754097556504628) (lf 93469494558756) (lf 12147990677)) (node (lf 3959857203) (lf 13690830920) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 8855464081656258527296) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 87970057289736) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 1026937272601968724) (lf 108863060230186) (lf 8043618171440365453450)) (node (lf 12953526453) (lf 7527136367765052981292) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 9150611993433217990732) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211535) (lf 7969687071156861091852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3539277) (lf 7969786154746709934100) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 8855274910680699322396) (lf 14496415832) (lf 10773348927598900822020)) (node (lf 13356277955) (lf 9150639001836842729524) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 1103473178103300116) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695879) (lf 963856091493089308) (lf 8191102050933888303130) (lf 1695879)) (node (lf 97318390243469) (lf 125355869110316) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979623499) (lf 8043744288718243676218) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 16443277380) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282159251) (lf 100064887046198) (lf 7969876235535350530084) (lf 12282159251)) (node (lf 1387139475112869908) (lf 128656551526476) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972254741) (lf 963886874261880904) (lf 48933972254741) (lf 48933972254741)) (node (lf 8120901689) (lf 7231889363602151653384) (lf 8120901689) (lf 8120901689))) (node (node (lf 121506572230797) (lf 1117012563684425818) (lf 107763951239216) (lf 121506572230797)) (node (lf 105015911276699) (lf 9150503889449974857772) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 8634112170965712289876) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 7969732107153134878732) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138699) (lf 3162463) (lf 84672461881366) (lf 1138699)) (node (lf 10847144907794593103878) (lf 1116978477548503068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 918834384642572342) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 16442900502) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456905) (lf 1138760) (lf 6494019613846566944800) (lf 11879456905)) (node (lf 7449485359) (lf 136351522422836) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 918839883542921280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057856689) (lf 134705744560232) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139159) (lf 105562176749632) (lf 7969822193439333613606) (lf 14564139159)) (node (lf 31339772698647) (lf 14630518874) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 1080983764853276744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577716415) (lf 7453367386077380771848) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375612447) (lf 94568469331996) (lf 7305793459875714990136) (lf 6375612447)) (node (lf 12685058205) (lf 9150620983040286703660) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 1053962166686449754) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 96766418878476) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 9396142092) (lf 1335431)) (node (lf 10625612834976808796176) (lf 774704904257503260) (lf 8560172060188781084734) (lf 10625612834976808796176)) (node (lf 12819292319) (lf 981883680853655604) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 9150666050922397696102) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3309935) (lf 101165136543766) (lf 95118293082253)) (node (lf 129204361732267) (lf 8855401011470265925660) (lf 129204361732267) (lf 129204361732267)) (node (lf 98531217785703672605851654) (lf 9150566945342316298294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 1103500666968145956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 16644137080) (lf 122056528871456) (lf 46732801187861)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302214727) (lf 8412697187890150195264) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 112159514951756) (lf 96768432144426) (lf 85232590831888008332066826)) (node (lf 66524279136309) (lf 7084360466799689891884) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 8855392030659290234956) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 82472767504396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 7010483405318030360596) (lf 4630618117)) (node (lf 11476967587) (lf 7822239228152575868956) (lf 8560199086184591867974) (lf 11476967587)) (node (lf 106115557171377) (lf 9150548929844295155764) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 1103466580496564236) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 3416479) (lf 6051252716781923729434) (lf 385055)) (node (lf 1351106279510458404) (lf 8855491083462813499420) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57730333745223) (lf 9150449853951027707962) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545428901930) (lf 1103509463866605616) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14295670933) (lf 963869285364187188) (lf 96768029491236) (lf 14295670933)) (node (lf 12550840499) (lf 786504) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 9150620994035402981440) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 7305649318299359805448) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 1117009263874179083) (lf 7969903260431649685546) (lf 18143888236557)) (node (lf 1116998273120780468) (lf 864785692898099244) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526426882121) (lf 963886874932985940) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195157) (lf 6789122472035066576908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3473749) (lf 7969822183543728963604) (lf 319495)) (node (lf 99517413499013) (lf 7822284264148849655836) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 7527109351664846848054) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1103489670777962516) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 8191183115727181119514) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206509478091) (lf 954868679756546112) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 134703328641092) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429905047) (lf 963872580610506763) (lf 111061680865316) (lf 14429905047)) (node (lf 103915996995749) (lf 119860995244116) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531272257522401300) (lf 1035944469373550664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521933528) (lf 765686710825992200) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 121506840682637) (lf 128652189450336) (lf 7969885249331675054128) (lf 121506840682637)) (node (lf 855787295844221082) (lf 8412670155297269645356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 981902372954128470) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 91268860657676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 614411) (lf 3391845) (lf 87970996813846) (lf 614411)) (node (lf 127005875364007) (lf 918820092333621276) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182403) (lf 1035927976699035702) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108013067185963206) (lf 1103486372645683226) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1543675923) (lf 14228217940) (lf 7305703374689027883040) (lf 1543675923)) (node (lf 4228243495) (lf 112162400469046) (lf 4228243495) (lf 4228243495)) (node (lf 182524098199564) (lf 8855355995265201438784) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175136944) (lf 5903588682303826657288) (lf 16175136944) (lf 16175136944))) (node (node (lf 12416360585) (lf 1080969472745799744) (lf 7969849215037097885734) (lf 12416360585)) (node (lf 101717107957927) (lf 131956025983066) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 128649974775880) (lf 48934106488855) (lf 48934106488855)) (node (lf 1818814) (lf 111059801817096) (lf 1818814) (lf 1818814))) (node (node (lf 6375596055) (lf 105563585773596) (lf 108863999754296) (lf 6375596055)) (node (lf 35738356244535) (lf 7084387492795500675124) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 9150621008329054142554) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 7231952416195958210572) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 7453367388276404027404) (lf 548869)) (node (lf 10671579287) (lf 119857237147676) (lf 111063023042616) (lf 10671579287)) (node (lf 12953575611) (lf 7822284277342989189172) (lf 12953575611) (lf 12953575611)) (node (lf 122610245099727) (lf 1080989262411497568) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1155085) (lf 3408231) (lf 738672809643114518) (lf 1155085)) (node (lf 8486322024707295297670) (lf 7896161312436369653788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839618) (lf 8412634131997808754742) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108012517094375590) (lf 1103475377931894816) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013707411) (lf 1138784) (lf 101165807632416) (lf 12013707411)) (node (lf 12819243183) (lf 125356540198966) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 8412670166292385923136) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 6789032397843495747592) (lf 811091) (lf 811091))) (node (node (lf 14564139169) (lf 119852807815179) (lf 7453376409769309945894) (lf 14564139169)) (node (lf 100617327796375) (lf 16107044960) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110882003) (lf 1080989262411497544) (lf 122610110882003) (lf 122610110882003)) (node (lf 925793) (lf 6051198665889813790732) (lf 925793) (lf 925793)))) (node (node (node (lf 1335443) (lf 3359035) (lf 6125012668180596998164) (lf 1335443)) (node (lf 12953329823) (lf 7527082315773431414812) (lf 8560262132181328658494) (lf 12953329823)) (node (lf 35738356162593) (lf 1080962874132201524) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 1103466580228128776) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552835717) (lf 3473779) (lf 8560145016600784257046) (lf 112711552835717)) (node (lf 129205167022243) (lf 9150566931048665137180) (lf 129205167022243) (lf 129205167022243)) (node (lf 127007486173379) (lf 1116992771199860790) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117024664621465828) (lf 1103489671985922086) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182981059645553156100) (lf 94564442800139) (lf 1044923081863004192) (lf 10182981059645553156100)) (node (lf 864788446912544912) (lf 119859653066816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449862223) (lf 1026926274868412480) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 5903651732698609958920) (lf 2007269) (lf 2007269))) (node (node (lf 120407060603027) (lf 1117004867103031372) (lf 8560118005998136262698) (lf 120407060603027)) (node (lf 1405189058732695604) (lf 819749695013699628) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8191327264458147414166) (lf 8486484170782192386124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 6272586616372495335436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 8560009907512451268628) (lf 10000343173)) (node (lf 15235080355) (lf 8855256896282189807644) (lf 13288456262) (lf 15235080355)) (node (lf 869299194305052832) (lf 1053941275965521972) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108474425541) (lf 1103483073171226636) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302673) (lf 819740903416971292) (lf 7231844337501482516506) (lf 1302673)) (node (lf 103915728511147) (lf 105564659515436) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259970569) (lf 102261024423994) (lf 57729259970569) (lf 57729259970569)) (node (lf 129758144512170) (lf 16443179064) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 1237015) (lf 1116991671687872519) (lf 7453313358275015016484) (lf 1237015)) (node (lf 12282388627) (lf 16643981384) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 963882476215304264) (lf 14430134467) (lf 14430134467)) (node (lf 2023607) (lf 6272640657369000624136) (lf 2023607) (lf 2023607))) (node (node (lf 1279038238836817932) (lf 117654187327499) (lf 972870985383084074) (lf 1279038238836817932)) (node (lf 1414164371814629402) (lf 9150449846254446313516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136903762043093) (lf 1026937269984690260) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 7969714092754625363980) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3424599) (lf 891794097462362132) (lf 1630343)) (node (lf 1026919682631049378) (lf 8855301932278463594524) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8338874188302428700867) (lf 7822284278442500816950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1103469879702585366) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 12214919222) (lf 108861986488346) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129206509461699) (lf 1035933474257174592) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143666995246) (lf 1103500669518282826) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12416376981) (lf 1080966174479351866) (lf 8560262117887677497380) (lf 12416376981)) (node (lf 9002857885867424759956) (lf 131955623329876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237829) (lf 1026938369496236104) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007277) (lf 7305739390291907379208) (lf 2007277) (lf 2007277))) (node (node (lf 8117414157133615939724) (lf 136348770959456) (lf 11812061232) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 9150548925446248644652) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 1080981565830070358) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 7453250294686092181516) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 108861046964236) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 128653330300956) (lf 127555697705016) (lf 14966579351)) (node (lf 12953575599) (lf 8412580087702768582708) (lf 12953575599) (lf 12953575599)) (node (lf 14967038159) (lf 1117019159478976608) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217674757) (lf 3441003) (lf 7305676347593705472022) (lf 42334217674757)) (node (lf 58827831877675) (lf 8486457122796149047324) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412670172895966150788) (lf 954863183003811894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 16442982432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161207443) (lf 15435874315) (lf 7969849211738563002400) (lf 14161207443)) (node (lf 855780697969082534) (lf 136351656640566) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1062970472097464516) (lf 9150539929242110165056) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 7969624018563054534664) (lf 2023669) (lf 2023669))) (node (node (lf 972878685320429716) (lf 128649974579211) (lf 118758396592166) (lf 972878685320429716)) (node (lf 9076653869361651925158) (lf 136354743648356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 1117019159478976584) (lf 122610110881943) (lf 122610110881943)) (node (lf 3187075) (lf 7305577262904345001996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7231817312605183361044) (lf 1089541)) (node (lf 12953329809) (lf 810733701276532764) (lf 8560199085085080240196) (lf 12953329809)) (node (lf 4362543137) (lf 9150503893848021368884) (lf 4362543137) (lf 4362543137)) (node (lf 15504007363) (lf 1103478674856214536) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 891795196973989910) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 1080949679992864796) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035941177349128326) (lf 9150639002936354357302) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 1103478677137915946) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 99516339626131) (lf 1080958476085461003) (lf 747687705479266340) (lf 99516339626131)) (node (lf 1080969475564863632) (lf 128655746220096) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122059683872966) (lf 1116998268757999680) (lf 122059683872966) (lf 122059683872966)) (node (lf 8121147495) (lf 84671522357256) (lf 8121147495) (lf 8121147495))) (node (node (lf 6862900449933387776138) (lf 981901273039798283) (lf 107763548586026) (lf 6862900449933387776138)) (node (lf 12953526455) (lf 7822257251347178405932) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1053954470105055308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 7305604284502109274124) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3440973) (lf 7010555462912068419604) (lf 11074117765)) (node (lf 1351717) (lf 7896044218846057807900) (lf 1044946171607187530) (lf 1351717)) (node (lf 4765294659) (lf 8634103146174271488052) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1103466581033435156) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1433739) (lf 85771235688476) (lf 7969714100451206758426) (lf 1433739)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1116994970222919738) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 16443228222) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256777044238822162438) (lf 864791193341919286) (lf 7305793448880598712356) (lf 10256777044238822162438)) (node (lf 1482805) (lf 13690994764) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1035940071326974024) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 7969741112153366380552) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 119853210615819) (lf 104465416306736) (lf 86322065875085)) (node (lf 105016045559963) (lf 1116987273641525292) (lf 105016045559963) (lf 105016045559963)) (node (lf 136354006221012) (lf 1117009263874277460) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162395) (lf 7231862344203410636812) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205138888510980100) (lf 3473755) (lf 9933013012) (lf 9740205138888510980100)) (node (lf 1026919682631049348) (lf 1026906483658915868) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 8412580088802280210486) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214755541699262988326) (lf 1103483073842315286) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10805715085) (lf 12885426187) (lf 118757591285786) (lf 10805715085)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (node (lf 8634004080183119200394) (lf 7822338327135587500096) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 2007150) (lf 1974385) (lf 1974385))) (node (node (lf 14563942551) (lf 954868683179196480) (lf 7305739406784581795878) (lf 14563942551)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 119853210615880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941693) (lf 828737105609293832) (lf 1941693) (lf 1941693))) (node (node (lf 2214846491) (lf 1080992560946429963) (lf 104465953177656) (lf 2214846491)) (node (lf 12953559213) (lf 1080958476085887020) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 9150639020528540401750) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211559) (lf 765688909849247756) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 118756651761676) (lf 1335429)) (node (lf 53328528793629) (lf 6862963500321660567580) (lf 8560289150480558047288) (lf 53328528793629)) (node (lf 12819325103) (lf 918833285130944564) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018337) (lf 9150621013826612281444) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 8560081966206000955414) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 8043744272225569259548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 47834058006599) (lf 8486466144289054965814) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 1103486373316771876) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1220629) (lf 16107266160) (lf 891800694532128800) (lf 1220629)) (node (lf 11216124835161333678096) (lf 119859250413626) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8707854107422429315212) (lf 8855401031261475225664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 81372987424776) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 963882479772155980) (lf 6789194546121779052586) (lf 1269787)) (node (lf 9076653868811560468630) (lf 131957099724906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 8043735291414593568844) (lf 122609976631495) (lf 122609976631495)) (node (lf 3285391) (lf 6051207673089068548108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 6051252713483388846100) (lf 4630585349)) (node (lf 2885984291) (lf 7084369465202851627036) (lf 8560289157077627813956) (lf 2885984291)) (node (lf 106115691389105) (lf 963869282746941492) (lf 106115691389105) (lf 106115691389105)) (node (lf 8634112179769926238370) (lf 16442785800) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385041) (lf 3539321) (lf 127553416003606) (lf 385041)) (node (lf 26941055131661) (lf 9150611967044938924060) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964805) (lf 864793389479493690) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 134701583810602) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14295474325) (lf 864790093830291508) (lf 7969759141945038684196) (lf 14295474325)) (node (lf 3959873587) (lf 14227767368) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 9150611986836148224064) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 6272631650169745866760) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 1053958870366240852) (lf 7969885246033140170794) (lf 8043618172539877081226)) (node (lf 136902151184565) (lf 7822284272944942678060) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 9150621000632472748108) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 6051252709085342334988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 8560081965106489327636) (lf 13221798021)) (node (lf 99517413499043) (lf 9150422815860589019164) (lf 127558247841886) (lf 99517413499043)) (node (lf 13624713411) (lf 9150666023434607001652) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1103475377126588436) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1433759) (lf 981870486713761803) (lf 7453313352777456877594) (lf 1433759)) (node (lf 130304007577765) (lf 126455380754476) (lf 130304007577765) (lf 130304007577765)) (node (lf 99739700883462732043010058) (lf 1080966172667281466) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 1103500669115629636) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429642899) (lf 1116992772475125814) (lf 108862657576996) (lf 14429642899)) (node (lf 1387137825643986964) (lf 131955086458956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 981901273039798344) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 13872496543862660726840) (lf 7305676339897124077576) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521223348365) (lf 125351037239307) (lf 7969876242132420296752) (lf 88521223348365)) (node (lf 105015911211163) (lf 7896161321232462676012) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 9150621005030519259220) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 8560027917512914272268) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3318163) (lf 7969687076654419230742) (lf 106507)) (node (lf 10847144912193109417990) (lf 7822338307344378200092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042021381) (lf 954863182198407222) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608413863) (lf 1103500666028621846) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 13690830859) (lf 7305676353091263610912) (lf 11879587985)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 8412634137495366893632) (lf 1679437) (lf 1679437)) (node (lf 16175169768) (lf 5460866824533992112136) (lf 16175169768) (lf 16175169768))) (node (node (lf 10805747849) (lf 105562445185088) (lf 8560118003799113007142) (lf 10805747849)) (node (lf 34638307581975) (lf 125358956118106) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 1117012562409111624) (lf 1761367) (lf 1761367)) (node (lf 2015454) (lf 107761266884616) (lf 2015454) (lf 2015454))) (node (node (lf 2080595991) (lf 98966515908636) (lf 107764488110136) (lf 2080595991)) (node (lf 12684992669) (lf 9150638997438796218412) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 1080983764853325914) (lf 14832853149) (lf 14832853149)) (node (lf 3162411) (lf 7969786150348663422988) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 8560262104693537964044) (lf 1597575)) (node (lf 10625756950164884652048) (lf 8633850931400998748188) (lf 108864402407486) (lf 10625756950164884652048)) (node (lf 7084410014100092207262) (lf 98962489540660) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 9150666053121420951658) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3482023) (lf 7969822184643240591382) (lf 112710479126669)) (node (lf 102815948431523) (lf 9150548916650155622428) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217821732469624815622) (lf 1026920777310273590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 1103509463061299236) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 46732801122309) (lf 810742500255236140) (lf 127554087092256) (lf 46732801122309)) (node (lf 106114751766673) (lf 12885491776) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 8486484164185122619456) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015243) (lf 7969786166841337839658) (lf 85232590957989897410068490)) (node (lf 66524816023607) (lf 810742497369554988) (lf 66524816023607) (lf 66524816023607)) (node (lf 122609976533143) (lf 9150539935839179931724) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 8559964867118130970636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 7231844334202947633172) (lf 2483200005)) (node (lf 12013838499) (lf 7896026204447548293148) (lf 909835983762571334) (lf 12013838499)) (node (lf 106115557105825) (lf 981883681256456244) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603338648727339076) (lf 1103469879031496716) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647215) (lf 3383707) (lf 6125039693076896153626) (lf 647215)) (node (lf 1351106279510458380) (lf 9150638988642703196188) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933166964745) (lf 918836583665827898) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 134701986463792) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 99516339626117) (lf 963869282075574283) (lf 7969786163542802956324) (lf 99516339626117)) (node (lf 12148170915) (lf 15301640264) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 8855491103254022799424) (lf 14698586323) (lf 14698586323)) (node (lf 16712130775) (lf 7453223270889304653832) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 1117009265149542484) (lf 8560199070791429079082) (lf 15944730714125)) (node (lf 34638576115739) (lf 8412580083304722071596) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332425) (lf 8855401042256591503444) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227925) (lf 7010483400919983849484) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581639) (lf 3490133) (lf 8560117993903508357140) (lf 581639)) (node (lf 125906229502117) (lf 864776896805077020) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 837769592691966006) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 1103492969312894996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187857) (lf 11543085067) (lf 7969849208440028119066) (lf 1187857)) (node (lf 130303739076749) (lf 100067638165556) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410282221763) (lf 963875879145504832) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 16443293766) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782145171) (lf 981886979388424203) (lf 7969903257133114802212) (lf 118209782145171)) (node (lf 99517816152213) (lf 14227865684) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 1053958868151468104) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933496) (lf 7231916385199915925512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572181645) (lf 131950455947360) (lf 891809490625151024) (lf 121506572181645)) (node (lf 855787295844155546) (lf 8486457131592242069548) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350171) (lf 9150566962934502342742) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522845) (lf 6494019602851450667020) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1155211) (lf 3424613) (lf 6125057705276382412822) (lf 1155211)) (node (lf 819750800901554310) (lf 8412634117704157593628) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 1080963973643829302) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108013067185963174) (lf 1103489671180615706) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1812111379) (lf 14362402902) (lf 7453277327278972731424) (lf 1812111379)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 1495237412451287052) (lf 9150503900445091135552) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506990739632) (lf 6051162634893771505672) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 14563844233) (lf 1080969473014235200) (lf 8560145025396877279270) (lf 14563844233)) (node (lf 105015777091751) (lf 136354072559706) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 131948912312392) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510599358) (lf 118756383326216) (lf 16510599358) (lf 16510599358))) (node (node (lf 10805829787) (lf 10469572636) (lf 7969885253729721565240) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 837768493180338228) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 995415378645057692) (lf 9150639022727563657306) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3375405) (lf 101164465455116) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p37685 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ce03384b2895b019c25652e78e7a4b9a94ec72b25394a5e22e9296a76b0124942526180ca49829acc2dd0ee501ae9ac806aa76718cc01653b1902e201644f8804a67b03a499e47fb87de0b8a0f1c6dd0ee507860f1877103c11f1e3fd88ad0f8e4de29d7c04501da4a0a9bcc1f900ba0ddc9bc44b580ce12d23fac0e90fe94eb63b88442a7570dd43fa47f18fe222b441947cf91721f3a9d4c37515f14e9e03b80e5057600ec049414b81fa052a9a1c0fd26854e96082802ca747080406e53a182aa04529cfc23b04d14e762968686a73703d49ccc01d002e01ca3e0c89b0f814c8606e80f101ee07aa443c8390f3d20ee02c806a8cdb19b4451888680e3016403847b985ee4c823dbc08306060372278c08509e11ece19180dc818303043dc814c800f03043d987b7117222b43cf883b00da001c24d44f5810a13d29cbc065060a03729cac3770fe94e4e0188096a7231ecc06048a3917a228c386538f847a0baa9a8c059006a01aa406c7a310194cc63c5821e8feb01649a888770fea09cc005800526614d4602c87a70f964d423e9d3470fa54ce600780c126721e423fec8770ff94e361358841847a0b9a41ac83510814c169829360a717013c1679389847a09923dac7b501814e1e019805901ce06ec03687bd02414e160788326a6b34d6410e538386fe111a9c0c23b26814dfe11d8264a6fb0164070809300da4dee3d187aca6f304040a5429587820a529bbc5370c06175a98cc06526314dd603d8294905322f441447b18ffa21dc3d8537381e20b54193537194ca1e1455f535380fe03c416a9352a6df0c1413f536d8b5e05bc2d2536b82ce4da60b18444a6330c1498c536782c60e4242cc8bd10b14d9619a8354a6c70cd41e35361866a0d4a9afc44b263b03bc98e47bd8f7a22ec3d0479981da1e623fbc8b90fed4d7611c866b04f14d6e45687f0a6b31f943d1c8ad0f454cf602e933c904f22fc41347ab91761eaa9abc641264f1c34993887aa6a7013c05547f991761fe23f6c05d26a51e6603f804501551e3e022804703d101be3f687f50f1e1e643cf883f00dd4d163db80c080df4d140375355818212743db88ad10754d4e11c82748f2f016c3cb535180d6000c0a5534f80924a0a9a6c1010f2d4d2e02d814aa6931ee406047978f2e03029a3c8ad0f8d1ee63e388ad0f6d1e5e3cb87b8901f1e644075345800e127298ec07f03ae4c729a1c05b06a20e8c0a588210f8722e43e15341861a01941bf827e8fab226c3ea47c98456112a3cbc7970f92052a996d32d0fd94cfe0fb814aa67b00cc035533b91721fb23e8c8bb0fa120e645c8838a67322ec3da533780f60bbc21580eb263f0874060931f0fc106ce04081b2a66b031c19353338f92226c3f95331829601ac997c7c3265b22e43cf532b843a04843f1932991761ef2993c8bf114109be041826ea52b021494a47e78fce08dc992c351007e094a991c7990fe9223645e888c84df0c2c156426784ce005c13741b7810206da990c23904e506de08581b6a63f22e43d9531d809a02aa98dc065061a4c6611d827ea62f0194186823b05014c5600c931380560992988c0f50655207e04081b68f371e6c40f52f3a5e6209a987c7290b8e1d82986c245048e1c8a966c3f10bfa4b32985c15d07254c2604f8518a60f06640e153059162204e45e8812a6031cac98053038e6a12642c0530186760d9a97fc7410e4a0ec43b052fda53200b297dc3eb026a4be240ec8bf10394be6392833d07720d9a97bc229026e079297ac7290a7a17242fd81370add4bce45f8810a5e31ca419e813d06cd229629a855890d7229438647db8fb6216e459885a8fb321ac45f87d8a5df1cec3bc479d8f3a21ac2ea52ed90e221e441752eb90ae4ba645f886aa5cf1c94351875ca5cb03dc19352e383320f22970c5d725bf1c3443688b311494b762c092db90ae218e45f8862a5b30eec22552d7a59e1c8a96ac7db102b22cc40a52d3888e4b46192831d01b94b3e01380290c6d4b36116809f03cd49be388926ea5970fc43b952c986160aa2963c30905554b162fc86dd08fe143a961c6d30bea138c28752c18b6a4afe2998556a57b00540148488a577402c15d91d6a57308fc11e83e0a56f0f741f092b5810608f418582aaa56708f416682a8a563101c1ee45ad88ba16b2957c0850a52117427a52ad9efe3e0425e8f7aa5570fa41f052a9818e032c30987450b554a9e1f78772a54b019c2578749095920f641e92a391361f22950c4af253f19c433a8722a53b0f9c19e83648b43083c2d0874702c14a6e06880d500594a6611f82410e454a5e033852909594a5629584f4a52704242a752918e2e1c742d4528f840a184a3b1c73d0ec54a363a28de890eb22e443a528b978e0fa465e47658e4a1d92944c7250e761d82943c0d704614a1603080f500e54a0e0308072a50304ac12b802ca4ff1cec3a186a68b5b021429484ec8b4f16b438c85a6a4fb019c22a84aea4f7151c2a487210e260d9493cc26304b600b293ac6e124e949de2cc8587031d49d638992738bfa0fdc3b952718e2649be1f8926d8bfa1dca935c243055121f645e887ca4d31c8438c820704120e42933c4d50bb5499608981b09b7f36fc6e685b71bcd36fe2dd85c11b7d498e2a08543005949861218309050d497e30185370ba949762dc84990995) (ReplayFast.packedGroup 6 0x14fc2b754c3867a0f82a60c85910fa18fc3838556a97f14fc2b954bd876a0db2a5dc1a903d152e60ae874d0b5d52de3a68390a96b14f42b854b391221afaa58c71d0cb2195c02b8459091152be29e856ea95b0fb43b954ab86760da2a54c3ed06cd529e44587fea94b11fc32e54a3a5e64d92a50c74d02ba0e42a4fc2a32555527631386c4a93717d427185e8a93317dca4a54978e9a05742e485a8a92b06a42f554938c5600b2a48c86d10b61562a47c1410ae5523631586290059522e29f85e88f670c6c3d9548987d21dcaa43c1370add521608e81c6a90720241605481879e1dcaa3fc2a30d8d51f60c081e4a8f7189c32c547985460f6aa3bc3210df551d619a83c8a8e708f4155547180fa01dc27e546f80fa01eca35546d8eea0f72a35c6210d7d51a636d92a6a8cf14d42ed546580fa148443c546380fe03bc06e5461802a0992a2fc5fd259a0fc406e807f03cd51763b787710a1d516e2fa85eea8b3115425647ab843a1eac049545780a202b2a2ac36100a609aa7fac0e101d23fd27f8c2f506023fc2912d1e705e64892a29c03900b6038ca27814b28a31f0c3d4544f8382024aa26c72b0e4e09aaa25c62d0d89512607284f9007a025aa23c0370976475e24e8887910e01b28e9d1d723ba13148e951d7897612fc8eb5445808a02b2a21c5450bd15106103810b035d50fe2f29264a87b1d143bc543b860e4fac195543981261eac10f543782220cf40d7543581ea50ce02592828b170584a1681950b1617a2a18c42703e601aaa17c1fb06ee4d2aa16c1610b1e0652a15c10503fe07240d7542984ce0fd4a13c26704d20cfc1b353df8da24f7aa12c1af0366044c2f453b38c6a4ecaa11c76f0ded50862fd8772a83f0b643b9541d8bfa02baa0dc7470eed5066230845f0e45505e1fa8364a6670ddc9bc933304e550569e083c4a8274ab42445411887e1dcaa07c86b10da1752a06c307064d502e18380f708760c9aa04c23526a24cb4139540786760d929d8d3b105794f9e07f93e6a80b14b425a540380c6083406e5401887a1dca9ffc6d30d954ff63138656a7f71b3c36453f9904a1faa9fbc04725054e8e03193a2a79f03849e753f58422107a9f9c3c103f2066a9f8c3f70db60ba29f7c40501b94fb631686caa7d71b643b953e9820605823f1c03310751eae3d587e2a7cf00fc1a88120a7cb4ab424653e390a213ea9f0c375267d0e2e1c583850e454f6629693d8a7bf189c36553dd812604843df87aca7b70dd499f933304ed4f662cf84b2a7af14b425642e585ca1ee29ead3c302414f4e19a83c4a7a317e42b753cf806220ea9e6c35b04d54f2e22a8488a79300ac24553c7a53209a29e2c7250ee54f0e3e187baa78320c438653bf8a5a49f29ded2b904c9003e3e0800ea777115425a53b98896107a9dbc5f90ee54e4e0778230a7231e5440853878e8a1dda172c7f3104a0e8a170c2e50ede0b8216ec04f01de0b740edc1db01554df636986d9172d0e561ba839490d321a4453535d8f864cfa9acc093116722cc3d6532f88aa12323d3c6d505cd0c563d3880f062a1e2418952ad88b6116439152a185be4d62940c83b265e4cfa45fc203046122f640e881091774c8c3d3883a917314d4237855691671e8c41d43958f721fcc951933e871b0e3438d8394915b019c950406f80be01ba455c13925010a5603d82949153017c9ae489f81fe4e1a44ec07726f9226e34492ac829707c40a5407380ce01ca44bc0772725168603185a080db0164036419b80f2066a139c05d04e5025e03b8096833b01e40ce419f80f2067a24fc05f093d127602f849c812701dc04944d980fa136224dc05f0935128e02f84a28943017c250427980ba09e213ac05d04e909de02e8276829b016c0a6414f80b6053a0a8c05b02a1135e03e84d6812b01dc04a429780f60a5a435c8b310d5219e459886690ff22cc43f4801917a20023c9c8ad0f251efe45687be90f322e49c8478d91721e32424c8b9112d20de45c8848906320dc418481b906e206a404c83710111f7e41b87de90e321e4438486990f221a242fc87910bd214e43c8852908f21e442347dd90f21f72448c89f1121222644f888890a3227c4284845913e2112440c89f11011e5645f8794911722fc445487790ee2272412c89b10491e4645d87908fd322ec3f4470d91561c32453c8a90e192286453870c8f2b2284386400f8f2a003a3c9c793001d1e463c8800e8f1b1e34007406b81ce016403547b980ba1ee299fc10100b64cfa97bc5fb25ed4dbe032936ea61f1cfc98752f987ce4be2978c3e725e14b1e04192c6a593020c96447638e4a1d8a959c083256513b604284ec816701fc05940af80fe02ba32cc7270cb10da6395836886d71cac1b5427f80ca09fa277c08509dd13ce04284f2850f0194143428380ca0a0a140c06505010a1603282848563020c15842a981060aa2155c08305550ab604182aca4d7020c93542af81060aba3aec7250eb915be394856e895f019c257416180c60582056c07f015902ae03f80aa816301fc05846578e4e195a32fc7270cbd196e393865a8cbb1c9c32e45758e5215d22b8c7290ae115b6394856c8ae71ca42b943678e560d9a1b6c72b06d90d9639583648ebf1c943af47618e4a1d82932c08124c906c604081b0835f02040d741b5810206d2258c0670961)) (q (ReplayFast.packedGroup 6 0x41e41ba90d480eb01d42bb80d1019a0a2e30987768117033c011827e80eb04644a7808b11c2023c042807f004a004c041848900ea23444ca898301223fa4804828f08e226da03ac075011f021403f80250026023c042807f0dba1452047c48d0a21022e81c873b0ec216c44a788e90e720cdc03f80250026020c3b685f50912022c4c6892911b226cc4ce846f012214ccab589dd1fc5022e2fa894f004a004c81c873b09121d7c08c807f0f0e238403a88d1132a26e44c180910d4a26d4238900880eb23e42bb80d100fe01d4012801301060204256848911ea11bc87090a9235e48a480481f70202016c145828d092a125c047808b267155b681c95549f431b3c7d0556b810a020c9ef86cb13b21874ab4c4752acf229cab2c85f0aad558e42f88a6a0771b5c3b949b7936e4f7c4da502b8bfa14527c5d03b205606f47c555618c8255764408816aab30fbc03f80830642432a8d2c33306a93e1e81b81bd1f0d40e61dd8fbfa6f624727ddc6210c813e2614780831f7e3e240de81bf20713e267df807f01063e240dd8fbaa1db1b7c13550c189aa17524a7c085010217cc4a7503da5b61562813c621051e408e26a86be9f4b15644abc35512a7206c430494f8a7e17ba45ec22b03cd04669bd8119117a0eec48e48bda6f6033401081612aaa24722cac5d7023718043bd411982324dec45e8021019a0584067841f0b2a046c46148cd8d4a1d722cad5552abd046e0b68167023504669bd88bd11d600840668161019e030c011808107f643044a988cd033216543a28231234a255c2e5877b2ab6167c0b88167077243b413f8fa500ba409c4a789350436408c79390c9097e0462813c3fd11e13e9603f8081217e409c0e08fa492af255c1fe89808b2b0fec01080cd02c21654066802102c24dec81e891ca95b0fbc03f80130106008c953936ba89a0ba2865c6db05cd4316448882c919b231c46e83fd0b9640f446650c1804203347d58160a07b0eecaad495393aa254c2e583fd2ab60eec4b95029910218fa7dfc07f010602047d390c1038240a27d8c0cf01860caa7d5c0850102554a4eec28f13b93e8604280830d913e363b8936a9e4b1a5c48b411b80fe0204792811a8b2b16542c7877a9e4b3e3481e81bf1f7d046e7d590c48233021403f80750106020408d811921963e847d88fa51df63e9c7d782191e49432e0428075010602040e090c121963c9c85f90c901c23c96036823908a63c92876c07f010243b481a537b8f06241a911d3b5089546f639594aca1db433c0e08fb48f1b08e43c649718f0625da4b6c5450bdd2556018806d26f6225a45ec8eb004203340b095592ac255744b8896d2aba03344758147019e01fc04083fb083e08ac0f08117026a22f43c18954917b22f43c18942917b1ccc19b839d06aa22f41bd496d92da436e1f8897b845611124b8c07f01021db43b781e702c607a24b6c08525ea020c04090db0e560fd409a83670ee61c7c2fe85f70d961e144b8896d12e625ec26a91bd24460f0487650dbaac6436c97a878512e325c42e08976aac7558c4a783a11269558e1cf839d126d46964bb83fd12a9436e041808121b646941e091f0aac301fc040816d02ce0782aaec021019a55640b0955d045605b4aad955f93021e2c4f3555d80420334aac816100fe02040f08167123a556e39f8760aab301fc040816902de0782aabc1c103763eca816c77108953eae81681c11f553e360dd81bd1f193f1e0df8fc6aaab1cfc2e58760aaa7151430485f0aaa303340618230aa9f0c241218280aa9b131c31e8b3ea6cf03dcaa5823b26de1d2c182832704ca10ec21f833b26ce0d9aaa5c3052a79552602880aeaa8f2d845a48471166d551638087070b014efe2d493bf0b55550e41383c4aa8309241258722aa7f1c8c12583e0aa7b08ec14040c182020302a9dc5f529b554e603e851f10f154de10483d7035d54d607b820301b954ce07b9531840a0372a97c30305560caca96c6cf0d8954ae18182c52a5308f415455278406545aa92c203060e10ec20f55238d361a5c6c655218d221a543468d86a92b1514a4a551f8c42190aa8ec05727c9546e23884d52459221e443849aaa331b3436984eca6eb16343bb44d78ba6135a3d8c2b701261ec49ba5517860e107a375c6b50dd55456041830b01b9544e95785ad2a231b4c363550f81d220ea3dec4c50aaa1ef4036550d8c12207a3dec7bd0245542e088881e9e4b1e443d04f1f9e4a1ad478f40c180b603023e9c1f703361f4c0a6550980ae00b2a83c62f2a0b1d2c39147f185f208e41bb82790fe20ffaa81c31f07de1b84a80c0a105cd4e6606d80cb27320a02a7fc59329fb081c0858160a9f71634a7cc52d0965534629494d0a69307c49a48150a9ef0cec1fa8366a9eb08241eb830b083d53ce1eb92c8a9e31d041d68760a9df0b6c197c0f1015d0ca619780c9065153b6200834307b553ae2fe80a903d553a65798af50d2e2bb28bac3b906cd42268ba83732111539e30f8640a9cb14cc2d98558a6af187c9ab54e3826a0d9aa70c13d29bf0ed41b354dd8e821a943af54db8a8a17aaa6cc105035d535e29f856ca9ab1b3c3b954d387761d82a68c45d095d124636b86fe890f121c00c8490a99f014428294cd88ae1222a3dc6a528f5532e40d8352a9931c7c32e54c790de214427f54c58be6) (q (ReplayFast.packedGroup 6 0x2444341db81de076ab11c441046158863b686d9295e121ab0fc23b050557261ba95c8ac3b189c3688658aa33546436348bb86ea03f4019961d269602f405a88bb04ed587601987cb25464c8c3d28277016e20eab0dc72107254dfe024937ea7d30cf41f383dc893f113c24f406fa7d20652006c00d00dd09e611c8278ac331d142a286090b49585e30494daa07b014c0a24fc78a663f1c2db903cac2b482490c86b5234d433e23a951e9f8f16dc29985849f6b3ed47e390ceac1b1a64b0656138e96189433e55bb968e1a445a0489bab76226ab08c3e1058a4adaae1cf812b77570cadd560f967e583634e8b8eac1711d42398b349b6f375c23a8db6a6b300c49ac45e582261792b04c23505fa09caa22c0ed2889581e11e8268ac0b14fc2f5560384165362b00c63100594b1e12192c6a6b303849ac55ff81ce20eaa0dd41b083d23ce1f988f2abfb0ee43af55fb8da618cc27086c493eb27d4505825113ed543e019950eabf357e468285b71a5d57e62d985bb1a1d57de15182e2abeb0c1414047ef846a09cc12a87e90fdd271602880aa936327144d885bb135127162e085b7138955e63359578abe717f40f555f18bf215caaf7c5350aad57b60f581b0abd7179c0d852b3879a4acaaf4c2650cb9579e0e087ab81c61eaaaf2c54f0e453ed60e081bb1f69578e0318190abc348a42639244abbf07ec34255dd83e201aaaedc5f50a29278e4f18974abb314cc43455d583825752aebc07b04721e42aeac0e30129574e3a68396aba3195cae7c71d0ae5573603380650e921a0aae5c6250cad572611a8272ab8f218440d8358ab8b55ac3ab55c3897e130492948b3aaba19123f6c2f70fd9225e459889690171fa44054f61896e3d82ae0c73b0eb908860f88220ab7f1c9c24655bd9efa13e478649e38f0a278aaddd2410992491248cc919120556e63ab8795115d56de3a18686ab6b12e47bb55b38c4a1962a0fc71d0e2e16aa936c72b24d94e5635886af0c4a1972342c2fd27291a0634287170d0143262fc94aea17f1b849534fc383e242fa7d7c4bb23ed2466008878312313c9e00484a29e273c4c86481bf1f853c4e0e081bb1f5d3c46285941e9dfb138c36240c183ee030277bcefd1e263bdc0de8f109dfb56cc77e81bf1e4d56ce0e081bb1df556c61288644ab5f1b6436784eea3af14cc30f8868921b14cc4869302801b003400291d6ab2b0facaca55ad8e761d7aad5c61f0c7d56a62999302ab4f0fbc190844aab4b1e9441283a6ab4717d48de55a18e820ec43af559f8dbe1dcaacec3bb2511511e3a083b30ec123b6227944680230044476559ba7220d4aaccc98329cd565e39b932680230eec0089288a9d70fdca7555958bee06a40f2559389323c72ac8c3e70ee549b61fa926cab1f0b14193558b880e0f9422354c98bee1dca96dc95326c9243696d855691ff0c8413248f38dbe097c473d4c906c900462e685cb00220eec47640118e76019c00f80110ebe239c8fe958b091a243447f849911e5562e0308f6900ce47f4ac591f6ab1b126423991f491cf4bbcac688e7081a23b2434c73510d24c0a476c9030f1623b2ac6c73b0ebe019c0328061003e0044ac691891e9a23cc25d9181091a23fc24c890cab1b019c0318061003e00441ba8f21215a42e4335890d091a42a4ac5c4bb11e52436350890ca6d71dac9b55589802e09faac3c74d283101be0378274ab0b1c74390824cab070ac415583432b030fa41ee557f8bee07aaabec44f096e126aabdc2352af30bfc13a550da53612ba98fc6772a79213622b84ec8ffb07cc212931e8faf03fc0df819c8fab1d1c3bc47b185ea03949a245e58bca207a3d7c4072a191ba6986827e89b3136437488771099000e1e082b70f5e066c001800b0f611ebe3eb87d50ffa1ebc14a8005012555de1f5926c8f630bbc3d855758a8e55ce232872284f30bdc13c5571890a014c32e41d183a25362ab7c89110dd55b64458810aad71ccc39687830f021e146528d2d081a1de2a76c3e529d918ee408881b0f2a22dc31d8756a5c30194140802301b91f6619b819925c107162eb87d90389532e1f28772a7db1d0c3bb537b8a7a45c63a68722a2d71d04355875ca25711cc870c6210c7d1c0e38187051f4943761d594f6a1ab15142f494d10b5d41e610195149ffb1a3c30f863f1fb713ec7ccc8531105277632c865700ae53324e1c6e30c461ae24dcc3f70dc202a417349b780a202ca4dac08501064fb24d6c075135a26ce3c38906935b556448b499d8e761aac3af4997a2d645c435a9178932b18844c2c6411307532c442496780fe020c36f825f05d125862e68760925301d4aac89670f0e258203ac07511d524961b9912a91f31b7424648e98c5a1b3203ad37b00ea247246ac7430ef1125e1fd8778851b253408e88dc811f0fb41b24075a072555424b807481171cec3bb407591b201d481c808b11d20464047894f261e0a3446a408f80ea40e4047955511a9023e46c80752072022c4748119011e5554146c0d1019a02044e186130519023e81c808b023201fc01280132ada24944d68985011e265c048846f091223e2047c5f5011d23e67cc8ffd06ea3f6a46cc73b11a318043bb48bd9f3a13e4854407580ea15dc24bc0d1019a1cec14583f100fe02042fb88bc892b1cf43af40758e7601d2146c19921ba) (ReplayFast.packedGroup 6 0xfa438a83db132206ac26d8085082e2464a8056a587d2248c20c81b10eee1c6c1f0492392461deaa80c7b32a020372b4ac0c72d295a8e3ed94e4ad431d14391569f8e7a1a1ab4ec0cb09e95a6e34a8b8aad330e7458653a5810a15b42b7845727495a560d880cb005213d2a47c5f90902523ab48c3ef278949d62e285bd1bc937c693a8df107ee17f4b2e4df1ad2237c2b39cb3d0f162c7a6f8c4cf011659cc3bb87451be25a4eb4987870f02373ab49cdcd0f06376a6f8cdf10f0e1e045c44df1970e1e0c5608df11c025a4c62b5691ad225a54a3b808b2d2f588cb195691ad225a5604596691a87350c3c487850f1638526a1cd430f061e046964d439a861e1c6975691a8ee5a44b445693823a4baab48c289099e022c9f687770e5a1d143a3966dacda1e0c3c28c6d1a2634ac69483330a665a3e311964cacdb5a2c69e878b1bf2383c65385350c460cccb264d3d9a4a34f46978d1918e614d4b36568d86664b7ab45cd410f16384ab44c08b2d0f5a1c3c1878518195a1e625878b18295a1618182b081ab0064135401f803e0352b41c22301b95a06234868921c1035606a84f4acff1054b3d567d8e1e1ddab3dc7470efd59e63a196778c4a1a1ab3ac85f110559ce3be830b056200ac27a80d928ee506ab38c5c10b8635fab37c207021606c2b36d25f0666188c96f566b9162204c42c83550e161562975d25f25d65392b34c4070ef955d6aba84f4accf1a843129666ab971a84ae556678e7a19f2b32cb3107362c32b31c5bb0b8a3552b30c02d0696570e2a487229137226cae1565f8a6a519c9758556acbb56fc3bb565b87a61deab2cc61f1c15595e1d08b98ab7f1c3c3b954b3a96621baa70c1ff088d49d6a7080a924ea0fdcadf965705d556fe26f85f5015249d41fb83030562005c28c95bf0ee5595e11e965680df01bc0c9565785620c2c3be5655a5e64d82b29c7b305d549d62fa81a924ea17aab28cc070f1630cab27cdcb0f16342ab26c86b111e1afab25c23d0cb9592623992c0ac8f591c3c4878b1891591e6068c138f0e304ab21d495186d5386a7085f52c8617aab22c4ad0d0d590e38c87769c23590c3c587891c21590e69587871a7d505619a87350c3e5052b20c5eb0e265222b1fc33310d558f61cd91a4ac770e748d2563990364692b1bc48304c3098432e54e380ae0baaa70d4e329c158d62e795d7a5060632a70c08509b6575ca70877cac67373c3c28d04ac6336043c28ce2ac5f1e14695534980b64d22b16c5bf0b8229d2b15c5bf0b823622ae3d5c70ab9589610d81c2ac471e2c3c18d0eac4316fc2d98cdeabef16fc2d98c1aabd7090c18482b0abaf032406382b1004e06baaeac73b0ef556d60828144aa6b16fc2e085b31ad9548e0ff8230a9c717d41f483d72871538618595370412006c06e54a78e4e1dcaa4ec5c10b6630f2a4ac5bf0b8230a2a1cc7730e1e1dea26cc52109b1000e1798002a85b038ca1c4041841e50b2004c0410011520e36b96209f8f1cc47e3536b8ece4daa3d7c20b0f5d1ec603b87b09ffb11c47fe47f183f61fc2999c2fd26651fd617887f4a8f703dcb1154598daa57daa27c05d2bad50fe26095b4a6f71ca49bd52b38d1a548a3e9c3072a69040608087d2a56300e4a27429585f20a52454c2fb11512276018889c8d7b17cc35e526b841657aa8d7c3f529c5437601c95d493df0eec4b049eb87da53824f4c5f72929276e36b947a8297016c0a5407381ea01ca4ebc3e52561270e19e962493471b44a4e45e5841617924c5c30b2565259e1f98966925f04d486e49278776555248ac20b287d2256184926a900f46d48d784bb1eb11ffe36d86cf0db21ffc40380cb016202bc4cf801909e5201e36d86cf0db21ffc27884ef133e006405947ff9316245405744fd8e321de2160c8950d9e13f436889eb11c61ffc03b807d00f61b5449782510582249c40349a185560c0c37e492b89e213bc29f84570ae5245600b80190556036c27748df8eda1ddc3be871907ae17aa006c66b0019225647184fd122a225449588df1129267e3b7876d035226462f5872107c124ae49587fe912b1ffc03e807700f622524c7c07900f651d24c5c0c901960aac01584ee912b27bc44a86d713d20944160880710a613fc238898e92131e2c03548df8dae01dc03d890911be529c484825111bd24ae03e80770dbe1b6c4f5946f1126249e42984ff08e2264244ac9ef0db624aa27ec8e309fa1e1c44a49238e360f6a47bc251058122563ff807d00ee01ec4ed86d50da2249c4eb82510582201c42984ff08e2262a35ec1a92c0913f63ff84fd00fa01ec35e946f13861afc487861d112a1d0c3bc93ed0dbe58ac350875f0eba19fc33e830d06fe14b42c694590cb608ec13f46bd8ffe224c429947089fb01f403b807b11ee1af427e889291ef01dc03d88f70de60afa47bc07d00ee201c27ec85309f91ffe3ff86dd11ed1ffe3ff899f0db227ac44ac78713ad1ffe03b807b0ffe58b449186d90da627bc497946f04a2520c44a4923ac5a01dc03d89a312461b3c12889a1294f0b04a53946eac5b1b6c37089a28fff1ffc46f86e111ed58ae3c0893093370d0c1c747ff80ee01ec12882c10ffe222ca37878713361b4c4ed5629880e1de2b13c40d0fa958961f383da910f0c1414240098aaa0492003c027002a09aa000c0070002)))) (q (q (ReplayFast.packedGroup 6 0x1e2c69e4e0f8f061e146934db988ea597a4c8c37909e2022c3be84072d0e13cc0158019099e264437d4c2583aa0ba24c8d67f0eee1d14203872d0e1e1c6c04580cb01b64fb44c8832697eb59fc06c87770e8a058438d814507d6064cb2e81cd07c126461f494890bfe09ac4c882e9051259b24c8c3e903aa0b241f0487790a22244867899109fd20fe43b883e97e708ac0f54bd584fe1a1a5d0c62b2c952ade2df84730aad2a5608b8356924717f44914a4980ae123251bc4752981267eaf496bf09e9237e06580db064d215601382aa8fff1cfc39145e18e1e1c4433e43798bc21b6c36b86d906f24fb4b3f808b11261df420387ff1452215454a47ffa7da207442a8dd71926367c5f18dd31a1e09440488bc3102e22043ff868929cd21563c28bb71a0e342463382510d1a0ccc1ce9598903b30d43c28c068fff201416183110df90de62f086d90dae1b6c3b684cf27da022c3be840711260de43ff93712c5e36e470c885517ed1ffe5d08a3286f3178436c88930efa101c045967f0dae0de440e87ff11be2adc5428a4914d20944867955d1785237e3c28a3714c1224e46f899e8fff59fc36c86d70ffe1b6c3b7876d099e2fcc5ea8a21133e06a40f48289022e224a5f9c6db176b1e143c18bbc903b1df4203968886f317843b6877d080e0fec36c808b2cfe4fb436b86db099e5a1c1bc881d176a2154b534bb59c1e34da40ec11d0f0a3094310885517690de608e96b917e62f545d68bf5178e188423a83332c7a1cdc1cd881710222204448881d21c20de435c56c7851251aa4abc9570ab95aceb598882ad87005c9b756518d461cf46cdc3bb0ebd17862f085f51b3506ae0d584190bd6524e38c877aa903585c1e7877a9bab16c4ae04dd186661cdc3ca4d9b8efa1ddc38c870f290217aa69ccae119f71e2c5754c918cbe19642419492985b0ccc1a94be1aaba0d625d4c5c30b8229b25cec71f256d2a462e5873f0eb92a3e1d994dc919b1cfc4664a8d994e2acc5f84a83813e08a40f34a5d8e9a05742d44a458ea6190251ec6a30ebd287e3518a1b87661d7a4c8c2b928d517864c893ed2cfe17845d48a23143e291450d8a91151e28f452e8a8d145209443118bc3102e2204320868d01162a52522c9910bc2288c50f967f27da29145418be11b3637546488dd11a160944048861f1786205c44088050c820b0c34496c295071784591967f15061e2c5ed8251173a205c6478bc386660e6c1a94b9d8c422204b5a864095670ccc1cd825106a52a0e3c58dc6948b26442f08a23143e5942511d5e92dad287e4c88ba90bc259fc9f68b9d14462f0c5418a1f157229145598a6508ea094430f83330736260c3214bc397521784b3f8bc3185a022c5344c2dacfe17845d48bc30f1633ec3108c2d08ea5b643bb872d0e761d145248a9f066614cc4504cfb97522aa2616c08b15092f0e3c28a61143228de52d96d1146d288e5d485e114461e2c5174ba98bee0facb2e4b9d8bc24fb44c884cf173a2ea46168cfb178634cc69c847504a2024430f963b89fe3e643214c2d899e59fc08e878b1c0a36bc23a8bed012213fc4278ca3102a58f242ac475012221525d4c991173a04742f0967f1be230b4b1d8ba92d8e11d4b6c881710ba15742ad85b10e1614ccb0c835704a22ee2b63c08b19fd2ea6b3f8df12d8e11d4b6c881710ba15742ad85b10e1614ccb0c835506ae0e6c1288ba8adb32204b6e56c78bc2022cb53563b932259fc2f08b9d185a314c0458d3698a71e2c5c04c4f873256b2616d3ed2d712ed667c8c65176a1a34b1d82512ac1309608e8c6f177e33dc69883330e6658ec0488623102220643ca87dd2d8d2e762f093ed099e2e745d045e187ca17825d0cc2d1742313c62984750122187c27f884f10fe18fc3478c24973b133cb6c96db08ea2e7404884ff109e21fcb6ed6b521c12e765ce878b173d5b6e602878b18555b66607878b18855b5eb5f84eeadab205443f83530c820e64344875eada7013c05956d184a20ccc1ce8983219d5b3e199839d06a55b362998558aae7118cab956cb8d4a1bdab64c69f2c821a0437e96132631215608e84ff109e215442d87df0ab65b1ea428531032e17aab58c25108ea5ac26c1c75f0d46360aaf4c02b003257a2b5fc0db01965afab62c09109fd5b0e18886fead83206c1ab56bf864e1beaaf4c46508ae57a2b57c23d2d57122432e528d809e02b24c8c08b07d25abc1f496ab07d22644b3f85e12d0e4a34b5ed6a92d771e0c3c28a5ea51b4fb4b5c8b331c1f04743c58e0f194e188c39b83330736469440887950a664a343bb56b9823a1e0c3c28c6d1a520ccc399963b0c4620443ca8533270e344ab5bc883110a206c42f83570e16156ab5ac6890ded5ace42f855cad63433c7cc84fead5f1784b4b56ad986a1e0c61956ab8bc25a2eb45962f8f0658bab54cab10f1629a2449c8931a5e329c7048333073651acab6835491271e2c69b946b08ea224c42984faad4f33fc3c58db286f319941bc56a587422cbab20c6250d3e19622f0c40728721dec2f096398e36275aadac11d2c71540623a92be9be3117429484ee932317dc0d49640924737c44c8801f28ee248c1f48085082e106420a9501019659743bb808b0df65a94283871b0e8a08c400a82e9255653f41de95b5276a062a491c3e9124526466f885f52912) (ReplayFast.packedGroup 6 0x16fc3a2962919d95e0e19985350f161e0c5cc84d52f0633b420388d51b1e1cdc3119744af170d4c969c39921b536b629a8caf19025d9cbc249898f062d6245acd9f2e0e5db445a8b8889ff13fc15c86be916b2dd43c08785018a0fac29a8dad2f160ccc399839d116a54d42e196710e8a26344c48ce32e36101c11586110c1e4b4a45ac5350f021e14bc684d5116a11a42378ce31afe5d14b3686231af522d61f595ef2cbe2174430885f032e214440d88b52ec213fc1aa83530eae021c08b824f0d1207a43b68658af1b5a2c6be840708de2354af78e0b10be1a5445a8756af1714d4bac8ca318f231b426a846f1baf155cb2f8857032e4ba4b9686010ba936b66d78d4b19ea32142e1840706661ccc1ce88d51b5a1a5431195b89b3f5c1cbb680c52f161e0cb118c931b8a37646cf8407066623546eb87370c465d1429b943d1b815d1626a886b10da5d12bc5c0c516bd5e2629a84d52f0f16fcbc1c46f2f055d16ba29266af0b11bc26a97838aae5e0627d977f90a22172bbed761256e5b8c32e80170eda5de2bbbc3af2eed5dee29a85d6aef307940f480ef015d574e0ae95d2aeef10041f5897aaeeb14d4933577397420aacbb8c01700561222bb7c15d2a695db620a87d4aed733842378cf2aa0b1c9c3129504ae8318ac314974093d318244f4576988f619721cfcadf073e2b82bb3cca70b7e3202bb2c39d15fd5d8e1ce8b04aec31c7c31596e2aeb75d6c682575f9bf214d46e7575d8ab6373aa4ad4951852312c2df8c34a92b5d74a4a85c518315d7660f85c318655d6e2e28cdcaeb3323c2e18c78aea32c3c1cd8b3295f30e841ce8af8ae4b0e84591570987422e22b31c07f010a1452aa4d7092e4954d6ba895352cc65522babd73b07b55d46bac97572ea15d666de8dcf0b7a3562babc5b70b863592baac4ad0d015d4e04080232dc55d466c085b51bd155266e085b91ac54bde2fd813725ee55240f4574f8b76306aba6c40725dd5d2e27897498a56022aba2c5d52e1f065cba456d987b6111c181864b81e20caa062c5fb2db2031429f86bd0352182cb8c85ee818b5b64242847d08fe0fac2fd87272e8a1cec3b9864f0c965704b8787230ad2171cb8a834b018a4a6c947808aae931804b9657478102020c1ef574587d617ec81d96d908fe04dc6a183eb080e08ac0f5844701e25522ba1c53d2d415d061f5973b005a0694b71573f8196184ab9ecbeb26ee2f9a062c3eb2e7207ac0f29549034a0314016573b86920d2c0165739810201fc0f457378c560932b9ac2fd28115cce1ee97318e3658a2b97c0db01960caab96d6392e355cae2038444ae4b329c1cd8d2eadb317ecb9296d8ae530c0c155572587d617ec81d84fd080e5c92b93c39b16515c96b7b8d42ae4732943c48c6cae431cc43998c94ae3f0d0c20a87472dca0e5ab8ec0db0c255c6e203877aa0771c9c81d571988fe5c5e22b84eeae2b1c9c1a4862b0e455c4e26a84faadef17ecb7b534d80b64d3224ac6a109292fce09b8bf2ae231b5c9e2570f8e32157c3ae570d832e499a5cec657173a197ab85c53d0b8e15b2b84c39d074231b2b83c7270dba55dab82d29904c95bc63a0834307d60f6c96396f0adef1734b7b4a8395060372b81c343082a0f72b80c343082a0f6ab7fc45709e516062c096fd90ce21b2b7dc70513055be602680aaadef04dc2ba56f58db652226b4c5bb0b8a35a2b2bd6571a815bce1998868adc3022cb7056f18766266ab77c25115a55b863be84072dc25bb2546ca8d1a5d5bb6b448b32add737e43c58d24add31d2c318c6310e455b9e02680f101555b9696383daad971c7438c96caadc70f841ee830b05555b86b3496b8adbf0e7458356dd8e521b642fc94caadb717ecb6cc1370ae55b461288ad0ad9709ec34356b98f0a5a563c18b28897b130c25e922894471b5c511568d8f162ac2b44c78b171159b636b86250d3e195ab2ec7490e452f865f0951eac9f17cc29f964b80ae0de60298572803f007c1bc96692c9d57a636b95e886f3022c1bc54778dae5b2a1bcd66906f12e865d082aa9a131b5c27994772bd1207629b8bd68f3709445b0437b8db651da1bcc01f06f220749f6967f2c96343c6848c67073a188c199879b0dae5ad41bd479b803e59fc633833327da3424311839d06f2341c346837b8e66340c26787770efa1d141fd8d010a6e229c386879510e21e6c45785d506f615ec3ab564b803e1e143c58dceac5f0d0c1f1481d903a007e045801eaacb1c6c1f153718666566a00fc01f2cd25a2a491c92321c12fd6299899f88e644ac491d5651105007e1bc801f2cd2267c491808b17e9267e36b899e97eb007cb3486d72cfe0de427884f3144603643bb86fb0052006423284570e8a19740b083bd276a173c1628bf503214c261cc86892b5936e61288ac69a6f1cdc96f49919c121e2c69b401f86f226444919669003e1b64b5f401f89ea115c01586d9003e02143be8777082e106438d870f05560374abb96950df60f8407887710a3134f62fe930892471b641f489232cb92646b3f93ed06f2133c27884f301b61ddc045802b0efa1c6c3968745080e5a1c4c8876f0db60aac1f0819726e218846dc94c11a7a1e2c6fc8ca70a6a5a34a3354c18f061e142db8d129b7336e469e96a70f1611d4b2f8df89b731e0c3c28d1b1b7233d29b8ce0f1c12)) (q (ReplayFast.packedGroup 6 0x4becb2382510666142468b85cb0ec20e64ae083530d125a02284c78707d617f4b63878b2de231c4b2383330a12348c29a8e110c4216cc39c956708e633aabcbcd2b17da311c12896f119462f0c40c885f1b5e27a46f28dcb08ea4b046be5563aac6156abbad51f08e23562559cc2b19ea2acc64256e5aeea30ca4cdc3432dca266abc9cda508e235ba9c8cca51bee31246f38251066614dc39c9391178534b63108c6d1a36344c6968c0d19c614dc39c825106661a64bc8c79510f63eeabc7cdc3186636f464797752f0f14dcbc1c73906664e42bc0cd1b1a3e33d2052c0a52be55dd65ed8d051566323abb9c73b03d2079c0bc817b0ec15dae61f8bf9186e30cc60f85370e7216d423995669bab1a246ea576186661ce44354847908e220aba9c5c7295d4b7e96f925eae8317f4b634a1f8e7a287ab88c741075a28f254ac3eb07c207a41988a94adfb11a432156f3826e17342b756c78db24f12b2fc6210d7554fea9f96e2a98f137cb9d45098e4a55dc2fe83eb0352531c54187212cbe516ca4c83df010a1424306841703ce004411480dcad5f2f0cb40d55d1f7559d61288994acbf0f4c977563182ce05b40f24a838bfa531c1f597532dc60f841ee801d0616106454154c78c16136c2f64583adfa160a9f1c52b0c254ef6015854ea45b156cb3a90e09f4b5e5cbbd4e1f8b9a5bdcb4095c09c0309446164dfd99ee3394bc48d329bb7220c42384cc9a3f135423a95ef2cbe21740cb88912d8e0f82685c5bf133d30466998db91821278e974887a93bf4ba4bc9496facea191245ac47512450d5619e91ae818b0d5445a833d235e0fac1aa88b5067a5e64ba9896f2e0e03143938d4320761b5cbd581d3039a0694bb6836b04b6278cba0802d2c625e8ca7e85cf2a6a06349da86ff0ca633f44ef963299fb5a9c632c78519e9277e237923086ab03144b78b5f2e9a25bcb8380c506aa4bec63286a52b8216c44ef8197169e2dd459e846f2cbe13545c24c67866614d47d24c6586aa25bcb838e1118ca319c5ce846f09aa33f40cb97751a034f8c4374cfd92de4bec1aa8c652e0e319c5ce8e1109aa11bc29a974b0e7603141f5976113be1a84bc092c10ab6155c08b85b10ec233e467e872106920d2c680876d1a16347c00c84af0c1e022a68fd3bd2a1a115432e4d0b8b5616940b6860103c2175404394c69a031c9c3b9864f245933f61f597730c9e37f267ccd130f12379a4efc3eb2ec25704ad697911376061c0c083490eda078432c804f04c925d64ef878912e9319e6d8878919e9319668d8c078f1237da1aac7272de21cec4b7970707d606a42fb87732076224cb91860b25f6591c19989bb0c9e2e746038b4f18ca1d840bd972706a931961cc817906a9301e2fb81a907d65de46fe80190e425e0a1aac46f03ca079c08b808706aa205c4288500973b338c3c48d7e93775704a3e95ac92df25bc45a974d137625bc45a96f10f161e1cb8380c507d6301c6868cef1a16319cbc786d70d4a0ccc68195c1173a172c6804b9d89aa14dc39c925f173a21bc23493e2937725bc45a974d12de22d467e86a52b821b5c4dd96f10e761e2cb8380c5165e172ca5897150b62319438f86590cae015c1324c658f161c9c391861d0c4a347c29a8dbb1bb633c466d8c6519f2180cb794ddb8f165e2458f4dbb98065e246024d1f98d6347c6058d112ed60ccc39a8d3f8a66559a67ec9bb12de22d4b83974d0f161e1c69f8cfd2f62348a4ddc96f116a5bc43c587872e0e03141f581a90bee5e3cb9996171a7e33f46388d172c8e0ccc2d985330e7233ac23797872ace133c31185ef1a761c84350979092df5ebc1f5833d2f325d4c3c587870f065c1c06297b3034236ec4b78d0f1bb626ec20397ad0dae5d044e1802b2d5d25bebce873b1a1a25bcb884dbb87d60314b83833d2f5e5ecc0d081970f0e1e0c97d97b5080e5eb44e1823d05120dac0e9903b1c0236ec70f57b5af5e1e2c3c197072d165bacb53978919d95ece3c587872f565ccc69f8cfd1a463434bd8d78919d55ebe1f5833d03524adc09a836aaf5b101c4e197a705555c4635283eb067a5eac0d297532e215eae36b9772af53151c93c57a781b63876a1e86130ef936ee6dd84d51c3a376cab797749c3b1afc31188d51c395e76bce97a5876e56b2bd1c5472d4146be1da91aeaf4314ac278579f8a8e1c8abcec3eb067a0edc1b28367256e19440e991bcaf374ba42eb5799827e098c1b557118e4e5c4436b81d329620dac391862924f15e5e436885b2bdd5e562d985bf124e35aabc9c4d511b21762bc8d7612dc64adc00b802b0912196aa3ec18728f95bc620a96f0916b0fac45a81a92f1e350cb99c4072e655e3e2fb83eb20755e3629584eeaee70f841ee830b2ee55e1623792c0af0713bc2f743398672003e0078120973b2e7432b81970c3a4b7c933571f82ba5c7abbec33307d62f0c1a98d410732101c4bd570f8c4a196ab20c3af294137f61f5977c9baf1b5cb204dad8e361de245ad707018a22d4a4a96ad2d0e375c3c18c2f1b5a30a26ebcc2b183e30fc623846f0a6a13546eb4dad9882315429a97849b5318046cfc7452e3526262ea970f0bb522d6bb697071b3e22d43c189891aee32746ff96eb1b5216fc2378333080e23546fe87370c46559c299943d1bbd26263c58783018a26246d697832a6a) (q (ReplayFast.packedGroup 6 0x5dea236c60f0eed05261f589bb2e6606a44cd814908da11dcb908a3d0b0637945f28c37192a3774310825106660e7429a959a8b0728f44dd899b029211dcb90846d080e16dc29985830c7a328c31d88d52cb118f64dd8407029211b423b8a3d0b0614cc2db899b2e42188431d88d519421a34491847318f118ee199839d0f2a559c31d88af06a618f43ab45838a6616dc62388d5188a1a344918473183d11de1f589bb2e6606a40a4899b080e00447098bf11bd25d7c65386210e720d54625825106661e54408978a88db0fac4dd9733035205244cd80111b96373c5ed8dbd1b86323c31097210a6e28f4619825106730ccc1ce959a829326ec4cd83eb2e6606a40cb8407002206e43c18339147a05242368ddf1bde2f9c64c85350c42094419988d51bda436c39b83992b3511b61f597330352065c2368bf71bfe32bc128937710da2054bbe446d8a6616cc3108b7f0c064ddc7d2886d08e65d8464043398f0637046ec8dc51926188429b937710da436cbb083b52d59052661e8c411296251c62a8bfb293a14cc30193770c421ce47d2858310da11b423b814910b621ac19c94e4947b0d544dd499b880e0fac3a383af1335277ebb0886c937700444dd89df2d1658ccb4386212eda552451e87852e422ef46898c6d04a214cc9b84a3d9bd214cc4f1cca72f062a324efc9bb0022277cb4587830f165a1c3108d19178e14cc128976d18e60ccc39c870d10365d441a949e18e72559a4efc0112c4526ee00883eb0e560cf4bd789bb1a86260cb1989df0f0a2e224efcd2b1a2657e4bc049bbaf5e0cf4395801107d6350cb1187830f16260c6928d191a8233fcafc8d1e93071b64abb497f8e7a28f24bbc9530ab5224e4f1951e909f5e6c408461588ea11cc6a8450989aa2eea008d74d002214240628b808a13031400883eb0f0e1e2c69a97410c2a27a497a85088c2b031400896f10f1631bc97d8c0f06660fac3c38d352e8233dc699873b1a2a33942dc86151a3a1354301925f177621b430e862310ce34c4aa286a3092619f230ac78b0022031468a897f018a1e2c00883eb0f0e34d4ba08d070c2a37f468e4615818a00443c58d0707d61e1c69a974119ee06a42fb977319ca021c23792c12efe1402284cd1d1bfa341a27fc5370b05004600889e925f6185428480c52de25d2c97a884f17da34ac27f8dca909f2b4c97a8977109e224c12884871376277c442881b13065b924efd0cf2ee926ee4dd8c9a91274bd44bb8c3f1866121c449898388ea1354133915092ef2f445598d991856094440b88a11102547a427c621177a33d46068d0518da346c12884750666433c4be88830b62217caf740118c2a004497d85092de2213c5f68d2b1b5e311c6518d7d04a211c45e18817110256c434489758b9a5702427c6152de24bec284862112ea25dc4c18b9f17d22f945d58bcb0666135439c853708e221ac42784fa9307142430a92fb2de218844ba8977002217ec4c18c9b17f231e426a825108e2547cb1d887b110a021c44589df10361afc0cb82891529260e28492fb130600424ddcc3f2f2609445e18985aaba547a4c1c62111262bac19985cd12f925de5e88ab31b4632146d29787185525d64bf8010912709445754011a5f6185428496f100222fb46958dcb2f2e13fe6d78c47194637d423a82511786205c40c888110be56c46ea95ee80230fac00892fb018a142430a96f12e961884bc7873b04ce121c5a78ad31142188444985b10eba1a24870887b1106222c429897509aa13fc8a849759bba16d46b74893914218845ba8d1f09aa0cc48a882512ed5004628487250c2a0fac0d485f72ee61dcc4dd88930d12182c30692ef0022105ca3181e5022e2d7c4ba88a188ea22824bad22d0a662db22c1c5830bad22862398d4a8c2b14241f585fd2d8e3844b78972325f6591c4bb878917de09445e188171102547c30a92f51b9a11cc5ce461587d617f4b6392fb2c8e14244bb878917de09444f096f12e463844310897519f24e4445086151b9925de1f585fd2d8e1424b78972325f6591c1998e110c422ef4128897d0b960fac2fe96c725f6591c2848bbd04a225dcb78972312ea384468988a11a0a1854696497d8e7657043b0868907322612450c3330c4214cc39c870d1142206c440835326123eea284c3eb0a1217ec062897d0f165bc497d92f513062a0c2e696f72de6570423492f70a621a240cb808b0c02175c436887f21c230443224bbb8e7214dc96f4a838bf633cc6358d11177634846058ce10e720944310833308e2190c43d87950a625bca4c1c50912ff17ec29f96f292fb14242fd878b0f0e0facb63897d1c2225fcb78862118e24bec97a96471a2e0ccc39c86151a4614dc45088811c3d18562fd81a90a7e2a0c2f7948f298d142697d8cf12d0214243c580c50e765bc469f85cb2b821d843448399165e1e2c4c185351a16336c23a84d5116a438430a879d8f3a21ea4c1ccf318d6302cb6890cf0666260a69fd74b0f162cbc3c586211a7e121c6dd82671b722c8423a84d522a134fe3c58cf318d634446058475066616cc39c8d3e99e35a04284878b07d606a42fb89e925f65dcc4dd80870d122cbc3c596212f3214c429985ef181233c45dc84cf2d615e663c58d0b116a336ab40c78b164514263c5878707d617f4b638bc51a1a384439d96f118e2) (ReplayFast.packedGroup 6 0x69c5fd8db5af1a17ba5fdc5f717f617ac27781a7253536be0d185ea9b5331dc63c85c1190136963358b949b472d1c5b48d418b7e2e22097d2791a2a04ba69fc74b19fa1c8a097c12f06cd136635a84d89a632c7c1d08ae29a5b115468a4c55acae3152690c74d2b85347e19a95669a2b0cfc1a0802c99fb0d1467e4be3979e2fc42df8be29a23083c0c947ef806a1fba67fc54517f533f61a3802c99f3471491383c121e533ce1d08ae695f32be45754cf1916221642ab95ef0a663772661c74d0a920d1c3914cafabee30c42dc8c18844707ac0f48223103d327e0bf81e0993b1d349854c93815240aa644c13506d93216a5c85ce98e35d9c6494c6f98de33b468785bf1a5d31bebad85c30b82338a636c5c31985317e8f891cb084e4422211c423084a4402084c34d0e45000602f8000820f041c0848722988f1b543b94c1184525a0a605d5bb1689286e3a08a1a97f717dc2f44bf7866a0ccc62f4af9ae122ca21cfc39f15f12fae3138be98daa51fa5ebcb750f0e2df257cd75115e90e7e57c839e8807100c9f74bd18f0236fa5ddc7490cfd22ce4598352975b06a42f74bab84a22b72546d13722be1ad48b449e988ce5cea4f1d131229a1ad48a349df88aa12c24ddc69b0d2e2d124cdc8b10ead26462998b6a930b0cccb3a463b88ea18ea491d2bb22a921de39c8814903b0edc22248158c42094419997908c7711cc6a9450988ea11cc6a441498a6a20720a1c4170ef103162fd856e8023142406281431c0a004470483eb02921ca43c08e0f1c0e5ccc20389832c5223540cb81a91b561c6c3a28e031be613541ed8de10c460a2429b881482870314008850902861e0c70c41438f06142400880c507d60524394814318a226443c384072e66386c0d489832c5223546fd8db50e8a1d1c70b84d51bd632ac31183331775050e0a48509002203141f5833d02860dac95b81a1035226ec4c84509802218ec38d88770c761c6cb1485088d7b26141a9450993361e144ef86bd0292188428480111245277e31d833d0e360044b149686933718ec38d96290a12004435e863b067a312c4f181488d7b1af40a445098a12004431d871b10ef58a4b454803a5a2112a284c78302924bd431d97310292188431d83430e2a0cc4008878b1a86346463989832d4e1af428496ea8d7b18ec39085fb07d61af40d485ef0c1604dc2fd857303d21414495463b975a18ec546887710062fb41288149175a27a46fa80111c26379429b87311336101c46a8ca31c16187c19c480382924bd44ef87810c4221dc0a48bad13d22a344cd972110062f945f48bab17de14dc19996dd2e8a2f4240ad4b324cd200e5d6840725a62a341288149175a17ec1f5840707b60a2427e881510060af41888bbd8456111a5d6c0112d1605244f48a8d10ee00443108bad0f0a248e5de825125ea1e1468d976d1a2614dc4914bc7adf619025d6c14913d22a3443b801113c74bd46fc86211bd25db429b89e2973b1d243918ab38c5e580254ad6e900592a360a489df10ee2bac43b83eb02860dac95b81a103520dac3c289bb16512a0e23c8572947b00ac13449df90ee00445c448778f0621da4a3c5bb0b822f5a43bc14925ea21da40ac87f102a0d641a981170e125bf42b948779506266c5418a3d0ba20524008894713ae065c546878710ee2fdc5d68be72e7a188429b89de90ef065c1f58251152a3264203833310ee0f6a54ac3eb26ee21b4437881511222a54bbe8cae952b14dc31097611962101cb6e83db19120a248114a8d8bf60fac62a8c3d0c424ddc203886f07b6224409b822b05121afc0f584d52db25b746174a83aeda00444a38a3d2d162a0c0a48729002218846a1878b1306346463996a706661422541c0112d0d28f651e8947002205244f48beb07d62a0c12889d7080e266c1ed8c9d066621de11588769507052400889e9188128f60a480112dd627a60d483eb07ba1ca429f86bd0eea54fa4a3c1490f060fac0a18367076a251a4ddd7ad080e08f41ed49478022223e3c58b3290ef0a241eb8445088e0e6418893b106a51d4636c85188b07151ca834149818a0fac0a485830ea238146e388771886223cb998197035237cc4a3899b193d251e29a840707d61ccc19987811c0e2354701862310d65d144368dab0bae17f436c86012871223e0a480c51c1e160a43bc33d235e031470747518f06160e0a48011018a0fac7048dd31c321d4462885832e66101c0cb81a91bf614d443b886d21b623541d78e171956188c39b963e90ef4ddcbbd8da91bd51d4619e91af0b0703140088990829305242c1863b880e50f22c1c63b0b06223c2c1875110ee18ec0a489e900220facb4587852d0e188468d82510a6a5c7c491cc6d2a921ccc9b8488f8f0a2ef23a8c8770c7605244f48583067a1cac00883eb2d16350c3c286211306346c67e97810a6a11d43a8922d0c7e045c43d836b25d25c3495b487782921d14b148583002258ca31dc1490e8a1de42c180111c26373c5f88407082a34bc653863b1896094454696af102e1a2444090cf1a8636cc31ec6d90ded18ee20385830022384c3108dcf029227a46fc8bf107d61cac6a1898319fa135423a863b032e519c436886f10fe21da31dc33d2ebe384c1f092b705120dac35f8117111e216cbae45838f060524a1e80110f16101c5994477a5d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac4d488d3023a24f2bf6c3352fd70a3c1e44bbb8d622eeabf4c6d52fc15f9e36786f6afcb0eb4a6e57e3a2ee42841bb91f2ae5b08140ff972cafc318b436357df813a0baabeed2972d3d5f6e39483f728415f661998994afaf1a1cbe983830e455f56186931b04fe4a74122808f083d5f4e18686e8afa3118c2f184f4af9f041c01657cd880e110ab01d6030bd15f2698697c8af973d0425f9156a793005c9e457c9861a0e0c13f57c7861a0dfc37457c58bf211fc2b64d219a4200b2be1c69f2f831b5c37b57bf8e8a18443bd57bd8a56512a78ec7430cfd202e2fa85e88627016402d805f1e39094e07482ef046e00d415a83131016094a0f3c76d0ede079a00ec02b0046007400b83eb2ead5eee11d9454af7314f43a6815d0b555ede39485f30ee55ed63b6877105cd52ce02294b297a713e415c8bd2af67059ca5754978a7a525a3cec5350c4211d431f84d50f394b7602a856ca47b4afc29992dca18314dc86050c38c5a58227d4d23d1f5206fc86157b18dba197a927c5fb0ae548fe3b5876903c948f60e08fa8a31b1cac391518b84760e248c3c30d04fd0036292800c95970ae427c8acaa18f03840365045ab361dea7e0c4710c7d3ef671f918b247a19ac9274e3f9c7e461c331918c9c7f199c332923e9c7b38fc73c81c11c7938fe0df81bb1c7d3eb67d681bf03763f027d6cfad0382431a7c7cfbd1f1d40d620684449f273e4c81a81bd208940c681781bd207d3ef682081bd20613ea67de81bb1f511a463488b8f17361a2c5ca57af971e2eac57a4691a5662e343488b8a86c30fb41b0844aaf5b009424557ab881a01d2bd4c3f103cd5e7eaa082a8af3b14ac426579b856e0bbc1895799aa824b22bcbc74f0d615e4e229851d0939043e0878160af2306bcbc3c0152f0d2ec619b83c697472e8c9b28bb0af1f082c0d7578b80ae00b423e97608d7b282c35e8a0eaf0f00a424551ed805600a41a692aca0ff42041b8907ea2f745ec8b7837723d945ee1ba837322f55e0e024826b04ca1b7c32b57818c4a1a8432c430984860c2413f577f81ea0c1419644b58a52117425a577d84ce4e7c19d83a907da014c1b3577588ae5e32b6cc6d12db11fee36d87faaee7138ca2d576b823a4692bb3c5f32c2d2f1e0ae81928e031c045e3576180ae09b2baec5c70eb95c3668a802d02560d9a9b4c3ab0e8e4da29b8c3ab06764dc4b86536986760fb4b95840d26d20e42badc5f727895d663a287770c125d5629584ecaea31c8438d85a8a66b1cac99a57458da64f12205c22708161122b91c3ed2e455cf62a485aaae570ea498057238752501ab8fc0571c1d5c361d58deaae13182467f52eda5da175a901c66b0cca480ab7ec1ff035d5bee2ce85972a815bde9868282ade7020c03f82e111c15bc61328e1b25915b961ba87b889371474229849a84970ab4154824b0d891ef601987bca8a310d43b950dda1ba51440a556d98c4e1b1ab02c5f32c095ac62e692889087216442151f186ee47c2b56d6ad26c95abe8d296ad92a6539208dc3fb02355aae074806ca93318b45f4546d90321f74b1249b18b62521c4d841a98e361c640d4949907d651b2a43c5fb290d4dde0cc9376ad1712ec91956838bf64b2ab2cc5450c1216bab2bc3350f293d267a4866b1ecd591e36d83210df151e61f49478ac7f09ac13483f3067658de1d583668feb0dd43fa56098d9e1b1a644c3f519112eb62fb8baca9af1b84b1b54a58dba5292a2cc3e928b14ac607192b09c370f9c70d45138be6535a288c5130eda14426ffc3712c111fce0f88dfe800b1fcc3d2883b000a09d2060c079018158ee18f831901b958ce31784acac4704749b2560187e61dcaafcc76f0df557de02a8488abb305841a08366ab874c1c96a9364ab771de4acdc411081e037286fc3e52e55434e17582e906320ac283bc6c7112a1a1a798d15106551a1679890df21a61a1483b556d80fe021428b5549810202142f7415f82be16aca9fcddd0b51348667e8d20a98f05541c954b782ba297439094b6a96703b4057510f830a07aa211c42323a210ac887400381ca000aa53c1e129fa062a6d4c03903e61eaa638cda918e1150e29f8543103d52762fd81372e7151fe1fb86d70bfa529a702c62b1c0951862a38466a8731d34bcf53ef986657bc61f53b185d20bac18d82b0825f098c09753918ca6119a9b8c23b19394cd619d9506857b0a3c15e531395c617145755309aada1aea97bc47f0a31465e23e85410ae544fe3a495c2a26f020404183e09c0b1b5c7024fe1a32e44c415d8fe09c1f02147074feb9fd6467c7fb82b9227d3fae89b82b505763faa89bcfd5056e44da96fc0c3019e0c9a969c68117764a5a95dc303055945c62a29170a2d32eecbaa515fabd213ba8a8c3030d8d27764ee89a2a28f0c0c1545109851e0f12811c0570cad3e9606b93349ec74c4c2444e1f847a0aba70dc33d06cd3866104881e9c27009ca304e0f88ae00b2702c01700565aaa6ffc0fd029937f619082ea9bf70c84171844706160ac26fac46309d936a6bac85c51b5137163938dc50e4e3484bd449e98e421c7c4f44def8c465762097c3f5025d37ae0ae8c9d296e379618682809bbf072c0e781949bbb14b42574dd9872e0ef26e2c33b22e1370e26f850e9b773d8c8ea84bb23b5069e2fb81a697f7055c0c641a78a9a) (ReplayFast.packedGroup 6 0x24f43b5828d0732110c39387250ece30ec62686fb19531ac47764c4d8e4e1d9c34486ff195631341ce8ca89957080c388870f2b9a32ac06e84ab0cf932ae388870f061a19fa654d521256632a261dc7150ed61d9c041807f226e0b9c03a4c398ed21d9ca568074927b0a343b3893d0df6047a604c407081a28feaac8074927b272c14681230ece1bfc49e8ef093971c9439485ce927b28fc393872b18721a5c61d48d38f062fe2146c123181233cc7748351051a05bc1b789cb127a4c6473483731d2d0a366ec828d0246234c6048cf31dd20d441cc870f0e2a05bc7768e9b19620e4c6554cb18e221c3c38a8e090cfa552a655c7270e4a320465586992fde32c2704c0672a964c6425587d3294137664698eed19e60e841ce8c0907321c9c38a8dd90d362c1c595843b29413766394872b166e2c7c11597f09b7b1c945a34c4d8e4e1cac6268c210d1a308a626c7270e561a6c34a8c4c99e7048c4698c090e4a1cac57a87270e4a1cac6798ef12fde53a2679c0f707321c5439287670e5633cc1cf94a1060e1bdc1964cf382de0e6439387150e521cac21d94a10fe633cc49e8aed15c60c1413f869b08e6005c015848d1db533ce3958ade98131cac5738a3f8e4a26a4634811d04562812469c72511a628fc21d8c0918d32dcc1d08b2498131c943958c3d19e6302251fc8d3024628fc0b78ee894bb1cac5734a3f8e562b9c38a83990e1e0e44392872916e60e741d08c8b18d204741158a3e927b24f475283751ce1272e07b870f040610ecb1583071363246423680dc91a703dc1cc81170ed21c9c38787150ed61c94395871311a60e7ca50930b04060c1c03286ad046219dcb9c93210c1e52e249ec37306e239aa469c43b05e31c3c3bc41238216234c09182f112791fce392872916d21ca4bb287290e562b92178c1170b6226c44e5839914ba1c94394872b292a0bc43f94c318e2a1dac0118083002601fc89b936b00e9297638a840d2941272ebff83990e4a1cac1cf823102ba03cc0c849b187321da438787150ed61c9439587132e7208ac114839f02ba52849858a5d0b560c34296980091a716c439287132ff2234c4d889ca96c31c94394872b2c8630c249ec10b13522d84115893d0b8238225b0c9a90e4a5304c078de883eb03a475d41238246042c5b085b1022e1c3c39287290e561c4c48c9535292a5ffc2d585a90a5a07d46de8dd91c6b1c9439387670df61ac26dec7690ed651ec07b97391b7937665b08eec9b7b1c3c38a87250e561f4c22093971bb12f8e2e28b5e8f3703f40a741f58b62045c393876b0e4a1d9c0c88ecd01e64ebcc0e92830d623a54009804b1d861554b29879a8247042c0b68ec6823f1c9c39286b082171c94395810b0e525252085cdbd0aaa16c408b8123031a06543b487270ed61c94394872b023a047cb1683bd0842607c0f5923f29fa042c5f194eb01463a642cf81f508aa123a0faced91d1a38d40fa806a9d331c9c39597f71d323a3471a8ed327160b5413580e71d623ae411d84bf05de3a9c0068edcafef1c9c394848697c71c9c39587af84ce3a6a085c5b1031a48fca7e820702161dac3b481eb2fee1c940ca872b077a018c39387af088e2f8c3b4870f0e2a1dac389963b05920f6c40f86070bd214a42d247af8e4a1cac1de870f0f5e1dda5f1d6ef0b822f8ab77d6ef17011ebea7e810b0f5d607e1788dbcac5b045c2d88123032a0ebc0c6815d1b7a1c94b1685c1301f1e2c68c562d822e16c40918195075e06340ae8dbd0e4a53046f44e4585aa099a720c70906a536f6c0d861b1d1d1e6e3cd872915991e6e39387290f35203e39287292a690c5e6e087831b79048e08b8123062e16c41cc818f0e4a1ca43959535292a05743f9cc71073a2da2091c123062f045c3b4876b275e07ac178c7250e521caca4a811d2c5a2ac42e1980a82473a3c7208b61024605c41788ecc82472d840918eec85e3390409181711d8d048e39387250d5a1ac439495350b621c3c38985ab0b5219dc2558e750dde4ebcc0d803f00c21c9439480fd0fe61f143e59329101e048c71e821904360704040820b18de390c96882f1062e3912720d80f303a3a540b88e6901fa1fcc3e29329275e390401c81c1024560763958727009209ac11e82670ed61d9c9d793b505cd603e2d887270e1e1c94394872b0e263a24742817104ce0124135823d301e01ce3b5876700e64ebc173581b8e522d7ac0cc37b0021605e02b826b302b00ac24658138c3e4c9e993863eb023015cc02580f8b5654d275fc4c51da90bc617f82f11d7d603611a827585e209d2c05cd59023a29b2c04cd610f02358a704c7250e563822c03c11d14e958ae38a876b019e44dc20f4e09987a1c943948dc1023a2a7a6e9cab1023a373a5f1c72b0e4a1ca4a4a872717c609446e9962b1c1160163938729265d600e3c38d80b003304406e820b247d5ffe3878713040a08042d457fd994e31ce3c58c72aff71c3c389815b0b5208140c6428d822e1da43b587250e521cacb9c828d137d5fde38a876b2fed5fe6387871300c6019c2d557f7a26e04626a0c5c316712d865b08d412feb170cbf9c5c116795fc6571811d13fd35063928b611a822d1a990c7690ed64c82bf7c7670ded2d8639387250e522d845b4869b166d26a63948b5a927b1ca43958a99186e04746de48d38e52)) (q (ReplayFast.packedGroup 6 0x12343f38e7f250239ca698c72b1a6236f2655c70f0e2a006c08183210e561c94763839f072204a4a90832301ce22fc7474153846a4cca00dc31b004e006c38a871302a60454104870f0e560c84392952100d207fc0c583bd072e0a041058cab0e521b6c642851b8cee1bda00dccab0e561c94190801b02aa05d41cf8ec680371cac393800700363a6a05ac52d0eed006ea90832101f61cac39380071956006c01087b3016a00a400a8e752c561e7c28d80590e4e1c94394848d1daa553477686ad1dde19844768edf0a5214b433b8ee51dd63aa40fe82ff2a7158ae9a895208fcf12ec76f40b58e4a1cac15980b501ce03847308e8f1c92061c0b782c91d8e39d4759839f06de4d2c3e187e71d3532ae6558ee8abc30dbc05e80b503f65024768837f1d55573e392872b077a0e7c7644cabaa4201a400d80210e1e1c4c2d8880f2ff6055c65587b2ab9b53b40915521802a0c8c9418e36a9db1c94a76981b0b6e2e22a76c7250e5216cc2dd8b68a9d354d471c54c38e4a1cac1de839f1c615306bf88b36a9731c9c3b5872905d24dac52454a1aa9e552c174549182e60e4aa2cc7250e560ef41cf8ecca6d700ac00c936a912f121c27b8896a7e31e949e7530b8db61bda959c051300944c63b487270e52121c02b851508ae1232375c2fb0dd540e6955820907b540de6fa84ed18a21c8a7d3c20b0bbe06ca792c53529221752761c111035d36e65708db91655244628185dd2f391d4e34492b32f821d4a485c21b260d23c629e965c8ea73e9c470903725663b0c4858fa70026020c0118f25069e0944136891111e2430c4899039261653b4475828f0ea644c2985ce45080e01d219cc73306713c9681b88f11e4a23927d3d0371f4e4aca812c3e52e653c9600980231e4a4092959c8f51d861a7448b48f9810a253c03f80250026576c47c8510a4e71c7438c867c9f1314cc2db8558918701fc04081e1118623847c49272a47f1b7491f49718f0a25c2812d02504d25c8a7d3d55911e12596147808500fe020c04080911fce3e9c26a819912c93e4e7da8f92a4e7244c512890aa47f17e423f956ca19701fc04193f0a17b004c011826aa06f1e1476150259b8201d4792d55912ce242c7928ec28f4f01fc04187a69f1f0be43cb49b58daa26d27c3c6e124e53d4e042808311d13d4638d871f0cf93d1e04885009e7301fc04190ca9e3f0fbc1f280749e27188c29b8dd09e0b1a2426095e09d873b0c48e4ed980fe020c76c82e69e073e1c8124eff9f6e42f40df90369db301fc009808300461b7c13582e09d873b0c769c8f10f16241a761c6892b4226b42038e089d733c4c7c74d199a323ae477f82b51e093ae615b82b91e713a9e06780cd00ea107a752c08301023a6620a962e9d2f3c7c78d4e8d9e8e1ad47a84e698ad21232722ca3f1c13020c04083e507bd376641393629b83020c04083e7298534667818f3705763d4a687c7430c5a19f2488c91112161a3c47a4cf38a8a17c2648c6dd192132a6a68851498a300ac014834c989b1b7432b4c4b8db64f1261cc12d02ae17240c84c358bf630561f8903a94bb17e423f95cf294918c63a18630946700a42a5945b2f1e17a2516c22b026e53aa512c083010a4f7a130c6df090a09824d4c2a307d2516449bc2e9080303c405643d98c560964a5243a587b21c8a1d0c609270d042e2dd810a851b0a341d28351074226a41cc8a2c87430e841d28401073a0d441468725023a24dc63483990ed60a3422283a506a210041ce83a1023a24dc2068b00926f0e6408b87690ed624dc51289f8944f1e0c3c08ca487430e9420083a1051a0e6408b87690ed61ca42259725164a04744a481eb13f910061d2828d0732045c3b4876b0e4a1ca42008a2708963464687811d14d207ac4a4c3990e4a1cac4a4839e944f0e941a8828d07321c943948a271b8228b649b87f2944f0e9408e8351051a045c3b4876b0e4a284c512c1eb0f363a6a49bc11702ba062cc0e8e9a88030e941468399022e1da43b587250802313408e893703d62dcc4a4c15d127b4ebc0c549378e4a284a3cdc7270e563912200c3a507361c943c58ca6874b1c94395840118961e2c392872b080230f4146893707321dac60a8445074a2894395872512921c3c49e8776874b1ca4392872b186a1c9c6288c2908e630f41cc811706de05741d2818b104203d43e192830f36012c7394a258e4e1c94395832529d232a249bc7250e560e643b5844b126e3052200c28d08021dac1cc844b19e524de747842b1d7510063c2967d051a0e6408b8a5d080206542c7818a88030e6438a876b0e4a1cac200844529420e7a200c0f500c21cac1838211080224dc30780dc8803084418380f500c20e6408b87690e2a1dac39487670e5630e420093af250607ac00b8013002a012c0d78deb01ba146471e97bd0c0e289c5128a29145e28b4bc48a32987303d4030893d880e183c61c959a851b24f408f828d18af1d9c37d4c4d8e4a1ca45b4493d851a24f40918eed0ece1bfc6268c57030a3ba262bc3511c6e36f474d84c709823b54c088ede989b1c9c392872b18a230a462b86991dd924f6626893d19e71cac3929686989b1e041d0893d051a1d9c62686890dfe2cc2658c4dd0d8932ae2d4852d0b5524f63b5828d0732110c206893c989b0a343b386fb1877047c776493d845e) (q (ReplayFast.packedGroup 6 0x57aa228c7250e521c4c642442580920562017c38100e6007c18d8321056605cca61817502d20e247188e231c6610940f984511c524dcc0ac8e21005e579a228c72b06a22b821c0c3811dd21c94394976f18e10e06109838108a2063c247c047091d13ce9fb818e891f0c8c9414451842613cc0c9438180e6084c00f801b0e4e1dac392872b06421b6c1de838106fe1144712818d1c665eec714848f11aa5282247c7290e560acc1648ebf1c5a073c11b848f1c4d11460be8e6102fa1cac392832100e60ef41c082b32b9a4ebc22841598e4e1cac11d826a80e7084c00f82b300e638ac0ac817d02e239547359453275e390a0acc321003e38ac0ac8eab0e1e1c54392872b1d460e7c1c981651caa042e0858af882b31c3c38a87250e5606247519491073d01ce00f832100e60564a61815d139613ce190801f29860574392872929d1056603987250e560c840b2817302e205647318e59073e05744074159842601cc36d832102e605c403187250e5613cc1cf8af902b232ac08587830ed21c9c388870f0e4a1ca43bb8ef30a5614b4a1a850f1dc256dc76b866b1b6e385a085c7250e52048c08585b316d113ceae68ec885e307c42be81508203007c71b4073803e38dc039810102fa0bc226cc019095d0bc615982f088a3392c73b94531cc50bc67248e6128a639d2080c01f0e1e1c54392872b06460c841598393073e530c7238e6f28a64fdc72c4073a6160b2400f8e370202011403941018e4e1c4438787250d0e1ab205cc0fd0f2d007e392872b0642007c05c82c905e20ef41b7845106fe04040738ea928120bdc17f8eb682030404747445182023a3c17884d902ea39d417884d9030239840f880e709e61c54387872b06421c9417883bd09b205d41cb836f0e4e03f498586ad0cee3b3c7778edf0a4a1142279c0b905923aca26cc1010e560c8439282f1077a0dbc05c82c9003e00d4034801b0e521364279818d1d7e073c37580b900d21cac392832105e2040400f82c9077a1364279818d0e52006c75f81cf06de0acc11b87b901ce1e423dcce8b1cce123c73c4791817201a4395872506420bc4080801f05920ef426c84f3031a1ca400d8ebf039e0dbc01a87911ce24a0473e4791803e08dc05c80690e561c9419082f102020634394801b1d7e073c1de836f05661e4473b8e83091f123c99f47919cea02e4034872b02020634394801b1d7e073c0f9801f046e1cac190872505e20ef41b782b329da05443e287f9052a3a02279c36f02ce0e047288e571cb6395407382f928111366080872b06421c9417883bd06de02e4164801f00d2045c0c683812b9a3a4475a8eab01ce0bdca04445180f63e3a080c2f10e561c94190816d030e05e41de836f01720b2400f8323056611447318e571c9a53b411b84d90372072c727933f02021f2c1e093231cb60dfc3dc8e5489b351eca9181ed0406393c0a88e5b091f1f143fc829488a30bc43958725064205b40c383bd06de02e4164801f006a016419182b32b9a3ad473b807b046e03f4af0934b0f8a1fe43c8845128f6548c1018e83052a3b42228c44d05921c9c38887290db6028c054848f1dae113c2288ee11dce1b1c6f842f18e561ca400d80b909b213cc164801f0e4a0c8c19082b31d8e0e7c44b816f0402057411881b903960bc475a8e631d0608dc99293e70f821faa44bc72b0e4a0e7c39484f300fe01a4387871503220e441c98203272e1c94387872908da173a279c1d71d7d136676380b900d2006c39287290e560c8426c8ebf032a25242e744d986421cac392839f15f2007c05c806903721364279818b039e3a3c01a88971cca07bc484489783e22422375ce7b1cda3a1c073928089e71c94394815d0b9d1366190872b0e4a0e7c034819302ba3ba4178c72529da31a45b040b981721b6c3b5801f049e0ba400d832306420acc26c84f30dd6392444e82f12a6e3a3c0de8e8090931e0c5c044f382f2058c27988bf0dd706e444e8e4889e71c3c38a87250e560e441cf83091cde391c7608ea301c20ddcb9a44d99cc202e419183210566392444e81b9038206fc74795231d0102e600f80350e4e1c9439482b326161ab43308e491dde038405c8ea90cee3b7c25d88971da902e60709351265a55ea00fce731d360b1436d94b91ce6392426c86eb0172006c74d8e73058a4dac15984f312aa13dc00f8ed509f23b9226cce9b058a39cc3b487270e4a1b6c377930b0d5a19848618dbd1c923acc28c8eef09760bec26c8ede8dd739cc72482b301c225547398e4909ee39cc74d82c526d6006c15986ef09e6007c73f84f91d623b74018806d0f3e21243754e7f8e521cac44e81b9207a39fc72f401f8ed21ca43958713003e06e444e44f3858a1c4436d86c6803f13bcbc684f301b2007c0d785ea9dd71b6cb5a4ebf809a051273fc7290e565302739c2d51d3536f68988ed49a6301540a244d99be23b9422884f909b132ae393876b0e560c8c36d87b30f6e1f9e03f90bd05d1006e393872b000e3a6c01480150e4e1ca424695210fce006c0bc8cab01ce3a3a655c72b06421c943f383bd06de006c0c081050206548401a8cab0e523afc6de97f3166d32ae74192811ced1f9e655831b004e1c3c38a801b02060c8439587251d8e0e7c1c9828106de0414a908727000e00a400a87290db6146c74d80351a62) (ReplayFast.packedGroup 6 0x40a495f572b832e17bab92d11f0eb6441ab8dc3f718954f361f893ccad9740a4b2448b98b8622e2b61c73d29a55a96b23875b2b4d5976bd985aaa05340a442e4ea387de3a8ab29c11d0ab9070e08e81c2ac871904aae958e98ab3154b528af0ac5f1d242d5562d855e0aa431680db095d58ae1d5970d02724c02712c60d1c4a17b42f482092925582e06e860b2c1638963b68e24ac1717b42f494250e321c74b8d967f0efe53d436656038c161ddab00d44b0d9a1b5444a55e787d65d6aaf1c10d069957862fc856c9cd3015473455cf9c2640f2ae3c6252cb9567e6289418ab330a9c126558f866a0d5aac4c39107260c34723557b8dae1962aa6c3ed076e0d9438d8760aa8f1e1c5e54bb397661e2c5e555398c3e3b92a9bc73b13dd0e3e206838eaa4714f4a57856d00aa122c22a81670b55371619d8dc4aa431b4cabb5509826a0652721c6d11c853b3ea1e86c707f63b3aa76c3e52f9953a619b88a2a9871824a4dc545293553069b89722a97b4c04a038139273d3906128887d1026390432054b9876655528a1c5b32a0139c69688e709083099c13586db1081420654883bc9b3b44a48a183772101185630a8d6108e23672a0dc47511651c3630f87350e1922ce19a88b2903b0fb440e4d2d8d1a5662337c7352a8a19ba033c0671a594ffe0d781b5041617a25a8d3ff28362d42a51c031007600f479d54a1a83212b2a3dc30d27e95086013802b2ee2324424651e189f2478260bcc21182e11d460c541baa8e4ffc2378b3ea81301549f253ffac16551a9fbc0ef01614f9e08e95c6a7c714642fa84f50a214f361d7897aa7870ed404753998a4615fc25153738e861dea9b5c20d061a107a9a8c555024d135e28f84d683d3014c02781e88f8f08e43e38294a18b080c11880c9083d1aee35d90c507894d2e36a9690952b0cec99a8a94a6670fbc36d97b692db580c4b65119820a06c2875d11921d606f480a532d820a07fc0d8532581de4b2e02680aca3430eb49805141a83212c289cc54d0a9649e2898d1310d161a4c59f513196821a645c54efd8da63bf287fc02b2bf60aba81cc7430e761ab27f6c4e327f53f8635186f69cfb18d473e4fa987ae17927c7c027002a09a27c5c21111a93bce36a82a307d20ba24edc6a50d9e276c02b93fc9dcf0fcc68a836a9dcb11d431f4ee1890257c276ec3ed29793b5e1f6972300a65caa768c33b075604e41b44ecf85120f12765c0530092064264ec02d025658fa1d4c33b075632721c7c3ed06765c8c1d4972b088611141c7805326cd3b2628c851508ae13d2762c0850a5654c2737ce6f1ff23f5c15a8fec9d831dbc2214eb78ee21112759c20b27c53ac6393959e9d570a3c7f04ea38642110a747c3f107ca06ba680c4d51a024302745c33504a25fb414788f7037e0d5a744c53d2f893a1e2e494ae9d07047496d855c9d031cacb004e7f8b6e540273ec4e327fd39ee87f91050d6a43d273cc02d24c611e49274e7587d61ca4a104c938dc2324a739c0f1009e02bc9a985fd25964dca738c3f1088d0ffe1b883fe9cdf39bc8d082b9228139be15d82b7227139b618293190476552c193832b2efa59b402b82651cd70fb4b954e678a221b8495785f50a31399626e86d3289539861de875b0319396e064827e9cb3015c32993cd112d31a61818c689cab0c0cac74e5186124c641744e4faa964c6434f977c9c9b4bbc3574e4b80ce037401284ae9c9314b43bf4e47a61a0a0226cd28327321362721c6270cb938ce03095e29c6304440898e2a9c5b13d427785f50bd538ae33c867b0e45389eac092c707c538963bb87170d89388e27b85ac9c430d14b6596e8893b19ac24e4e178bca5f5a6dec23d058a0aaa6dbd541056136be074935089431f3441a84a09957082c3bd483d907a0542642c57f094131a6162832a98bf178ca8c97d096c308340b049cb87e64c024aad419095d25260799432921319dc9cc84ae917f030c941489d80c203d406e42f980f60be49a24897a55a5422139c0cb2505002e0058272901f562494147ebad864a0a3dcc52b2fa11e466df8b9a8dd7528c9b1459d879a0fdc964457b87ee02740f5451b826e5362247c56f290e5362228d23109763dfa212cfa91f15108e2c885890e450e062cb859d2619042e1f49038820303a484a40738e9a16a2022c5f71b5d00be2118c5e8037006c080401f8d5a1bda00dc01f0e4a1cac190801b077a0e7c744802f030a573a017c3210e561c9400d839f077a007c744816b1cde123c72c8061024615f42bd8ec51d960814017401b891e007c00d818303123944ae68e908037007c00d8e89008a06147644045891e006c72c801f1d120184091816b003e3a2438787151cde0e442be857b04063b14765802f8a5a32aa00dc48f003e1c943958321005e006c0b58e5102163a4200dc02f0642123c030801b0ed21c3c38a876b06460c6c36d818f07260e44212820319564ebc174823103d20f5c40f860b283500be1b7848f003e006c38787150db606140b98e6707260e4421293af1d0a39443b4876b05d207aca9b8e791c7a4cfc9e193e6803f0c843958725003e0dbc1cf83bd1d8d007e00f8e3700e610943b586db005e0c249d782e8805f01cc2128381031200bc032870f0e2a1dac191831b0db60e449418017008a0a0428d82e908a2084465597bd082a)))) (q (q (ReplayFast.packedGroup 6 0x1eb43df81268c370cec98087230aca4f92098c057047609ac13483f300ca020c184833b2602225c09893e48c3301ec17793448c0b11d4b598ee48b2b1c6c38f867e8ab714544e2850e8a3f047429984752ac5132e2da92c11086132a28bc68f0c3e3f0223bd4a10d0d10a62dc85370c0621a210bc3472741070e1f783f72d5100f61fb982d08ee00f40e1968c842b1abcb0e41c3b05a0e8401e8477180e0fcc1f483ef0386336457c8771042a085c08b861a842f37e40cc93651022206441387dd26c610a498342159bf206642a8811d2c46304c4088819194e4ba441387dd0e9a16520e1c78b08ed00f623b878b07420fdc1f483f3042e11dc60382b316ea1dac3b88a69163228245af81990aee14d408e981f0386588c10a881110324ba43ee885f28ce175ca42855b0a3e13e401e98230c0a21d43d44477980e085cc1683a107ee0fcc1f483ef0ee21dac3b78477196e346c52f8d2f033229a46828517303e588a28bc11d0a6a204440c92e90fba217ca3394850ab6133c04384690a2e606a23bc3a107de2c9cc16847707de2cca23bc47707de1dac3b883e907e6085c5348b2288ef301cc1683f707e60fa41f782b308ee27f43b8811d114a215c43092e90fbe18645fe928a8c33066498386192ef511de60383f707d20fbc2d885bf181a556c1cc9811196606640e196230c2e11dc4084c0d8aa20fbc6374bfda972172cc008a4b17fa31644a9c953114929a62e594b90e7e14f4b85965d14d247b46ee4a678b8e23345334c0787e60fbc69c4a698e7e14f42e38cba8b5f06d40d9966f022600a406c84af0b5d299e39f853d0b8e5c2cb2e930f2f66548c23c953e8d0b1dc43b78ec8842f0fcc1f782170d0a5a1a481c20b03651a161f7982d042e2cccc16821707d2303453383a1305a085c3428c070f16240c4f38df90332304c5348ca6982758f49799820980f085c1f983ef180e1e2c57c4c078d0a60b41d0821714ce1d241f483ef180e30363c58cd8980f4d94408881925d2209c3ee859503325baa2cad3632c4a0fec6fc975f0b291a16c16821714ce1dc408b811d0f16186e7438dce842f299c1f78771180e303460982170b624b9caad83990c361a1408b811d2ea632943c48dcc994b1dc41f78a67180e303460982170f16186a342c199194a51b49b2461b8b62556c1cc92e70d0a4d9440c87dd260e186c5944685822e0474ba9821991e2341210bcc13181a299c60383a107ee0fa41f787712dd2085c08b811d2ea6341454886a311e1085e59481991522172c351955b07324b6c9b288111032209c3ee9363260e0fec10b82190d0a23c63c38d0c8d0b172caad8a910a7a5d4cb2e97b311e205f433b97f10d095ba66038a6718263034b74878b194b2a440cc86a32972172caad839926ca204441398210f123292b74ca67181a1dc408b811d2ea61e2c5af4c1387d20fbc3b78c130f161e247f08cd699774c3cbd985a8982732dc3c38fe1197530361f783f30ede33ec6068fe1182537ce3c58d6e9a471e2c6f94c0787420fbc6038d1b15221a8c3c38d22980f0e8454886a30f16301a534c7710ed614f4b74982894cf0fbc1fb982d14ce29a45588a910d461e245574a6987de0fdcc16878b14cf29a452f8a910d461e1c533582d8f061e141f78b28b05720ac42d88a488db1d1422a846d095d60a629e8e870b924cb4b9984550ad95eb6079934e996b004cbd64bfd822e292c5fe811d1d0e32d2c13c02900320512c12cddd283d4b5622a932c83870664b1192d503854bb60cc853517634bb45d84c5998b25dac5fe562fa57a34c2478c53d11e219c4b17527d8ce249f296dd2db1149376642b83fb1bb1608e0718096b0430ff45d8581f87325552c0dccf508de338ac08ca590b7e297ac07c71f2b11310e76192d7035d28c66218a310436303ac00c3992ab55ffe2a286092c2e1d14a2085a8acbb1cfcb2e930eaff71c6c2d554db92a60d5a2c7d0d50b1e5104a6d57f98e361c543908db69bcf1e0c3c08de6afef04345b057f3a7fe17babf8c111036934063018d00afdf1724256852d27da12c2b99c12d027600b2b00c62d2c015486a909732990b148c64248f18e5223c2519c4df14655e6e072979aaf731b3c37d41a7804e069abd3c0d72f4d000e0fc8002a6d70e249b547eb81ea1faaa45c049273d2a0e2fc8a829e3b18b478e47fb86421fea863c031218d4cb62e497b888170ebc2054dfd8db637f2992c5f32915075e0eb93248393072499653fd8da24ff2bf6c74508d9081e367944a836f081c0db4dfb8db637ea869c3ef21a54ec636d93b0ac8b1cf4b2241a7802a069abd3c40f2f4d370e2fa8dc29bfb0fbc6fe41ab8c1a06aab74c3452dd15b2636b96c8ad371a6cb4d57d188aa117c2b957cda52e1452be2c26704d608f4bda535b81de515a294c52929a24a5c2c48e2b115a45a2759c5e71d654bf602992fca68f0b54739528186ea4a0405b93da80174d1c9ad800b285d58b61f583f7228d43fe15490ff2c5a036c8b484aeaf1f10cc3b9576f8bce4a52b0dc7192c351146bb78451097e12dc7bb576fa48248a42628f7aaecb0c3414250298c3e1a342db902890832104175575d8c1217ccb0c8df12915211e423925caeb7171ca91930eae731cfcbae57358db65f6ab99c0110dc255da95fc22d089519be24c866e9bb73f042388ddaa053) (q (ReplayFast.packedGroup 6 0x481a0cfc7f90fa20a5c0cf86b50ba2481c957971f23fa47dc29288ec83b703a417791ef263645cc18a933c839706dc8e4809701ce42740008e1b07e60fb416e81db0f324524a5580151ed25bf486c81cb218a47ba0e5cdaf0f3e1fdc07495df22e622548d18237056a0a520dbc09701ce000470d935306da0da4a5583ed0e36549c3bc409781ce000470d905b1ffe025c8a4836d06d252ac1f983ed06820cfcb7e90d9037e06dc8e4914723460ae450a8a1714320ff4a9391ee836f416c7ff80e70002386c04b836906825bf486c81bf0e361c841b683f3213a0d3c26b4097a0b63ffc01c80e7213a03f40008e1b069e025c15983f306ce0d04b7e90d9037e06dc8e480e527b906de07380011c36025c1f9836706825bf486c93010566427416b82c51ca2468c8b981130f8e47ba04bd05b1ffe00e4073909d01fa000470d834f012e4724a9580f71cda468c8b9811323de0ddca1787c50f964ca4a2793230242113413c81bf0cc243640ff943706ce0fb446f84af242222a48fe4113840610ec183841f06761d1c1c94097a0b63ffc01c8077213a386c1a780e5012e08f444a9529259245cc06b82ed23de48440fd8377022643640df80fd27aa4cfa089d05b213a03f40008e1b03661e5c29085270aa9025e7ff905b01ce000470d834f234606dc0df90d92dfa04441b383ed0396468c15b905b007203943d6809709ee0d3c07381b7037e43640008e1b2dfa04441b3877103fe06cc0898029002a427402d84e523fa162c17c861903fa48342f39207289247dc326848a85f30d9c1f687710ede00a484e8e1b1d8e1c8c3a382f88b17148c28e8555a41a179c90342f9a346016c2aa91ef03f60be429292108aab107c3ba80db0d8e13bc2f444e5836604440898029002a3b1c2729207284a51246ee852d23ee38c4456848b0c9a45a2272c5e7252e53446f887490b5218b421141cb8f46072ca878f68839707fc0798230836f0adc072905b0072427407e93dc8347386c8a48369274e0ae419f91c9228e468a093c001009e11ac05540e7a0b64274883834f01ce24f47ff40e783e203f401c81c101c6048499587bf0fca4cc2000ce1b069e416c0dc83f529ee049c1b68367220e0d04073909d00023ffc24d803901c61ea48f74001a75e0002073c00107ea049c70d93af008315540f0400187ea0d9c1a0836d047e049c88394f70372386c1a7905b1ed200cc07381cb23de07cc48c87a9213a1f7c08c81b70bee07ac027846b1a2a01fc0ea81b7008248340ca94fd0b2647f42918577220e3da407381a30b165c7c27291f701ba12ec17680008f5307cc07e812126561eec21387c3239250bc98c91728397049c1fa83670682386c0e5849b83c207ac2fb8e18839753dc1fa836d263645cc093905b1ed200cc1b3834103720d3c763846b0936472499e87a12652048407e80ff213a4364a7e8041270d049e0e581268f1b0fd43e4449b809e0b541839429015e1b74739446b9c36416c06480c701e203bc07691c9220e3da4019846b03720fd4a7b9431277247ba235c0ef220e416c0768f69006603c48e480df1c360d3c235909d2882436407f81bb03de048499587c10842109c3d291ef267a4dac8b9446b81de03b40a3818a81a73b0cbf880d30bea28cc68a41cb81e60fd49a7836c824f3da4235905b00660fd41b3834106da08fca7b81b91c360d3c03181190fbe53f40e5816f0aee3ffc9058127218e1e7c3d0883926524d448fb971f00ae019c24d920688d7416c7b4803307ea0db4a7b81b91c360d3c84e80fd08d608ac09090d90f761f043e187cf0f4a1e348b99379267a47bca9391c88f1b4c6c18491ef27e6468a235d05b069e00cc0dc80fd02421f043d287bf0f5a1eec02c83f506ce1c6c390836d29ee386c04081cb1ffe01dc07090c70126025415984d70f5247248fb952b263211ac8d1878d22e51f7ea7b8e1b0232018c82d90d901fe01e4019805907ea0d9c1a0836d047e06e41a781210f761f7c06f80e101d23ffc8e4804f05aa39b4a95802d22e6468c226878c8fbf416c1a780330372436407f81210f821e94a7b8e1b023201a41fa836706820db40368125024e482c3d491f7097647f42c9816102de529c06381e5009e50723d4c23f00ae019c13491fd0ca613049074127898a049c02b91f68937126c8fe4555aafe06da26bc0fd01ca00e476381210f761efc3e187ad01260adc8d188952f3245cca1791ee824b0fcc1b6836706820d3c70d825704ba04942a8891904be0acc82d84d71ed24ebcbd681731ffe441c9058039038215542df91f7285a383c24381ef1926210a26bc91907e60d9c1b6825d2602386c08c8d15089a0d041a78257024a154412f905b00d200cc093920b0f5247f425d91f71c1e121c90384f71926510486c84d702de441a26bd05b01fe084c0dd8041024248343dd883709ad1ea6093920b0066246468a844d06820d3c2c9806729fe11740b0816f23ee4364903820f220e11bc07f920d0376135c09087c11095049e25f84c523fa019c8fb4125a0b60acc3d48f6900661f7c0938125037203f407f909d1087510486c47df85661ea47b480330f7e1f043d687a50fbe441c4218fff01c2024c0dc81bf2dfa4362421c2b30f523da416a950f23911f7e3e087a505661ea47b480332bfd1ea69d797ad1ffe441c95881c10072) (ReplayFast.packedGroup 6 0xb4416682b30ce61d2c1b793b52f5a4ebc0ac84e507060e1c213854b0af50e1e0249283018608ec03080c92a7a025c0ff86730e9605641c3457b882a0b7a272c2f506023fc487d91d128a605fc827438782fe0e0cbeb963f08d6498c35085ce82ab055417a93b5212a0bd418093b52316473a0aad3b52172462c91240bb856602fc05e80bb00924a0c064953d0476025c1b780c7276a5eb49d797e92f6a114c3d4862f0f42462c0b2817102e60e1c0aa84e520e215ec90a912523d6471c0d78fb5266d1ea63d482fb05ea43d47ef919f28a605fc82547a98f520bbc8e38fef21f205fca29904c8f5347ac7fd910502fe514c82c47a1a76a18bc3d0445380924a0c064953d0ce608ec04b874b0cc2032c06193b502b20184229862f0f261e8684882ef21311e4e0249283019254f411d80970e96462c3bc462fa76a0c0417d82f5211a462c8cc4453817e02f41b7857d02a21f3441a84a3089a114c67e82dd09ea493417d91ba8c3318648ef82fb2335186617782f52371141628297d68b1707f42bf883d19091556807923b09f248a20fdc1f103f644322a6c0792699152e042872308c601b228ec5e30a5637d216fc6c505bd1416040926905ba446227bc7831c0d127e923849f246913a6378911e89cb0fa41ed44d98e9a16aca0f872108d5135e93185728943113c1fe446ba8723482213cff72202514c82a43fd80be14949aa43c18cf61de21aec74b05f10c56b99857085f30cec1d58390852b021414a962a85bf57ac17342dd8e460b3e2a6854b00590a5e024826b0c4a5e0a14ac463266909e645e90b08473514c82842378b6e35020ffc74b0476584c33e939f04d618bc1f9962a83f30ed422441db83b615f421391da83db1494250815083b7428c2be921e83970fbc22541b7a6021dbc32b41a3a5ce299a0cfd03d1a6219720cec3b30e8225820cdc50b28ad05ae0b581ef03ee41ea0b5cfc320e5053636a863505421b1a093c9090cee00ac26c80c90501038610483d51d850036070800c824b2b5456684731591048689a8fd3056e44f2086d3050ead03fe39493b681d7101c074c3e507b5039e1ba892481cb48e48d986b5245d038e9049003234e47e48a5961517a5034ec12929080cb019488f40979cb64a0a04ac375214d01b603080472f9d019630b925280c704a40f0405da432480c8bb405995a61e0c56e403f8092509a01cc4e92c1500268e0901b056e4792001d2550de2478a000d05b069e386c00080652882436407f800307e60fb400494ab024e3ffc01c81bf02421efc3f287d51316468c00791c9060e502c193910701be07bc998932a801f00e407282b700b1002600183ed07e6000470d8065288243641a7905b0012009c014810d06d2049c7ff81bf007203fc09087bb0f9e003c8e4952b007e468c10693f323dd003e0df80ff007204843df87ad0f761f3c0728059012a0adc27b91a3112a4b248b991ef242201740fc87b10a4e14843eb920d240e1744baa400980060fb40008e1b00ca510486c905b001206ec0df91071ffe08049c9400980060fb403280011c36002402e88cb119223148b983fd26d647ba004c00307da0fcc82d80011c360194a2090d901fe0d3c0078369024e3ffc01c8009024201643dd87bf0f9e018c06b81ed041a54a40cd91ef0782468a031c161007e472415b91a3047a4b248f7921103f21ec42938525241a167c8fe403faa56468c9f9951723dd003e00183ed07e6416c0008e1b00ca510486c80ff069e0d7419f9149007e04843dd87c10f9e1e940078fff0f323da46d791c9228e468c9f991ef00670834a8b400fa0b60d3c0008e1b00ca510486c80ff229200fc09087bf0f5a000c1f9800903460162001d05b0002386c032944121b203fc03c8063069e4c041b68367023208fc1a0800323924d4ca9593191ffe468c8b98039037e08e402e8033001201b47b4800f089a00b402b91f7089e47f404981610b261ef49054093841a08042228fa4801f03fc03c800e80db0db400193b5239100260718008806700e403182b304ba345422687930f5a024c958800981c201b2001c36706da019470d930102320004a2090d900c6416c00191ef0012097498d8d1522e61134019809701d203ac036c06d1ed100ce82d803900663ffc7b4846b2505025e15980ff069e01647ff82cf2346513c3d0933d275e3da2036c16b220d016607f81bf27b900261b38065000647bc38d872106da416c0008e1b2882436407f834f1d8e049cbcc8fff234600e40df80e5056e4f72001c36d20b6000470d80652882436407f8079069e0bcc0fc8009024e3ffc01c81bf01ca000c8d1889522e6017490881210f761efc3e7887928ca1eb40ce8525240e02542e88e2323f900261b3836d2602000470d806520b6049412e944121b207e41fd8311023203fc1a780091ed205ac8838449037603ac2138a4b26560f0401c91a3059e3ffa004c1f905e603fc03c834f00b200cc074889f00da441c3cf87a110f24ca4090816f037e482c7ff800901de47dc94680670a0a47f428e920680cb000470d905b213a016c07e80e7012e01fc07781b72392072c980836d06ce013c093928d0e3e08fc1a082b3059e0b7c06991a321b201ec17781f7275e3da407481db0f8e0f048b980652c3e198490886c7033e1f143da814d0a4a14842bb91fd252e))) (q (ReplayFast.packedGroup 6 0x2e32091cb9b2c1a2d1a07ece152ce2373205fc76b0ece003c175801b2efd025e05f8027012e4d043ea40bf80b606240be9283019612b42bb812701ea031c06193af02e2060c33d800f00c200b41228243017e16a430482e10cf25c3ca8985111c561dac3b495ed03c21cac07e8e3d024627d474e40fd9cae397c7c88e5d1596394a05fc4ad0cf6165c3bb40bd83c2004440f405b824e003c025845500b64a0c065817d031212bc05f84ac80b7012cc028455024e003c030805b017a277c25780d101b60a1c12282472e86508205ec05b0fd6012c093800f00c209cc22a80bd0cf66014256853d0b921d8c05f813d025a4c340168e0f010601fc3a98f5305c239bc48f892d126624841ce9614817f02f4a5790c90eda56cc24540bd891a122436e95b280b7012c02d928281771e04c01405b88aa012cc0280610186032c67e84af095a09ec33c846a801f0184024823b02b24a0c04b80c30192032ca9e800f024e19e402d845519fa11ac256405b8e96030c0248061052e016c19d8363283258aa02fc4b92481016e1d581b72c7d00be0178ceb0f0233b2017c7850f123652007c23b0092025c94180c92a7a1d2c06197ad275e056403081ff0ce602ec02f800f0f26016c3a5866106de037c05e907d22223f14890857d089e12dc03b85250b160ff4060802e817b030c2d884d90e9619841b780df0196031c05e80bf026203f42be82f10f9a20d40a385251e4e4d220a3d235096e127a07ec66121723e748548077096e12840f981ef2146385c83a40bf817e15e42918d65138e12dc9a490a8817b0dbc30b80bd017f42d492c90190afa149403b9348817b16c405e405b80c2012411d8159012e4a0c061800f0b620324a9e81ff0f2613643a5867300be032c06397ad2226016c30b9243017b184c28982dd2a6a0df4944405b80924a0c9238061019254f4061823b012e07fc00785b10ce61d2c02d852102a248ea02dc06100924a0c064953d018608ec04b81ff001e1e4c85697ad222607c49d7900f00ee016c05d86730e960dbc06f93b502b24d2443c87970a9a1f8407e90e7043e088483181b903b605f41c1850481731b6437d400f8172003c0249283019254f403080c30476025c0ff867306de4ed4bd693af23b6403c920911302fe418ca2982b3056e02f48da40b9801e01249d7823b012e4ed494180c92a7a1d2c03080c303fe19cc02f80bb06de037cbd6815902aa02e40c483ab2236405c83482650566514a05cc04925060324a9e8061018608ec04b81ff02b24ebcbd693b501be0dbc3a586730176017c00781550cc202e48048fc5203a3e4422781f10a4a03f40a5854d0f2e1f347d9807d106a405425193990aee3acc80c40b980924a0c064953d00c2030c11d809703fe05649d797ad276a037c1b7874b0ce602ec02f800f02aa58fc35080770172410c89080fd0a4a1e5c0fb81fd005f07ec866802f223902e603b823b0092025c1b7928301be4ed40f880bf23ce414c29280b8817f01dc0a397ad031e08ec024809706de4a0c06f80cb018e030c9d7806103da149405f82b3056e02f48e141ed83e24d243cb85770afe03f483585cf0c2617cc26b415580b605f40bf91e324aa482c88d901700da041c292842b03e201dc43c854d26921f84877857f043a49440dc926b122a119a02fc1590476194c9cf826b2c7e5eec1f9861a805f5f5c7d485e5079e5c02007c793217201840249283019254f4061823b012e07fc05d800f005e05fcb1f86a103121e4c02f86730e96037cbd693af02b2149483e8f9d2042427403b81c10ffa428c1c197d708d6498c2e7402f8f2642ca007d3b5001e424c0b991dc801f012494180c92a7a0184061823b012e07fc339874b275e056401782b326fe02f41a7833b125e0b740aa816502e659bc8329011236e003c87441559f360adc847402fa15a4ed4bd693af231605940b88173005e41948089221222a07046d440bb80924a0c064953d00c2030c11d809703fe19cc1b793b52f5a4ebc05d8619017a0acc0aa823903da462c0b9922105e6477211cc23905ea404c924911728a605fc8334239a3ba43f47f9817f047107b685782f5212505562d893b5017618640249283019254f403080c30476025c0ff8673017a0b44166874b275e04c416f81518ef208ec024809725060324a9e874b2f5a05648c593810706152c0c74131882a1de205dc04925060324a9e8061018608ec04b81ff0ce602eca458151017a5b642298130817b0184024823b02b2025c94180c92a7a1d2c061937f06760b7449780c7112a02f439183e724ca0f72098d3b50c5e1e840b9813082a30184024823b02b24a0c064953d0186025c0ff86730e9602ec9bf948b0d424ed40a3835d2fae371493180bd2db2114c0a882fb05ea46720a8c5cf026347ac17791c6817b0124941823b012e4dfc1d5833b29160324a9e874b02b25bc4963854b134502ee030804925060324a9e80c30476025c0ff866106de5eb49d782b301760b340aa8131017a02fe92a9121203a05fca29906e817b02fc05e836f0afa05443e688352afa128c91a844d0ca658ac135413182aa01840249283019254f4061823b012e07fc05d80bd0e9619841b793b502b20c0417a83870afa07b425b91cf23aa4e043298130870f0bd40aa806100924a0c064953d018608ec04b81ff0176) (q (ReplayFast.packedGroup 6 0xc2c2bc8529055209242bd85250a9915ee31887672895149618582a90c6a121c34886a70d8a1d9cbcf87750a4914a62bc84e98daa13a41f7944b0a9a121cc0486a70d22141423a90e5033233343c48cb289d31b542748c4685430c2c15087670daa5e7c3a1873b24fe1dd429485799aa61e046a845298a5215366ba854b8f0235da294c691090e149629184a10a4a1e046b0452588ea1412291d237245e174c87245059b121e046c344e5985230646118c17184240a460d42a18616092c15084e50e4a4d2c3b9859d14b21e2453944e589ca13a638886c489cb0a8495387730b3a070c3c28a5889731214ab885728947128c1eb977289471b4c27186c88943358c31d8d88893f0faca5d446789f6353a229c9192765113ec038d62889b3acc36244278c665d52205d13116890ff636786f8834b18242d44063834a018a1e0c6ab2b810e4623c95e087130f5c0d943878c5a1cf4392808b2896147494b97d6870718b436a86cd112a5a7a1c0c4bb23010df601a95dc81cf3674073907f2105003617f800c86c7097c175435d8cd64852180c6d901fd0bd639097fa85e70ed470d817b21bd0bc6a6a801085df12ec88942df88e6187cb6542c381220b0a168c33d01d50b3608b83ed29bd0af63688772852f17cca5f42878dbe5f6a13ec3f701521b8417542739ebe3d847b2421da28a44a4335914c83b70dcc1b8908a812b02548bf41c18c3e1a2c31f41bf90f62214413880910363a2a08cc7831afd00fe0ed81c113d60d0439081bf027a3b741f683b5007e15cc02b802d232e509a01fc21d03b604642e4813d13d61c6c4f7871f076a06fc76e92f10eda159c32b826900325fbc7a8803e848b2d1c5c7868f172900fe1f683b526023b74b0f871f0cae00fc38d87792fee044c37c81230472090e0ff8b4684733e04b45924484431cbc3998b08843f1e0c5ba421d83b6070408c85c913d61c6c4f783410e3e1c841f6813d076a4c0476e92f1043a4c6cbfb8113043e15cc3b6844b081e104411780dd0df61ac43579279094e56da10fc0570ca6509a0edc1c1023217244f583410e4206fc09e8edd076a4bc412e802d1506076cbe8845d0bf608743b683b50e3e0fb49808edd26365fdc089844b045e4a3436281fb2f69044e9da8113031508766d689ea83b704f476e83b513d61c6c08c834103b64ed41f693010b9207c40c58b61088907c621d877883b71ca41da89eb0e421c6c38f89ef0232070409e8edd04be076c1a081bf04ba1724978821d045e08ac3bc8721005a2a0c946871f03e21b5436286c709ce41e20f8d64702461c840168a83049e1c6c0fd97b509ae11a4b8f97f30eee18040f888490c8a21ec9748783170a2db45a790c116e908761da83ed089507c65c48b9916e62dfc6808b5883b71ac435697d71d4507061f6813d076a4c0497889ac82330fb409e83b526023b749788e330382030c08c934f0321070609e8edd13d61c842b88057290e0d04a6281c10e3627bc0df802d08fa076c0f881ff8f061e045c341fd80ae509a0fdc30b2ff107c602b81ed86f609a20edcedd0e360cc402b824f04d22e3c23481ed1426076c5bf41ed8d12591c09141db8332191443d8827092e0f1a0e0c3b525e227ac38d89ef163a1e0c1da92f1163106fe19f89ea836f0cdc19a8bf882a31b7423f85f92ba1052e0798185286615d2098c7272e2a5982092c41d2f7d025eacd943c80c3251c5f285b717b5016e04b805b00c20492093c78316790186255812700c21bf407a83050fd64a0c0ae8013008e4fb42c69533031d0496256852d0cf61dda072d6ef15d502fe05f8f0281c7038c0df81bd2085038e7c881bb1f8902fe77f81c103763e8a036cc8d0736340a02dc14b00b6589cbbf40658d8a434a02dc14b04fa0184032805b01e6080c941801301ba14b49f6405b80ca052c1c1827b012e19e433d800f00b6049cb87806d06d202fa036c17f00da1d8c394815902463b347788e931d7a10ac63740bf829601949d7809700b6049c0078389031e0e0c1b78679017e458c07191cd2006417c850910b0576514a071d16301c6039475e910320ae425c8ec852923c24372072c12501ca42da092d047224e13a41a88af281cb0aeca29906c81c73fe47c88fc91fae3e7c21581f1268502feb878a1b024501960a581271436003c0a58151095a032c9418ed1008e005429680d900b64ebc94b851103b6049c33d8679012e09f40db970f024602fc032817307220d0cbf788951cde1b340718c55024a0392032d25700ca2be490740bfa52e09f413d93af024e003c17080bf02620bac3b686d503d6560c0d8932502ab173c0aa4151801e049c02d8097029609f40db81511a8501b602388bf00d9076e0a5827d012e018407981852506004c0ed84ab2a6252da0edc67b1c9212b20dbd70f00c2102cad08449275a048c0798177030a15d4941801301ba12ac0aad53524a5052e0a584ad02aa50f433d80970fd6052c256830d04fe005c94180f302b20e043bb41598ed6112a0aac67b02aa09fc186877882ab049c007805b2e1e025c0a584ad02a2048ca2c87eb275e0c2417086790cf6005c98683812506151406395132a321444071839f2faa1dfa0a8c5cb0ec5052e06d80cb101d051e40482bc82631dc43b79489007a57ac94b944a812f025c00b93410781048e09189bb2c1e) (ReplayFast.packedGroup 6 0xbc2ab86690ce62cec2338b428ce71cec6b88cc91b0a14d426a86730c76589c63d46738776360a31dc6230c7519a639d87250d9e1de4045842706f618fa2abc5570cd1051e0a388848cd3336c3c58d4a8c7f0c2c12580bb2f31155e2ab86168bab35747f093ed0db618045e485d52ade409a31dc3370e6e2364a07461799ba1e2c6ac4557877e00bc2c585570c2e18be6f98ce08c2f119c674878b1af9185630f83370e6e559c6ea93268aaf11d439d85792fce1de4045868907f6084421382890616107c30b862f10f6220c30a882710be4f4c60e83c529e21c2c2d885568c5f11d4ad58b408c2f331466595ab0c2b220c42f95ef0b62511a2c5cce50f1635e2213d3fb084e58221dfc3bf1aa61e0c6a5457992324fb446a82110e861b3c316820721865ef42d6951520ee152e19186fa877f00bc24382a109a20f0c2bc874327da2354b13840f0a9a5e84274857d27da180429a83bf1b2613542c585d50d1221bcb2388910a950efe29a847511aa103c9f686012c4e0efc3449647055a2d0c26a86210baa46b4436828f174e15fe19b873310d50efe3a183bf0afd1536367862d040e5ef42d6854d09d915e62bc84e88ba71e0c6b745798af20f0a2c5c6210a6a11d487083bf10f61cb43a38795066e32022bfc7831af915e62bc857d9ac61e0c6ac4579ac4e11d429a85791b1e320430f83370e6e09149934579ac4e15e42bdc68d168115e629a85790f0635ea2bcc4750c3e1cbc9938783066e31e22a6c02b17a9152e8138bce89a31344676878319c5141638b877889a31e2c3c28d80805f00bc31841c392321de420895bb2c764afa017c62f0a46070c017861908cf135423a853508ce1a24ae085b12bde215c97488d90ba900be0178d910f0e35f2233c8d90f39070e2bc9809005e121c0e187430a0a119c6ba8d9102460efa233c54b005e141423386973005119e23a846709aa3f6c87044678f02364a1dfc8d10f39070e34886a7038500be59a8b370c5e00bc233854d09a214d42918475077e00bc233854d0ba6148c23a802f08ce15342be43bf805e119c2a683bf197d153639d8725011618b42f2820b2a161c8a233c02f08ce18b43a187770ef208442f28e192a1600a439197550ece1b12233c57930121a9c34884870387070c28243838f12338a0e1c475246500be0e187130e321c74390802f0176119c045944b2c02235447483830daa4b24a0c96fb0a5a5912233cb35166e070c01785310a462d1423a83c10b6215fc2ab440b804e4ef21dfccc908ce3302017c02f0d62343c78e85ad2c0100be2bc802f301102ee38c851d0eed00be0e186910d4e0a8429884870a0a11d4872802f017636546c683bf0e5e187c90e9327081a0cdc63f41c383861db4121840b0c5a512c2d685088817090c2058d510d5656b43c483bb19b5102e59b82430a4611d4233854d1aea363429a840a8a9b186c121852308ea162a233c475198a3334665857b038109261dd95ac8387092426785ad03861c9439d974909da119439183310a12119c6a48d511a8a35346a785350c3e1e2466d808b2c4e180463a8d370ba91496128811d2c851426392873b0e465a7cbe492ee88cf5d2427684650e761c9423385090a9a3372284c7891ac1119e26784671ae235d46b985091fb60702233c4cf0a6a149430a847508ce174e6c6840b8ba616c4af7885d1102102cad5446788ea0f042d895ef10ba220442881c108cd1856ba484ed08ca1cec3928d870f1233942a6c49d2c4e40da292c5351992333466584750d16187c0e0932711061cdc42f8c5b2bde16c48b541c38af209242d681c30d62343a274cd6f0f0635da1e1cd8905f71e0c6bc41c3849216b42a6980903861a9c34884870a6a0bec6668d951b1a361c30a872f0c3e43948d983c3264d0bee29a81c30d4e1a44243850508ea439491591b305420f0c17d87811b1d0bee30f93270cd248e20e1c6c30d8260243538691090e14d40e18d951b1a361c30a90290c3e1cbc76d8d6b264e0cc4b5041c38d4e1a44243850508ea3b6c872922b2472070c44a91850cd6332c0cc85250ee5070e23a8edb09d206640e187728493092417d86170c6335443c38d4a8c2f185c317cd750c371e1c6b7461791d2148c30b86199ac21e1c6ac461788ea162c5a245d39b1a187cae0916b0d1231fc77283372b2d162e1e085b12bde15fe42e888103821e1c6bd457da2621e2467395ab0af7220c42f95ef0b620f02291cd8709a71e1c6bc44d18776267224ec3b713390bee124857911d2121c2a686910d4e1414c0486b30a6a11d48d9852321ca48bc26882a107861b3491c861d0c660bec9938ddd245619a42bd97928543333c3c18cc684930924977857904920a842a688d5090e1a443538505301222543598475243a48bc291918509a2134c17e877924721d14a7c922b0cd612742bdc83f0dd90efe6668d951b1a0efc39798128a4b1e043c48a7507e233b2274c781199d0a862bc84e90af21b54a2581c30d4e1a4424382a10a09070e0e183f70f0229ca150d8090daa11d476d877284930a241fd82a104921c9439d97990daa4d2c740944b0ee600f42928d510f12336a292c5251aea1e2467045258a4a15ec6b0878919b915ee29a85290f1233346c68c271ad61cd430f83350a3d14a66598c0319ce505466f45259b0e1e2467242498542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e5440d8e8b0e722f3c640840d1d4513a63c18d651afa307c29987310c420cd4c0588a709cb217c7c444a1923213440e080450db200bc2fa83f124e21dccaa4870f2c0612843049709012e4fb426f94d1045a027c69e96191cd207aa250c02f008a17d40e084d10db20fc43b984e909fe46f458995350b9e0f0c27287831b2630a42508bce89cb35f45e58c1f09430a3c1288eb51c3e3a72227c60927da0f1201cc9190db23e842718039079238943d986fa87931b642718fed1dfa092c38b868a808b15f401783a10942011426881c1162654d429283c3089e0dbc20683bf11aa139419a83c90f061c22292c6db06420f0c2928d531ada364c29988b50d121be2292c7831a9635946be85331cfe1cc4310870910ae0cdc3ca44a1808a134424381c1005e1b3c1d095350b9e0f0c1bd85230b1e1e0c6a984a1179e149453a458f9a9622845368bcb0a4b024480545238162147e07886fa82eb512c31692970d0d011648c84d1038200bc2fb83f109d2147c2a287450c123eacbf6970927da01148228df121aa08b4b0c81751005147e01781c109a213a458995350786113c284c40d2799113e2848d6d1b26113c64085330c42217c19b8739114d14263c188a11aca35f463c97210a66188419b956689d324641f885f70d9e3e84a6a870f2c061de4166959a8073246406d80cb01b200e2227cd531ada450c6c043c99aa635b46c78a750e6a187c28f43c58e8a163cbff43598e560fd4a6a41c18c3200bc0e085f504862c4c33482a106b20dcc6c38d7f14e62f34bca844f1b2218841dd95ad0d120f142928c26878b17d41508bcd1b220a3c39d83bf0ef231fc1fd8337124e0f141e48d6a889f138ca6186d3289635acad192c31b1a14cc61384690c3e1cd468f4359805e090c0e086690bea0a8439d8b130cf60dcc6c38bcd1b220eecad687790d1210344938c7f1ad60cdc299873906b2205461343c98a661ce49e043738f0e2cf21acc6210a661ce43ca8c8910f6093c7dd41c18c3219a4121802f06e6182429183bb251256b42d886890c62180423a8a3710ca07046b585332a0222d442e8d9111023b94ad5861d2a8a3634249969f079214220e0ca3710ca11d4300873b0e4a1e1c1ac8d6510ba14cc44088b51dca07046be861d2a8a35ec24992ef2d3e5f5c1e4c51d2c010dce045824286b354043c38d6485f728dc4cd42a18dc25a42017cb37162600bc1b982a12ce6589c59f8b3b06b21b6457d8535167a27fc7f08b410c3e1cdc49382fb0fb10d661f8974085f7180c59c42a18afa2464268802f06e61b6415095352fda0d642e0899305f50d6648c95352fda1b644c682fb812e0b3619286fa854313a43b1802f06e6134437682a1059a113c017837309a21bb41508763059a2cfc361878317960d6460f42cd8a6a0efc1668d89179e29d46408199066e0bec6c98621051e0f24415882f10d621c439688d10bad0bee48c83b5077e01d41f695fb0efe4f0c1b3813902565c34229823d2c110b361df82fb0d86066429a86a7066e1ccc3c18bcb059a35f4310828f0afe20ac1e442cd833214d43bf82cd114a215c41387950792187414496088eff1c6c38f833f0ef24b24b0446a78f0631e2227cd89179e30a422782510d4d1d8e017837309a21b6437682a124da1d8c6c48bcf1852094436c85fd07e21dcc93687ae8ec71b6493682fb0f062f2c60f82510e121ccc1ce96b502191c26b138c7886b3094408e88a510ba2184440881b06ae0d643848a448ddb00bc1b986c109a11b0e3c18a6c8d830c8405c469780361bea346c2b10d170c2c3bc44ff9f0e134e00d80b8878f081c356438f8c5a41da1b9c6190cd2090c39d802f071e35d46668d870a6a0f1c5e694d3124e0eec34585b11ad656b46bf8c7f0c061ce434484d3184e20546c8867b14e60664976811d09fe0dcc96d467b87e217f4ba244d3999a35d43bc83fb08224bb43468a72878f1cec3928f8714e635fc4938d6b0ef2180c1fd840d25da31fa1c7c669048600bc1e3867b071e1a2c269861a8d17103497744d38e76534c2d884d30dda1a5c19b86c10d1604743c388a517961b0c43046ed8a6a0eecad68689124e0fc42fe90db2e8a103436086972a8e1e1c6b288771af91b0e12896c08d831e1c60f46a792a6563a1c7c02f048619a41e3867b0e760e3c3bc84110d1a186c39d877907f61a5c34588d925d91a361f6868c8d2f1e1c63c468d8bfa08ac8d781352a1607921e3c669048600bc33d83c70c361c947c3873b29a616c434581990f0e307cc0588a51bb21de2345c78714d90f1e01782430cd219ec3928f870d16186c1db92890b6256b4392873b0d2e066449393690d561e1c4c68c790ef21a3419b83fb022e60ac1e346978a6a0edc94485b12b5a1c943708f870e76233c536962714720cdc4938a6b0d561ce43468117114a4bac42b84cf0f2a512c3108a708d1b24641f796270ef21044bea94a906da1c8438f833f2fee0974b868113089608bcacd84a72fad1a2e39d8d7114de35e429a96270ef2066463d83fb1762180c4938d668cf71e1c663467982f6112a339d29720ed051e0a38fba8cd30e0c67585d58f1635fa1c1c7870705155e3c08118877f1d1c1c7402f966a0efc01785570cd219cc6ab8cc11ab6357cb138c770baa14dc4938d548c77163434045d589aa18ec2ea4673877e) (ReplayFast.packedGroup 6 0x210e394884296733c14a1f8f7a966f3da426091fc8d3b1354202c28f01223f9a08cc7810d3a101408c469d880a1e0c34e4b358a9214a234ec69d170d1016be1840489cb588c08e84e510311016017869b1091100e1f683b5080a100c11786ec9627110c22282270b152b8e0bd818108892b2e06b971c959350143bb4ab388f6313254ac0f125952a0e027805303d529c62e7819294df15240af441b88361f52535c47f189929a6304944294cf0cec09e963686c71b7c1b14a5f8f062e0a476c0d7018e0caa34ac6950e9e302a34ac69d0d2a2e4a11bc23711d910c6218877281fb171407e4a59aa9e1b1a525c78315f129163c18a08946f33442dd8cd282bf1d340af4a19af1a5b824f4c78313d1285e94682e6942b1a24b2349ff8b923a224f5c62901a527a634a8b8293c3032c06c823093774b3c083499d8f162cb24cdc02b003209a24c9c3f117e52636b02852b128d15eeb4d857b2d362cfa125c24b0d91262e0c594330ae525866b48d7c92a70a5cbc89604928f14fc2f9892dafe604142f7492599fe510467949218f06039248fd6d115d1246645f802c9213061c0b7839291db2d6c2dd8b5e91d3013c0f048d988360372467c76f0df119a601e82e88aeb22fc33444798bf215d42b7856d08f21f922bac5f90a8213a43f284810ae9232e340867f0a5a58ca43fc2e310fe0b9a464c01b1f49231600a80a3093522fe96e856e86b704dc1ad48bd8f06383245ac783155d213e4279364915b0d1ca6344f78f0213da455c533023a536c2ac48a98e121c8a453c5470f99227eb2a93d2912f14d44bb9364805f00bc32195372ce5222e3bc86cf0e5217e4bc786fa90ff013c13543978686083c1058e27072d20fe39d8779107e022a401c5cd100518fe367863f0ef121e630695d50412581235fc6cf287a1de43be871b0e2e11341ee4643824e2d1a27cc621105620b443f88051122190c47b84f90d7d21de267972a8ce71b3c3a1862d0ce6081a43ac28f2c9921c61998d2c90df1ca4b4142f1ae6a1ca42fd82f090cb1d14304877a85e30fac178463f8c7e109a427c199109d212e43d888b2cbd210e29e87cc907f0844b8e841e878b18241e2483d81924a1a41cc60f01b920de07c87a086e70dcc5a24835ab7a3dda40acfff240e13e48fb47e1881a3a9c3d047bd9c325efc40f4477a3da122a1add48f0f7907f61ad81fc81d31c743908476805f00bcb39974d005e59cc12187e1080e235435680e92cd2082c81240e9880e382437e83250642162c3bc877d0e361c5c305852b01d2275c0d880272a5d203e305877c8fc3101c46a82d106420044179c6ad2fcd025ebf68096835306a43bc42d1af7260620e4c40705e650f42038e09067a589c16893e9076a4f0ca7e94ed21be386c1628ecb047a0c0c113822f0256072401682ab09d61f82401c3b92511135e48c84d689b3246426c47fd923256ea16ec91905b90b3e48c82ce88d72464235429592320a5218ac919062904c648c8130807f246401f47f9923260a23fbc91925f91f9648c97328fc32464b0547df92323b9a3ebc91922711f4e48c8c9c8fa3246476247cf92322aca3e6c91917391f2e48c8a948f8f246473840979232025a3e2c919112d1f0648c8e588f7f2464b8f47bd923239e23ddc9191a7d1ede48c948c8f6b2464b3047b392324c823d8c91920891ebe48c978a8f5b2464bab47a9923258ea3d0c9192b351e7648c970c8f2f24646084793923227a23bfc9191c1d04be48c812e88072464201476392323452384c91919f91bb648c88028d872464b9d467b92323242334c919274918c648c90788c3324643db4617923254ca30ac9192a29181648c87d28baf24643d945d59232518a2c7c91928bd162e48c92d08afb24644554529923249e2292c91924f5037648c80dc805b246401644e99232498a227c2a3089d12865f482a30e3e1c5c9fd92ab1d661dda227c4270eed0e0e1c18cea87871e242ea43878c665e8a0e0c5f52c2d01163708e80805f0114b398927166e2ce459f802f070e17d40e080452ce60f0cb288533089d0f0e48c87710e76580c7d087790822566c968822f25b10e1e59f81c1008a59cc1e19651070e1b648de8b3d2c4e2ce45a0861f0a6627fc57d8ae31ba2047442b94e4870f070402296732ca22ce429983872ce62cfc227cb13167a16ccb13844f1b16353c63e862108ea0cdc4f0444f889e2cfa1c3c3c3005e07040229673167e1cec39286cf2c4e5f9c01c94d50ef20e1c8de868908624a242d88b410c3e113c5358d4718360474302444f8a6601145898b510c2a2bea1e1c1c1005e011439d96030bee5c6c1e1844f0c2d0f0e0e08045005e17dcb8d873b2c060f0c227c3bb21b65eac48c83f1077608ac86d841110050f0e0e08045005e17dcb8d8b130b162cf41e1844f0db249b425086090115128636c8bb30f16337c6748fe10a660a3c29483fb25dd113e59e85f72e360e845d9878b19b6337c67496210a66450c45a885d0d122204ad690cf04a20ee460143c3805e2c4c0e080450bee162c59e971b0d9e0e841ac83c91fc21e2c66d8c0319be339cb108475066a14cc39a861f2acd01162be802f008a17d4250844f005e070402284a1007217d436c84d1237a2c4c1e184e91ada36046c98a75185214cc3108335023a5ab4a72839910ba215c4308805104e)) (q (ReplayFast.packedGroup 6 0x11624e839914821cf43b083ed0896110c0bd836703f61a841f683990e7a1d84225817b06ce1cac221822f23421c8438f8ce11672097498d816f044e1984210834f008a02b42ea92a105da141c66383a71042209499d87a519ce001413b83750201339e8b6950f2091011635083ed07321cf43b0844b02f60d9c02284430e421c7c21097b505421cac1a797d7252e31ec671cb5119bd011624380450a165ed2670d31b0e7a509c00c964516734fb429697d6948312741cc8b3925de13d621d84f529e2170227ac3ed0d56096c131825f060e0cac061879d0052031c21d93530ca21924329872b0eb213d40b093c503160d7c52087230bfe118c28843818702462259cc3ed093a0e6422586ab04b6110c6f28b3925fe0cec3a0890896730fb424e839908962ce465fc17b25112ce61f683990896110c35592f906ce26b438d87611526103c65f808a90773a347a542b99eaa0ae479d4239967208e205bc3a71042209499d87a52bfe20ec9e780b71f6e3e54ae48fb899bf3d547bc86b51ee933761d388250f4a4f3c80784bb2011336e25d90ac99b30e9c41287a52bfe4f3c7e24c7bab4a31ea669c05500ae0db2666d54d02fe0db201bc0371f9d332e77c8f0127c23bea663cf831efa1ad47ac4c7b9fea1f8e9e787e31f212fd65b9849917292cde59b920e957747f47d78f68956b484490386b523452a767b484bf23f92a6636e80fe8007000c9294a93a9f2022a539cb5909aa2dfa349c6931729295623996b3225501961da83ed11e61b7c12f8365063e3ac4244845703365dc494e8064893b12741da85cf2a6a482a24ec3b525124da424e4a478e561a1cbeb93190e42023a520c72b0eb21aac12d864905b912761da95ad0d12072455a849d148e29b45558a4115162a645578a510c461b8c39a83370a6612643364a478e761ddc0e485b10c021e1c5238a73153a2aec52a8a93066e37ba24ec73b0eee1cec0e483b52b5a1a2455a83ed29f612744d68779081e2f2465f844b18f603c45fa4cbf876a0fb40bd822f06ce0db43e88cbe98f731ec1954cbf8e421c7c1a093910a5131ee0e483b507da23cc75886df04be0d94bb8819b21a52fd60008ccb02f65c9255ac3b52b5a1a240e485b10d4200bc65f8ab50f0e29045458a991552294439c85330c4211cc63d4ab5956a2a745fa8a92997f0ed439d83ed0e564fb46668cc706ce32fc390871f045e3324beb8778999b0ed4ad686a103921cec1f6872b042620742258cbf08222f24bea812b027233342008cca999b3334adb871f0f9e5024668c07f010a1442666c52d095a28cc3094ccba1b206f47ff4cc98a5a12b401287fc997f0fb440e8cbf0895331e0bd9106998b2d9c5c68bf516e1330690291790cce486265fce1b06da2f249a9842492df11cc4b7964899072e5c52ec787170913d61da83ed2e4639ac19d825b02d22b8c6f28392899711bc26540fdace203f46b044d78f6e1c249bd43d994ba48fc23f85f90dba465c28c804f09ae0f6405580cb09ea4b123ddd5070f9e1eea1b5d23f14ba5294096813b0f6d0d961f9836b12ce097c47983650272320a65dc6232cad32de041807f0186033c19682e6996706040b381a58a8a1d140d247df810601fc174436b84be1b841b587df0e3e5da23efc25f12ce0dac3ef871f29ad2ecea1b8bb2994b172429e95e0993b1a7c37c4c978db61f9e04187e6992b00c43d54c93a196175cbef80dc99234ebca1a82ea853f04dc1f49137053e1f92646cfa525be237c972889d00dd322e1f4829e990b11fc14b429f86920a7c1f0810b2231320e23d876298ff2acc294867a98fb1b749ca97b098f70cdc9934c798a7e36d4b0245538aa6438263bc6dd08f6370a63ac2e92d0a0baa637c47d0ec5318694a96e098bf221c37d4c5b8bf640ea4f5d31b0612270a41cd61929a229a23f0c6111071104e31289ea859b1b64166439788260e5a2bdc4070fc109162bd824488db11b44ef49a98a5626a262cc3211c9d19ee559867a83930d540e4438984120e2224fc5f7093d315601a95fe946717d451941a78052069a559c629156507ee1e981fa870b0e14bfb4c29912a43fa3e9c7d304d51cfe39f975a8f971cac3e54c1d87de37ea4b6c54512d926a62318c5e87ff0bf41ff448f8a86123a3d6c6d5135104feba387ac825f04bc09f498d8e921c7c60e8762928f251c27780d929b226324a9c0d912a5309e39192ad0aca57da611c473190503f63a780fc984314cc19b95b8983b12a43434c1b813e57ca60cd43d0c1e1e825fec61907b5192e19b97ea865f0c1c3254087810e140216ac2d5065d17060c9810316c116ee2dd8bfd191d16ee2e085bb1915305e3c08c10916b1e0445a4c138b6e30da608c78318913036199895682070654081819298170ccc6304c078e421c6c3748594841b083c106877a980718449c34bfd8b6e32525f9c74501ba500c30885a897cb0fc4bf68097018e08b43764bd5a2324ada5e9ca0f15b202445aa4bcf88325efa5e6c5f5035513966e484e51bc51cc63978730979303841048bb3a9b20d9a09fc3f5282e0db409f87629763084410685a6974f04e43b14b9d844e064a5a1c78314812d0620388d490eb0cdc43a47318e621ccc64b4a1782ae27aa168c32105a127a650b82e292af04744ab4119823227a40934b3f81de0b9a59dc6e101fd) (q (ReplayFast.packedGroup 6 0x144437d86d716a2438c8d890ab072a460a0f6c23b1bca1a7c0f640e1806e0ed400283ed18b203849808e1b06ce0d0417684450b9e089c40640e1800a0c841da83ed01c205a40b189b28573014c94c87230fee18a413440e1800a038462c8037076a0ae421d817b2a6a0e341b286a719010ae601b82b881c30014190812b063a51cc37a8037237a4da411a80e1057210ec4e196fc85730ed4538423596c23e32070c037000a31641908053016e038437a9297237a4da41af83ed256e28fc9a985110926045c18e9473076a10841a78a71044e10ec0bd858b2a6a17fc296920b0be21f5c356866103ae05ae8c7851102d60dd413c8b5916923f1c5a5416b85ca0e8c41287a5279e3fa2070c0050642014c05b80370b9e114205bc6530fe100ee17b82ff1eb900de34483b5000a0fb4210872b069e1d3c35186a506c25c8c047929d06da5534390871b06820cfc51f8117027216c40bd8ae302d25bdc01695a7089607ec070832501562a4c01d802f084200dc234848714662d942ae885710c62dbc5c28b9116f614cc3019302806f2aec5b280371e1a05ac23982b915b100ee54981170e9e00bc11a84570cea2ad405b803b1d2e29541ba8afe8ceb20ec05b8996846b0e0455d80b700763d0452a823516c62d6c33a959286c30014352802f000a1a8c1f686a513d60ed41b08a3d0896110c65f9427003212c4027917503fa08bc3a78421069e2aec2bd86fb2e921b6466e883516a928f600286a50d460ed41f683212a963e3c51e92f922ea46841768dac947b001419086a50d46014c13487f1005612c401786a50642014c134824100560d7c19283ed0e5611443ac8a3d15c50d861da836125110d961b28a4723e2427a523c37506e242921b2d08922f90d8600286a50d461d3c1da83ed08420d3c4f5836125f245d4a138e1f03fa006402784b106ca112c221822f005e15ecba48511157633746714365800a0fb435289eb076a0d8497c875906ca07e47c782ed0ef1290617b82ff05fa46a21b0c3ed000a1d6435289eb0e56014c0bd835f15c609a41b0802b04820c9451ec57b0e46580c94949eb86f60012411c3b510430fb4022438187023d32406d5d903210e9e9b483a68feb12745cc47f1947a12322eac3b50b8356b42e7449d8f022e5a002c00519050d961da8e6b06765df41b1c16907250bb65b0811281271cac1af812b012507e698c931b0885075e7ad8f4f1e461fc47b94045808a0d92002c005076a0fb41b28005008b0ed4022400583ae0ed41f685d506da023c19f929d280e001408c874f069e07de0a981f926de0bb20a9c42102f650ac0b1953521e642ec9098f8522ce07dc0a991e904a61fd48e283092329054e21d936f244e054c8ca41f9876a07e42e785c085db54d42e792131f0a448c8b391950b823154913879f267637fa0ebc1d7076a0fb4221849d0baa0ed4047871b03e1075e1da85d5011e127421d80050e9e0fb41b6822f2f2e1c7c38d87210e561abc59c82ed03ae0d8c2bd42ed876a0fb41b68139011e0cfc94e940705d91fa61d182e510423c6c9ae8f2a8f870e8c172882527e23f3233ac37507460b944108f5d1eae4cecabc449d8baa00141da83ed280e1d3c24e45d5876a001408c874f07da10841a787e904be098c3e1867513d6089c11780ab2a6a484c9b4880d244e29042ea88230f4a4654412837107452906909834f26ce31a48ca91c506e20b92406d01f084210ec95a91e9238a5e6c40685d48ceb1fa41da83ed148208bc9b48a47088600143a786af0c924c6cadb867519924fb2523c0050e9e2904357843b11a929063e187e913d7097c1da83ed13674da4032c5c100ca1122450cfe3200e1ad48064823a6360c244f58bb319f2000c58d47e9800a0464bcb874f02a91f0e00287bf8e9e173a002c0050e7b2e6c372c787171117567c293cf203d141e11c802e808b0fb4022449d8b9e0e9e2e0844486cb0db40238177250603d422542ed98fa0d9423d80750f39024e33a941925365282032c193012601ba002c49d0732019400295ac84ab1efc22b825b091901961f68ccd008b5eb49114005808a0014355849d07320fb4aa6836d15c612741cc808f03f60e6404780e1070a18e41f69407253a26b419f82830e3e0db4aa68421069e04e40bd879d08960c1c032832b01e200ee05b816b08ae20ec1768235074e208c41087e90f86095401d8cca85db3cfc7a286b51e6d05ae7868f4d29463d0411a825527f20e9a05bccd9074e00c401a88211f2e3f347e5933b2dc900de66c8031006a00da002c3ed084212741cc804506da55340bd844b011e1c84a03871b0e562b8cbe981fb01c20c1c0b481390d4219842d8871f0d120d3cbeb9297265e141c19580df01e200bc66285110f0e001441a8cdf1b5622846cc4005800a00d405b4005800a3f6484390d1225e528c94040058dca0bb4002816a8a0f0e64047871b0e561c7c39083ed0896501cbe9831f1672591401287a085db42149d5912c808b4bbc52086a1005e0fb424e8399008a10ec13b81390256290435082ed0186032c18f87cf273e09a40159644800b0e9c412800485db01141f6849d073210ec13b812b14820d7c350868926d20c1c195825d04ae4c6c1cc873d0ec216c439582ed29425a7c3e789b319890bb639580d125361f3ca0c8a4684ef0d9c080c3850315) (ReplayFast.packedGroup 6 0x3e040048c7b0ceb1e0456d41f987da0ed4170836d03f200141f683b505c20d9c1b683a9007e124c131825f02d62632249c6b10b110b861d4803f05c2090c1d486af076a04e41f684928b13048c2438b5124650b8601f83a9076a00141f6812b02720b841af85891b8201d412f86b1005e124e225817b092516263a4872b0f9e1f34270852504761ac4341802f0b12124a170c13907da4a74047833f0cea1e74041807f05c201d233ac08f0e4200143a483ed0952112c0bd81630b5518c625d91568753001449383a906420efc1d48607864a0c84002816b012d136626c83670e421c6c9b644d982c605ec2d344098e921f3c343440399a6019a1d4c3b5000a0fb4395844b088600fc20197231cd63b5c19d83a902ba1d34204817b2826136479c94c12cda5df2201c3ed076a112c1178005080628fc04b406580ca463a201c3ed0896110c10180051b820cf42018e1b253a04ac0bd81630c0e12ac25286fd0a521ab2303c5a70c0e5ee41bd8bd489b31d341c9823b09b24c7c37e461982322e645ca8a731c7d17563c18bec8b830c1437444c994e62e62261c72b2d425e8c59a449391364f2c1d1c493074613242618f768b2b486c7b884bb243d15763498b9a89eb18b427044eb84b6189427044e7948a284a253ceb91dee12ec7d68f91094e06f481744e1a27e229c01644c7a0c212ec83144a7a07e12ec82042538d5a141a090cd191b76201c129812089270e8c91984c51f01114e014848c81c32c143c18b0e800b114c1da80e1000a0fb41b693b50f91114e09a8004876f126c22343a7876a08aca8443a3a4623dfc263925281c30014115813501c10d96bd08776800b00fc00243618602122a17bc6d70c561972176ca9d24150b96195840f088907b61ba81c9a152336c790416b9b8201d20a9d35326bd03a6228802e8127024c33286672409024e8b7866322f101967a684c523010016411806507da0ed4074815300ca03a40b5812b0272001436796470126020cb03845318fe2772074c3b5000a0fb4395806529aa1b3c074972327863b7494e871f067e04e451f879d0d8a57ec27585fe81d303a41da83ed05ca08bc11385cf03da014c09597b9076a1b3c1f683210126020c11e96070c3207243ce42e5876a1b3c1f680e12b4e112c22280530256024c041823d2a56581c3ce84030393139c4d140e9876a1b3c0e493c31dba4a74aa6871f067e05ec07495a7228e1b1a0e4c3b5039232fc1f686cf22ea4be438f86c703ef54ac37d41c98d4a0ed436780e12b4e014c0959607012501960329723000a0d3c1da93c31dba4a7419f81c905ca587409181f685cb001403293c303921ac4368833f1dba04e41a08e430efe512c35741c980ca3b7409c93c3067e0d0438d83b5000a1d7c0e486ab1c861dfc4d141c980ca3b741f6954d15c605ec0748307076a4f0c19f871f253a00140e492970d8a1b3436a82a88393019476e83ed2a9a2b8c9e1833f2e46461c38d871f0d0d01960e48064852b308c6434065876a01920aac0f71e61019603297a5052a173c00283ed044e07b4029812b02aa4ff412a89a282ab0194bd2812302a90a561da829507da0e9a14ac0650ba9024e36386c9010a114a032c3b500ca0a542e786b104c6097c12d80050d5e0fb411381ed01265b6444a9678852b0edc94483ed00ca0a541db8443000a0b9412d825f0c92194496486c685cb1d6414a80050d5618b41f683b708861cac117817b1cd645d43908b3919c218c436a825d13d21e9c36584e10ec50a56002952b2db21ac414a817b2d865b64355429587da39ac8ba93190e3e5b6436697dd0d5503a61f683b7089501961f683b508960ed400283ed2a5603a417286b10d5e4f7c12d825f052a0192172c3b5103a5b0c27a40e9aa56001407496d90d6103a6a9583b5000a1cac40e875901c213d4183805306be18b4350872305ca0cac9cf80cb01d10b9631686d5136a15f423186ca84ef4dbc8c3844683af075c56c862315ad075e56e8acf158a2b0c5668731184102de02a848c808b121c22840378ca61142002c3ed076a011401b83b5000a0fb405b8153ae46023c38d95fd03ae0ed4047833f07da05ac09c9723253a28fc3ce871f2af61c6cafe87210e560d3c0a982451ea2129c58997d30b29075ead385cf00c902de01b80b702d70ed41f683670e3657f407082270b9e07b2070c3b507da09dc22240b7806e0ed400283ed022e014c09580b7044e05ec0b187652a6a591c98e80e108860c749b38dbd02d65f04122925282d70fb41da8443071a39142c58421069e19843e7868125a6124c25386f70f3a075c36c977102d6482a070c005006e02dc21d86fc816f0ed400283ed2b4e26cc1da85c1006f0ed41f68045076a00141f68037016e023c1b6813901c2112c22195350b9e08bc0fd87fb01563fac02c42358f062b4a070c3b5016e4a740029723147e0fb41b68139011e0cfc3ce83410e3e1c6c01b8421069e0c8419286f526de4aec05591bd046a03840c9822708765bf4a9a858b05ca019c25388e70d590b961b2918f0d0e2904356920b0c721fa43f787c281c300dc2e740b7806e0ed41f680e10896173c11380b703db4c0440640b787da0ed40708443016e07245e440b780a6001401b80e107da0ed42e795350886112c0f6837b016e4ad498e81630c860ed4228920b252e)))) (q (q (ReplayFast.packedGroup 6 0x1d0c36a87a728951f0e3a186d528964fb43bc852b0822184a3d3c3c5254d1a5634a8a870a6e2a223cec71d0fae19723c6c53513211d96b5c97fc8ec71e0470647498f06323a366c78316091a9e3c18b5e8d2b14d42998a968d271a4c64c873519591a4e39b87391bd90f6664283d88d17000434046838d06284a123c2830612091cb04468397322b7458e8b59168e2fd414780911fc91a06b5c96ec8cf320dc223465b81b206ba31fcac10f0e2ac230cd7a72a5110ae6dd826908562aea303c7871a2d170634584d88b4724b4277978d01b253642f5459b8f16373226cc4d90ef1164e2c987890f16381a2c9cd270f0e34d22c8c9f311ba25ac49989a712ca27522c4cfad20623e422c1c28f09aa5a3a2bec5332ad1157638b96088a8b09bc3bc4529883e1de2292c6c70d9218cc27644f58366082465544eb8c1617a2270c7ad009a3bca26cd3f50eed130e19b92e2897b4ab4af244abaeaa1b12211d79d0ef9100e00983ed804a1234ab643c58bba1dda1d4ca370b6e31b21d3c5f307890d7e31f8776867f187ca7442ef8da603fa134cf3505de44420b5c0d7055605aa12ecd931aa613546bb416b87b608241f04067a9a205ac033406f9a2201ba12bc48518dd0956b7f977512a624aa121c161031502be11180af018e207a0fec5470ffd07b6a59910e82d718cca96405f80be12f40b5923280bf494c02f923082d712dc9224155957607b41c04153926e0b8a097c933051e25aa089c4b11bba5d42033c4af29a2036c1254001876a000201fc6d70cb900260239284800320840004005a83216aa000c005125e0002002c001076a00140048067007e097c6444067aab22f9201fc005124e002400083b5000a08ac01f8135074e062ca7586b10b26019a004c001076a00140b58be500020d540028927000208ac1da83ed089605ac00083b5001204bc00c802907da044c63f81351912062c16a8040822705ac00083b5001204bc00c83ed000a044c1b68367263226343574113826a0002004c00900020ed43c64009801200140b58001076a2f92004c001235e054c01783ed06be07f498c871f02aa002400289270d62044a120d061230242a445d8f7683f3371c2378daa82ab141c358969f0d55054e00083b51911023e23884731b3100060028927011e5c8c0a9825f04ae0004002874d06763b5c395803f27ca33449b8833b0e56160c3e94153877e023e000808f0172181c047c243007e00041da800507da05540fc824129a2023c1b683670e361c7c2018511009e1d8c25286af189a509c05087fc811f1abc1da808f00a653440fc83ed02a61154997825b0f39054e1da83ed0a22095412f8152811f1abc0fc83b507da023c38f8403189a0956017867907450906000815503f2090c1da800507da12a4120836d1c360d9c390871f06820cfc20187630a52097402786b1005e12a425585110746164c2c6818b2dfa38b4a9d8c292a3107e6041807f1b8201d4bda81f884830014121803f04aa014c1af8269265e0902134c72b09d509061af805309521cac2be86b104d2090401784230745095600284a907510556121803f00020ed41f684d902aa0db41b3931926a60d04201851108ba534429486b1005e044e08983a282ab000401f824309b20554a68825526a6014c261851089b3004c03f80851b8201d42888967265d130e22a932f095e097cb974255a9a20ed400283ed011e1c6c19f840302721e74252851101e21ff20aac243007e00041da800507da1cac3a484a907524d4c029835f02aa095c12f84f527ca399a0aac35f00a64d4c3a4872b04aa3e3c3f887cf0f9a144421185450b364abc0c986d302a90ea61da8ba7011d090e01f8001076a00141f6824304a60ea422584d909270b3460c43a9807e090c129800505c30c9404b42b98ca61ab212ac35f0e56149409582b884a707fc39e4243802600946e08075147e259c358848d0a0d07e66e080750dc2598a000d369000a249c0004067890e141a000c00107520ed400283ed007e07e4033836d1c360d9c4d6871b0e3e0d04121840306e61abc9ba83a2848754ac9a9824304c6097c294825304aa4f7c1b986af0aba406c8e0924b05c2496a129d72f0d5e4ff4a30865709e21db41e24067800207e41d4803f000a019c029835f092604ac2618fb104a60022261c3b5000a1cac12b950d004a506425287a90b22168c5ce449386be014c095824304be3ec4129c7b70985090e243825280cf221c35783b5000a0fb494e808f135a1c8438f8341067e162432c961d0cb61db41218cd300ce1dfc9ff896d11362cdc0b4861924b6464492290f1216e0bfc33593da83f300041d483b5000a0fb43a481f906da0d9c98c871f092619fa089c3b51c360fb41b680050b261634089937289270ed41f6836d06ce001498c86b104c6097c7d8898c83f300041d480050e5607e4312849300a60d7c12d825f1f621382249c005076a023c94e81f9007e04e424984a92bee1d8c47980748927000400283b50e9207e4047872b0e421704b3b42e18d6a2f4a0fcc03f0752124a004d72f133612ba000c03f07520ed41f68421069e0b841b68e1b06ce1c7c1a0833f03f21abc4d6858904be14a4b6982430d02000422a93fd055e1cf408c80088d03098c12f86af1c360d3c59b823904aa195436282af0012157634a855c8013) (q (ReplayFast.packedGroup 6 0x1d436c8e411c0209443c188b1102e34b43ab88810c821874b0482cd112a025c3f884e50751262601c82fa8b7701d417d82cd012e16ec3978748866f01d417d8af111a61ccc16680970ce61e0c6198bff186e0cdc622495794e62d0c39987831516287452882511752043217dc6390e9e1a2c17d454d805206c217dc2fb10b20bec2a687fb8f061fea2a6c9dd06f6099a1aac1bf1f750bee08c96b911460bec4ee899103fe099c127878306aa4ccc4c4854d12ae30b22a6cca10e861f4c46a93ed080e15345fb8995194526263308d2d29ce1c2c1998bf710f6326c3d684a125d2262426a887086ab1e0c1aa874f191e1e9e638872e8c8b0cd460542fb85f61a6c01742fb94e61914b5d8a7313ba093c5a1833305f626543c18aac85f727741278a7305f62d0c1998d2d0e5227743c188b515561b3c9f687430fa6081c13387a70a990bee17d8645873a2d0a17dcb430e661e0c5458ba905f50d56616881711020d543224a738f0628ba31ac3490c6902ee38e80ba94e300f41fc404d809a31d2537cc131865255e40b888112ae1912525c6cf21860c243f849dd8f0a5a54b1389dd0af1264e39487450a7a1f5a3aac7550f02289c5f789931c19291e3c08cd72ad624dc0864a43adbe2bb2520d6b72b6120ce12880911fad002e005883286ab18e44ab434186aa0d020fec72503f918d631a9598942f17cc63c4377805229ba005c377001526a639497428a831c744d443918a820e42401c8030d15070e1f781c2918b1ca471541a38b8e068a312c625142d13e612884f885fb0fdc462414b82ee052a005c2fd00151e6e3cd9346947b08bc2244579823215e251dc73311a528e614795428af315e40ff4a37805e270e2e1872e8af30decb13857892570a3c5ff457983fe24ac51b89c3146608d412896750f0634b45c28b830ce60e842bc4a3787ca101c35f88d5138608d4128878310e25f645824871994621c47054a3386660cd457b4337866e187c2db499384a221c2495c1dd10911eb62038e0907ca5fb404b8bcf0b1608bc22345b78b6e14ccadc44e185461eb449584e1002a0a5c5f4871f0216527a4b0d55d2b61255e238802e83f30fc45de408f811e07e24a9c0270361239e628957283bb0774b5c404d809a239a42cc78318c90e9e1d386092dc11c1693a89608d9b14f42e483148d4f14ccb2b45838e9e292a05dc0bb0d89108e38e980e83bb589c0ee415f8a7a11f40af83b7890a11f426b419f8bf6264a083c107033d07b60bf81ec857f0fc409b822b076d087e1f894c883bb1b3446181dd073a26420f4d0df2c520734b1c41dd8d9a0afc393821f0dbe5ae40ee85fb254d077621182bf03d25ae410f86df0e4e4a9c0ff8dfd1c0a077460e4423857e087cb5c82d103fd087e15f96b9043e0fc462d81fe855b5e9c156421f83fe108c19986a7057e07a400887331bae1e0c10f8b5f170a2d3c5698b19170614d42c1464b973e192c5ff46a7857e17dcb5c8c1503fd07a6b5c82bf03d207fa1fad7ed07e9108e4618c17057e5ae41f88c5b11861d3ca4a811911860afcb5c83f10dae1c9ca6487330eae22c442c8783186630ac60f846f27dd07a6368886f07e2189c72186d10e4e5324362837b084607a215fc9dd0e0a0afc35347058e0a0afc519874f18e11cbe08e872e8e0b28dc51989531bae0464382872f023a28ec2378a388e5f1c0cb3587568e0b28f445887570e0a1cbc4ab8a42947b2164b2989f8946f230c4698a3393861ccc08c97f50eae22c4409976b1489108e203842292a70afc3a796930f020afc4618119182259c44a949eb8c12367a4bbc11d12ee5daa15fc1ff2d720afc4d9c321132d241e5fd802c857f230c15f88a38f062006bb18aea857f0afc4d996b903fe0c943c18b3d120e025c2de8b6c857f08d4366811903fe375c110875711622004b5c89b3064a1b5c4e1831106661e0c5048b4f120e2e0c04b809116da0afc14496d9170a188c14788a3163214dc1f297b716e91716989839d0b8927764e1839d0d99270e4618990936b0f9420386be936707fc4cbc6d70df526463c18aea8b8b2c142e28afa931b0fbc758496d8dbe0baa4b2c3fb27a5254e513839d2b8a22c445a8813073a1d3cbb59692840308042e2974e926f1e0c3c08a27073a3122499c77105d524ae3d680511de5080661b85bd183d06560ca819104020582479d43301e6063a07ec78101f907a6721977103d123ae15d9010842b1d3c10a48e782a64b2c06482b087570eaca0348d993461b4437d88df1099230e3a7868a85535ca421b83da8447451cb6c41e9adb2268c15480db109902be0f48223009e02ba45dcbb52dd91f2e16787ca89d3020c27448a7918623aa425c62d177513a63a9807f09d120ee4b8955e906f2b4c3c58ac6904b1e2c56948238bea4faa126c24d0e4513a673796f2849b09342744821883a23621e2c3c527f52076063973e901b07841eb8778900f1724a5a47ff94262d640488adc8ff71e046d847f18e8605d22aec84b1f75113e151855d089d042e08581b08fdf1e0c50e47e993fa129c58f41e983d25de21fac7e10f610d061fa91af026a08ac1da8edd0682112c222849b05ab013c16a433f8db6324a0a4cbdd17b22f7c0a4833e8faf550434640a18dc21ea4a8180a1271e1a323e9c40f11a91f3e3c58b868f9b1b6c18d86fa8f93) (ReplayFast.packedGroup 6 0x2e0a303c3992b5a52e434486990f1618e401788f112de181a399cb230e0b25bc5924699967a2d7c5b68b870d3225ba380cadb04a22bca35acb870d371e2459446758f0e2cc2325c6b522690d06b138639068219163c580e48bab2d7c5c28b6d0afe2cf22e0caf104a22b62263c4c71e2d16ee3b7844a8a8711cc2a145b788e2211c28b459ba7a2122c2b8435584a20d522bfc5330b6a267a2a9d42307b5150e24c873511a248f2286c63301a513ce69d878b1c1913962cd8d0c8947173497f4493aa82054a207c343082a51e21dac5f90a1d0ea626e824a868318e46dc41f9918607e215fd3af2506012c28c427d82ba13cc5e34235a75e14620fcd6270b050646479819083af0c8435841c3a62e0e4a0d2c081010601fc0f382e8833f11cc2388cee826b1c6438e823481530184b5c40a580961232050c133005901860308003068218e4030800307e204d41da822b19120294a75942880070284451806103f2000c51680a8820b4a643fb834d2ae502a6030822b00c2000c39481f92a420fc408284470bfa4fac47680a910dd041603080030e5207e4a90886f082202a62fe83f1026e067c0f2850d0a8657c2001c06103f217f41f880030dc256fcb1480a909fe0692054c22b0bfa1b841f895bf2c5249bc05494eb2f5204142728efd1c3106961f885fd0dc256fca5681c3063e07c40d297ed0f4213920e1c9b9075209f20d2c3f10bfa1b84adf94ad217e02a43a7863929d65ea40828bd1092638640d28ecd0386073c35441a5886e128a001c0610456000a04fc52d0ef9000e2db80030df601840fc85fd07e2000c3b985b7089618e41338553080e104420781d7034a5fb42bd809f2be604a4659881e834b01840fc8553081e104431c82670b6e1d3c1f885fd00061dcc0eb80a503722f44a7e81a52be6027c15f857a834b112c0c081a4857f032cb1a41d787e2112c2fe81b903ca163ca3e9631034a5fb45e841a5889605f421082be800701841f885b70896154c2038ea7082207e42fe86d30db2000caf997a902ce04a40be8181103e06945e881d70cf2073e30593ec800707e40308553013e15ecbf681f90db2018404f83f10b6e112c05285fd0da6000ca7e81cf0f7e575a001c74f00c218e40f2947d022e2f44ae288b10afe1ac400145b78aa601840fc85b707e217f43b984371d8d16de2a9840700c207e42fe83f10ece50ec9668411013e57cc082881f074201841f881f90aa617f43b3943b013e57cc08b86d90da616da2a9c06103f217f41f884470b76027c2a984e50db20cac3e9943d046e075eae288b103ae390460b41d780c200443a781d68aa717f41f885528b7701841f881f9088a111c2fe95f32f52045c09485530022139436c88ed103e32cc2dbcbd12b8a22c43c0857f902601840088c111c822e8a2a9c6d309cb56fc3bc44c381aa1fda249d4eb01520acc21081b90d62124a251c9b904fa08f4a2a44938926484c88591f3200605fc0f987ab00623db2249c17d0302448c913901f1f0a07cc64a42bf9cee38e474e837d1d21029609980a483f3018431c857905f6001c0fc84930e5217ec43792a105ae0afa249c74f00c215e431c82fb03f2093c2498c170f021e0c3fd96932836335a0fcc40703f20b1424ed73101d5035601580d4892718e41bd82fa875308f434642fb84ce15e211ac5c12c11018646188a300c108063698cb0836f50f460187cd083d018603096b882931d3cb4396bb13865a5a01cc0391dfa1c7438b84a30ef1018603080a18d3618e401740618e9e1a2c17d80a10e5217e485f80a100c20bec0a481b72dba1e043c18a27130a2fba0dbc061046a052605082fb02925b7460b4149947601d403080a10c420bec46981b7182e1e0c5ff8201187e0524415857f0a6e0ea2100c1b70f0617e429f849311621d5c2d897ff0401124e414888d0c9621dca3541b78f0624ac5cf40a180c21d3c050849d036e0decb4941b7836e124c522449d81420dec60b40a180c2028424e874906661e0cb3a8bda893b06dc249849c836f1d3c3d38b428143028403088d30e66305c3c181b70f5a29ba0dbc6390eae22c443e80e51f75028603080a1036e29143c18b5f09270ccc39986212ed61cbc40b88111102154c3ca41b781422d0c3a4874f0f4d028624982fb00c2188435988d30e660fbc3c1894318662ffc0db85b7014230da249c061092608d611a96750f062fda24ecb43066659d43f7449380c201d431082fb11a61ccc60b878318662ffc0db85b7075330dc19bc2cd012d018619b80608143025cbf68745018e028219bc2fb0d8207fa030c061066e0ea424e82fb0bf21ca436994cb0cea1b4c12887810f06289c5238cd70c8a30b43aa88110c5a1d0ca258827071e3b3c94b43a9982e0cde17d80612dba01d419b84c30baa390412883a90f0622c4438875727da124c38244c385f61b643a7863911161d0c00f43a984a21c0219bc2fb00c25b74578803911161c5c39687452a220a241008757116220a43c18149945e2fe45ff84c3187d0186030814905f61d3c31c849d0f021e0c45a96930da61cbc3aa8dbf2fc20c244254149982e01860308149136a17541288783168221c20a4c9b515e101864ab833700c218e43c18a371b95018603a82fb0c7216ec399898907520b3404b867300c21cbc3ab8baf029222c21d4c3330e66))) (q (ReplayFast.packedGroup 6 0x1be21d6c3ad2db2103c3bc873b0efa1d1c38d943d2f7208f434582c52a56384c98a826503ee5d54b27926b0c1a173c4eb8161077a3b2a207c3ad0c4e1de439d868b2db223543a392610efa14aca1e84b5010a1b5c32e81dd109a1834bdc858b073e0ef48b991fd1b4a48421f9c6d707861974a1a86fa87874ed437d43ad810a1b5c1d6845708ca195c3be86a50a565e84345915f0c1a0efe2eb86fa875b5e343be4383970e0de63c58b3086b30eb4a55420780ae014463a41f7847a0de41c183bf0d9e0d640fb92c90b3a081c324903b0d16101c36285f7262a103a103c23d03ee53cc1df960700a6013c0f086cf28161bea0fbc3bf047a081c2fb83c3040e0efc367960700a6013c24f81f6840f0de41df835907e60e0c356899b04ce081c000840f89da0ff646f97b887e7268c34585e90ef90d661df85fd06b217f41df823d078740ecb1697b8877f004470f435986b2099a1c1c3832fce00421bcc72506f21b5c35283831306004473a93fd13b6122497d931486f30de41334383aa560ff470f437986f2000472a92fb2f72387a1bcc0c925f654a2098c53d08fa12140984369996a5e1c9e487c086cf0324063841e86c74bd4864945681db03b4288432d87aa0d32102c40b2531080e10182052ba90ca606b80c706590be67ad91b7097646c216ed2ef28f6022a13dd51725dd09c600a845284c703dc196416b82d606c4b71425f860e4bba12dd76525dd0866a7c877682730d1c96b41218432103c49781391b820cec06880cf019a030c09083992aa21a2c3a392892b5a096c4b386a125c20e4c0b488a684b725e43c589d884334da4207412f825e27ca09cc139081e52e43454139881e04e410c97110d1508662c981390e96103c1cc83790d1504e6207892f0272103a0e1d6bf096504e63458399081e04e412f833b0e561d04bf2819d077e4a24ad683290b621a2412d811702d205ec0e1842307265624a0382712a9e1eac298840b0ede1e742348c271cfa022c30085e3043210b42178e7b1c2108661c182190ab2217442b888910c6098c689866f1a51098e3c384e484b756b4549928904be5f941df8329033a1d0419d872b1c360da41b3825b04c6194c32487ab05ba46344568393121213d42a7846302e65174b6987e908560f0a12fc3f304be501a09cc40f0d16103cb13833b0e5604841cc8741033a164c3b0827b06c61dbc3b8802f1526129c09c817f02d205eca0482f908460e4caa78de52c1200ac3e580b32dae1f9c21782688fcf29845df8cf71a0e34cc048846f11411f2e1cc87512dce1f9a253c3990e82164c207962704f62a4c017833b0ec20d8c1f38771024206741b481c3133605cc0b7944114921fbcb6987cb094e1e2c55447ef8ea24d4c3f3c42b165509ee4e583f304f6501a3e5ca61094e33922c9d6270b25108e38b84228f7f1e1c5a2462b84b218aa0f1c72703c513ce57c8783111d13963c584e509e633ac4868d1681c7038c86680e32aae40ca3d5cde525dd16262c48f93096e3ae2315c6df1c8631d212cc6df0c56096432e47a7967e27a23aad29909250a862fa82a083f31d1c393864703f11cce3928f868b2704842c945e9abd25d5222fd4f9096a12c422f85e88d370dac23f879b0a31103e34d840e8d8f1c9c3a387792db21ddc4d1841d082a5e6429585e30c251a6e3c1869a82a305443158a6a8d371a6c207c40f2c4e2be235ad5290d8d1a6e2079627111d1a6608e88a50fb6242a0a8cab30fca054233ac36b03b9175629f87292c9e5c12207c1210732175420796270baa1e2c09083991656537459846078c4e3bf22ead6270abf1e1c34d440f970253745c343ab88aa16aa1bcc6a10ebd0d3e136976106f1078e2fe81e286830a042058e4685bf11ec241870883f312142af847d11510486090868b2c4e048457c812103f2223a095c11d16d10486095812100023b4a095c1211da6067409089270ea618e447288fd120223d42bf84732c92244c42e88812b6223841f786d50fcd048609083990256272c1f983ab04f60b7c4e583f3075609ec00086b484f71d0450f827a85bf04ac3c580010ce909ee0e181690ec1070e19d81c305f104ae3a08399033a04ac50f875f29721a2413d8b5f17062db416f8b3c84f718e4017819d0256287ca5c83990e821d842d896272d021e2c5968543164904aea5c819d024204acb1386b50c720e64b4095ad005e1a243c38af316e259242bf8857172e209c36a97e1081e4bbc1448965163504ae31c86ab189d04861a083992c4e04840958a1f0d6904ae31c802f2972286c344819d02562d7c4b78b6c825718e450d86ab25120d8c1f394b90d12067419d87410e4a093ca5581690726108c44a96090ba90486a5c8a1b033a589c09086890c7200bc3c5873282430d041cc863925120d8c1f3833b005e52e450d819d125e0d3cb1387410e4a093ca558ed1022e04aca04817b02d205fc1c988950c0e287c13d867706521f2c045881d0f0e10acb7c81211789181e1cc87410726225494485b10c7200bc34487250d56450421196090c0e1a6452a87498f162cba34ccb6314062c8c5ad8b1516ca086c24c828f21ed181e3c5874886c70cec3a094bd06c646821a0d6270682067430394b9143e1d0434c4749976e2f042a18bb88d3318e401783990ebe1a243b085b10e661e2c5af8b6d0a86) (q (ReplayFast.packedGroup 6 0x2dc45c394e52e9a2c6c42b92e90b7e2df41508adb11422e5c9be817491431cec5c3888915e60474a728857092f209c147849727a516fe5c3937703cb5d3458d417596e22d9c5c3888915e6284408e94e510ae218c39d8b71168a1ddc97796272bf6180420393d70e822e4c0ba838e810f1f3c598962707e222545b88b67170e2d142df822b077656b40f2868916ae11bcbc2885d108a21442668069010e529a44acb871117249c1bc41e58bfa0794af993af1bbe24f42e594fc91132e1c000837880db048403645178a2e286219bcfa1066d0cb6088832c8a1b18b428645b78d1e16da42cc52b2dc1213e09096988793040c1e447f390b25a9a398c1212cc9000e001858282a348fc0a841a587ee0692349c7310d2516661078598887b04843f942a9887a0aa2255c717095500162a380048b5f240c2d7433f87ee0cfa033c6cf00cd046e08e85350332213c08d86ea900328e440847e7875e484a3dfc92716e1193e1dd897a88cb17ecb858e752e72193c2324707967a190c38386b90f7d1c1eb3983bb0c851ae63f3802e8137026cb0e45d993862d7a29dc567090d0a76bf09499053a1f2a29cd7ed1806175cbdc4527883a175a149d6d92076268c28197b92a56390a148c121100102360908b052e4e2baa044c4d50332570c375936503e6205c408881911224ba441387dd24ce1764a3a81c70e0e14e429d82910526023404486b90a4e4ce235ac6270da2268caf484ed01b61ad2423c6270da2006424282612db2390ca9486c501b613b21c3cc51070d1fa63e8960127391896117958a874b24541d245a78f0e2c6212bc4972211045636f82e8822717cc97a853d0e4e00a4312812d02ae045438d81132e79045601481150e463e9c0d985a701b24a9209ec34d027a095c2b84751833a2d7a37fc68b077919eeb8c82968bab1d0c2ea451fa94a077228bc10318c113f62808f990a2d137e55f8aa709aa2a1226dd0230cb1134e00088fe806f4ed401b447babd24a521cfc121073d103e1fc903a878f18a432e41c183763ae20dec1212751026e367840f2db1024e04d875080bb024c02e41bb972a2dcc24c8b46820717d408184d30db213f41338727299606ec37b41ad8e4e571a081c5f50db20f1c39394cb020606b4040867b03771a9434041038bea1b641e3872729965db4b5c970709fa51dc081884700d2375c2fa86d90e4e532cb5c96e128ee0ef427994a50cba11ec6ee846914262c3c5a38af516d22a746064103878e375cbb685f50db21c9ca6596b909fa5b84a3b8b95077a13cc1b5810318ee1bdc6ee8c5f037619744a488888377191c44493af0ea1040e2fa86d909fa0f1c39394cb2eda5ae4b838dd709e60ef45ca81c10206117c0de83c70bea1b6439394cb09fa5db41de84f303760fca0decf331e5a3c1c7b381bd111506ee6eb86d90bea32a439394cb2d722e5438e87172dee45cc3f486470ea1040e1e38dd70bea1b6439394cb2d722e54b8384d30f323cb4b0b84d3078e5c1c3cc8f330bea1b646eb84fd08be3d9c44581bb1e2a3afc2e7810287a32b7c5618251160d0f1e36c85f5078e3fb428f84fd2dc2137cbb783d12996134c22b83c71fda147cb7084df2ede3a642fa88950ea20f1c7f686d90a3e13f4b7084df2ede0f44a6596b9179a1dcc3dc84db09a6004437f86fb0dee50d41d088a101ee1c4c3ba83cb0e4649f4451806f1cd202fc5098fe1259e090a451c3bd0eb6114c01748a181ba5034ab28142912b134c36c83c71fda147c2fa96e109be5dbc1e894cb017203c4a0687139b5a0f8a37fc6d90bea0fb231ed7af1d29156e072821b1b71147e1e38fed0db2134c00885f50a2a147c2ad44e3933a2e0a1f6c013129e0fb21f0c39112310f463b5871507c10f1e1e8876b078e138cb7087b90c7a134c05c9729207255021e8c3c70bea1b641e884fd09a65b1c3b990252e06179e27983bd0d2e3a5227ec72b2b210f462f396e0878f17d436c83c70ee60f441e684fd28b51a5ebd787851b710f1e36c95db0e262eb426985f50e4a1b642ad850f019203c404d86ff078e1ca4c0a82aa89a71b642fa83e909a61dca15ec6db0bee1a5cb7a41e98e4e00440f482bc911f127c0ee488d8a3202acb4e83b491172a7c24c8a748d975cbc3fe426d8046020c009808504da1b54365439fa5121a2c1cf436186c22922444cf491edd21f636f95cb2f02599c02b93ca90ef1b5436245998b32043a438caeb0f0e2bca374c2850e861ba227bc0a909ed212e49097ae908f1c5cb1496ec825f020c03f875313e6269c7d589d51d4a19a426a812f237d0b963b782e50b7520a601e896c8ff713cc3a98085077a5ae490489d513e613544d347f1a322496c33592448fdf464c33392468fd3480c66047e78d4a56b2261d0bd09851f2e39d808b27ea1de23e0c3670c291eaea73955d26c1000e090800314851e7685f87111df91d2e538860929011d062da95a8859f5614167469b8a6a342a337c71f0d7e0f4cb0446458bf21a6a2f4c35115bd0116022802e8b3b2dcc1ce8ae683b7444c79a84bf22350256bf181db012908b611680dc8b272a0c13242bd87ca0af2272cbab171d129e47694e0893f0fc40f1442d824210b45a344658bf61cfa231c28f26124d920bac6d52fd20c240ba44578c8a36e2229d7cb22c110b61ce8afa884708fcaf1440faa56) (ReplayFast.packedGroup 6 0x574b2c97ed029204bc20d97c3050203ec13c84f1029e128c36b8125001e1c9c12c8e130282265c2c585bd01e202f43fb94b12c36060401b84d084b31b5cbf6803d0bae096404e887684f3003c313976d2c125ee416286b4828314f4927814109ad053e314946081f7057409784a30dae106cbe182810292390c32e865f0d4a11ac1d286fb01e25fb43a385bd024a2274206833f0c5213bcb84871f01be15dc1b783930826060405e80fb0fe620d413c814f25461e943f143a58292099420d97c305021b5c32e83a508d610343a3800f14e240ec0ae965909a74cb42ff446b8dae197438f841b2f860a04ae943a58e3e0e92140c2812a7a0bda1dfc343074b1054ae941af9c325c240d742df8f0a5a22132c00f025e5f0cbf684af0056006436b846d0c5219741328125077d052609784a3029203c44cb4149af821a94097812509461b5cbf68747001e1c9c09081492aee127c27f81e31a7a40ac234847f0c8e0b7c2678cc322e21a1440f943d2f72502c3bb81e10c02045c321823f2d2e170c3c28f25164d08fe5bf8b69163a225c57a4149af821a9409781252fda1d1c007872702421a641d284e908fe191c16f91710292284c5bf8b69163a046c57a41498e8e5fb4092812f2f821a9434c83a509d2120c23f800f0e4e191c661814505be45c40d884d30ca611ac41485452e6e1a14251823f045e04bc00781252f821a6435286432fda13a423f81210d12052211fc23f01c65aea269c58b0b7a134a274c6d7001e13a234cd76d0d310e96bf687470e4e0d0cb3f81032aea1a1428897032e02191c1d248298bae20a234cc00f2c4e29c414944e9a7c6144427485d72bd113a636b841b0e8e003c39393e30a3214443b895732bd20d0cbfc82e689a7038cb5e412f9d4a13a40108013025e48fc007947f028a049443e80c304624a0c2698fab143605740c685b112e226044a689e713aa25ac4df869911b913a643e84d30186106c0078501064e13a243ed559081a134c36b800f0a02196438f964089a7589c4b886a5123904be09786a510761a9400795590a02077448e412f944a021400980230dae1be4a5c883b09a60774097423fa706112a085c23f047a042c95c48778d1a0b9a431c9611c01213e29e93bf2969211644d89df0745200e26291528f9f0bac3dfc0492f89193e32797868b6b16d4b66479589de5fca398d765110e110a380c015017916f6302877884bb09746678d770332435a1c8c5f907220f6423f86dd0276144c44641278d6e16f409346b78f062db2345c0dd0ef20c1c37d43e78f1227f21dccabb0e0d003e000855f001e021a1b8d7ed12a9003e34583b9001d0a2e39d828a86db1e2c532435994c61e2c55540338f16296a007c68b0e760004944897f0066003c1ac836d269e05fc0648e1b0f950db6345928900661cec4bf800f06b2000494e836102fe57e41b6435986765242007c68b2512096c007817f295500ce401803300020cf6b408b5e80671a2c944897f0e7600cc2e582188067154434595ad0d4a1cec0008033067a0d641b0837086b31cac19d94092a3a0d621b8c68b0aa256b435280330172121a1b0d2ef060e1f2a019c68b2b5a1a944bf92890d72000455d812104b60e041b085cb07ce05541b8816902de165470d803308550f9e345873b160e2c240f28b0086c31544345897f2b5a1a9494485b10e7600042e580a981522c9219ec72b07ce0cf494e8cd3255a0d82350c3f70eda3092139d1d304e5193e013802108f209c22d9c07f08f251122c2c0cb01a2025a280c02300260992266d74909dd128ebf68125083603721c1c4731165068e2fc81a286f30dec0434375936a00420f2c5b50a8502a63838b231656150c5964087970e22245798087022e02a4508838302ea16fc0f28b0d06660eec4938b710e7221f45b3982729ca16cc29988ab10ae2184380886310362e348d2849517262d1425884990b0a0dd412d918883cb0e0c2df974d16360484043811711122bcc5c38927094622820bac38302ea2dc449385be82eb02a45088b8703ca084c1c183ef11122bcc0438117122e15dcb138b0d06661ce40ff8b9b07765d34a9b844508962c6c5b383fb08220c7ca72853329b21ea40ba92cb10ae1e54ba488270c3a21dc87593d30d6e2e5a0f2c38311122bcc0f28399109e2e6ca9b8b670706249c054808711124a240bd8b4502ea2d5cb17846f222107961c1888915e62e1c04381170f062e6cb138b0d234a206442f87cf16ce53943df40a9870616fc0f28b8706f22224579833501522d5c0dc8087022e2e1c09b8b670f062e6c49383bb16e216cca72885d10c256b4422885110361a241ab8b4508de49742668b930d422e3412893590a0102a64448af301522c6c19a85fd010e045c5c3813716ce1e0c5cd888b0e620fc4ba2864f124e2e5c1fd8b7129ca215c399882722122b6a445cb8711122bcc0438117015204dc5b3878317362c6cb56888b16e122865b396ad16e102a6a9097070e4a2e345cd878501525ddc5984895840608c2098c6470261021e043887d83fe2e6c3e7cb870f1654dc5984087810e16fe0ff8b9a810f2d9c4448af3170e2d1444a8b710f9e2cc40438a11023a539442e8861108a214440d974d1636588c1cc95ad02ea1a245ab846f1e8e418492e8adb090e21f45c9417591122bcc5088b67023a))))) (q (q (q (ReplayFast.packedGroup 6 0x119494481670b5604ec645804d28aa00142e388cd2b3a157c0ba404d8b8e14f42b6876d007a1f7c0a986cd03f611840fe4005800a5ae402680ef027d01360258005050e5cd427b4005a5ea0134077955f009a03bc00280730646350a039c74500e6056c0a189b080e717243a2853d0b52050c3f040058b92013407484792eba02b43a2803d0a7a050400280d30b52184403987e081a71d1401e815b02ae00b403987e101ba12942d24073882e0a6c0974005815a01cc00280d30eda3a1c0b280f881a71724056804d01d2050400284792eba032c27880d3001e00f413582ea81a703a40a08157005a1d1401e86df0f6e11f40a782e71352167cb2d4005815a013407481410b9211e43a2853d0e5216ac00284550d861ed424581ad01a5001629e85c90e8a013407480ad0e5215b418a97b502920012039c04d01de172429e89e1107a03cc07b807281e71d143f093a30b5101ce056804d01d205042e484792eba03bc4f084f10e8a003c01e872901e601cc0178029005a05743b697b505d650f40fd87c5283211420aec5c90e8a14f4743856d02c60eaa0a0c5c9007a14f400c88bf0d9a1db4a7140738b9211e402583bd187200b423e807281df1d1401e8d9f080e1844307974702861ea431287e0815b01342e4807f01d211e40ae8401015a03bcac5804d00fe1724074847902ba02b4077800f00960ef42798141220d057603f801900a21b32014c5c90052193c366414987a61de2074c5c90e8a14f400b802700565c541a4859b053e210c2f98838809b17243a2803d0a7a1ca40a4804d002e2cec3aa404d827e012c2e483a11326057c03f81490e8a003c01e853d0e5216cc23c821b100e0c54026815d2b3e03a210dc07f0b9211e42d98745001e1ca48f6805126b61f94483415f8b9205243a2800f009600f429e87290cd20b9c94c93b502be201c864805708ee19341de89a918720d320a4c6e10291057e096813b0b921d14007853d0e524a6411f826b02bb1ca429e804b025a003c3a29299069a5a8409d813d0c921fea09fc5c90e8a003c025803d0a7a1ca459d87d702924a9c09f86692f6a4a640ae813b025a130c4d6813c82bb4ed439487450b92003c403805708ee19344d4842303e2063209fc5c9007a2cec0a4813f063e2a541b1880682931d14007804b0a7a1ca43b686df117e11dc2b6413f807a2ceca22807f0b921d14007804b0a7a1ca43d389e905c6026494c887f027a055c096818c827b172429e8729005a04f43db97a2825f04fc2a683de80e713cc1de881516b101560118a250435012e025815f00aa00f45338073265a12a43a6853d0e524a6485e80070f8a1b32039d497265a14b43949587095d012e02580730b924bd40ae80550e9a00f429e8729296a15b409d876d0fbe054c00295410fc9012e0399497265a14b42e4815d02be015401e853d27925e1c65a84550ff21f940168ddd0eda2314028804b2ba60bac302818c80e717240ae853d0dc232949e88481007a1f7c02a874d0a7a15a42d5807308aa377429e8729025e1eea026c1490099081e8a986311e81057e02a937b02ba17242094149802e124a02ad4b90e3e01540a486df0cae09840af932d0b9200dc01e86af09521c240618cb7075e09f20a4d2f500aa0d1c1a28343067605243a6803d0a7a1ca42e48ca5100e15b4261876d009901561a3834500aa081c03f8254840f01541a28347040e095696a802c840f09540a4833b06860d141a38207047e32d212ac255068e00f436f83b72c4e32da12ac037068a05241a1803d27620cec02a826a847f00f429e85f90dc20f8491f90bd18e9081e394803d0ace01542e3815f0ad207ac1a283470efe0d0c0a4853d27fe081c3b98345067643b2103cc7527621b844ee826480ab057c1a3834506861c7c0a4803d0a7a098412c805500ae0144103823f27621db42e381eb04aa27749ff826581c618fa12cc03d0a7a1b840538ee100a631d211fc019002600f429e88bf0eda081c366415f868a057c11f962702be00f459d834302925f6c41e89e1292e5fe430b87a6847f1db43fc415f807a589c0af421b8eda09ac3ef415fa93a55420a4c15f068a0d1c0a4821b010a00b422e932c84371b540af871f0d89052609d86d5007a5edc99686d502be1c7c29e81491dc216b4362414982be0d141a3803d0daa05243ef802d25aa201a0a4c15f0e3e052410d8a2504d9086e403815f068a0d1c0a483b704d506be1a98aea82bf4dec0ae85c90a19052601e8a6682832ccc509821b171104be0148021004e1f94138812f03020502097c549068e009c09741418a920d1c138950506ed04be0d68dea81f72bac9b08b18806f0524bf6874704ca00dc07d9717025e1824b2c967f124904be01b8149025e5f0c092841b2fda05040d7803d0bae3ac419f84910bfe07e40af41afac4e00dc0d78491029204bc0a081dd0d4a5bb20d7c149025e00dc0a081dd2fda03ec23484a3024a1d1c00787270242162c2de80f12f821a943238779198610541db81af017a045c11f41af801e17fc2074141824a5fb4007872700ae194c32684911986175c1db8f6281f75fb41d0884d134500de0a480fb006e0e8413c40378faa1b5c37d840d006e003c20a8a71207604bc0a4826501f60494bf685d722be384c0d7955309a500dea3b841b2f860a041df82650e8e) (ReplayFast.packedGroup 6 0x48446a80090d5a1c9c36b87790e8a173c0058185044e05bc70e80db013e0a1437d94110ace0554070400ba5de23543568399001e13cc09086d70ef21d142e787171d46108486d800921be1124443831d0c8a1df429183f329f6240c06786531c2609a41c085950b4207cc1ff800b0391033e28f865d142615a40e040a9864a28f2041c399251216c4ad686890e76003cb5885cb0151017ea9a87ff1fa900862ce8121160100260418009044e2194010822f029e017c0678e4c8133021c3c38b6d170602645c28b5f17ee37ba067c0830012089c4328021045e053c02f92ef0efa1ab430586d7012b162c37d4083801e0532010c121001e008401280cd01a20584256814d0186004c94180cf0242008c13f8025004202540048399001e08ac722814506e623e42448155098e231c49a811d12a1017e04a81210732003cad684f310ca173ca9a805f0102020c3a98e0919f224a202fc3992b5a025400784f310ca173c0048227045e053c0a5880f0966162c1b98845286a017a0a7c7d3039e03720a5c00f012a00241cc95ad09e608ac11788650b9e110c1f7814f1d8254d4282814a829f04841cc934f1c26573c0ca414b8cb2091400197af22cd02563bc85f3001e0e64b5884f310ca1d0c22f87170012053c113822f0296253c394877d0c1603740a98373108a08e40b7815b28224e5c04a81510caa277439e409582420e641228003012a2c3a0adc00f09e604841cc8ec1254e056c12280032f5e099c8b1415b89b61964b0f9389061d054e589858b119d053e2f987290ef21d0c81c86af0dae504437d4009801e00240a6d2ef09e502a60a680a915e22b9c572857f15d902a61cd80a8829b0e6400784f32b5a1a24090814196022bfc583857f161500260a08865001204841cc92ef0efa173c0374149840e05541e8400990ca050400492ef0b9d00261cc844901ea4a0c02380150242111478f88651d6e063c0b080d70c1a524c004414182420e6400796b10a7e17cc279844921b62194222876f07de1df40a0856d286a01ba0a0c00f07325ac4279860b129e18342c5814d01921f4c365871722a205040bf9435052d05061cc96b10d5e17cc22f8373001e13cc86f853f0242050411c898b138a53f42f780e30cf605220a6c00f07325ac4279860b129e18342c5837321be048406e889d01e205040c594fd01c627e4509839d13ed05260018a12828317cc29f800f0ad224b494b82390d5e17549ca4009828217aca7e81930012063a0a0c60b0c1a2274037413f9c1226b209ec00f02771e0c148413196c62c245778a0d0f1a25da097c41525dd04561f78114822706cc0d88015025d03ce39394d52db2268c1e683ac81df2bc46178a351882300434e8ba481d30d748ff407780ee1e0c48240d3abd2145a03ec60324be14dc39a84990b72160203dd7030bbe59fa03cc4ff089d01de03b88ef0f16241203bc07b01a6246c000959d00f201dc49385cd00fa25044e08987135e14ccba6895f131e20ac417885b0fba2adcbc2948513a6266424f88d680fb56742e683bb124e01f4439883101d2263cba680ee81d301f4436886710b624fc49c893b0a6e180c55b874101d22512077c07d10da219c42d895b12ba256429a8603156e1d044b180e9892a243a03ec07900fa519c92f89aa81a701ec4f289cf124e271c29b807900fa00042ed8aeb10e620c44c7974d163101ee03c8077001e2414074894b01de25a44c7882d105e201442887dd01a6236ca4281c7058226f408b829700f61ca42f992a7126101ee234807d00ee01ec47b89ed2d8a11fc4d240d3801e252c0778969131e20b44488851100a01dc03d85f701a627b447b946f126227c43ce94711349034e1f8800f0e4e034a077c00f07ca101c4f589cd01de06a446d40ef929601e403b82c12f6e26f408e96a3290903a6074800f11c503a607488c10e7601e403b974d13de03cc4c7895b023a52143ed80ee81e701e403b882f0fba521447d40ef8e76249cb14895912b616d44ae40e98e4a003c1f880d385825322056d7ed074250f46018525089e1f0204cc00f15d501ce55f8a211d56295a02ac6db0df5012e21284df240d00a6acf84ae800b01340258073000a06dc6a140058e52001436a800f007a4a9c0a68055012e0c7c0148099028100a6394804b000a01cc014800f070d00a6002803d001e1ca436a92a700aa0bbcbdb814d0b0a13b401689a300510156009805480e7001401e82ef000a1b54bed85c90e521d1429e800509c24a6403985f32ece15d45344073800a0a8c36a97ed0a49013600286d5007a0bbcbf697b7009a0a8c292404d807a001417786d52f6e05343948c470096171cace829d036e32dc0268847022604f2026c5c707810016025803d0a7a1ca400285c72b3a2cec045861100e61db402685fb007a1d143eb8529019209ec4f4404d8e8a1de400280730eda171cae0959d0e8a00f405688cd196e04c402640ad815a01360268806815b001404585c70e8a00f459d814300e61db4307853d196a2fcc2a58175007a001459d808b0c1e1d142e395c1074211940a1853d196a2fcc308978703621ca4944836900e615acace804b0eda1ba464886ab015a4aa4204816d00a2038c1f340ad801e00f42cf929f1cc20f4c13187a680e700f459d8eb10e7d013629e80050e8a171c1d0803d1676)) (q (ReplayFast.packedGroup 6 0x187c06b8083001e247c097806d0b9625f41998c9b0f1631aa036c12f001e020c48f819b031e1a3c0ed94e7110a206c03683991c022c0a036c18f03262a4c0078083123e18e4133819b01ae1cec5b596b1093245140f2806c825f511c0418639001e073c1338121123e063c0c9819b0d1e539c442881b06a60cc40df93610eb6451424c9555025e33520edc08315a1073e0078083123e56b41cc818f03361a3c0c98bd72fce076c442881b0c72099c1a98331037e456c24c8a9116d506fe39d872506e22a4a0cdcb7903272f5c35186fd17ad036e12895611785035e06b841125dd035e0c78bd7032607140078083123e07cc0e780db2fda5d24977974d077656b45b580d70dea10cc12581db1106217cb24819b06022d720cdc08303e6073cbf681930336063a06bc3bb037e035c22541f3877606fc5eb83250196030c37680d78e760fc45eb8193031e07140078083123e5ee406b81db9f762dea0e7c57b25dd06fe39d8bd70326003c041891f2c4e58a40f88ad115d22de458b8a330c3e5b5441582572f722dea0c9d65117ad035e007962916f62b445038ae9037e2c5a041cbd701ae1b0439d819301061de4108808a838f441c3ad81da838b1a3c5bc41c18412082caea408397ae035c39986db031e1cec31c87251fc206b4bf6974925de278437d808327f60804163838905921c7c18085112812038c54b8a8903ca2a8a041cbd701ae18e40c781ad0db61bdc37d873313c2022c29697492fda3f8404181c10a2207143b88514838b2f5c77580d70e66063c0078639060209c469881b101c62a5c544857f1549070639293af1e2211440dbc75b157506b62eb805481f31cec9f686a31195035e0c780f901ae06540cdcb6b16ea2d342db8b7881af4bbc0cd83b3081a035a0cdc18f01f22f5c36d8fe115264bbc39d86390e4a06dc06d80cb06f61bdc3e580d72dea0fa43ad81c12e6a22540e281c7035a4ebc0cd8450838f05f42b58450835b071c3278369192206b20e3c0e324ca15c20e2ca9715462a842db8a7a83830fa436d80450bfe4ebc0be81830786203417441b781f20a2a0d9d3af0f9d03e65eb86db0e76003c31c87252fda001401e8c9718963f843e685ff0b9652e43cb80290d16175c04e87cf01f100a6bf6800f2f7e2f3c0148bb0835f36dc20582b0835b2d840c640d7a5122f5c4bf873b031e18e40d681af01ae1de4227841d09b106b65eb81b31f42113cbdc83610bae0484bf697492d6206b20d9d28917ae25fc0c78639035f020cba596b10b9606b60c78639090e2f5c4bf8a9315764ebc40a8da11b2e56346d341a9893247d20ccc78716e9063e30d818f168906567c593ec831f174c0c7862e832725cc3c589d0831f35dc1dd86b882f31e0c4588813027d05d63c58b1882db239c276416382c6591c04395ad0dc905960958a1282c7591c0ff415f8e8a06c4747805e82bb2dcc5098b69023a5ab4a728c632b6a21820adc8450e0d054e39d800f15e904fe5758bf7035d017e02f80870f0204fa0a6c6d1134617743b9413f8e761cf402fc747027e017c223877d0277182c306858a80bf1d1c054813f088208bc113877d0c16037402f813b0eda1bea095c12b15e904ee38d83dd0efa182c3a387430e1e1c643b994d528d217bcad7802b0275017e007873b015208bc3be8179030e5314115870f0012177c81d93eb28d2099c05885792f5e017a09dc283055e0c3a054c747027e1114221800b015204ea09ed3151c261e5209dc73b04a5033e3c088bc81530c743be80618c16185a02ec0611091002e00586010ef9002e00487470e76003c02e80a9019e2dfc5c48b0f15ea04f40058b692ed6436c509400b8e76033c004800f15ea1d1c587844508861d0c398800b15ba084c02e80a916fe2e2409e8e01171e14dc54c813b0ffe284c0e28199032e409458e413d801e1cec57a8747161e0ccc29b881110364ba46e8870d24be188c5c784cf13462e6209dcc35044a5cbc70e40cf8e8e003c3c18b0515d611143a187470e62002c004873b00ba01843c18b750a6e2e0405480cf16be08dc633811d21b62822067c717001e2a6428f824f262a0ce43118b8503fe1b3c255877c81531cec3a1806f94be2e5202ec6b716e5002e3a3806f00c23a8c3a1878300ba002c701405d801201bc3c18ea30e761d0c36f80a900ba1d8a054cea30d5d01be751873b0e8600245ca800b0dbe1abc02ed1730e861c5c32b806f013e0172037d28f2776485c333920080171cec3a180090d221aa40059217013e4a3a005c73b0e861aa402e4009a5de002439e81ff0013003c09d83990012003c97784f30242391403788d50152025c0108b951712002c3b687710ef22c4c38b877d0a561b145cc862316fe2c3c57a833308521c1a037cec10df5002e46a92ef172a003c27981210012221c00581f1044e10fc3878e1d2b7e53549f5877d013e1bd429584c91f79002e005800f02424bbc1cc84f31c8a2e2446a8b950152025c349802121b6002486f8b1d16fe2c3c50985370c061f6430e861f171e1df41f9806e80174bbc46a8121001e13cc72283990152025c34980211d46002400580cf0e0e173c0a897e7027a2dfc5ca8b89099201f20a5ca1315ba2d642648b99080a2c72067c12100065ebc5c78b7f172a2c3c57a8537066609149ab400b8e0e0e6400792ef09e6) (q (ReplayFast.packedGroup 6 0x6ec2654037801a1b5c007803f0112025405997ed22be00dc2f997b72e121d2a01bc03f01665ae4025955f0dae034c01b847d078d00de04480b30a7a034c025800f007e00dc97a87e505ee5c542b58a712075012e2e388cc806f02ccbf697c3095e034c006800f012a457c01f80372d7214f4044872709e60ef407494b5109e031424289b72cde055c01695412e2a012c41e92e512920bb412e8072809759bc02540e98b9202ca069c0b30a7a022400787272532384c98a87af0d9902ce36b86fb012a022401f800d0dae003cbe08a2325be237c7d287790eee184c18385f30a7e5edc2f783cf07f2074420f96db03f2031204ac47f0bf21b5c287800f060211fc044803f001a034c1fc96db0f721dda044c03f001a1b5c0078719011211fc18096db076a034c1fc40898dae1d0c01f8745038600343a396b90e761c640078a23011217cc2f7932529fa1dd462f83bd09e62e240dd909b22f631ca044c00f001a00fc51187430e8a1d1c39d86d703860ef427996b9099206ec8fd403f8dae1bdc01f847f090a1b5c437800d0e4e1a7c35286470572147c04487190e4214fcb1497a7055a1644126962705090226044803f0c8e1a7c35282b90a3e11b423f86d710de1214059800d0e4e02543a280372fda1eb41d385af1d0e17242c8884f0052025c2c5822f205a05c45098eb91dee3e4c25f8706812b022401f86470dae1c9c04a872307e603a43b8877928a210c408040e98ee6159c3bc8385032210e40c64095812a5e9c044803f0dae21bc00687270e361d1c07480ef204a532c07594fd0ace0aac0c68027044e06c2077c03f012a11fc00696ff0c8e1a7c35282b90a3e1b5c437848501660ab40a540e98c8e0fca04ac03f0c8e1a7c35282b90a3e11b423f86d710de1214059800d0e4e17ccbdb94cb012a1b5c37d8433075902562f997f3004e0abc3414089801a1b5c437803f08fe1a94323869f0572147c393856b299611f424280b30ad615942d182ad2dfe052a01fc6d710de00340078727007e17cc29f8297299624b4af489470a320b34b7c405380a604c203bc34d135100fe00686d72f4e2e8424e86d70df61c9c36b80e9012a041c01f966d001e4c5425880f31c260f0c04484110efa1684189807681131b5c083803f012a59b400793150962384c1e1962700ea00340b0858b062601dc3be852f08662a646844077af4e1b5c083803f0f36195c393962728ee03a404a966d001e4c5425880f30e3221bc70981b50d120f0c1278693001a2e8423d8775076a002407780770ae615c40448771030e002a03bc11700ee11440c08aba80ef003c03b818e81df049c049407781de284c6c98d5300ee333a079c00f1c260f0cb13877902622d8437d978f0ac603ca083c09501d251dcbd3800d0dae2e84437800f0e4e1c7438b81310eee11ec40e83b50156041a04ad62700ea1b5cbf68c03012904c6007970481d3003400780e90e2e1ddc23d94772f4e1b5c5d0886f0dee4b143248523020f07740a540e9ac4e003c00b8015069a1b5c01f957113520f0c0748b610df603ce21d810681d31b5c43795712c4e59b4a3b800f002e00541a689a90d26195c344803f009e093c0da80090ef21c6425c85710ee216c400581870112024e4c8810d03b502260718a12801b003c31396d9001a02244da8093007e4e24a94964f2f4d024e3138089136a0fccb1386d7001a003c4d195e92db21c9c23f9759075a4b240138b610df610ec21b978f0ad6062a044c00d001e268caf4808908fe5d6436388d92db2268c1d694f5061617ccb0280f327e90226006800f134657a4b6c8627007e0ff40fb93892c9e13b40fd85f9054a024c19397b8801b51dcb6c8627001e003401f81f72b9e0224074400d8262003c4d195e92db2189c5128727001a1d14a1e803718065d64185841f09060a9c3da400d826251dc00789a32f865b6436384b503fa498431384f3077a533ca9a83f322e63dac800921523fe0bb40064131944a003c4da81312f720c941118097002e009c70280e9093e0512098d6d9144a003c0fb81c52b9e03a60fe89a32db2189c07489b5026200fc11e952925925e9c30383ac82632894a3b81fd001e268c07489b5013654d4b6c97c30d8e498425a86d70e4e11a415c97b9064a088c702849f0792137428187a12802002490a91ff22e619ac09841fda8ee173a074c00f0d8e51dc1de96d92f8649842799173134612d40fe8b952a6a03a20fed4772a6a5b64be186c724c2268c25a86270d661d3c36b86ef001e160c1de905d22e647fc90a866b05fe1b9c44c87a303fa454464641fd8c4e472c1f9933d1ed5022600789a32bd25b6431386d70e4e1d14a1e80372eb21ddc185833709b25ee41de83d325ca26a4b50808924ed07ee00796d9052654a4bd383f883e74c54709854e83b71e0c58c41cf8dba4bda089c74507ca367c812840713d600440a186110362215408941c5812e0c94bdc4107886e062a044c727020d01de03b808883372bac44f8b1883270f5c02040d788de0a52041c407001101b60078bd7010601b4097891f01ad04be39d872527da235435192e712fe0c1c07c97c706fe25d42c3840b04fd03e697386a327da18ec07c40d796f2020c56880d7164e063c0e2812f0c3e036ca738b03110a048440d93612eda2c5a097c00f15d101b60078ae90336) (ReplayFast.packedGroup 6 0x1a2439d8743172a1d141998b8916e62e6402586430c46040c2148b7e81271cec079408981121cec5c740898e761d0c5ca805f0e8a1cb4007861f01120ccc049802116d214ccab384730859024e199873b0e862e5430f805f0e8e1d14396870f17122dcc5b485330126057458e814b2ace204423a835316b23e1c5d540938e762da43a28b7317120ccc02f870f001e024c5ac952102ca5aba049c73b0e862e5430f872d0af9022639d8747161d017e3a2873b2a69014e2038779080e014c43283e500bd014e2038e0907ca08bc115972d0046013cb14871b0e8a03ac4eb97a703620374013809f05560dec05481870306014c44d870680a71d0c35740238e7658a4b1395370776555402994772b3a022c30080230b62013c04c870680eb06dc11c4053805e022cace802329f6003c1dd9537030a05bcad684870d562aec1bd812104ce096c0a4402381161f4c101959d0e4a014cb1386e904fe161c011822f2a6e053c2054053ab3a014c1d8840d02de0e32029d2ef0fa6080c39d84352a4a10e41178075273a56b43388495005e56740c286612a6e05ec0b7848700a62aea03ac00f01ba3b642bd404f809e08bc3a18779080e3d4c9f6862d0fa61fa43fe40538242055412080d715fd013e01f800f009e014c04497e70d2201d41338b5915ea2b745c7822b14264fdc419407580ea058c044c053009e1ab203ac053009e1ab421c804f287a060c0c38845005d014e39d962900a501763c380e480a7013cb1392ef2a4a10e4ad697b90d55013e39380530e76589c4d192ef01165d242038435029a013a029c1b50c4e1b4401f8b950d5e195c52c846d028a1fc201fc05d032200fa027c00f02d900feb13804f019e00fc044807500a65fb409e405380ba00fc24f804f13fe003c08c8156809f017401f849f009e0dac0078119024e06ea027c04f00ba00fc24f80890e4e024c1ec80530ac20e42049c24f019e046402e80890e4e0414b13817902121924be0404f80ba00340ff403f80ba077402796d30112041406784f5049e1c9c3a7800f007e17fcae781ff0dae5f0c039809300121714062945101c5024e3c1811903ba093c0078aeb16322d7c09f881910be024c2ec8aa1117229f2049c00f15d6063c08d8a6c807f033c02e81dd001e093c0448727007e589c0578937012502be0078e130a0216c4093853d2532014c3d78570809f1424082805d03ba033c30c800f2db2384c28083f101121c9c057871d0c921edc02997c1009e08ac0f0849b094e02f2057c105019e01740ee800f0a02022439380af10de042407e8be503fd04260078e13021103f6115800f00ba077470980cf020a1ef407e813311d103f6082800f00ba077470980cf0f7a02bc437822b01121c9c09894b1021a078416a8399019e01740ee824f025a5f0c07e8092825b1d3c37d86ae821b01740ee80cf020a186400796d9015e21bc1cc80890e4e08ac280811703020434be197ed00521f1c1fd81dd049e04dc3c1811915d62c645af85c3025904de0ee824f0f062c646be8bcb051e066a086c18102fa017439383f1015e1dcc0ef81dd001e21bc04481312962194c11585012fda19e421b877b0b2e11442ab40af84560414067805d03ba003c70983f101121c9c3b686d70ca219540578a830b2604dc10287bd03ce52cca77844b03020e8c2ab4109840a07cc08440cfac520226067805d011200343a18105021a0852067c0cf00ba022400687430e36003c1f2840713ae085470984a702bd033e02e81c303d20e6406741c380ba127c0ee8089020a043630c96d8819f1e0c02e849f03ba093c04486d110de00340078aeb0e8e1d143a78781144e1e44b67881b116e0464ae240898e861d14396805d020a003c08c8127019e02243c18aeb03862c640e7810d038a093c44741cf801e0a420e2cb5f024e04643ab872f115e1a545558cbb1559070e02e80cf01121e0c5af81052f4e1b5c3a2812702321cb438d800b01d60e645d0875708d233c2067c747001e24dc00781050e8a1d0c3a3812702321cb43ab88af0e9e1e0c3c08c170fea289c0678de71e2637da0a8c00305f503ee07280fa8017101c1f2800b2c5104f63bc82cd0f410416082805dac4e0172082c74f020a04f41d085ce827b0e8409e872702a2087c0938689020a003c0ddc78315d62d7c148872f141105e6007812702f106d64d9800c827b04143a79535023204f20c8c9b303fd04f609e872702a2087c082800f2f82055e51387830f02305c45a839d0bb22d12049c119001e55ac04941518dae07fa09ec1210fcd04b6381810c820b17cc4a7853f0e4e1d3c007867502ae06440a88653052e144c0c0817b025a24b409e8411081a146cb028775020904f632982970ca217cc4c6803f0a7e003c40784492dce54ac0e786af2fc204f20c8c5f30e4e0f9420394cb0caa0a5c571851282a317cc4c681510cea055c00781910be614fc98a8e13027a196c50b41918cea17cc4c6800f2c9e4e24b6c418d985a4d8462e4179926e003c0bc95c482af14fc393821f0caa5b6a0a5c7350d4d05163f786650cc64622083c6df0dee040635280f393661a02077c60d2cf503a63ea85270df5034ebf681ac818b284c4fb89f913f60464110839d021901ce54780728167114438340958836037437d962711bd01ceb13868080971c1c5b48b7316b2)))) (q (q (ReplayFast.packedGroup 6 0x139210dc09b134d085604d8c988427026c6f44209813630f2102c09b197907fe04d8c2e83fb026c6d941fb81362e220fcc09b17e107de04d8ca683eb026c58e41f381362d620f4c09b17cd079e04d8af4835f026c599416581362da209cc0910e0e11c427e407b8e8e1054b3d839711aa0d0c1f49581020e042448a807b027206c200ec30905065d9400e4049a75e4ed4024938c82a7526c00d41378dc24ebc09b8519275e1dc40d7939b18e904de11a93af276a1efa08cc165003503e639d92e70d4625fc07c88d527da0c341bf811902a6161c939852d026d0776007803d03b7325c06941d79c0651dc70641d188de1c1a0e7c74507420cdc3d68158838b0fac35f41c3838607140e782b5229e12fc8aa41cfa35612fc17c41c58386131425d82f9056a45620e1c1c503860ad47ad84b71ead071679d82b51ea906ee13981bb038a3cec15d8f08838b070c15d8f0f096e3c2a0e1cf3d096e3d0a0ddc1bb098a12ec47591588377248c25f914f057640120dbd16122a612dc8ab41b58c2a4bba0d7c76d1265066e23897128333067459140038006239a0c8c0031045063e00181ae830f000c4dd4029800600a20bdc00308ed05e6001959e8273000c09c41778006391a0b6c00306810596001821e82c7000c3e4415f80064faa0aec00309790566001835e82af000ca6441538006301a0a8c003217d0536001838a8297000c3fb41458006310a09fc0032f1d04de00194a08263000ca04412d80065352095c0031c41049e00191ec8247000cbcc411f80065e7a08cc0032f8d043600193e48213000cb7a41058006500207ec003261903de00192a681af000c39140c580061dca00bc017003218da04fc5f5003501c6001964b278d01b60018f8680b7000ca90403f8006260a00dc01b17ae00fca3b8d2300da00fa00dcbd7007e51dc00d806d1a3900fe00d803f1a361e0c692403f8f161e146fc403580be58a200dc03f16fe066400d947716f9006e0368b768007000c01a817d018a016c2d880710ed600d400d8767275e031417580d680073b1c392872b09e600d4763805b0b62006c0ac822b02ee000a02dc7270e4a027c02d80f702463bc204fc0f7013e178400d87670df200d439387250e5606240c281590d2213cc76640f7803638d2062d81d0069027eb3e87250e5216342e740719d3a573472940038e4e1c94394872b0006284c6d1812b1cc500d601a805b8036315a01ac05b00361c9c392809f0cc203142df80351c5e3abc75081f50fda4cec3cf80712c1a03f201ac7250b7e031404f866100b6006c393876b0ece1cac01a826710fe08cc71b81f51d5209d499d879f01ee01c207ec6b11d79031639580fd271608f4a2680570ece1da428c87270e52031207ec01b0e4e1c9401a811f02463af201ace3700b63aa404f87250b7e3a6c01a86610e4e603499d879f2d5603deb068c3a81af1c9c392872b1095027e39387250d521a44776405b80361c9c3b587250ece1cac04f86a90d22553c02d8e9f05c6212a02dc01b0e4e1dac3b3872b0476016a04fc0d7013e19dc77640d78e4e1c4438787250d6219f204fc01b1d76027c3788eee813f1c942df405b90fe099a00dc1050e0e027c39387250e56006c35682451c763bd407a943525063b6c00b80192bea12c47568ee30cd612dc5ca8ef100060624766401b80b6041439387110e1e1c9439586b10036099c07b868701fa1c9c3958267013e1c9407a928301ae00642568e9b11be0544bd740f78e4e016c39286b100361cac182810901ea035c3f58327024205441d780f682131c9c3958267020a1c9407e405b820a1c9c388870f0e4a1cac33f85e100b638ec09181190036099cbd78e2880b703d4941801900b5041604f810d252e1da43b38109020a5f32084c109013e01a438387270e4a1ca424385cf0745042639387250e560422086cedf0e0e1c9c392872b09823bb4084c6b10036099c4258e9a820b4acc28740fd909638a2062cb511da9027e07e809f0e4e1c9406282e102450316062843d0e0e1c9c392872b00062e3c2398af5013e15dc1468eed03ae2b74bd78a4081fb03140908c31013d03160629627013d03de39387250e56099c31e40d78ed21d9c15f40c5813e30c40628319063e1c3c1fa40c5813e1c9c392872b04ce026cbd78e95086e50f204fc09f018a006c06b409f813e2324194409f8e2a027c18383052ba5027e09080d700364b9476387270e56099c392809f0d2e3a1204fc7270e56099c74d870725be237c39387250e521cacbd7855b013e27d43d981811dd1035e3928d42819f03dc11840c58e4e1c9439582670bcd02be0bf8185275e1092017c63900be02bc5b2802f017a03141cc8b850f0e249c0438b6f12fe07945c840c5815e2d9431c802f017a2974ace85b108e6017c0628abd124e0eec54d897f03ca2ae2062c00f15e24f9c1bc85c0817b026c5cc40af8e922e12054c6d30751027e2e18be280bf017c04dc03f2d71026638b8be88113014c86f405f82a61cec5c4878700bd020e007808309e5017e02f8088812700345f5809881131cec5b4405f810e022439d8743172a017c3a387450e5a1c64049809901e65f043448b0f06662e245b98add1732012c3218b1d0a66188c43a842910d2133c5bf86011015026600681010135024e3a3873b161e0224049800d2f82) (q (ReplayFast.packedGroup 6 0x2c60079433024e02dc13882428137003439d8a3f027a013a04bc2490019020613393af090e05fc07189f516a2454a027c04f001a008c39d959d1b361d6c07b404f801a51dc24387070046008439d825b147e01140078321064a056404b8a9307761d7c37a808b25de104409f85ff009e03cc2cc8b61070a01c696780d6809f4ebc94180470e010116006804f0136000c04094770042003c38383a1152602c41338071018e080c43c81c10c1a121c02285ed036e4ebc94180470bee0352038c00d25de003439d80b12b3a1ddc0409477001e099c16e87610042013c04d800307422a4c38380712c063a9c1b3868b0eda1dbc066853f0bca0b3c2438045036e4ebc023878f0306035607189f4819b17bc0a2848f034e01149d79283008e060c24d40b1801a1cec040960301624bbc75380d5019a1bf206ac58b2a2d0336006875b25de026c06680d506ce008c07bc5bb0df50356010800d0e76013c04d8003074251dc2438081001e099c12d875b25de3a9c04580b115261c1c03896030d161e843b6876f01aa043c2f282cf01e64ebc02381850f1e03da079c2670291035613385ef29fa05140f68148819b173400640b18042003439d804f0136000c1d08a930e0e0204038960328ee003c06680c7040621e40e0820d0c1a1ec424385f10ef617b406a940d0bee0b743ad826701620b3c079804701ef038c5028a01102a023450585b7141903ce0e48075070210ac0de40038e76003c00184cc81ab003439d875f0eba51dc04d848700422a4403fca9300fd02e603a80b281532b3456c8ad31a162b5204dc6d90df617d436c9663001a1cecb01825f027a1f2a042cb510d7a27da040c6db001a0dec37d831b0f9501fe0c4850680e3013c006873b0a8a1a3414c87cb2b3a0a8401196a4809f003439d96030d9e1ddc3bc860d009e582477e86c5036a0c2c2ee851d06ce03dc08f404f801a1cec3bb860d0ef25f9cb01871d00e206d40918367064600e4027959d0eb6072a038c00d0e761ddc30687790d9e0f14bdc813f2a2d00e60368038804b09449b084971021007e0108246801b088c038800d004a1b64010801e80e3003c0f3802100de02f4311807f006e0914110821f2ac201c203fc02500be3efc0fd81f501c205943c581af00b2139c3bb87790c020fec976813d2c06006a02cc5fd07e2057a025c609003500960f98021004a024c07997c10e0e1a2401b80bd03f6059402597890742006a012c00f004a088c4254025844200840378025102e220412294e6804b088401280bd00420bca012c00f004a01c40fa8a3326c213cc0048a1507f60164884828f09f101c6010806f0c3e003c320887b104e07d4519936109e600241bd83fb22120162012c00f03cd0086007807f004a01c406a8707010203e4110884b01361a2401081cf074202f400d8fbb1106214c0cd81f28043026c34480f90102003c01280711096088446a80d5080e19cc05e8fbb110a206c44188530e861514133807f0e0e103437d876f00420e64042847109f6192c8b24085831a07fa010c00f004a01c446a80d5181206543e980f90102099c4258743080e19cc2a280bd00fe4fb4225822f0fa2053c4f1801b010a07ec0f98d010041026e01286fc81030dec06a40718dae3272030d1331fa20adc89d402591aa0c1c188819527da1c1c01297c300e20e84030813b0c16175c07c80810ce65db4525408180fe003c11084f3109602f43f984712a3e2214404881b2d0e22ec5f093610586045c02b95952d7901c6012819500e2162c06a407180fe4fb404086cf2f421bd436d876f0eda5f0c38386010e86003cbf6852d119649cc07e809b025e006c05e80710fe5026e3a188d5081a07c413b4071844211c426a809b2f12340418b820903d201c4128915c81372bac0fc81fd04a2224a040c01b27da5f0c37b8fe10d12088404097bd017a0214870888310a65c4c03f81f2810b0884383807f08e207ca040c0251fc206542c58680804b1c1c03f8013004a02147d080810036026c37b86a30d3e02f410d82210916546a04dc08101a2030c46a86db0af6026a040c0d1004a3eac25680810dee49cc3b69548810301fc06880c3004a3eac25696c901023e8450b80130d464a0c2e78044813704bc41d407f91aa02e4183807f0e0e1b640ca93ed001e03e4054837b00da3bac191810b01fe064400d97c30442325c06e8e65013602f2085c6d90ee20b4c01e8dd7021614ac28a410b8db2175c1f686128153235405c830700fe1b643a193ed015210cc46f810b07421a1486183cd023e165c1c7410b81f2003c46a80b9060e1b6405484330dee1a7c42582670ee201fc28a832701ea4b7c46f84f30e0e06549f686132f9a3acc08185e32292114c20f83f90302173c10b812b06b502a607c88d501720c1c36c93ed001e03fc06a82cd080e15ec054826f2fda14acbe180bd0b9e54d4133884b1519035607c868080ff1b6437d86d900fe4ebc7f088d5032a4fb418380f10fc2037429680d501fe057c2e7850b0165035618382d908664e12056c4990e0d026e007809a80af05d4102402d8db602b4250400787d2041c64b8103000e03540858517005a029c02b851081370cf429a84730d3648b404d968684470dec34042138db621020fec213218207f204dc09b1ba5088604d8b8e8097026c025421f8136) (ReplayFast.packedGroup 6 0x4f640df85770056037c3b08331065a0f2c1e9866f00661e640c1817d01da201c05f8084806701948b088031e7e3ca478c803b1e8a1484060402780721cec3bb804d0e0e0014a3b800f04ce0084003825b043a1d6c012870708a6009ca1a817d00c22072012c21d0eb606da00fc77d004a007a013c1b72866114a00fc0330036001c00680050042003c01380930d9e1de400f943d0d7e1c4c97787190e2e017c3b882a700de1b141a784cf0a56184c10787070442187c01b803d01ce07dc03e8214806f2bac03e8208804f00cc002800f0016001c00687790e361d1402f873b07c6389c565803728e60aac01385a11096039c3b2403d84420384128833303f210a40f4403980161a02019c00b0042082c0198039008a51dc340403980660094003800d041606c41a5802722322454b37800b000a1d1402f8acb103a0aac11883db03161dbc3b886fb286a15ca019c6cf0ef250f438b844c804b001c00592ef0dfd002e003800d000a01344da8407204a002c01280532b161bd408287790efa177c38d820b12a60aa2012c007001a101c1f28301009d002e0028007001a26d408983e5001606440444007801e1d1c0028073000e1f5420a962702420094133845702420ecc8a4402988e2024427e4025801e02f401282208027184c40e80d10129001e002841b0e8e0484010800f0d9e3e84bb696270ef21ddc12583f9042214ac09680dd12225ee407a86810e0e019c05c40058db600140098029018a001c3bb8fa10db65ee407482c70a564fea014c0050026589cbb68121000e1ddc3bc821107f63e8402681010db600843b88fa7005200e4bdc95fb0a720c0430980cf1592137410086c90c3a1c7c14482c90a2250d400787070d5a04c40e380e30d2a0d6401e803315d632bc5158a310a8628a201eca4f14a607945264033866a4f4c415886b0e6a2812014c0050026001c7d086db00ee013408080210d5a004c0ce85fe802700147d0800d0a721282003c74701320032002c0050e76088a002c013001a00a408483e9009a040436d8021001e001408183010ef21ddc20c8223008a1bec00380d30832003c10c86132e9200cc95582c90a2209c4086801702b900ce1f483d300b20ba40538792800b1de4009800d021200142ff9603005210640d6400580260034b14804d0db6004c00683e92f6e0014111870700422a4c08481010d12003c02a83230ef210641188045007a014403494452506011c0718a05141216e4505836d0c42376c01940518b9a02ca01ed7870a7615aca1981611cc21d82009c22300f6106c090804d02020084383803d043206741d992890b6201442438013003613d40b6836500ea4ebc0b980af102a0e4c53c8a8114fa29fc53b83310c06475a009c04d007a06740808051090e0ecc944802104321c1c09080710026030c941807480e3580c36d80e880a301440ce804d02021b6c201807100ef580c07440718db6312c03882d90df501c628a97490d09014603d803d07664a240ce8021009a0864383841b0242040436d800f0ee201440c8818f00b204dc03a40598ee2142cc0b82e880a3003c02681010ee2325c38381210db617fc2438051036601d201ec04d0202003c01e812503b5015eb13800c809b1bdc36b86cf00b202f436d8221001e013400687470242589c012c05711760094b434059809a286c006405186461d1cb01882101de175a026d30b00a21c6402f804d00e2016403b817f0ae61db437b405980e2014402f871b0e3217ccb70805903561dd437e942301ea2ff2038c05100be00dc3a2871b2fce008403884b30a0e01dc08196e127921dd44d0855280ef014402f80372fce1c6c00886f70ede1b649e4978702d501c6bf380510e361c6400880d90dfa1bdc3b6805911be409407581b1004e268202cc85909d5013602887450042056c37b97e700a21cec05e805f006e1c643b686d90ade1bf407a817d01120134193405180425db4be086f70db258a4340800f0eba1d7c028908100fd01464ba8486809f017c3bc404d882e1df40a1874525de106c00783030e26099c041884b0dfe3acc4f140458362499408880708053003c08383e9192d00360068029009e011441f4029801a1c1c027873b28ee008400785cb2aaa025c01487770136077402c804d0b5605c40288061a9061bea028d477001e099c39d827325de048c0e18836809b01640069477001e1cec01085cb0e0e013c3bb809b15221a24aaa804d008a006c2a385e5026a01440c193af03c202942c48a03141e282c34d8a0880a3003439d80210b9600a4383804f28ee003c3bb809b03ba04d42a285470a62099c54880970d12013403b848d00a202a41338feb1a3212fc22b806080b3003439d80210b9600a40279477001e1ddc04d81dd1522025c34495552fda01340be816705ea16ac09a81870e0e003c133854500b204cc08680778a62165c13981c30151016613387071d7e609c69884af0b5606ec29880a8809b0114006873b28ee00840078059009a171c987853d0eee068c0ac8077296a059c2d5809b82f2377203bc00f0c9e05ec9e4801700ed025e0278361001901660278045107e0032027c00d2b3a1734010800d0e76096cace9477001e013c36c8059012e1d6c383809b01960364ba497ed0eee4bbc29686fb06f654940588511275e02ac079801516c1))) (q (ReplayFast.packedGroup 6 0x46cb11801f1032008c42f8445089615641fd840d063e14c429986eb0006065c007800d009627243fe401395a6006cad68011004e00d458c8013170212545c28027006a2c64015801116be0014043828f066a2e0c50486e30c46047435d846307f60022009c02b0d12009c002802f15a60a3c1288355028e15743798aae802308ac00d801107e2112c00e82d5276a005409089270052529c00d959d0eb2249c0008027025205a400b8501262a099c0a586510026046200bc01b02424c640dc82b305ae0b14b4881d3004a4d647d98fdd1f3a0e547f4401580360fc4225801d00220b549da81b92b3a10847b491071ffe00c4aee909d02d25d340204011803600b4002801d00220fc4225831f034a111418381b90056009c2108927002a028c00c81d503be062ca0180370e7602d41dc8033002e0d44021904320663c5c0f7806a802f3d0400b9156806f4af4244845b08b205345b04015803600b400e801107e2112c22280272b3a005401b8169007600f41658039090e5dc4a6689a321a500e61f88011005a00740dc862b007100f6016801d002206e408a8039804e121c21080388077009c01a403783d607840c581930d4100b600d83f10896004418f84452b3a05fc9d79283005a07ac17e83d70d4100461f8844508960c1c0029311003600741f88445089600140dc80272b3a10841978011090e00d45a8803702d2010201ccb51006d004600283f1088a112c1978011003a00e40138015091200d400d80010e76049a01cc3f12069004600d849507e2112c002972f002204841dc89270965004600d8e43092a0fc42258005088a0cbc00d83f108960014b97801d124e12cc0088003010e1e1c5c18b4f16da02b42aa40379eee4444854837d22a5005600d801507e21114099974d093500ce830835122a50076b1383f100da112c00288ed088a0c1c19581e3003a045cb97858f032e016c1fd802b0002021c519803300ba0d5a019c811104e4d8c2d3402da75e327a015c005000221c2014d5ad0035009ea9b801a804b3d647a68f21072a3cba010c04b02a5007e04f8150803b032c06480c307e2306c112822c8037001412940198896031407882db05c9005e25d8706802717442a7400f8be2006a006c60b0035002e0028086800f058c3e140058016022c0028013001a0bc40059477009a1c1c00e800708420fac15e803f0e7600b41b2800f192e5c6c36d84870286008412d8689004a007c114879703b2073410187e125de14b402a8027002a006400b81610a9e035c1e982e9009202cc3ad81550281009e38392830f2602cc26396110eb601d40b7820702aa17a2012c00d000e108400283eb003a0af401f800b0e7600b41b2800f28ee325cb8d82f1090e050c01081d5014602743f08a930f264aac1648054803f0014009800d05e2002ca3b801d000e108415e803f005a1cec0108063003e0064099801703c206840ee854f25de0f5406b401f800a004c00683eb001e002ca3b801d192e0bc401f84870e76050c0108707000e084c19187e125062a4c0598269085e01d200ec00b0e7600340a1800507d600fc010825b28ee001c210800f04ce00443678fa1038a1ddc33786352bce02ec06b84270c6653d4bdc938525ca018c05081e08027002c00987510f16001a009c00b28ee001c00280210dde004c0368551090e0484383878b011e00740eb83b329722a4c0d48de0803b1cec5c194b903ca2db2009c121009a002c3839477000e1a24007976d0f162bac58c80e507062e02005c2df000f001c0d7800506f60dd402b4007800a001c00582d100ad002e00386db000a0fdc0ab801b2e6a01b402687070d122c8c005801d00f2004a00ec01d19ea119c695401d8a6a342c5974013800a001cb9a806d009a1c1c005819f16461a24010800d00264b04a5c8b24802721744408b2d2a722c82005d4771655001e026873b28ee00840078267000e048420d976d003a36e4005801f07f6009436787770496019c0098cb9181e4d84408882727a60a242a0817707660872009c0072eda00740059477009a003c6dc81210d12004c3d58b1080270134a3b800708365db400e800b003e0094367824b099e1cec3bb841d001e1c1c7fe8c05079252e4009402587f6003c6dc81210d120094a738885103603ec5708689001e36e4a7388851036220c42f81210e0e0d4c3858ab70331009665c8c0f177e34cc19a880126c1007e3ea8006803b1424002400b80422cb2003d477009a003c1338707000a1a24010800d003a00fc1f5837500220bc43378db91646121c0df8007004a2cb2003cdb90e0e0e64aaa870516550016002800f005233ea002c027000e003400f810300160014015947716562b1c4fe8139164100ae00581ae805300e40138007001a007c0818005009a51dc383802b13f22b0c583802915f900ae3448c530c3e036c4124027800e003400f81030016001402686890042003c037947716a62b5c5848b8b165a2bbc38384710736218a00fc00b0042138c01c873b0eee1c1c0029477001e099c003800d003e10640058021004e0e641cf808d0b9a5554a7d881d281a08c437d97b90db2011424380810f1636e41034027807251dc002800f0016115c01c873b0eee1c1c0029477001e099c010800704b6003400f84170832009c23694d1043214b46ee8e4b29f6) (q (ReplayFast.packedGroup 3 0x1e1c00d8003004e00d458c802b00222d7c39d959d0b62282408e800102363a0cb11881910be15642998b6d004207445a740018036004450480030056009c01a8b19066a2d7cad680052b3a16c4000892716da22ac00486ab000e0392004c01b005600241fd8027006a2c645af801114120474ace85b1124e2db4299855910ae209c9e982892db2000e0058b85004e2d7c015800d023a000c00d8027024200ac01a8b19066a2d7cad686892b3a16c4582892716da14cc2ac800f0e72215c5c19657092a18845c0400f8e6e1b8c31180ad0cd900360088a088007006c00983ef004e00d458c802b16be1cecace85b1023a) (ReplayFast.packedGroup 0 0xa021c3c387891652006c1dd8005010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37685 : (runProg 6 (evenMask 217) (s37685,get4 s37685 0) p37685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h84 h100 h104 h112 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s37685 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z6997,(R u1 Z4 1)⟩,⟨(R u71 Z736 71),(R (R Z4910 u20 20) u84 84),Z7751,(R u71 Z736 71)⟩,⟨Z1580,Z5338,Z1580,Z1580⟩,⟨Z2401,Z5835,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,Z7205,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),Z5007,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1756,(R Z5452 u100 100),Z1756,Z1756⟩,⟨(R Z2662 u119 119),(R (R Z6274 u40 40) u104 104),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4156 u20 20) u84 84),Z7440,(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R (R Z5093 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5608,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6718,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4464,(R (R Z7607 u40 40) u104 104),(R u76 Z588 76)⟩,⟨Z1375,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1375,Z1375⟩,⟨Z2210,(R (R Z5691 u100 100) u112 112),Z2210,Z2210⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z6876 u40 40) u104 104),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R (R Z7048 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z783 u12 12),Z4935,Z7778,(R Z783 u12 12)⟩,⟨Z1606,(R Z5357 u100 100),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z5954,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,Z3833,Z7255,Z289⟩,⟨Z1056,(R Z5029 u112 112),Z1056,Z1056⟩,⟨Z1790,(R Z5489 u112 112),Z1790,Z1790⟩,⟨Z2694,Z6406,Z2694,Z2694⟩⟩,⟨⟨(R Z461 u12 12),Z4196,(R (R (R Z7482 u40 40) u104 104) u119 119),(R Z461 u12 12)⟩,⟨Z1223,(R (R Z5116 u20 20) u84 84),Z1223,Z1223⟩,⟨(R u7 Z1993 7),Z5628,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R (R Z6759 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,Z4539,Z7641,Z628⟩,⟨Z1407,Z5204,Z1407,Z1407⟩,⟨Z2234,Z5717,Z2234,Z2234⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7075,(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R Z4959 u112 112),(R (R Z7823 u40 40) u104 104),(R u65 Z847 65)⟩,⟨Z1649,Z5395,Z1649,Z1649⟩,⟨(R (R Z2582 u54 54) u58 58),Z6046,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4051 u20 20) u84 84),Z7295,(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5054,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1828,(R Z5522 u100 100),Z1828,Z1828⟩,⟨Z2755,Z6534,Z2755,Z2755⟩⟩,⟨⟨Z484,Z4283,Z7520,Z484⟩,⟨(R u121 Z1271 121),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z5648,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),(R (R Z6801 u40 40) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,Z4591,(R (R Z7680 u40 40) u104 104),Z663⟩,⟨Z1461,Z5242,Z1461,Z1461⟩,⟨Z2254,Z5759,Z2254,Z2254⟩,⟨Z3417,Z6938,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R (R Z7147 u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z4985,Z909,Z909⟩,⟨(R u65 Z1701 65),Z5428,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R (R Z6150 u40 40) u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4124 u20 20) u84 84),(R (R Z7372 u40 40) u104 104),(R u7 Z335 7)⟩,⟨Z1123,(R (R Z5075 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1903,(R Z5590 u100 100),Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z6638,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z545,(R Z4396 u112 112),(R (R Z7557 u40 40) u104 104),Z545⟩,⟨Z1328,(R (R Z5151 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2166,(R Z5669 u100 100),Z2166,Z2166⟩,⟨(R Z3120 u128 128),Z6832,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z699,(R Z4664 u112 112),(R (R Z7718 u40 40) u104 104),Z699⟩,⟨(R Z1498 u125 125),Z5273,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2330,(R Z5796 u112 112),Z2330,Z2330⟩,⟨Z3469,Z6972,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R (R Z7011 u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R (R (R Z4914 u20 20) u84 84) u112 112),Z7757,(R u71 Z745 71)⟩,⟨Z1584,Z5343,Z1584,Z1584⟩,⟨(R u127 Z2439 127),(R Z5841 u112 112),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z262,Z3789,Z7223,Z262⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨(R Z1760 u100 100),Z5462,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2666,Z6310,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4167 u20 20) u84 84),Z7449,(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R Z5097 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1960,Z5612,Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6723,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4486 u100 100) u112 112),(R (R Z7613 u40 40) u104 104),(R u76 Z592 76)⟩,⟨Z1384,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1384,Z1384⟩,⟨Z2217,(R Z5696 u100 100),Z2217,Z2217⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6889,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7056,(R u65 Z32 65)⟩,⟨(R u76 Z795 76),Z4942,(R (R Z7798 u40 40) u104 104),(R u76 Z795 76)⟩,⟨(R u64 Z1616 64),(R Z5361 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2541 121),Z5974,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,Z3840,(R (R Z7267 u40 40) u104 104),Z293⟩,⟨Z1070,(R Z5036 u112 112),Z1070,Z1070⟩,⟨Z1805,Z5494,Z1805,Z1805⟩,⟨(R Z2714 u84 84),(R (R Z6430 u40 40) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4228 u112 112),Z7491,(R u76 Z467 76)⟩,⟨(R Z1230 u84 84),(R (R (R Z5120 u20 20) u84 84) u112 112),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5633 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6765,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z635,Z4554,(R Z7659 u119 119),Z635⟩,⟨Z1421,Z5213,Z1421,Z1421⟩,⟨Z2238,Z5730,Z2238,Z2238⟩,⟨Z3372,Z6922,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3661,(R (R Z7102 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z4964,(R Z7829 u119 119),(R u65 Z854 65)⟩,⟨(R Z1657 u128 128),(R Z5400 u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2590,(R (R Z6082 u40 40) u104 104),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z321 71),Z4065,Z7300,(R u71 Z321 71)⟩,⟨Z1105,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1105,Z1105⟩,⟨Z1838,(R Z5526 u100 100),Z1838,Z1838⟩,⟨(R (R Z2769 u119 119) u125 125),Z6554,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z509,Z4306,(R (R Z7526 u40 40) u104 104),Z509⟩,⟨(R u121 Z1279 121),(R (R Z5138 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z5655 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z6808,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z679,(R Z4596 u112 112),(R (R Z7692 u40 40) u104 104),Z679⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5248 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u76 Z2272 76),(R Z5769 u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3427,Z6944,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R (R Z7163 u40 40) u104 104),Z141⟩,⟨(R Z913 u84 84),Z4989,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨Z2630,Z6178,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4132 u20 20) u84 84),Z7379,(R u7 Z340 7)⟩,⟨Z1127,(R (R Z5080 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1911,(R Z5594 u100 100),Z1911,Z1911⟩,⟨Z2848,(R (R Z6674 u40 40) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z576 76),Z4415,(R Z7563 u119 119),(R u76 Z576 76)⟩,⟨Z1338,(R (R Z5155 u20 20) u84 84),Z1338,Z1338⟩,⟨Z2177,(R Z5676 u100 100),Z2177,Z2177⟩,⟨(R u126 Z3205 126),(R (R Z6843 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z703,Z4679,Z7728,Z703⟩,⟨(R u126 Z1535 126),(R Z5285 u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),(R Z5800 u112 112),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3489,(R (R Z6977 u40 40) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,Z7018,(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R (R Z4918 u20 20) u84 84),(R (R (R Z7762 u40 40) u104 104) u119 119),(R u71 Z751 71)⟩,⟨(R u127 Z1589 127),Z5348,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2446 127),(R Z5847 u112 112),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z267,Z3806,(R Z7237 u119 119),Z267⟩,⟨Z1038,Z5017,Z1038,Z1038⟩,⟨(R Z1764 u100 100),Z5469,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2671,Z6334,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4172 u20 20) u84 84),(R (R Z7463 u40 40) u104 104),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5102 u20 20) u84 84),Z1182,Z1182⟩,⟨(R Z1972 u104 104),Z5617,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),Z6732,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4503 u100 100),(R (R Z7625 u40 40) u104 104),(R u76 Z596 76)⟩,⟨Z1390,(R (R Z5183 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2223,(R Z5702 u100 100),Z2223,Z2223⟩,⟨Z3319,(R (R Z6896 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7061,(R u1 Z36 1)⟩,⟨(R Z808 u112 112),Z4946,(R (R Z7808 u40 40) u104 104),(R Z808 u112 112)⟩,⟨Z1633,Z5373,Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z5990,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z3859,(R (R Z7278 u40 40) u104 104),Z297⟩,⟨Z1075,(R Z5040 u112 112),Z1075,Z1075⟩,⟨(R Z1815 u100 100),Z5506,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6462,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z476,Z4247,Z7502,Z476⟩,⟨Z1235,(R (R Z5124 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2083,Z5638,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6775,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z647,(R Z4562 u112 112),Z7663,Z647⟩,⟨Z1427,Z5232,Z1427,Z1427⟩,⟨Z2242,(R Z5735 u112 112),Z2242,Z2242⟩,⟨Z3378,Z6926,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,Z7121,(R u65 Z68 65)⟩,⟨Z882,(R Z4972 u112 112),(R (R Z7843 u40 40) u104 104),Z882⟩,⟨(R u1 Z1666 1),Z5406,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,Z6110,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z326 71),Z4084,(R Z7319 u119 119),(R u71 Z326 71)⟩,⟨Z1109,(R (R Z5065 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1873,Z5542,Z1873,Z1873⟩,⟨(R u126 Z2803 126),Z6586,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4332,Z7540,(R Z518 u12 12)⟩,⟨Z1302,(R (R Z5142 u20 20) u84 84),Z1302,Z1302⟩,⟨Z2136,(R Z5660 u100 100),Z2136,Z2136⟩,⟨(R u64 Z3088 64),(R Z6817 u119 119),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z684,(R Z4624 u112 112),Z7701,Z684⟩,⟨Z1481,(R Z5261 u112 112),Z1481,Z1481⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨Z3443,Z6952,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3739,(R Z7169 u119 119),(R (R Z166 u12 12) u20 20)⟩,⟨Z917,(R Z4998 u100 100),Z917,Z917⟩,⟨Z1724,Z5440,Z1724,Z1724⟩,⟨Z2642,Z6198,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4140 u20 20) u84 84),(R (R Z7390 u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5084 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1921,Z5599,Z1921,Z1921⟩,⟨Z2885,Z6694,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z580 76),Z4432,Z7591,(R u76 Z580 76)⟩,⟨Z1346,(R (R Z5162 u20 20) u84 84),Z1346,Z1346⟩,⟨Z2186,(R Z5681 u100 100),Z2186,Z2186⟩,⟨(R u126 Z3209 126),(R (R Z6851 u40 40) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4715,Z7737,(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),(R Z5296 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2347 u125 125),Z5814,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z6983,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R (R Z7028 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z773,Z4924,(R Z7768 u119 119),Z773⟩,⟨(R u127 Z1595 127),(R Z5353 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u64 Z2464 64),Z5858,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z285,Z3821,(R Z7247 u119 119),Z285⟩,⟨Z1050,(R Z5022 u112 112),Z1050,Z1050⟩,⟨Z1773,Z5479,Z1773,Z1773⟩,⟨Z2678,Z6370,Z2678,Z2678⟩⟩,⟨⟨Z446,(R (R Z4182 u20 20) u84 84),(R (R Z7474 u40 40) u104 104),Z446⟩,⟨Z1210,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1210,Z1210⟩,⟨(R Z1976 u104 104),Z5623,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2956 121),Z6750,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,Z4523,Z7634,Z609⟩,⟨Z1394,(R (R Z5188 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2228,(R Z5710 u112 112),Z2228,Z2228⟩,⟨Z3326,Z6909,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7070,(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z4954 u100 100),(R Z7817 u119 119),(R u1 Z823 1)⟩,⟨Z1638,Z5384,Z1638,Z1638⟩,⟨Z2560,Z6014,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R (R (R Z7286 u40 40) u104 104) u119 119),(R u7 Z306 7)⟩,⟨Z1082,Z5047,Z1082,Z1082⟩,⟨Z1821,Z5515,Z1821,Z1821⟩,⟨(R (R Z2740 u54 54) u61 61),Z6502,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4267 u100 100),Z7510,(R u76 Z480 76)⟩,⟨(R u57 Z1250 57),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2100 57),Z5643,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),Z6795,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,Z4580,(R Z7672 u119 119),Z652⟩,⟨(R u76 Z1436 76),Z5238,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2247,Z5748,Z2247,Z2247⟩,⟨Z3386,Z6933,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R Z7127 u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z4979 u100 100),(R (R (R Z7847 u40 40) u104 104) u119 119),Z897⟩,⟨(R u65 Z1694 65),Z5418,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6130,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z331 71),(R Z4096 u112 112),(R (R Z7357 u40 40) u104 104),(R u71 Z331 71)⟩,⟨Z1116,(R (R Z5069 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1894,(R Z5570 u112 112),Z1894,Z1894⟩,⟨(R u126 Z2812 126),Z6618,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4375 u100 100),Z7548,(R u76 Z525 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5146 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5665 u100 100) u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3105,(R (R Z6824 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z691,(R Z4652 u112 112),Z7710,Z691⟩,⟨Z1490,Z5269,Z1490,Z1490⟩,⟨(R (R Z2319 u46 46) u61 61),Z5784,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,(R Z6958 u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3763,Z7185,(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z5003,Z943,Z943⟩,⟨Z1743,(R (R Z5447 u100 100) u112 112),Z1743,Z1743⟩,⟨Z2655,Z6234,Z2655,Z2655⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4148 u20 20) u84 84),(R Z7433 u119 119),(R Z386 u104 104)⟩,⟨(R u7 Z1143 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z5603,Z1931,Z1931⟩,⟨(R (R Z2926 u119 119) u128 128),Z6714,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),Z4448,(R Z7596 u119 119),(R u76 Z584 76)⟩,⟨Z1363,(R (R Z5167 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2194,(R (R Z5687 u100 100) u112 112),Z2194,Z2194⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R Z6862 u119 119),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4906 u20 20) u84 84),Z7746,(R u7 Z719 7)⟩,⟨Z1547,(R Z5320 u112 112),Z1547,Z1547⟩,⟨(R u126 Z2391 126),(R Z5821 u112 112),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z6990,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z6999,(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R (R Z4911 u20 20) u84 84),Z7752,(R u71 Z739 71)⟩,⟨Z1581,(R Z5340 u100 100),Z1581,Z1581⟩,⟨Z2402,(R Z5838 u112 112),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3782,Z7206,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),Z5008,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1757,Z5454,Z1757,Z1757⟩,⟨Z2663,Z6278,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4162 u20 20) u84 84) u112 112),Z7442,(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z5094 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,Z5609,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z6719,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4476 u100 100),Z7608,(R u76 Z589 76)⟩,⟨Z1378,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1378,Z1378⟩,⟨Z2212,(R Z5693 u100 100),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R (R Z6877 u40 40) u104 104) u119 119),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,Z7053,(R u65 Z29 65)⟩,⟨(R u76 Z785 76),Z4939,Z7783,(R u76 Z785 76)⟩,⟨Z1611,(R Z5358 u100 100),Z1611,Z1611⟩,⟨(R u57 Z2518 57),Z5958,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,Z3835,(R (R Z7260 u40 40) u104 104),Z290⟩,⟨Z1058,Z5031,Z1058,Z1058⟩,⟨Z1791,(R Z5490 u112 112),Z1791,Z1791⟩,⟨Z2697,Z6410,Z2697,Z2697⟩⟩,⟨⟨(R Z462 u12 12),Z4211,Z7484,(R Z462 u12 12)⟩,⟨Z1224,(R (R Z5117 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u7 Z1995 7),Z5629,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6760,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z629,Z4543,(R (R Z7647 u40 40) u104 104),Z629⟩,⟨(R (R Z1415 u12 12) u20 20),Z5205,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2235,(R Z5718 u112 112),Z2235,Z2235⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R (R Z7077 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z4961,(R (R Z7824 u40 40) u104 104),(R u65 Z849 65)⟩,⟨(R Z1654 u128 128),(R Z5397 u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6050,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4052 u20 20) u84 84),Z7297,(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5058 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1832,(R Z5523 u100 100),Z1832,Z1832⟩,⟨Z2764,Z6538,Z2764,Z2764⟩⟩,⟨⟨Z485,(R Z4288 u112 112),Z7522,Z485⟩,⟨(R u121 Z1274 121),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z5650,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6802,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4592,(R (R (R Z7681 u40 40) u104 104) u119 119),(R (R Z675 u30 30) u46 46)⟩,⟨Z1464,Z5243,Z1464,Z1464⟩,⟨Z2256,(R Z5761 u112 112),Z2256,Z2256⟩,⟨Z3422,Z6939,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R (R Z7153 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,Z4986,Z910,Z910⟩,⟨(R u65 Z1703 65),Z5429,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6154,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4127 u20 20) u84 84),Z7373,(R u7 Z336 7)⟩,⟨Z1124,(R (R (R Z5076 u20 20) u84 84) u100 100),Z1124,Z1124⟩,⟨Z1905,(R (R Z5591 u100 100) u112 112),Z1905,Z1905⟩,⟨Z2826,Z6646,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z573 76),Z4399,(R (R Z7559 u40 40) u104 104),(R u76 Z573 76)⟩,⟨Z1331,(R (R Z5152 u20 20) u84 84),Z1331,Z1331⟩,⟨Z2169,(R Z5670 u100 100),Z2169,Z2169⟩,⟨Z3121,(R (R Z6834 u40 40) u104 104),Z3121,Z3121⟩⟩,⟨⟨Z700,(R Z4666 u112 112),(R (R Z7723 u40 40) u104 104),Z700⟩,⟨(R Z1499 u125 125),Z5275,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,(R Z5797 u112 112),Z2332,Z2332⟩,⟨Z3470,Z6974,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,Z7012,(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R (R Z4915 u20 20) u84 84),(R (R Z7759 u40 40) u104 104),(R u71 Z746 71)⟩,⟨Z1585,Z5344,Z1585,Z1585⟩,⟨(R u127 Z2441 127),(R Z5843 u112 112),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z263,Z3801,Z7225,Z263⟩,⟨Z1025,(R Z5014 u112 112),Z1025,Z1025⟩,⟨(R Z1761 u100 100),Z5464,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2667,Z6314,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4168 u20 20) u84 84),Z7451,(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R Z5098 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1968,Z5613,Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4487 u100 100) u112 112),Z7621,(R u76 Z593 76)⟩,⟨Z1386,(R (R Z5178 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2219,(R Z5698 u100 100),Z2219,Z2219⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6891,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,Z7058,(R u65 Z33 65)⟩,⟨(R u76 Z796 76),Z4943,Z7801,(R u76 Z796 76)⟩,⟨Z1623,(R Z5366 u112 112),Z1623,Z1623⟩,⟨(R u121 Z2542 121),Z5978,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3841,Z7268,Z294⟩,⟨Z1072,(R Z5037 u112 112),Z1072,Z1072⟩,⟨Z1808,Z5497,Z1808,Z1808⟩,⟨(R (R Z2715 u84 84) u100 100),Z6434,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z469 76),Z4239,Z7492,(R u76 Z469 76)⟩,⟨(R Z1231 u84 84),(R (R Z5121 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5634 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6767,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z641,Z4555,Z7660,Z641⟩,⟨(R u76 Z1423 76),(R Z5215 u112 112),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2239,(R Z5732 u112 112),Z2239,Z2239⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,Z7107,(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z4966,(R (R Z7835 u40 40) u104 104),(R u65 Z856 65)⟩,⟨(R Z1658 u128 128),(R Z5401 u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2592,Z6086,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z322 71),Z4069,Z7301,(R u71 Z322 71)⟩,⟨Z1106,(R (R Z5062 u20 20) u84 84),Z1106,Z1106⟩,⟨(R Z1839 u40 40),(R Z5527 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2770 u125 125),Z6558,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z4307,Z7529,(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5139 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R (R Z5656 u100 100) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6812,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,Z4614,Z7693,Z680⟩,⟨Z1474,(R (R Z5251 u100 100) u112 112),Z1474,Z1474⟩,⟨(R u76 Z2278 76),(R Z5770 u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3428,Z6946,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3733,(R (R Z7164 u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z914 u84 84),(R Z4993 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1713,Z5435,Z1713,Z1713⟩,⟨Z2632,Z6182,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4136 u20 20) u84 84),(R (R Z7383 u40 40) u104 104),(R u7 Z342 7)⟩,⟨Z1128,(R (R (R Z5081 u20 20) u84 84) u112 112),Z1128,Z1128⟩,⟨Z1914,(R Z5595 u100 100),Z1914,Z1914⟩,⟨(R Z2849 u63 63),(R (R Z6678 u40 40) u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z577 76),Z4416,Z7568,(R u76 Z577 76)⟩,⟨Z1339,(R (R Z5157 u20 20) u84 84),Z1339,Z1339⟩,⟨Z2180,(R Z5677 u100 100),Z2180,Z2180⟩,⟨(R u126 Z3206 126),Z6844,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z704,Z4683,(R Z7729 u119 119),Z704⟩,⟨(R u126 Z1536 126),Z5290,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u125 125),Z5805,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3493,Z6978,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7021 u119 119),(R u65 Z20 65)⟩,⟨Z758,(R (R Z4919 u20 20) u84 84),Z7764,Z758⟩,⟨Z1591,Z5349,Z1591,Z1591⟩,⟨(R Z2449 u112 112),(R Z5848 u112 112),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z268,Z3808,Z7241,Z268⟩,⟨Z1041,Z5018,Z1041,Z1041⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨Z2672,Z6342,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4176 u20 20) u84 84),(R (R Z7469 u40 40) u104 104),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1973 u104 104),(R Z5618 u112 112),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),Z6733,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4508 u100 100),(R (R (R Z7626 u40 40) u104 104) u119 119),(R u76 Z597 76)⟩,⟨Z1391,(R (R Z5184 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2224,(R Z5703 u100 100),Z2224,Z2224⟩,⟨Z3321,Z6897,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,(R (R Z7063 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z811,Z4948,(R (R Z7810 u40 40) u104 104),Z811⟩,⟨Z1634,(R Z5375 u112 112),Z1634,Z1634⟩,⟨(R u121 Z2550 121),Z5994,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z298,Z3861,(R (R Z7283 u40 40) u104 104),Z298⟩,⟨Z1076,Z5043,Z1076,Z1076⟩,⟨(R Z1816 u100 100),(R Z5509 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2719,(R (R Z6474 u40 40) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u76 Z477 76),Z4248,Z7505,(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R (R Z5125 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),Z5639,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6783,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z649,(R Z4564 u112 112),Z7665,Z649⟩,⟨(R u76 Z1430 76),(R Z5235 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2243,(R Z5736 u112 112),Z2243,Z2243⟩,⟨Z3382,(R (R Z6927 u40 40) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R (R Z7123 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),Z4973,(R (R Z7844 u40 40) u104 104),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),Z5408,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,Z6114,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z327 71),Z4086,Z7328,(R u71 Z327 71)⟩,⟨Z1113,(R (R (R Z5066 u20 20) u84 84) u112 112),Z1113,Z1113⟩,⟨Z1876,(R Z5544 u112 112),Z1876,Z1876⟩,⟨(R u126 Z2806 126),Z6602,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4340,(R (R Z7541 u40 40) u104 104),(R u76 Z520 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5143 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2138,(R Z5661 u100 100),Z2138,Z2138⟩,⟨(R u64 Z3089 64),Z6818,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z685,Z4627,Z7705,Z685⟩,⟨Z1484,Z5264,Z1484,Z1484⟩,⟨Z2310,Z5777,Z2310,Z2310⟩,⟨Z3445,(R (R Z6954 u40 40) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3741,Z7175,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z938 u20 20),(R Z4999 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1726,Z5441,Z1726,Z1726⟩,⟨Z2643,Z6202,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7393,(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5085 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1922,Z5600,Z1922,Z1922⟩,⟨(R u64 Z2887 64),(R Z6698 u119 119),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4440,(R (R Z7592 u40 40) u104 104),(R u76 Z581 76)⟩,⟨Z1347,(R (R Z5163 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2187,(R Z5682 u100 100),Z2187,Z2187⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6852,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4716,Z7739,(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z5301,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2380 126),(R Z5817 u112 112),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6985,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R (R Z7029 u40 40) u104 104),(R u65 Z25 65)⟩,⟨Z774,Z4927,(R (R Z7771 u40 40) u104 104),Z774⟩,⟨(R u127 Z1597 127),(R Z5354 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u64 Z2473 64),Z5860,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z286,Z3823,Z7250,Z286⟩,⟨Z1051,Z5025,Z1051,Z1051⟩,⟨Z1787,(R Z5481 u112 112),Z1787,Z1787⟩,⟨Z2680,(R (R Z6382 u40 40) u104 104),Z2680,Z2680⟩⟩,⟨⟨Z457,(R (R Z4183 u20 20) u84 84),(R (R Z7479 u40 40) u104 104),Z457⟩,⟨Z1212,(R (R Z5112 u20 20) u84 84),Z1212,Z1212⟩,⟨Z1977,(R Z5625 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6752,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z620,(R Z4527 u112 112),Z7636,Z620⟩,⟨Z1395,(R (R Z5190 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2230,Z5713,Z2230,Z2230⟩,⟨Z3339,Z6910,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7072,(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4955,(R (R Z7818 u40 40) u104 104),(R u65 Z840 65)⟩,⟨Z1640,Z5387,Z1640,Z1640⟩,⟨Z2563,Z6022,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z312 7),Z3868,Z7288,(R u7 Z312 7)⟩,⟨Z1088,Z5048,Z1088,Z1088⟩,⟨Z1822,Z5518,Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6514 u40 40) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z481 76),Z4275,Z7515,(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2102 57),Z5644,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6798,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z653,Z4582,(R (R Z7673 u40 40) u104 104),Z653⟩,⟨(R u76 Z1439 76),Z5239,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2248,Z5750,Z2248,Z2248⟩,⟨Z3412,Z6934,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R (R Z7132 u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z4980,(R (R (R Z7848 u40 40) u104 104) u119 119),Z899⟩,⟨(R u65 Z1695 65),(R Z5419 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,Z6134,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z332 71),Z4115,Z7358,(R u71 Z332 71)⟩,⟨Z1118,(R (R Z5070 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1899,(R Z5587 u100 100),Z1899,Z1899⟩,⟨(R u126 Z2813 126),Z6622,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4383,Z7550,(R u76 Z526 76)⟩,⟨Z1316,(R (R Z5148 u20 20) u84 84),Z1316,Z1316⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5666 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3117,Z6825,Z3117,Z3117⟩⟩,⟨⟨Z692,(R Z4659 u112 112),(R (R Z7713 u40 40) u104 104),Z692⟩,⟨(R Z1495 u125 125),(R Z5270 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5786,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z6963,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3775,Z7189,(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z5004,Z958,Z958⟩,⟨Z1744,(R Z5448 u100 100),Z1744,Z1744⟩,⟨Z2659,Z6246,Z2659,Z2659⟩⟩,⟨⟨Z387,(R (R Z4151 u20 20) u84 84),Z7435,Z387⟩,⟨(R u7 Z1145 7),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5604,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),Z6715,(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),Z4456,Z7598,(R u76 Z585 76)⟩,⟨Z1364,(R (R Z5168 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2196,(R (R Z5688 u100 100) u112 112),Z2196,Z2196⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z6864 u40 40) u104 104),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4907 u20 20) u84 84),Z7748,(R u7 Z722 7)⟩,⟨Z1553,Z5325,Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z5826,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z6991 u119 119),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7009,(R u1 Z6 1)⟩,⟨(R u71 Z740 71),(R (R Z4912 u20 20) u84 84),(R Z7753 u119 119),(R u71 Z740 71)⟩,⟨Z1582,Z5341,Z1582,Z1582⟩,⟨(R Z2426 u63 63),(R Z5839 u112 112),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,(R (R Z7210 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),Z5010,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1758,(R Z5457 u112 112),Z1758,Z1758⟩,⟨(R Z2664 u119 119),Z6294,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4163 u20 20) u84 84) u112 112),(R Z7443 u119 119),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z5610 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6720,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4480 u100 100),Z7610,(R u76 Z590 76)⟩,⟨Z1379,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1379,Z1379⟩,⟨Z2213,(R Z5694 u100 100),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6879,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7054,(R u65 Z30 65)⟩,⟨Z787,(R Z4940 u100 100),(R (R (R Z7790 u40 40) u104 104) u119 119),Z787⟩,⟨Z1612,(R Z5359 u100 100),Z1612,Z1612⟩,⟨(R u121 Z2535 121),Z5962,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,Z3837,Z7261,Z291⟩,⟨Z1064,Z5032,Z1064,Z1064⟩,⟨Z1802,(R Z5491 u112 112),Z1802,Z1802⟩,⟨Z2703,Z6414,Z2703,Z2703⟩⟩,⟨⟨(R Z464 u12 12),Z4220,(R Z7485 u119 119),(R Z464 u12 12)⟩,⟨Z1228,(R (R Z5118 u20 20) u84 84),Z1228,Z1228⟩,⟨(R u7 Z1996 7),Z5630,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6763 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z631,Z4547,Z7648,Z631⟩,⟨(R Z1417 u12 12),Z5206,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2236,(R Z5725 u112 112),Z2236,Z2236⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,Z7078,(R u65 Z62 65)⟩,⟨(R u65 Z851 65),Z4962,(R (R Z7825 u40 40) u104 104),(R u65 Z851 65)⟩,⟨(R Z1655 u128 128),(R Z5398 u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6058,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z4061,Z7298,(R u71 Z319 71)⟩,⟨Z1103,(R (R Z5059 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1833,(R Z5524 u100 100),Z1833,Z1833⟩,⟨(R (R Z2766 u119 119) u125 125),Z6542,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z491,Z4291,Z7524,Z491⟩,⟨(R u121 Z1276 121),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),(R Z5653 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6805 u119 119),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4594 u112 112),Z7683,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5244,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2259,Z5766,Z2259,Z2259⟩,⟨Z3424,(R (R Z6941 u40 40) u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,Z7154,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z911 u84 84),Z4987,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6170,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4128 u20 20) u84 84),Z7375,(R u7 Z337 7)⟩,⟨Z1125,(R (R Z5078 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1908,(R Z5592 u100 100),Z1908,Z1908⟩,⟨Z2829,(R (R Z6654 u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u76 Z574 76),Z4408,(R (R (R Z7560 u40 40) u104 104) u119 119),(R u76 Z574 76)⟩,⟨Z1336,(R (R Z5153 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2171,(R (R Z5673 u100 100) u112 112),Z2171,Z2171⟩,⟨(R Z3123 u128 128),Z6835,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z701,(R Z4667 u112 112),(R (R Z7725 u40 40) u104 104),Z701⟩,⟨(R u126 Z1530 126),(R Z5278 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,(R Z5798 u112 112),Z2334,Z2334⟩,⟨Z3471,Z6975,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R Z7015 u119 119),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R (R Z4916 u20 20) u84 84),(R (R Z7760 u40 40) u104 104),(R u71 Z748 71)⟩,⟨(R u127 Z1586 127),(R Z5345 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2443 127),(R Z5844 u112 112),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z265,Z3803,Z7227,Z265⟩,⟨Z1028,Z5015,Z1028,Z1028⟩,⟨(R Z1762 u100 100),Z5465,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,Z6318,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4170 u20 20) u84 84),(R (R Z7456 u40 40) u104 104),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R (R Z5099 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,Z5614,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6726 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4488 u100 100) u112 112),(R Z7622 u119 119),(R u76 Z594 76)⟩,⟨Z1388,(R (R Z5180 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2220,(R Z5699 u100 100),Z2220,Z2220⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7059,(R u65 Z34 65)⟩,⟨Z798,Z4944,(R (R Z7803 u40 40) u104 104),Z798⟩,⟨(R u64 Z1624 64),Z5369,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2544 121),Z5982,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z295,Z3854,(R (R Z7273 u40 40) u104 104),Z295⟩,⟨Z1073,(R Z5038 u112 112),Z1073,Z1073⟩,⟨(R Z1813 u100 100),Z5501,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6442,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z470 76),Z4240,(R (R Z7496 u40 40) u104 104),(R u76 Z470 76)⟩,⟨(R Z1233 u84 84),(R (R Z5122 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5635 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6769,Z3018,Z3018⟩⟩,⟨⟨Z644,Z4556,Z7661,Z644⟩,⟨Z1424,Z5220,Z1424,Z1424⟩,⟨Z2240,(R Z5733 u112 112),Z2240,Z2240⟩,⟨Z3375,Z6924,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R Z7117 u119 119),(R u65 Z66 65)⟩,⟨Z859,Z4969,(R (R (R Z7836 u40 40) u104 104) u119 119),Z859⟩,⟨Z1659,Z5403,Z1659,Z1659⟩,⟨Z2596,Z6102,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z324 71),Z4072,(R (R Z7302 u40 40) u104 104),(R u71 Z324 71)⟩,⟨Z1107,(R (R Z5063 u20 20) u84 84),Z1107,Z1107⟩,⟨(R Z1844 u40 40),(R Z5529 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6562,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4308,(R Z7530 u119 119),(R Z515 u12 12)⟩,⟨Z1282,(R (R Z5140 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z5657 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),(R (R Z6813 u40 40) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z682,Z4615,Z7695,Z682⟩,⟨Z1475,(R Z5255 u100 100),Z1475,Z1475⟩,⟨(R u76 Z2284 76),(R Z5771 u112 112),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3430,Z6947,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3737,(R (R Z7165 u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z915,(R (R Z4995 u100 100) u112 112),Z915,Z915⟩,⟨Z1720,(R Z5436 u112 112),Z1720,Z1720⟩,⟨Z2634,Z6186,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4138 u20 20) u84 84),Z7384,(R u71 Z361 71)⟩,⟨Z1129,(R (R Z5082 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1919,(R Z5596 u100 100),Z1919,Z1919⟩,⟨(R Z2851 u63 63),(R (R Z6682 u40 40) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z578 76),Z4428,(R (R Z7583 u40 40) u104 104),(R u76 Z578 76)⟩,⟨Z1340,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1340,Z1340⟩,⟨Z2183,(R Z5678 u100 100),Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z6846,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z705,Z4687,Z7734,Z705⟩,⟨(R u126 Z1539 126),(R Z5294 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2345 u125 125),Z5809,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R Z7022 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z761,Z4922,(R Z7765 u119 119),Z761⟩,⟨(R u127 Z1592 127),Z5350,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u64 Z2460 64),(R Z5850 u112 112),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z269,Z3809,(R (R Z7243 u40 40) u104 104),Z269⟩,⟨Z1044,Z5019,Z1044,Z1044⟩,⟨Z1767,(R Z5474 u112 112),Z1767,Z1767⟩,⟨Z2674,Z6362,Z2674,Z2674⟩⟩,⟨⟨Z436,(R (R Z4179 u20 20) u84 84),Z7470,Z436⟩,⟨(R Z1205 u20 20),(R (R Z5105 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1974 u104 104),Z5619,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),Z6738,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4516,Z7628,(R u76 Z598 76)⟩,⟨Z1392,(R (R Z5185 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2225,(R Z5705 u100 100),Z2225,Z2225⟩,⟨Z3323,Z6902,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7064,(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4950,(R (R (R Z7811 u40 40) u104 104) u119 119),(R u1 Z814 1)⟩,⟨Z1635,Z5380,Z1635,Z1635⟩,⟨(R u121 Z2551 121),Z5998,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3863,(R (R Z7284 u40 40) u104 104),(R u7 Z304 7)⟩,⟨Z1077,Z5044,Z1077,Z1077⟩,⟨Z1817,Z5511,Z1817,Z1817⟩,⟨Z2735,Z6478,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z478 76),Z4256,(R (R Z7507 u40 40) u104 104),(R u76 Z478 76)⟩,⟨(R u57 Z1242 57),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z5640,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R (R Z6788 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,Z4568,(R (R Z7668 u40 40) u104 104),Z650⟩,⟨(R u76 Z1432 76),Z5236,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2244,Z5741,Z2244,Z2244⟩,⟨Z3384,Z6928,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3679,Z7124,(R u65 Z70 65)⟩,⟨(R Z888 u20 20),Z4976,(R (R (R Z7845 u40 40) u104 104) u119 119),(R Z888 u20 20)⟩,⟨(R u65 Z1689 65),Z5413,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6118,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z329 71),Z4088,Z7329,(R u71 Z329 71)⟩,⟨Z1114,(R (R Z5067 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1879,Z5551,Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R (R Z6610 u40 40) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4344 u112 112),Z7542,(R u76 Z522 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5144 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2151,(R Z5663 u100 100),Z2151,Z2151⟩,⟨(R u64 Z3090 64),Z6821,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z687,Z4644,(R (R Z7707 u40 40) u104 104),Z687⟩,⟨Z1485,Z5266,Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z5779,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,Z6955,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z194,Z3750,(R (R Z7183 u40 40) u104 104),Z194⟩,⟨(R Z940 u20 20),(R Z5000 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1729,(R Z5443 u100 100),Z1729,Z1729⟩,⟨Z2647,(R (R Z6214 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7423,(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5086 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,(R Z5601 u112 112),Z1923,Z1923⟩,⟨Z2917,(R Z6710 u119 119),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z582 76),(R Z4442 u112 112),Z7593,(R u76 Z582 76)⟩,⟨Z1349,(R (R (R Z5165 u20 20) u84 84) u112 112),Z1349,Z1349⟩,⟨Z2188,(R Z5684 u100 100),Z2188,Z2188⟩,⟨(R u127 Z3256 127),Z6857,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4904 u20 20) u84 84),Z7741,(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),Z5305,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2382 126),(R Z5819 u112 112),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R (R Z6987 u40 40) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R (R Z7030 u40 40) u104 104) u119 119),(R u65 Z26 65)⟩,⟨(R Z779 u12 12),(R Z4930 u112 112),Z7774,(R Z779 u12 12)⟩,⟨(R u127 Z1598 127),(R Z5355 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2507,Z5866,Z2507,Z2507⟩⟩,⟨⟨Z287,Z3824,(R (R Z7252 u40 40) u104 104),Z287⟩,⟨Z1053,Z5026,Z1053,Z1053⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨Z2683,Z6386,Z2683,Z2683⟩⟩,⟨⟨Z459,(R (R Z4184 u20 20) u84 84),(R (R Z7480 u40 40) u104 104),Z459⟩,⟨Z1217,(R (R Z5113 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u7 Z1990 7),Z5626,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z4528 u112 112),(R (R Z7638 u40 40) u104 104),Z621⟩,⟨Z1398,Z5195,Z1398,Z1398⟩,⟨Z2232,Z5714,Z2232,Z2232⟩,⟨Z3341,(R (R Z6912 u40 40) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7073,(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4956,Z7821,(R u65 Z843 65)⟩,⟨Z1643,Z5388,Z1643,Z1643⟩,⟨Z2576,Z6038,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z3875,Z7293,(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5051,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1826,Z5519,Z1826,Z1826⟩,⟨(R (R Z2743 u54 54) u61 61),Z6526,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z482 76),Z4278,(R (R Z7517 u40 40) u104 104),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z5645,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z6799,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z4583,Z7674,Z654⟩,⟨(R Z1442 u84 84),(R Z5240 u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2250,(R Z5754 u112 112),Z2250,Z2250⟩,⟨Z3413,Z6936,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,Z7133,(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z4981,Z907,Z907⟩,⟨(R u65 Z1698 65),Z5420,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6138,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z333 71),Z4116,Z7359,(R u71 Z333 71)⟩,⟨Z1119,(R (R Z5071 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1900,(R Z5588 u100 100),Z1900,Z1900⟩,⟨(R u126 Z2815 126),(R Z6626 u119 119),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4387,(R (R Z7552 u40 40) u104 104),(R u76 Z529 76)⟩,⟨Z1319,(R (R Z5149 u20 20) u84 84),Z1319,Z1319⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5667 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3118 u128 128),(R Z6828 u119 119),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z693,(R Z4660 u112 112),Z7714,Z693⟩,⟨(R Z1496 u125 125),Z5271,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,(R Z5789 u112 112),Z2323,Z2323⟩,⟨Z3456,(R (R Z6966 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3776,(R (R Z7197 u40 40) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z5005 u112 112),Z961,Z961⟩,⟨Z1746,(R Z5449 u100 100),Z1746,Z1746⟩,⟨(R Z2660 u119 119),Z6258,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4152 u20 20) u84 84),Z7437,(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R (R Z5091 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5605,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),Z6716,(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),Z4458,Z7601,(R u76 Z586 76)⟩,⟨Z1369,(R (R Z5169 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2198,(R (R Z5689 u100 100) u112 112),Z2198,Z2198⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R Z6869 u40 40) u104 104),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4908 u20 20) u84 84),(R (R Z7749 u40 40) u104 104),(R u7 Z723 7)⟩,⟨Z1554,Z5327,Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z5830,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z6993,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,Z7010,(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R (R Z4913 u20 20) u84 84),(R (R Z7754 u40 40) u104 104),(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),Z5342,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2438,(R Z5840 u112 112),Z2438,Z2438⟩⟩,⟨⟨Z247,Z3786,(R Z7214 u119 119),Z247⟩,⟨Z969,Z5012,Z969,Z969⟩,⟨(R Z1759 u100 100),Z5458,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2665 u119 119),Z6302,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4164 u20 20) u84 84) u112 112),(R (R Z7448 u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,Z5611,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6721,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4483 u100 100),Z7612,(R u76 Z591 76)⟩,⟨Z1381,(R (R (R Z5175 u20 20) u84 84) u112 112),Z1381,Z1381⟩,⟨Z2216,(R Z5695 u100 100),Z2216,Z2216⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6887,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7055,(R u65 Z31 65)⟩,⟨(R u76 Z790 76),Z4941,Z7792,(R u76 Z790 76)⟩,⟨Z1614,(R Z5360 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z5966,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z292,Z3839,Z7263,Z292⟩,⟨Z1067,Z5034,Z1067,Z1067⟩,⟨Z1803,(R Z5492 u112 112),Z1803,Z1803⟩,⟨(R Z2713 u100 100),Z6418,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4227 u112 112),(R Z7488 u119 119),(R Z466 u12 12)⟩,⟨(R Z1229 u84 84),(R (R Z5119 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5632 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6764,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z632,Z4548,Z7650,Z632⟩,⟨(R (R Z1420 u12 12) u20 20),(R Z5210 u100 100),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2237,Z5727,Z2237,Z2237⟩,⟨Z3357,Z6920,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,Z7080,(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z4963,(R (R (R Z7826 u40 40) u104 104) u119 119),(R u65 Z853 65)⟩,⟨(R Z1656 u128 128),(R Z5399 u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2589,Z6062,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z320 71),Z4064,Z7299,(R u71 Z320 71)⟩,⟨Z1104,(R (R Z5060 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1834,(R (R Z5525 u100 100) u112 112),Z1834,Z1834⟩,⟨(R (R Z2767 u119 119) u125 125),(R (R Z6550 u40 40) u104 104),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z493,Z4305,Z7525,Z493⟩,⟨(R u121 Z1277 121),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z5654 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6806,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4595 u112 112),(R Z7684 u119 119),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5245,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2271,(R Z5768 u112 112),Z2271,Z2271⟩,⟨Z3425,Z6942,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3719,(R Z7157 u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z912 u84 84),Z4988,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1706,Z5433,Z1706,Z1706⟩,⟨Z2623,Z6174,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4130 u20 20) u84 84),(R (R Z7378 u40 40) u104 104),(R u7 Z339 7)⟩,⟨Z1126,(R (R Z5079 u20 20) u84 84),Z1126,Z1126⟩,⟨Z1909,(R Z5593 u100 100),Z1909,Z1909⟩,⟨(R Z2847 u63 63),Z6658,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z575 76),Z4412,Z7562,(R u76 Z575 76)⟩,⟨Z1337,(R (R Z5154 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2173,(R Z5674 u100 100),Z2173,Z2173⟩,⟨(R u126 Z3204 126),Z6841,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z702,(R Z4668 u112 112),(R (R (R Z7726 u40 40) u104 104) u119 119),Z702⟩,⟨(R u126 Z1533 126),Z5283,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,(R Z5799 u112 112),Z2336,Z2336⟩,⟨Z3488,Z6976,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R (R Z7017 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R (R Z4917 u20 20) u84 84),(R (R Z7761 u40 40) u104 104),(R u71 Z749 71)⟩,⟨(R u127 Z1588 127),Z5346,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2444 127),(R Z5845 u112 112),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z266,Z3805,Z7231,Z266⟩,⟨Z1032,Z5016,Z1032,Z1032⟩,⟨Z1763,(R Z5466 u112 112),Z1763,Z1763⟩,⟨Z2669,(R (R Z6330 u40 40) u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4171 u20 20) u84 84),Z7457,(R u65 Z428 65)⟩,⟨(R Z1177 u119 119),(R (R Z5100 u20 20) u84 84),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z1971 u104 104),Z5615,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),Z6727,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4499 u100 100),(R (R Z7623 u40 40) u104 104),(R u76 Z595 76)⟩,⟨Z1389,(R (R Z5181 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2222,(R Z5700 u100 100),Z2222,Z2222⟩,⟨Z3318,Z6894,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7060,Z35⟩,⟨(R u76 Z801 76),(R Z4945 u112 112),Z7806,(R u76 Z801 76)⟩,⟨(R u64 Z1625 64),Z5371,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2547 121),Z5986,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z3858,(R Z7277 u119 119),Z296⟩,⟨Z1074,(R Z5039 u112 112),Z1074,Z1074⟩,⟨(R Z1814 u100 100),Z5504,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6450,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z472,Z4243,(R Z7500 u119 119),Z472⟩,⟨(R Z1234 u84 84),(R (R Z5123 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5636 u112 112),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u57 Z3020 57),(R (R Z6774 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z646,Z4559,(R (R Z7662 u40 40) u104 104),Z646⟩,⟨(R u76 Z1426 76),Z5225,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2241,(R Z5734 u112 112),Z2241,Z2241⟩,⟨Z3376,Z6925,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3674,Z7119,(R u65 Z67 65)⟩,⟨Z864,Z4970,(R Z7842 u119 119),Z864⟩,⟨(R u1 Z1663 1),Z5404,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6106,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z325 71),(R Z4076 u100 100),Z7303,(R u71 Z325 71)⟩,⟨Z1108,(R (R Z5064 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1871,(R Z5530 u100 100),Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R (R Z6582 u40 40) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4320,Z7539,(R Z517 u12 12)⟩,⟨Z1288,(R (R (R Z5141 u20 20) u84 84) u112 112),Z1288,Z1288⟩,⟨Z2131,(R Z5658 u100 100),Z2131,Z2131⟩,⟨Z3071,Z6814,Z3071,Z3071⟩⟩,⟨⟨Z683,(R Z4623 u112 112),(R (R Z7700 u40 40) u104 104),Z683⟩,⟨Z1476,(R Z5256 u100 100),Z1476,Z1476⟩,⟨(R (R Z2289 u100 100) u112 112),(R Z5772 u112 112),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3441,Z6951,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3738,(R (R (R Z7166 u40 40) u104 104) u119 119),(R Z164 u20 20)⟩,⟨(R Z916 u84 84),(R Z4996 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1723,Z5437,Z1723,Z1723⟩,⟨Z2637,Z6194,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4139 u20 20) u84 84),(R (R Z7388 u40 40) u104 104),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5083 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1920,Z5598,Z1920,Z1920⟩,⟨Z2878,(R (R (R Z6686 u40 40) u104 104) u119 119),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z579 76),Z4430,Z7590,(R u76 Z579 76)⟩,⟨Z1341,(R (R Z5161 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2185,(R (R Z5680 u100 100) u112 112),Z2185,Z2185⟩,⟨(R u126 Z3208 126),(R Z6847 u119 119),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4711,(R (R Z7736 u40 40) u104 104),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),(R Z5295 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),Z5812,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3500,(R Z6981 u119 119),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R (R Z7027 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z762,Z4923,Z7766,Z762⟩,⟨(R u127 Z1594 127),(R Z5352 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2461,Z5855,Z2461,Z2461⟩⟩,⟨⟨Z270,Z3818,Z7246,Z270⟩,⟨Z1047,Z5021,Z1047,Z1047⟩,⟨Z1770,Z5476,Z1770,Z1770⟩,⟨Z2677,Z6366,Z2677,Z2677⟩⟩,⟨⟨Z440,(R (R Z4180 u20 20) u84 84),(R Z7473 u119 119),Z440⟩,⟨(R Z1207 u20 20),(R (R Z5107 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1975,Z5622,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R (R Z6743 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4520,Z7633,Z599⟩,⟨Z1393,(R (R Z5187 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2226,Z5709,Z2226,Z2226⟩,⟨Z3324,Z6903,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7068,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4953,Z7815,(R u1 Z817 1)⟩,⟨Z1637,(R Z5383 u112 112),Z1637,Z1637⟩,⟨Z2556,(R (R Z6010 u40 40) u104 104),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z305 7),Z3864,(R (R Z7285 u40 40) u104 104),(R u7 Z305 7)⟩,⟨Z1079,Z5045,Z1079,Z1079⟩,⟨Z1820,(R Z5514 u112 112),Z1820,Z1820⟩,⟨Z2738,(R Z6490 u119 119),Z2738,Z2738⟩⟩,⟨⟨(R u76 Z479 76),Z4264,Z7508,(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5641,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6794,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,Z4576,Z7669,Z651⟩,⟨Z1433,Z5237,Z1433,Z1433⟩,⟨Z2245,Z5745,Z2245,Z2245⟩,⟨Z3385,Z6932,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7126,(R u65 Z71 65)⟩,⟨Z895,Z4977,(R (R Z7846 u40 40) u104 104),Z895⟩,⟨(R u65 Z1692 65),Z5415,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z6122,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z330 71),Z4091,Z7356,(R u71 Z330 71)⟩,⟨Z1115,(R (R Z5068 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1893,(R Z5569 u112 112),Z1893,Z1893⟩,⟨(R u126 Z2809 126),Z6614,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4364,(R (R Z7547 u40 40) u104 104),(R u76 Z523 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5145 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5664 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z6822,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z689,(R Z4651 u112 112),Z7708,Z689⟩,⟨Z1487,Z5268,Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z5781,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,Z6957,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,Z7184,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z5002,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1732,(R Z5444 u100 100),Z1732,Z1732⟩,⟨Z2649,Z6218,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4147 u20 20) u84 84),Z7427,(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R Z5088 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R (R (R Z2925 u104 104) u119 119) u128 128),Z6713,(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R (R Z2925 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4444 u112 112),Z7595,(R u76 Z583 76)⟩,⟨Z1358,(R (R Z5166 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2189,(R Z5685 u100 100),Z2189,Z2189⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R Z6858 u40 40) u104 104),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4905 u20 20) u84 84),(R (R Z7743 u40 40) u104 104),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),Z5308,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),(R Z5820 u112 112),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3517,Z6988,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z7032,(R u65 Z27 65)⟩,⟨(R Z780 u12 12),Z4933,(R (R Z7777 u40 40) u104 104),(R Z780 u12 12)⟩,⟨Z1600,(R (R Z5356 u100 100) u112 112),Z1600,Z1600⟩,⟨(R u57 Z2509 57),Z5869,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3830,Z7253,Z288⟩,⟨Z1054,Z5027,Z1054,Z1054⟩,⟨Z1789,(R Z5488 u112 112),Z1789,Z1789⟩,⟨Z2693,Z6394,Z2693,Z2693⟩⟩,⟨⟨Z460,Z4192,(R (R Z7481 u40 40) u104 104),Z460⟩,⟨Z1222,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1222,Z1222⟩,⟨(R u7 Z1992 7),Z5627,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4531,Z7639,Z625⟩,⟨Z1401,(R Z5201 u112 112),Z1401,Z1401⟩,⟨Z2233,Z5715,Z2233,Z2233⟩,⟨Z3351,Z6915,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7074,(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4957,(R Z7822 u119 119),(R u65 Z845 65)⟩,⟨Z1646,(R Z5390 u112 112),Z1646,Z1646⟩,⟨(R (R Z2581 u54 54) u58 58),Z6042,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3881,Z7294,(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5052,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1827,(R Z5521 u100 100),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6530 u119 119),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z4279,Z7518,Z483⟩,⟨(R u121 Z1270 121),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z5647,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3047 121),Z6800,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z657,Z4584,Z7676,Z657⟩,⟨Z1459,Z5241,Z1459,Z1459⟩,⟨Z2253,Z5758,Z2253,Z2253⟩,⟨Z3415,Z6937,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,Z7135,(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,(R Z4984 u112 112),Z908,Z908⟩,⟨(R u65 Z1700 65),(R Z5424 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,Z6146,Z2612,Z2612⟩⟩,⟨⟨Z334,(R (R Z4123 u20 20) u84 84),Z7366,Z334⟩,⟨Z1121,(R (R Z5073 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1902,(R Z5589 u100 100),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R (R Z6634 u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z535,Z4391,Z7553,Z535⟩,⟨Z1322,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1322,Z1322⟩,⟨Z2164,(R Z5668 u100 100),Z2164,Z2164⟩,⟨(R Z3119 u128 128),Z6831,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z696,(R Z4662 u112 112),(R Z7717 u119 119),Z696⟩,⟨(R Z1497 u125 125),Z5272,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2325,Z5794,Z2325,Z2325⟩,⟨Z3458,Z6971,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3778,Z7202,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),Z5006,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1755,(R Z5451 u100 100),Z1755,Z1755⟩,⟨(R Z2661 u119 119),Z6262,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4154 u20 20) u84 84),Z7438,(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5092 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5606,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6717,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4460,Z7603,(R u76 Z587 76)⟩,⟨Z1372,(R (R Z5170 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2207,(R (R Z5690 u100 100) u112 112),Z2207,Z2207⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R (R Z6874 u40 40) u104 104),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4909 u20 20) u84 84) u100 100),Z7750,(R u71 Z733 71)⟩,⟨(R Z1578 u63 63),(R Z5333 u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2396 u112 112),Z5833,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3527,(R (R Z6996 u40 40) u104 104),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37685 ok37685)
