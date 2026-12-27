import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s39300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 7674674281662374150170) (lf 57349)) (node (lf 12013887651) (lf 94566053527596) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 116556286443604) (lf 1613893) (lf 1613893)) (node (lf 123709958095056) (lf 666607513789169672) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1138699) (lf 94561892663307) (lf 8191183122324250886182) (lf 1138699)) (node (lf 26941055131685) (lf 954862082686779444) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478226456714) (lf 1130512367248523272) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 679987) (lf 8191264170624869285896) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 105562176995392) (lf 999910174259609674) (lf 10403111059)) (node (lf 3691421747) (lf 1053942376416755766) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130511268944838682) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 8781559983183671934988) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 774704902646890524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 963875881829974080) (lf 12953526455) (lf 12953526455)) (node (lf 8120901717) (lf 1130514568956166192) (lf 8120901717) (lf 8120901717)) (node (lf 3260721) (lf 7674737328758622568468) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335429) (lf 3457387) (lf 93464394285088) (lf 1335429)) (node (lf 56628540137507) (lf 954857687056285740) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 117656200872022) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219142) (lf 7453160220494521352200) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95118293082253) (lf 1053936880133685292) (lf 882798991359115306) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 981883682867068980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 1130507969470382092) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007253) (lf 5682272791614206427148) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 116554944118795) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112755220) (lf 6845694010) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1744981) (lf 138002265882656) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 6493947549655459119124) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 918820090991296540) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 105561572819008) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1130511271360757822) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506491) (lf 7453223278585886048278) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 909835981346619424) (lf 2483101701)) (node (lf 12416508041) (lf 94566053888044) (lf 12416508041) (lf 12416508041)) (node (lf 48933703852103) (lf 123153356210272) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941739) (lf 6789140484234552836104) (lf 1941739) (lf 1941739))) (node (node (lf 9961593105864873558022) (lf 98964099989515) (lf 7305766438277950718008) (lf 9961593105864873558022)) (node (lf 11879702699) (lf 100062269489206) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1130507970007253012) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264353848) (lf 855760899175350284) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 963870385950048390) (lf 1053962168901124186) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 1008926169741606970) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1130517866685792292) (lf 52232775720983) (lf 52232775720983)) (node (lf 3375389) (lf 909808493555613716) (lf 3375389) (lf 3375389))) (node (node (lf 2214846491) (lf 8633995046589074866204) (lf 2214846491) (lf 2214846491)) (node (lf 105565935485086) (lf 1008926169741606984) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 1130525565414785092) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 855766398478565398) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221666949) (lf 810733704162213916) (lf 7674674287159932289060) (lf 13221666949)) (node (lf 58827831877675) (lf 954862082686664756) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1130484879457419272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 7674674271766769500168) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 9060532282) (lf 7453367415764194721854) (lf 9731940489)) (node (lf 1369129474381430828) (lf 100064014434358) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8781650092566125297862) (lf 1103489670912180246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523604031) (lf 8781415867995595816972) (lf 8523604031) (lf 8523604031))) (node (node (lf 5972860937) (lf 9329164388) (lf 5972860937) (lf 5972860937)) (node (lf 9076626847213796245654) (lf 1008911876090298432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130534359494672422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 7453250299084138692628) (lf 3260711) (lf 3260711))) (node (node (lf 2214846493) (lf 1053928082765594652) (lf 2214846493) (lf 2214846493)) (node (lf 106115624304816) (lf 1008918475173527628) (lf 106115624304816) (lf 106115624304816)) (node (lf 122610245099679) (lf 1130525566220091472) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375445) (lf 84668301180954) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548869) (lf 3391845) (lf 909811793030365210) (lf 548869)) (node (lf 55528894275619) (lf 8043645201829859950636) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 8634058128869695373398) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7453151213295266594824) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 918828887084204043) (lf 909818390100131878) (lf 614411)) (node (lf 1351106279510458404) (lf 98964100153396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 134699301928968) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 1071931485487562760) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 123151745351687) (lf 14161240211) (lf 14161240211)) (node (lf 3959840803) (lf 918839882200645690) (lf 3959840803) (lf 3959840803)) (node (lf 5839151171) (lf 137999044771866) (lf 5839151171) (lf 5839151171)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251))) (node (node (lf 120407060603027) (lf 6715425576528734748700) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 981890279936835648) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 1130525564072607792) (lf 8120901705) (lf 8120901705)) (node (lf 3424565) (lf 999880487445659668) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3244399) (lf 855785088431357984) (lf 1335431)) (node (lf 10847144912193109417990) (lf 963864886311043116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 1008926171352268890) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 6789095448238279049224) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 94567060717612) (lf 8191264189316566958122) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 98964100382772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1130517865075179532) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 6125012663782550487052) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 116557561659476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 981896874993221690) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522515988) (lf 138003608223776) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293455) (lf 7305604288900155785236) (lf 3293455) (lf 3293455))) (node (node (lf 86322065875085) (lf 864776895194464284) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 112158239719496) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224362949183415074970) (lf 134702925807678) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277119) (lf 747680007421476886) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 111056580591648) (lf 4630618117)) (node (lf 11879620745) (lf 94566456688684) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 123153759010912) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 747672310840082440) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 1053942377691824182) (lf 7305793459875714990136) (lf 1433745)) (node (lf 11745452199) (lf 100064014319670) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 134700107235348) (lf 7449731143) (lf 7449731143)) (node (lf 2056413) (lf 6272631652368769122316) (lf 2056413) (lf 2056413))) (node (node (lf 3825393685) (lf 119856096591962) (lf 3825393685) (lf 3825393685)) (node (lf 101717107957911) (lf 119855223881786) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 1130496976098770982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178785) (lf 6493992585651732906004) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 954848889621086236) (lf 2080595991) (lf 2080595991)) (node (lf 35738356228129) (lf 123153758814280) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825498701911) (lf 1130517868967493702) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293515) (lf 7674737329858134196246) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 7305793448880598712356) (lf 188423)) (node (lf 90068884478223274941366282) (lf 864790089333997620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455107) (lf 134699301470216) (lf 113813212455107) (lf 113813212455107)) (node (lf 1958065) (lf 7453340364479616499720) (lf 1958065) (lf 1958065))) (node (node (lf 14026940553) (lf 9060728890) (lf 7674737351848366751806) (lf 14026940553)) (node (lf 1450159) (lf 963870383869182006) (lf 1450159) (lf 1450159)) (node (lf 1513254010252525640) (lf 1130517865746268182) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1040481) (lf 7674674273965792755724) (lf 1040481) (lf 1040481))) (node (node (lf 5973155873) (lf 9060728934) (lf 5973155873) (lf 5973155873)) (node (lf 35737953558581) (lf 7896125303430559924288) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 1130511270018580522) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 792714904183635988) (lf 3195179) (lf 3195179))) (node (node (lf 6509830173) (lf 810742498980167724) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 1053954471044661324) (lf 4765294659) (lf 4765294659)) (node (lf 1008928926440472734) (lf 134706147213400) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 7453232287984164061210) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 909817289648668704) (lf 548875)) (node (lf 11611185315) (lf 864785694911365164) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 8634085150467459645526) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 675614713043927048) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 963864887586111532) (lf 828755795830571050) (lf 1663115)) (node (lf 97318390292621) (lf 918833288486420532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 1130485979237498892) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635))) (node (node (lf 3557007381) (lf 9329115208) (lf 3557007381) (lf 3557007381)) (node (lf 12282388643) (lf 1008911876090232890) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 137999849668640) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 7305586274501646270484) (lf 3293449) (lf 3293449))) (node (node (lf 981871590655615114) (lf 810733703289798684) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414162721943142426) (lf 1008911877701107776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 50033349713947) (lf 1103490772705525816) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359031) (lf 693636811892932630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597579) (lf 3482023) (lf 882809985133166624) (lf 1597579)) (node (lf 819750800901554310) (lf 981879284820557868) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963883583311200390) (lf 1053962166686498906) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630361895557480490) (lf 855758700152094728) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7526974222789667537028) (lf 918833285130780683) (lf 7453340386469849055280) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1053941276905127988) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132620) (lf 1130485979774369812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 7231817308207136849932) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087519248516) (lf 117656804704342) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 112158642372666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 1103478676735262756) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 8781343814799604269076) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 864776897073512476) (lf 121506572181645) (lf 121506572181645)) (node (lf 96114251527134608856825886) (lf 1053958868151468104) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832853197) (lf 1103490773510832196) (lf 14832853197) (lf 14832853197)) (node (lf 3522881) (lf 792716003695263766) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 1351817) (lf 8043600170231632674868) (lf 1351817) (lf 1351817)) (node (lf 12101460469257547055112) (lf 8456700004) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030076833871) (lf 7674611221371986198536) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695883) (lf 105557411708935) (lf 8191246182614638837816) (lf 1695883)) (node (lf 16040452263) (lf 8043645207327418089526) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1130488178931875862) (lf 14966989007) (lf 14966989007)) (node (lf 2007229) (lf 6789149493632830849036) (lf 2007229) (lf 2007229))) (node (node (lf 5972959255) (lf 123153356161035) (lf 5972959255) (lf 5972959255)) (node (lf 105015642841239) (lf 8456536122) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 1130507971215212582) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293473) (lf 6494001592850987663380) (lf 3293473) (lf 3293473))) (node (node (lf 6375596055) (lf 8634058096983858167836) (lf 6375596055) (lf 6375596055)) (node (lf 35737953509409) (lf 8456552520) (lf 35737953509409) (lf 35737953509409)) (node (lf 105785658228184424664121374) (lf 1130534361642156102) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457357) (lf 738675003700281370) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 6789194543922755797030) (lf 1237127)) (node (lf 129204227498147) (lf 8043645206227906461748) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 1130494775062216712) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906513073) (lf 882780299661443080) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812111379) (lf 105559827677191) (lf 7674737355146901635140) (lf 1812111379)) (node (lf 106114751766673) (lf 981884782781349942) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 1130534358420930582) (lf 123709085573325) (lf 123709085573325)) (node (lf 794689) (lf 7453367388276404027404) (lf 794689) (lf 794689))) (node (node (lf 50029859676187) (lf 128651921178730) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524816023607) (lf 918839885556187200) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 138000118513706) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375405) (lf 7305739396888977145876) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 8633895976193365557292) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 963886876543598676) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 6051162634893771505672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424599) (lf 7453250302382673575962) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 909818389160312864) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 7822338316140471222316) (lf 12148056197) (lf 12148056197)) (node (lf 116561454579844) (lf 1053959967663243350) (lf 116561454579844) (lf 116561454579844)) (node (lf 195719848542244) (lf 6789077433839769534472) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 9887797112474035109892) (lf 1008900883859898412) (lf 8781505956480817807402) (lf 9887797112474035109892)) (node (lf 103915728511117) (lf 954862085102796852) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 1130494775330652172) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 6789068428839538032652) (lf 1859795) (lf 1859795))) (node (node (lf 99516339626131) (lf 112159515148364) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 105561169854522) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 138001057775648) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 8781325800401094754324) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 819740902141902876) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 105561170149440) (lf 12685058221) (lf 12685058221)) (node (lf 1558295504352788506) (lf 1130517868027969592) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359035) (lf 855766396733489174) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 104459510726688) (lf 7158066364012550996100)) (node (lf 1368229) (lf 1008900882987483180) (lf 1368229) (lf 1368229)) (node (lf 963883583311200390) (lf 1053962168028708954) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234498250) (lf 936823494652723208) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385035) (lf 981883680853491723) (lf 882802289893998640) (lf 385035)) (node (lf 7449468971) (lf 954863182198292534) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 1130494775867523092) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 8781343810401557757964) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1008926169741606923) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930791) (lf 981902372551442490) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1130511269615927332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 828743699054985236) (lf 3195163) (lf 3195163))) (node (node (lf 990895282651873420) (lf 864776898818342940) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691372703) (lf 1008923970718318664) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 1130517868833275972) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 828744800714293270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 9329115143) (lf 7674611236765148987428) (lf 10000375941)) (node (lf 1515657) (lf 8633895980591412068404) (lf 1515657) (lf 1515657)) (node (lf 50032947060803) (lf 128651317149802) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 7010591485112017682440) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 119855827861562) (lf 936849883469054008) (lf 1433759)) (node (lf 35737416622125) (lf 8633941017687197483062) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 1130496975025029142) (lf 16040714443) (lf 16040714443)) (node (lf 1126034063100707004) (lf 7305676342096147333132) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2214764553) (lf 128649974808587) (lf 2214764553) (lf 2214764553)) (node (lf 135801968320663) (lf 128650914381882) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 1130517866820010022) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227941) (lf 8781397857995132813332) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 1008892086894460956) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 954875279242330188) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 1130525565817438282) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211601) (lf 828746997589868570) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899020805) (lf 85771236081692) (lf 7305739406784581795878) (lf 4899020805)) (node (lf 1053937981860438154) (lf 8633941016587685855284) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129207314768067) (lf 1103483072902791176) (lf 129207314768067) (lf 129207314768067)) (node (lf 974931) (lf 891787498916200456) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 105562176946240) (lf 999906875724726340) (lf 10134659219)) (node (lf 1581233) (lf 100064014663734) (lf 1581233) (lf 1581233)) (node (lf 123709085556881) (lf 1130496975293464602) (lf 123709085556881) (lf 123709085556881)) (node (lf 3219847) (lf 7453376395475658784780) (lf 3219847) (lf 3219847))) (node (node (lf 50029859659795) (lf 8456699915) (lf 50029859659795) (lf 50029859659795)) (node (lf 8120639541) (lf 8265105220901695832128) (lf 8120639541) (lf 8120639541)) (node (lf 66526963769429) (lf 1130507971886301232) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 855765298966937620) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 963864884029112364) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1008922872817385556) (lf 14161600707) (lf 14161600707)) (node (lf 6510223393) (lf 7453115184498247565320) (lf 6510223393) (lf 6510223393)) (node (lf 3440987) (lf 7453277323980437848090) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90117) (lf 3342687) (lf 7231979445490303877146) (lf 90117)) (node (lf 15235113123) (lf 94566456180780) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 1053958869091172436) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101313232) (lf 6789068426640514777096) (lf 15101313232) (lf 15101313232))) (node (node (lf 106507) (lf 94567328596012) (lf 8781478932684030279718) (lf 106507)) (node (lf 26941055131661) (lf 963869282075738164) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 1103492968507588616) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1666396739890462770) (lf 936823495189987336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013723795) (lf 105561572507659) (lf 1071967769371279434) (lf 12013723795)) (node (lf 3959857203) (lf 1053942376819408950) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1130512368456482842) (lf 5839167571) (lf 5839167571)) (node (lf 3318163) (lf 999876089399148556) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 7895981168451274506268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 8265123235300205346880) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769417) (lf 1130517867491098672) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309873) (lf 891794095985967124) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3506539) (lf 891809487940616224) (lf 1597573)) (node (lf 56628540203047) (lf 8043744281021662281772) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 1008926170010091610) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 7674521149379438624776) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112710479126669) (lf 94566053412875) (lf 7674737340853250474026) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 981883683269722164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 1130511268005314572) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007221) (lf 675616915825278988) (lf 2007221) (lf 2007221))) (node (node (lf 117110136348821) (lf 1053958868151468043) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995733) (lf 128649974579258) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369477) (lf 138002668584992) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211535) (lf 6789095454835348815892) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 981870486714007580) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 1053947873974894656) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675210) (lf 1130512370872401982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522875) (lf 738672808166719510) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 936857579513495584) (lf 4630585349)) (node (lf 1515687) (lf 94566456541228) (lf 1515687) (lf 1515687)) (node (lf 44535120453641) (lf 123153758863456) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 738665111585325064) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187979) (lf 98965375615028) (lf 7453340390867895566392) (lf 1187979)) (node (lf 11879702695) (lf 100062403706934) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1130512368053829652) (lf 6375989323) (lf 6375989323)) (node (lf 2056427) (lf 882782497342226444) (lf 2056427) (lf 2056427))) (node (node (lf 963870386419851398) (lf 119854821228555) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 93696104730989123407855654) (lf 119853613269050) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 134701180977188) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440925) (lf 81369766297620) (lf 3440925) (lf 3440925))) (node (node (lf 2214846487) (lf 918820093944234012) (lf 2214846487) (lf 2214846487)) (node (lf 105015575691422) (lf 119854821228616) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690034775) (lf 1130534361507938372) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490121) (lf 7305793441184017317910) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221798021) (lf 819740903416971292) (lf 828752497295687716) (lf 13221798021)) (node (lf 58827831894059) (lf 963869282075623476) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407344681134) (lf 828737104132898824) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 11879456909) (lf 128652189450298) (lf 7674728344649111994430) (lf 11879456909)) (node (lf 167130062790702) (lf 918834387595395126) (lf 167130062790702) (lf 167130062790702)) (node (lf 1712209) (lf 1130511268676403222) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 7231916387398939181068) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5973155861) (lf 128649974824967) (lf 5973155861) (lf 5973155861)) (node (lf 9076653869361651826838) (lf 105559827742784) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1130500274902138922) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 765693306419363860) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793629) (lf 1053928083168247836) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115624272048) (lf 112158239916108) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008928926708973774) (lf 1130534362313244752) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391829) (lf 7453223280784909303834) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286727) (lf 3424613) (lf 999883785980543002) (lf 286727)) (node (lf 55528894341157) (lf 864785693300752428) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 981902374564741206) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7674512142180183867400) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 954857684640038923) (lf 6789194546121779052586) (lf 1155211)) (node (lf 1351104630041640972) (lf 98964502806580) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 137997836812296) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 5534689831825006821388) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 123154362794056) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 954868679756480570) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 1130525562596212762) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 6272568606372032331796) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 8043591149838238384156) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814629418) (lf 981890280339488832) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 1130534360165761072) (lf 1794139) (lf 1794139)) (node (lf 3473717) (lf 1071938082557329428) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3285391) (lf 891813885987192864) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 963864886713696300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 1008926171754922074) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 7453178234893030866952) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552835717) (lf 94566456066059) (lf 7453313364872084783152) (lf 112711552835717)) (node (lf 1433647) (lf 98964503035956) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 134699570364428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 6272586616372495335436) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087519248530) (lf 981902375571374166) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103915996881045) (lf 112157031759930) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 138004682096672) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 7453178241490100633620) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186389) (lf 7527136358968959959068) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148511) (lf 112158642372680) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956382669815962) (lf 138001460691006) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309887) (lf 7453250300183650320406) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 999910174259494944) (lf 2483200005)) (node (lf 1450149) (lf 7084369478396991160372) (lf 1450149) (lf 1450149)) (node (lf 48933166948361) (lf 8053899364) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906480301) (lf 6494019600652427411464) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 100063611633675) (lf 882806687940509752) (lf 1695889)) (node (lf 12819226795) (lf 7527136373262611120182) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 137998642118676) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 7453223273088327909388) (lf 2056381) (lf 2056381))) (node (node (lf 5972877333) (lf 123152013983755) (lf 5972877333) (lf 5972877333)) (node (lf 105015777091751) (lf 123153356161082) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 1130500274633703462) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211553) (lf 6789140490831622602772) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 954848890963263516) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 8053882952) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 134703462678598) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 891795195497594902) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 954848892238331932) (lf 999889283538681892) (lf 319495)) (node (lf 90068884532267570048622602) (lf 7527136372163099492404) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 120410416455883) (lf 137997836353544) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040730801) (lf 855758701897170952) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027202705) (lf 9329164346) (lf 891817185730150462) (lf 14027202705)) (node (lf 12953460911) (lf 963870384271835190) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791076940) (lf 134700241453078) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1040449) (lf 828739303156154380) (lf 1040449) (lf 1040449))) (node (node (lf 5973155849) (lf 8456552459) (lf 5973155849) (lf 5973155849)) (node (lf 3825655861) (lf 8265060184905422045248) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348809) (lf 1130512369530224682) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244331) (lf 8781442893991406600212) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 810742499382820908) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 112158642733132) (lf 5033730115) (lf 5033730115)) (node (lf 1004422578034032798) (lf 138004682096728) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3539285) (lf 6494019610548032061466) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 90165859352608) (lf 286739)) (node (lf 12148056227) (lf 954857684640268332) (lf 12148056227) (lf 12148056227)) (node (lf 116561924366530) (lf 1008923972329013334) (lf 116561924366530) (lf 116561924366530)) (node (lf 15772442787) (lf 6051207670890045292552) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 981879282806915079) (lf 7231979454286396899370) (lf 1155085)) (node (lf 95119232770189) (lf 8043735278220454035508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104460) (lf 1130488178260787212) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603))) (node (node (lf 5704491029) (lf 9060728904) (lf 5704491029) (lf 5704491029)) (node (lf 12282388627) (lf 105559827677242) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 138000118136864) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 7453160227091591118868) (lf 3326217) (lf 3326217))) (node (node (lf 981870491076804746) (lf 7084369465202851627036) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559221) (lf 1008911878103760960) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224275530) (lf 1130512370469748792) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3408183) (lf 738672804677025814) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3359091) (lf 891817184522125344) (lf 1335443)) (node (lf 11879637157) (lf 981879285223211052) (lf 11879637157) (lf 11879637157)) (node (lf 113263053914246) (lf 119854821326938) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407546245291) (lf 882780298318970888) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7527046280383705464964) (lf 954862086109429812) (lf 855780692129726512) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 1053941277307781172) (lf 7449485359) (lf 7449485359)) (node (lf 8707854107422429315212) (lf 1130488178797658132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800631) (lf 7305604284502109274124) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 117654589980683) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 116554944118842) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 1130500274499485732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293463) (lf 738671705165398036) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 864776897207730204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96114251527134608588390430) (lf 116556286296136) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853149) (lf 1130512371275055172) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7010591492808599076886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 7453232293481722200100) (lf 10000343173)) (node (lf 12416589961) (lf 8264961099116549947444) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 128650914381926) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 7453277314084833198088) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302663) (lf 105557411708939) (lf 7674755362948341383224) (lf 1302663)) (node (lf 16040583343) (lf 8265006136212335362102) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 137998775877654) (lf 16040730831) (lf 16040730831)) (node (lf 1941725) (lf 7453232280287582666764) (lf 1941725) (lf 1941725))) (node (node (lf 3825393673) (lf 123154631426144) (lf 3825393673) (lf 3825393673)) (node (lf 105015642742935) (lf 128649974825018) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 1130511269750145062) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326241) (lf 6789149498030877360148) (lf 3326241) (lf 3326241))) (node (node (lf 6375858207) (lf 981870488727535644) (lf 6375858207) (lf 6375858207)) (node (lf 4362543153) (lf 128650914381896) (lf 4362543153) (lf 4362543153)) (node (lf 105785658228184424395685918) (lf 1130517869235929162) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490125) (lf 747682203089240090) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 85771235917852) (lf 7453277330577507614758) (lf 1368199)) (node (lf 129204361715875) (lf 8265006135112823734324) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314784459) (lf 1130496974085505032) (lf 129207314784459) (lf 129207314784459)) (node (lf 1712305) (lf 8191237149027105013768) (lf 1712305) (lf 1712305))) (node (node (lf 1812127763) (lf 105559827677195) (lf 891820484265033796) (lf 1812127763)) (node (lf 12953460909) (lf 1008906380142968886) (lf 12953460909) (lf 12953460909)) (node (lf 14027448525) (lf 137999044313114) (lf 14027448525) (lf 14027448525)) (node (lf 3162371) (lf 882782498684698636) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 128652189614186) (lf 32437539397651) (lf 32437539397651)) (node (lf 8120639543) (lf 8634031095177303195712) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 1130525563669954602) (lf 5973401673) (lf 5973401673)) (node (lf 3440941) (lf 7674674278363839266836) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 819749698234925100) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 963886876946251860) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 6272523563778688778248) (lf 6510338129) (lf 6510338129)) (node (lf 3490135) (lf 7674611231267590848538) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 91265370996768) (lf 1106053)) (node (lf 99517413499013) (lf 918828890037256236) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 117655798071382) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 7010438362724686807048) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887797121270128132100) (lf 94567328956460) (lf 7305793452179133595690) (lf 9887797121270128132100)) (node (lf 130304007577741) (lf 954862085505450036) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301387) (lf 1130496974353940492) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670547) (lf 112159515197516) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139475112869924) (lf 105561572507706) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569923) (lf 138001460477984) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 819740902544556060) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 105561572802624) (lf 12685058205) (lf 12685058205)) (node (lf 122610379350171) (lf 134702523154488) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391803) (lf 891795194289324054) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3539315) (lf 891820483057057824) (lf 1089541)) (node (lf 12416589991) (lf 94566053871660) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 119855224127578) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498218) (lf 74772696530952) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647175) (lf 98962757812235) (lf 7674737344151785357360) (lf 647175)) (node (lf 4228243495) (lf 963870381587251254) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1130496974890811412) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 738667307118886924) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 119855827959898) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638441930775) (lf 1008923970718318650) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653250196) (lf 1130512369127571492) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3277083) (lf 855765297221861396) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 981870486714122268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 1053959967663112264) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 134703328460868) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 7305766419586253045782) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 774704906874748956) (lf 8191120070829955956772) (lf 11074117765)) (node (lf 828759099600830600) (lf 819754096281436212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 1103458883646619656) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538449985582) (lf 7231952413996934955016) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1695903) (lf 119856096297018) (lf 999900278654959672) (lf 1695903)) (node (lf 1369129474381430828) (lf 864791192066850870) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966972615) (lf 1130500273559961622) (lf 14966972615) (lf 14966972615)) (node (lf 8523800671) (lf 7453250294686092181516) (lf 8523800671) (lf 8523800671))) (node (node (lf 3825475605) (lf 8053882891) (lf 3825475605) (lf 3825475605)) (node (lf 7010591510958326464662) (lf 128651317035066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 134701315194918) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162407) (lf 6494019607249497178132) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 85769960849436) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 981896877006602316) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195679) (lf 1130534361910591562) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244369) (lf 855768595756744730) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188989884648439812) (lf 85771236130844) (lf 7453313359374526644262) (lf 1188989884648439812)) (node (lf 1053936882281627786) (lf 864790092555223092) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634058124478226456770) (lf 1130504670667014152) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 974899) (lf 8191246156226359771144) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 105561169854475) (lf 936857580050448454) (lf 10403094675)) (node (lf 1450129) (lf 1053942375477198902) (lf 1450129) (lf 1450129)) (node (lf 14027432081) (lf 1130500273828397082) (lf 14027432081) (lf 14027432081)) (node (lf 3227907) (lf 891789697939456012) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 9329164408) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120705081) (lf 963875880085143616) (lf 8120705081) (lf 8120705081)) (node (lf 6510288981) (lf 1103489672657010736) (lf 6510288981) (lf 6510288981)) (node (lf 3178801) (lf 7453367392674450538516) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 981879282807029804) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1008922873220038740) (lf 15235342531) (lf 15235342531)) (node (lf 123710025212113) (lf 630578720528236552) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473755) (lf 7231952423892539605018) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7453340374375221149722) (lf 155653)) (node (lf 8338730055520019054755) (lf 7527136367765052981292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 116556689244244) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101296848) (lf 7231790284410349322248) (lf 15101296848) (lf 15101296848))) (node (node (lf 221195) (lf 864785690750451719) (lf 7453340380972290916390) (lf 221195)) (node (lf 24741897609229) (lf 1008905279020531764) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 1130514566271811592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023669) (lf 8191291192222633558024) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 105562445430848) (lf 999913472794493008) (lf 14161207443)) (node (lf 3557187619) (lf 100064014827574) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1130514567479771162) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 5682272796012252938260) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 774704904660156444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565532897460) (lf 981890278728876096) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288969) (lf 134701986283568) (lf 6510288969) (lf 6510288969)) (node (lf 3375413) (lf 909808494495481876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3539307) (lf 909823886718533664) (lf 1138823)) (node (lf 10846928735012479320070) (lf 8265105209906579554348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 1008926170144309338) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 675614716802023432) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112711552868493) (lf 94567329103916) (lf 7674755355251759988778) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 1008905280631341108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1130512367516958732) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 693631310576697356) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 116557293224020) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 8053653562) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 16442392608) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7010456383720266088468) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 1053928081825677340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 1053947874377547840) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029675162) (lf 1130514569895690302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211583) (lf 6789149499130388987926) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 108857557303328) (lf 1409392645)) (node (lf 1368201) (lf 1053936878858616876) (lf 1368201) (lf 1368201)) (node (lf 48933166964745) (lf 1053965466160939104) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726061) (lf 6789149491433807593480) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 100064886734902) (lf 7674701319752812838968) (lf 1187975)) (node (lf 12819243183) (lf 1053942375476838454) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1130514567077117972) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 909804095509102604) (lf 2056411) (lf 2056411))) (node (node (lf 2214780949) (lf 119856096542810) (lf 2214780949) (lf 2214780949)) (node (lf 93696104730989123407855638) (lf 1053962166686400570) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 1130525563267301412) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 1071938082556870676) (lf 3490077) (lf 3490077))) (node (node (lf 4228128799) (lf 918820094346887196) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 119855223881800) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 1130514570432561222) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162443) (lf 7674728322658879438870) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 85771235573788) (lf 7231979450987862016036) (lf 1105927)) (node (lf 58827831861283) (lf 98964100038708) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385855918090) (lf 1130485978969063432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1958125) (lf 7231979435594699227144) (lf 1958125) (lf 1958125))) (node (node (lf 14026940557) (lf 8053538827) (lf 882809986475393086) (lf 14026940557)) (node (lf 167130062790700) (lf 954863184614424630) (lf 167130062790700) (lf 167130062790700)) (node (lf 53331750395977) (lf 1130512368188047382) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884494345342271550) (lf 7305739392490930634764) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3825475593) (lf 8053899275) (lf 3825475593) (lf 3825475593)) (node (lf 9076653868811560468630) (lf 105561169920064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1130504672948715562) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326247) (lf 7231916391796985692180) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293663) (lf 85770363666460) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115490054320) (lf 112158239932492) (lf 106115490054320) (lf 106115490054320)) (node (lf 1008928926708973726) (lf 134705073340504) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424597) (lf 738675007189975066) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 765702099425329184) (lf 548871)) (node (lf 55528894275589) (lf 8633941012189639344172) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926090784102505085681668) (lf 981902374967394390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806339) (lf 666607517547266056) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 954857688331354156) (lf 7453277332776530870314) (lf 1269899)) (node (lf 1351106279510409228) (lf 918833286741590068) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 5682263784414951669772) (lf 2056439) (lf 2056439))) (node (node (lf 1946329107) (lf 6711476235) (lf 1946329107) (lf 1946329107)) (node (lf 12148170915) (lf 963875879145439290) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1130534358689366042) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 6789077440436839301140) (lf 3178761) (lf 3178761))) (node (node (lf 711654513434574986) (lf 810733701544968220) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 1008911876358930496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909905947) (lf 1130507972423172152) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506485) (lf 6051225692985136201750) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204363) (lf 3309935) (lf 909828284765110304) (lf 1204363)) (node (lf 12282290339) (lf 981879283612598316) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 119854821310554) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 693629115311538184) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 94567329153068) (lf 828759094365454384) (lf 112711552966797)) (node (lf 3288719403) (lf 98964100399156) (lf 3288719403) (lf 3288719403)) (node (lf 8117504253868195217548) (lf 1130525561656688652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 6789095450437302304780) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087049461892) (lf 1008923973335646294) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 1053954470104891450) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522401300) (lf 1130494776941264932) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162391) (lf 693635712381304852) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186381) (lf 7896071240443822080028) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705591) (lf 963886874261880904) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305051) (lf 1130525565012131902) (lf 15101305051) (lf 15101305051)) (node (lf 3326271) (lf 765694405930991638) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 114355115524128) (lf 4630683653)) (node (lf 12416491657) (lf 7822239241346715402292) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 128650914381924) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 6789167505832317108232) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 100064887242806) (lf 7674737348549831868472) (lf 1302667)) (node (lf 16040452267) (lf 7822284278442500816950) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1130525562193559572) (lf 14027448523) (lf 14027448523)) (node (lf 2007277) (lf 7674584201973245181964) (lf 2007277) (lf 2007277))) (node (node (lf 2214780937) (lf 1053965465221333003) (lf 2214780937) (lf 2214780937)) (node (lf 105015777091735) (lf 123153758814266) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 1103483074916057126) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244321) (lf 738671708655091732) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 954848891365916700) (lf 6375596059) (lf 6375596059)) (node (lf 4362592305) (lf 8456536136) (lf 4362592305) (lf 4362592305)) (node (lf 69825364451407) (lf 138001997561926) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375437) (lf 909809594007109654) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 963856091493089308) (lf 6789167522324991524902) (lf 581639)) (node (lf 90068884532267569981440010) (lf 7822284277342989189172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509478091) (lf 1103472077786349576) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941713) (lf 7305793433487435923464) (lf 1941713) (lf 1941713))) (node (node (lf 936845489248239752) (lf 981890277923356679) (lf 909831584239665214) (lf 936845489248239752)) (node (lf 12953460909) (lf 8634058111277509328950) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791076936) (lf 137998776336406) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 991329) (lf 7231979437793722482700) (lf 991329) (lf 991329))) (node (node (lf 1269787) (lf 128650914381835) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 918839883945574464) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 1130514568553513002) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260715) (lf 7010591491709087449108) (lf 3260715) (lf 3260715))) (node (node (lf 6510092321) (lf 819749694074175532) (lf 6510092321) (lf 6510092321)) (node (lf 5033746499) (lf 8265105231896812109908) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1130534363252768862) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 7231889373497756303386) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3408231) (lf 828753594659684384) (lf 548883)) (node (lf 12148121765) (lf 94566053642284) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 117655798054998) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128658095751330) (lf 6272568599774962565128) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 42334217805837) (lf 981879286095626284) (lf 7453340383171314171946) (lf 42334217805837)) (node (lf 103915460059277) (lf 8265096207105371308084) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495237412451287052) (lf 137998104789004) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403))) (node (node (lf 5704687637) (lf 112156897542155) (lf 5704687637) (lf 5704687637)) (node (lf 819754100241744018) (lf 105559961894970) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14698602707) (lf 138000520839200) (lf 14698602707) (lf 14698602707)) (node (lf 3178765) (lf 675621313871790100) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 8043600157037493141532) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559213) (lf 105559962189888) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275482) (lf 1130514569493037112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424567) (lf 765694402843901974) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3391859) (lf 909831583300042784) (lf 1597587)) (node (lf 12416508069) (lf 1008900881376870444) (lf 12416508069) (lf 12416508069)) (node (lf 117661100425350) (lf 119855223980122) (lf 117661100425350) (lf 117661100425350)) (node (lf 131407411962059) (lf 891787497707929608) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980976582794) (lf 954862082686615563) (lf 7305793455477668479024) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 98964503199796) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 137998641659924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798679) (lf 7453178237092054122508) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 1053959967663112203) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 116556286296122) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364884) (lf 1130504672546062372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326231) (lf 765693303332274196) (lf 3326231) (lf 3326231))) (node (node (lf 990878240020267148) (lf 8633941003393546321948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96114251522628260181950494) (lf 116556688949320) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305045) (lf 1130514570298343492) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 7305739397988488773654) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 6789167521225479897124) (lf 11074084997)) (node (lf 1515697) (lf 819754094939258932) (lf 1515697) (lf 1515697)) (node (lf 50033081294923) (lf 128651317035110) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438324303) (lf 7674638242969750470664) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433735) (lf 116557561364538) (lf 909828285704781880) (lf 1433735)) (node (lf 8781505959783715651750) (lf 864791190724673590) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 1130493676490096662) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 6789167508031340363788) (lf 1941693) (lf 1941693))) (node (node (lf 5972877321) (lf 123154363039840) (lf 5972877321) (lf 5972877321)) (node (lf 135802505322663) (lf 8053899322) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 1130512369261789222) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789))) (node (node (lf 10671579287) (lf 981870489130188828) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 128651317035080) (lf 4362477601) (lf 4362477601)) (node (lf 105785658223678075989245982) (lf 134703731114058) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3539277) (lf 765696601867157530) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1630343) (lf 1053928084040663068) (lf 7010591501604692099110) (lf 1630343)) (node (lf 783720904639398026) (lf 864790091213045812) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416439491) (lf 1103478674856214536) (lf 120410416439491) (lf 120410416439491)) (node (lf 130857723101360) (lf 7453376393276635529224) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 3422773267) (lf 1053947873035026439) (lf 8191246189211708604484) (lf 3422773267)) (node (lf 11879686289) (lf 1008906380545622070) (lf 11879686289) (lf 11879686289)) (node (lf 15101206735) (lf 1130493676758532122) (lf 15101206735) (lf 15101206735)) (node (lf 3187075) (lf 8191237151226128269324) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 8456699911) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362543157) (lf 954868682172563520) (lf 4362543157) (lf 4362543157)) (node (lf 8120901719) (lf 1130534359763107882) (lf 8120901719) (lf 8120901719)) (node (lf 3457325) (lf 828743701202665492) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 819749698637578284) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 981901275053113428) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 6493884492663606050824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359067) (lf 765696604954247194) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 828755793682972704) (lf 1138821)) (node (lf 810742502000967812) (lf 918828890439909420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 116561924366468) (lf 117656200724566) (lf 116561924366468) (lf 116561924366468)) (node (lf 195719848296484) (lf 7231799291609604079624) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9887797121271134789642) (lf 1053936879865249836) (lf 7453367404769078444074) (lf 9887797121271134789642)) (node (lf 103915460010125) (lf 963869284357554228) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1130500272888872972) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 117110136283283) (lf 963886877550231636) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869908) (lf 112155286896698) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569875) (lf 138001863180320) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 6125012668180596998164) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 864776894657544220) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 1053947873035337792) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 1130525564609478712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440955) (lf 909809593067241494) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3252619) (lf 909834881834975264) (lf 872488965)) (node (lf 11879637129) (lf 94566456524844) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964805) (lf 123153356193888) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 6272631650169745866760) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 385055) (lf 98965375451188) (lf 909823887658270768) (lf 385055)) (node (lf 7449468967) (lf 981884780365168694) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1130500273425743892) (lf 6376005711) (lf 6376005711)) (node (lf 16577642678) (lf 765688905285763084) (lf 16577642678) (lf 16577642678))) (node (node (lf 819742003734659206) (lf 119853613269003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772698647) (lf 117655797940282) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130514568150859812) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 882786895388737556) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651824268) (lf 85769960620060) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 105565935550638) (lf 117655797940296) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832803997) (lf 138001863344196) (lf 14832803997) (lf 14832803997)) (node (lf 3293511) (lf 7453340372176197894166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 774704907143184412) (lf 7674638258362913259556) (lf 13221601413)) (node (lf 1400875) (lf 819754096684089396) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1130480481410842632) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538181550126) (lf 7305739390291907379208) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 123154631229498) (lf 1071957873766629432) (lf 1695919)) (node (lf 1369129474381430828) (lf 864791192469504054) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040714439) (lf 1130504671606538262) (lf 16040714439) (lf 16040714439)) (node (lf 8523735135) (lf 7674611223571009454092) (lf 8523735135) (lf 8523735135))) (node (node (lf 5972959253) (lf 9329115236) (lf 5972959253) (lf 5972959253)) (node (lf 9076653869361651925158) (lf 8456699962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 137999850078246) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211559) (lf 6789167512429386874900) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 85770363502620) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 981896877409255500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025162959) (lf 134704133767248) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260753) (lf 882790193923620890) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9731907717) (lf 810742500255236140) (lf 7674674288259443916838) (lf 9731907717)) (node (lf 1053937981793255562) (lf 864790092957876276) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 1130507969201946632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 7674755336560062316552) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 105562445381696) (lf 8191291226307494019142) (lf 12013707411)) (node (lf 12953460881) (lf 100063612026934) (lf 12953460881) (lf 12953460881)) (node (lf 15101206673) (lf 1130504671874973722) (lf 15101206673) (lf 15101206673)) (node (lf 3252619) (lf 909804096448970764) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 774704901707366428) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719541) (lf 8634040102376557953088) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426865737) (lf 1103490772168654896) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 882786896731209748) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 94564845568044) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 116556286427220) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095056) (lf 5534689829625983565832) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490139) (lf 7305739400187512029210) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 891797394520850458) (lf 286725)) (node (lf 1351717) (lf 7896071249239915102252) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 981902373222563926) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 94562832187403) (lf 882796792335859750) (lf 352267)) (node (lf 26941055082509) (lf 98962757976116) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 999873890375893000) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 117656804573256) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 105557948629050) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1130517866014703642) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 675621310113693716) (lf 3350935) (lf 3350935))) (node (node (lf 120407194837147) (lf 774704905868115996) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 8634058116775067467840) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967257) (lf 138000521166896) (lf 8120967257) (lf 8120967257)) (node (lf 3391797) (lf 936830092259754004) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3162479) (lf 96762929217568) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8634040091381441675308) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 8634085152666482901082) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 6272586614173472079880) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 94566456066055) (lf 909820589123387434) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 1008905281033994292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 1130514566540247052) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523817079) (lf 6051225687487578062860) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733704834072708) (lf 116556286296075) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447573) (lf 8456306746) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531272257522516036) (lf 16845045792) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260687) (lf 7231817312605183361044) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305586188) (lf 85769960505372) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 105561572966464) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029609626) (lf 1130517868430622782) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244351) (lf 7453232285785140805654) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 936859778536783904) (lf 2483134469)) (node (lf 12416589989) (lf 1053936879261270060) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 1053965466563592288) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941709) (lf 7453232278088559411208) (lf 1941709) (lf 1941709))) (node (node (lf 1302673) (lf 864791188308672523) (lf 855785090176237624) (lf 1302673)) (node (lf 16040468655) (lf 100063611666486) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1130517865612050452) (lf 6375989319) (lf 6375989319)) (node (lf 2056429) (lf 76971719786508) (lf 2056429) (lf 2056429))) (node (node (lf 1543675913) (lf 119855828156506) (lf 1543675913) (lf 1543675913)) (node (lf 93696104703966975552176150) (lf 119854821228602) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 1130534359360454692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522845) (lf 6272631656766815633428) (lf 3522845) (lf 3522845))) (node (node (lf 6375612447) (lf 8043735265026314502172) (lf 6375612447) (lf 6375612447)) (node (lf 35738356228145) (lf 123153356161096) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825498701915) (lf 1103496271203270726) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 882787996242837526) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 864776894657298439) (lf 7453340379872779288612) (lf 73735)) (node (lf 90067113590792198824411146) (lf 98964502691892) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 1130488177992351752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958097) (lf 7305766411889671651336) (lf 1958097) (lf 1958097))) (node (node (lf 11879456905) (lf 9329115194) (lf 8781532989073698357310) (lf 11879456905)) (node (lf 11879702701) (lf 954863185017077814) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292552) (lf 1130514567211335702) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1040505) (lf 7453313345080875483148) (lf 1040505) (lf 1040505))) (node (node (lf 5972959241) (lf 9329115238) (lf 5972959241) (lf 5972959241)) (node (lf 1515577) (lf 105561572573248) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1130507971483648042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162411) (lf 7453277320681902964756) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 7896017206044386557996) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 112158642585676) (lf 1597507) (lf 1597507)) (node (lf 1008928926708908190) (lf 138003608223832) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 6789149501329412243482) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 891802890870751264) (lf 286731)) (node (lf 10773132750418740527108) (lf 864785694508711980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 1008923970986836054) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 5682272789415183171592) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 963864887317676076) (lf 7453313361573549899818) (lf 1400971)) (node (lf 97318390292645) (lf 918833288083767348) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1130534357481406472) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 666609712812425228) (lf 2023651) (lf 2023651))) (node (node (lf 3556941843) (lf 9060679752) (lf 3556941843) (lf 3556941843)) (node (lf 12148170899) (lf 981890277923356730) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 137999715434528) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 7231799298206673846292) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 810733702887145500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814563866) (lf 1008911876493148224) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 1103489673193881656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 7453178242589612261398) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335435) (lf 3342703) (lf 101160975794208) (lf 1335435)) (node (lf 12282355879) (lf 8634058105779951190060) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 119855223963738) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 828737101985218568) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 98965375107124) (lf 7231979457584931782704) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 98964503052340) (lf 3288719399) (lf 3288719399)) (node (lf 8707800064226900869260) (lf 1130534357749841932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 7010456379322219577356) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230220957683957892) (lf 1008923970718318603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 112158239719482) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1130496975964553252) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227927) (lf 8191048004439824875540) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 8043645193033766928412) (lf 103914386137229) (lf 103914386137229)) (node (lf 96111964126363120197550110) (lf 1008922871206674504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 1130534361105285182) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 122052099637280) (lf 4630814725)) (node (lf 1515685) (lf 7896026217641687826484) (lf 1515685) (lf 1515685)) (node (lf 12101460473106039095364) (lf 128651317035108) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438324327) (lf 7453250292487068925960) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433739) (lf 100064887291958) (lf 891813887195267128) (lf 1433739)) (node (lf 12819226791) (lf 7896071254737473241142) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1130534358286712852) (lf 14027448519) (lf 14027448519)) (node (lf 2007261) (lf 6272640659568023879692) (lf 2007261) (lf 2007261))) (node (node (lf 3825475607) (lf 123154362990688) (lf 3825475607) (lf 3825475607)) (node (lf 101717107859607) (lf 8053882938) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 1130504672680280102) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277089) (lf 6272640663966070390804) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 963856090218020892) (lf 4228112407) (lf 4228112407)) (node (lf 4362592289) (lf 8053899336) (lf 4362592289) (lf 4362592289)) (node (lf 105784551419033653416149022) (lf 1130525565549002822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440973) (lf 936831191771381782) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122439) (lf 981870490002604060) (lf 7453250308979743342630) (lf 1122439)) (node (lf 129204361732267) (lf 7896071253637961613364) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410282221763) (lf 1130493675550572552) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941681) (lf 7674728314962298044424) (lf 1941681) (lf 1941681))) (node (node (lf 1204243) (lf 981890281211904064) (lf 936853182003937342) (lf 1204243)) (node (lf 1450157) (lf 981884782378696758) (lf 1450157) (lf 1450157)) (node (lf 1513262256791060552) (lf 1130525562327777302) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 991297) (lf 7453340366678639755276) (lf 991297) (lf 991297))) (node (node (lf 32437673631771) (lf 128652189565034) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543159) (lf 918839885153534016) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 1130517867088445482) (lf 6510288983) (lf 6510288983)) (node (lf 3309867) (lf 7231952420594004721684) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516225564) (lf 7084369473998944649260) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13356277955) (lf 8634040113371674230868) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 5460866824533992112136) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408215) (lf 7305676349792728727578) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 891803990382395424) (lf 548899)) (node (lf 11611185285) (lf 94566456295468) (lf 11611185285) (lf 11611185285)) (node (lf 112163408068740) (lf 117656200708182) (lf 112163408068740) (lf 112163408068740)) (node (lf 195719848542276) (lf 6493929528659879837704) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9887652997285959254020) (lf 1008900880973791243) (lf 855777393594843178) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 954862083760619572) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 1130493675819008012) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 1053954470104891403) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1053947873035026490) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 134702522892320) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 8191029990041315360788) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 8633895967397272535068) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 1053947873035321408) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224209946) (lf 1103496270263746616) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522871) (lf 828744798566613014) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3424627) (lf 936853181466918944) (lf 1597603)) (node (lf 11208532105) (lf 1008900882584829996) (lf 11208532105) (lf 11208532105)) (node (lf 117661570228358) (lf 1053962167626055770) (lf 117661570228358) (lf 117661570228358)) (node (lf 131407411765419) (lf 909801896485847048) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 954862086377865268) (lf 7674728336952530599984) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 864791188308705334) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1130493676355878932) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 693631314334793740) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 117656804851798) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 116556688949306) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 1130507971080994852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162395) (lf 792714901499150356) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651873428) (lf 864776898415689756) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691372719) (lf 981902372551442504) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 1103496271069052996) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 7453313350578433622038) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 7453250307880231714852) (lf 13221568645)) (node (lf 1450121) (lf 819754095073476660) (lf 1450121) (lf 1450121)) (node (lf 58829174317131) (lf 8456700006) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438291535) (lf 792708307113869320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 117657073008698) (lf 8191264197013148352568) (lf 1695879)) (node (lf 1450033) (lf 864791190858891318) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1130494776001740822) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 7231889365801174908940) (lf 1810621) (lf 1810621))) (node (node (lf 5973155863) (lf 123154631475296) (lf 5973155863) (lf 5973155863)) (node (lf 135802505322647) (lf 8456552506) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951430) (lf 1130514568285077542) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195173) (lf 7453232284685629177876) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1008892086491807772) (lf 12819095707) (lf 12819095707)) (node (lf 11806208975238511067168) (lf 8456699976) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123710025195735) (lf 138002265997386) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178833) (lf 792718200034033690) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 85769960259595) (lf 7231952430489609371686) (lf 1122313)) (node (lf 8633859947400709554314) (lf 864790091347263540) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 1130500272620437512) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 1053947873035026443) (lf 936856480538820676) (lf 5570256915)) (node (lf 12953460881) (lf 100063612010550) (lf 12953460881) (lf 12953460881)) (node (lf 15101206733) (lf 1130494776270176282) (lf 15101206733) (lf 15101206733)) (node (lf 3195139) (lf 8781532961585907662860) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 9060728952) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023605) (lf 954868682575216704) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332425) (lf 1130504673351368752) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506477) (lf 7231979442191768993812) (lf 3506477) (lf 3506477))) (node (node (lf 2886000675) (lf 864785690750566444) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 981901275455766612) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 6789032397843495747592) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391835) (lf 8191120065332397817882) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 909820588183601184) (lf 1204357)) (node (lf 1368103) (lf 954857685714108460) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1053959968602800214) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7305586267904576503816) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 1053936877918584843) (lf 7674728333653995716650) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 963869284760207412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 1130504670935449612) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 666609716570521612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626117) (lf 1008922871206674443) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 119852807815226) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8043744303020015894674) (lf 138001997414432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326221) (lf 6272586620770541846548) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 85766739279900) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044384964764) (lf 105561170165824) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 122610245066907) (lf 1130534360702631992) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473723) (lf 82469277925398) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 107758045659168) (lf 1409359877)) (node (lf 1450151) (lf 1053936877919060012) (lf 1450151) (lf 1450151)) (node (lf 40136939708425) (lf 123153758847072) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224435015574619766954) (lf 6493992579054663139336) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 647199) (lf 1053941275965161483) (lf 7231979461982978293816) (lf 647199)) (node (lf 7449600047) (lf 1008906378532044854) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1103483073708097556) (lf 7449747535) (lf 7449747535)) (node (lf 8120901689) (lf 828739301008474124) (lf 8120901689) (lf 8120901689))) (node (node (lf 963857191810515078) (lf 1053962166686400523) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424767508503) (lf 117656200593466) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232775721031) (lf 1103496268921569316) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326235) (lf 891794094777696276) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 85770363273244) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 117656200593480) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832738461) (lf 1103503967650562116) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 7674701301061115166742) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 810733703893778460) (lf 7305739405685070168100) (lf 11074183301)) (node (lf 32438613270563) (lf 864790088797077556) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829979607107) (lf 1103463281693196296) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943823) (lf 7453313342881852227592) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600842271574581133446) (lf 6711361547) (lf 7305793463174249873470) (lf 7600842271574581133446)) (node (lf 167129056133164) (lf 100063611781174) (lf 167129056133164) (lf 167129056133164)) (node (lf 16040845519) (lf 1130507970141470742) (lf 16040845519) (lf 16040845519)) (node (lf 8523735103) (lf 8191120057635816423436) (lf 8523735103) (lf 8523735103))) (node (node (lf 3825377289) (lf 8456536075) (lf 3825377289) (lf 3825377289)) (node (lf 9076653869361651925142) (lf 954868679756546112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 1130525563401519142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227943) (lf 7231889370199221420052) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 85769960865820) (lf 14966841503) (lf 14966841503)) (node (lf 106115624304824) (lf 1008918474770874444) (lf 106115624304824) (lf 106115624304824)) (node (lf 123710025162911) (lf 138002668650576) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342673) (lf 909811792090497050) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79174032212100) (lf 819749699509993516) (lf 828753596807315494) (lf 79174032212100)) (node (lf 1417261) (lf 918833285130944564) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1130511267736879112) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811059) (lf 909801897425715208) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 105561572507655) (lf 999907975236354118) (lf 14161191059)) (node (lf 1466419) (lf 100064014680118) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 1130507970409906202) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3285391) (lf 8191264172823892541452) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 7084324429206577840156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 963875881427320896) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 1130512369932877872) (lf 5973385289) (lf 5973385289)) (node (lf 3244337) (lf 8781532965983954173972) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 1053936877918699564) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 116556689080404) (lf 15235375299) (lf 15235375299)) (node (lf 15101313244) (lf 5682263782215928414216) (lf 15101313244) (lf 15101313244)) (node (lf 3277151) (lf 7453313352777456877594) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p39300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe261c4806f01aa323c5118d2a871334ac1c48d8b07b20ef41a68cf104a6053464743898e5a35d41c482811a8e229c695824d191e288e51281db144528961e1834d144705346784a0983ae464a453c3890e5a35d406c82c51b160a046a388a71a5622a41268c8e915305640a68ccf19e203e409e48a78e5a35d41c482c51b160a046a3834d19e209346478893829a34aa36dc2250e6220ac3b043898d8a0e2451988930db61bac50448938d8a225444991b70e5a35d436186950d1a031c0ef81db03ae37b46788d0d01e646a46ed914f114d1b6e1e2872d1aea1b141c489fb0d8628bc1318895112646dc0438a250db61cb48ca8d748db71b2c34b868d0db60f0c1c08361047e0f92453cdd10ac2151451146db878a1cb46ba86c5071227ec3618a2f04c6225444991b7010e28921c4d1b70e5a35d404386c30db6229c4568a03148e098c4548a3d078a0e24512c0c901ba289251ec72d1aea1b6c50886ef1491260e42a883291531b1436186950d1a077c0ed81d71bda33c4686858f1bb6453c4c18dd087131cb46ba86db14061b0c523826304ca22b445388a9236e021c8e182f707b2367c1c483c301be0cdc25b823f237e35821c4ca3d0d86291c3058a030e5a35d40ef81db03ae0ee46f68cf11a1a27d42c7858d07120cfc316911122da207a8e1c3c50e5a35d450186c3148e098c45391b7010e362c8e181df1bda46848d651c38d9646e61e18a2b87020f924c1c5610a8a28aa396c6c30dff023c8dc46db8e5a0f1436d8983236e021c8ca80c9019e037415582cf058a35846c5806b0dfd4656043807107860cdc1a683531ac201ac0fb82b5044a1d7c37e8725232a46dc17b91c3238b037c25b80c0a38734ac36586c90116023465781b91a1a066c42e51c183ee0ad48dfd1bd044946ee37e91a38e4a03028cac6cb07c9450603591ac93f31274240472d8db6260c1de83c1066e0d4c15582c5059635846c58d7500d607dc112875b0dea1dec37582dc8db7260c8db86c519e21b6c6f6872d0782037416585eb1aea14f44fc80ef01e64652396ccf100d2260c8db83c50e5a032406780dd05560b141658d8b1aea021c37f472d99e2260c1e183810e5a367a513c09122811cb60ab8dea8db733c40348983236e1b2c36286970d0e172c36d80890b1e343404681952376007c01980ef01f635d466789f9078a289c1e18337070204dc6cf832f0e5a087437a8d470eaa07d418c804b041d289e04691b7019203741558a25858a362c37fc6ff1a5527e603483bd07820cdc15582cf026e358441bc73303ee0894384c7030ec51b6e2e385cb0b82260c51e86c90d8a1b0c34a868d1bb602448a791bb0ac235d451289f9144e182c316881f0e1220dc36d8d0d032a00d424284cd0c011b6e2c683890db644424c1c6cb0d921b1436186950d1a031c06680db03be076c0eb8ded1a1a34ac2e585c70b1e468c6ed914f090215844c18a2503721274300481d90a220728dec76301821c0c39451af8d8a46ba8ddc6c323730b2c13c51b79a5646d60df86c50382070c6868cf1236702348d751b183ee08928d7c101032946b616d80c10ef646ae42687208f031b1436182db0ef61bd439080c1097212ec8cf46ff8d8a0b6c3bd87810dea1bfc390874f018246846f685e70bda07bc0cb91a3032234328d4cd0d1a56468c8d080850d8a1b0c2c78a2f13f6098c0c08739234f1be48d2c7230181468e0cb81990336333c6578059015d468636286c3098e130c8cfcdd1229e376a8cec0d301aa0f0a8cdc0c701920f0a8ccc3e50781465e1a58d9ea32b34348c9c6c5232302340ca518f8d2a1a34219843509b6156a1dfc4db0bf90ef61df80d90779463636182d30cc6462e06d83c08f2f16ec299470b8e161e5a8bfd17f0f3145861cb9160a31305dc0d05187863a21043c3c8510f0d460e3519182a30b1ad42118546a3070c2c197518183f600e23c8c8550f2145fe42a8784a2fb1414294517b826a0d128bcc8370d0545de27d8674a2eb1d0c3f2c8450fc928f651e86e7147545ce2ca838d22e31ff440287a08feb21543fa516f89fa18123f8c54708b61fc42c987090ff145b642288368fdb21543f6516b863a45a63a18789908a1e228b3c2fd05d6037a8b2c5070b29458e01980350c2945862df80a30371457e1cb86d8a2bb0b2c13a515b859209da8acc6430b6211cc25551578aca45562818526a2a7007c01a8414a2a30c9407e8126a25f0fdc897514f812213541fb8484a29b1a8c1c183930659452e16f91498eb6451e426877aa28b031c06585e6a2870e5436c41fd80ea10ca0fdc1fb03fa1a7a2acc55900ea1354219443180ea1354218514189ae121289fc4df01bd147e07f851ea27b1a3c34c855aa27712e4275513981f204a289bc5b7096944d63618b5aa26710a427387b7226321343eb512f8122135423e455f8abe1a442ac512d990a163c646512581220fc4892512b899e179603a83ef0865178e2f280db0bc544a626885e6a24f01bc074807ea24b1264266847ca247133c21851218b7e0e7436c511f8d2a1a2c1cb911d8b7e1b62319c63322370b3413c511983fe09d288bc8411013214440451158b6e1b62889c45b0b314446305868290a72154429510f8212063a886c5110a2600e2885c30707460e2a884c1ff059208c2883c5c30a0e164a227c423089d) (ReplayFast.packedGroup 6 0x1b1436186970d1a0f041e18381066e229c8888361044a037c44d875f19f61bf439280c1039a362426d84d71afe360430f862916a605ec61852018d960b2c51551ff8c3e10aa8fec6c3010a021c67d8d6323260b2c8fdc03304f947b666d897f057a01ac8f5c0c10e4a1bf43af91d3067a35dc12c91faa3a701ac3618225236207c46b182cb04f9327e04591ae910b0e244bf800b1a960af403591c7193a1cb40418d63110a474c64f80c10786033c8d7cd150382070c67d91af19b547a6362889b19f607346c491e58aa617aa8e9c1f701060af403586c50d861c8c39286f90dfa1da43af82270c3e35fc8a78d810c5209a41428d33049e09446bb8c7702d6361a442c00b1a96471c3968d6303ee32741c4897f057a01ac19b82250ebe1bf43928885193f020c0df80c0910b352c8e3872d1ac607dc15e806b066e08943af86fd0e4a3274041897f110a03024bfc6c50d8613142648d81229e35fa442c885113633ec0e08d14913702348d7488599b6070c68a400b8d960b3c00581bf1455002e1c491d3110a002a05dc6c3115a2284327889a8017471c39682cf0d9602ec1f283bd07820d4c0ef81d723da1b2c36481b9010e327c141897f23ca132c00591e907a209148f551e9848a47a205dd1c70e5a0b3c11a834b04820ef41e183c503be076c05d91fb00163254648814d18b947ee68a8c771153053466d400b810e0a0c00540bb8d8a1b0c05d84c50996132445491e3a29e373a8e9c885238e1cb416791e30696474c1e151f981de03cc5048cf8a3c7359436583e51a260ef41a9814f19b125fe6948d0b23c6066c4bf51f79a06453c6824c9f993e32540a78c90a3bb477425f8c86a3eb025c16d91f38e2e47c6427877ca3df024426680dea3db35dc36583e51a2a0ef41a9814f19b547ae0a98c6aa3d334640a68c7aa3cf0f448d651e599a6337467783d10996002a8f1cd2907a236728f0c72f23bf20f43924885847222128eec2b323590b8617087838e061e0a8edd1d91a16074466851d98392073467751d7801210aa005c2b30d8a1b0c16d91ad0ef6002c034806d0dea33646728767229e09a48e4c62919cd46d6042808719f1221616786cb2392076c4428cd51a1e053c0a68d35048231ba442c1db110a345466d814d048a31da442c389059e022c3c091d303ea075c0ed81df037e1b2c36382a10502090c36583e5077a0cdc15c80870d8a1b0c4428cf319a634a40798069099646d40608d210e4a453c37e8d1f0e5e47562a28136910b0ae404391d50ef61bd4390876704d2475c1e888851422195406051d799ba367403484cb0181475615c82dea3a7076c66c8d130486053c6b251cf90561cea8dac2b9010e13143148269234f469c3b451118d96031c8cc4d399a7231bc21f8d3a91530ae40438d811a7a376414084cb23591e0636191ce87131b2c36386c3071246d404588a90f020b3c88882a1239f07fc13e51118712474c3c091b71b3e34ac1a99110a36f0f641a583bc8f0346dc3c051c5866e0f148e65149a2920b6a3c0c8a91a8e35840f9806b236a022c3c08389239e362c16282911aea021c15a91d507860f0419b83d9044a1d7c41e88a70e4a47128eac389236a0a446ba82b5010e01ac0ef81db1bda33c48d080c10e4a1bf43af91b1066e0cf41de83d91b3d474e17683bca3a30bb41e051cf9152351c6b081f3236a022c1c4827f0d961b1c36182d705420b2c13e803314123434042919705961b0c8da808b04fa00a43c084b72342037c0ef8deca32f0abc03580c1235a1c941e286fd077a1d7c19b8224915346d41c4827f05260a5c6ba8d8b010e0ab445481bf03be076c6f68cf1234201a406087250dfa1d7c8cb8d61235a46c41e283370779465e45481bf236a0e241498d75010e0a5c6c582ad03be37b48d081db19e201a406087210dea1dec13f82db1a5646d41c482971b160f141e89197077947261e183c106960f92454cd2b23920b3c6b088a9239e323a454d1c9059e358406a88a9236a0e2414b8d8b052635d40fb806b055a09fc19b8225029a1d6c67886f5069a1dec6cf83d105b5473e8da8389052635d40fb806b052e362c156827f049a367c51183d1066e473616d91490449472e426875aa39346d41c482970d9628ae1e18a2b078146d61c486cb0d8e46d404780cd23960a9a8dac389238e34ac36586c7236a0a9c8e581db19e205348e451cb8712471c69582c507820f646cf81652393092464751b5995e0e248e38d2b236a0b14041827f0d8a1b0c147827d1a8e00cc01b8047141234340cd80970e2a1bd439b91c90782036c0ef81db090a37b46788ddb01e6163c0c051c987120bb48e3c6cb0d8e1b0c8e1c2a50552023c16591a88f030e2436586c70d86030c06380c907820bc43c082a523570aa48d4c1f904f91e061c480c701920f041788d8b078a466c06580c304fe1b2c36286c3014a039407084811bc634ac1f28c8f1bb646d41a58067011235841578780a267121c36286c3229e127c24e8dd11b86378c03684bb07d210ec8ca8ded09ae179c2f585ed0a7a44ca8cec84d0f6d465625d806d039a030439087250dea1bf43eb87bb09ce170c214516d909e1c8a888c14f19e10e261c48d2b1b3e05a46f54a3d818246ac3a44a2f8d8a2896046819094471b2c1de83c3058a0f92453c6970d1a01c403983612339)) (q (ReplayFast.packedGroup 6 0x24433a89f9099a449464c84811aa60a0c024848705be1f2e8f9809a8e0f213c38b40bb8712002c0ed889b0176097c1e991df236a221415986c50d8601ac383914f04ca28d46ec82810996073469e824f01821c9437e875f144646c2383c3890c3e07dc03588850566371438382dd03c70e2444286c50ca2193c90b89f9238e28cc0f18a028e0f0e2430f88850d8e0a0c4fe8ca48df30cdc8d843d38d8a1b0c67b8d050c3e453c681425fa3be076c44d91b50176221400583890d8e1314314825f19ee01ac30f8d0307a609fc140828319ea324c128805b18ce19d4045807101ca133c8958433016634041f3848700863424231844b0f9601ec383871287a707dc03586f884bf0e248ef81db110a002c91b889b236a18a436286c3243618a436286c31abe099490592350c521314159825f12c61c843b3826b02f6030212fc629098a0acc36182811a5a093c6a783d305c61dec37a88272476196c12f9238a46f0e248ef8629098a076c44d91b5110a0acc361806b03ee48dc91d86f50ef60b8c91fc6eb247b1bbc62c523b8e421d9c060817b04d948e63738b58a46f1b14361923598721b9c61b52339b9209946f05227994a099465646f985660b7613487670ed21bd437c877b0eba46c419b83bd078a0b72910c61913071a0c4c18806a437163c90ac6dd1871477e0ed889b236a02ec1c488850566002c36286c31a9233e4035861f1ad6453c1328d6d1ae613140e6858f01821c8439187250dea1be437e877b0e721f1c3af91df242a089490cc337077a0f14171521584fe1b0c362861f1ad6453c6b684c50d8e004c00b81f30302119c2308d2f032e193c04a8949193619d4072920980b602ba8efc06b098a0acc8ccc0c10e42258e37a877b05bd02ee0ed889b07122214159800b0d8a1b0c05d914f04ca258c8cc8d491ae633e46b684cb011201ac0ed82651ae607348ef80c1235a1c941e286fd077a1d7c19b8228a3bf076c1328d730b1e0734044806b23be0302902d2212445477e13f808900d61c8c39286f90dfa1ce43e3875f0452089c19b8013002e466c1e1818108c2033c0cb8487012a02d464d51998d86023c1658279242a076c36586c704a2096415082cb233131561348b218eba28fe427876892c70e2400588850176076c4b14a35810e076c13286c30d8a453c44d8d051aae37640e681f70996465a4c2d1df0ebd258e132889b0566261426286290cb220a437e875f12c6357c516c06b2401258e36286c312c630c4900858f19ed261604382650d861b148a7889b056634146ab8dd900d64804265921884cb136c90240bb87122214363921b0176022c132827f050219d407289f9130a18a41308dc51a7a2c8402d825101663214252843f1b692616361898493fb27e433a42658d8e19d490d80bb0016482c1c4888513f20acc36182650c52261662a86e718a509966ab914b2401078e0bd91968177486c043800b2416076c44d8389110a0acc36586c90d8e1b1436191c70372489c9198283145a27f451f9209130a099406e867502ee02ec67b8cf3146a078c8cb5233810e32646498c95240207048de40bb8d8a1b0c05d8a2d13fa28fc4c2862909ee05dc2408d04a44f1b1436184b7097e132c26491ed1b92373c048848109ee179a904c2b30d8a28b490489fca437002c9058389110a0acc91392151a9235ac63984c92436326c915921ea46307040cd80c1013248b6390884d0e29486e9169227001648546398d6b0116486c221843f1ade35a407284a5245f0174059522da44e002c90a8c731ad6471c90d922b888a35c290ac6c3011e0b2c13c9215238d489e0ed86cb244e48a616583c107860d341f252278016482c0ed889b0712221415986cb0d8e352490b80e9244209441508d2f03e6089c3ad86f50ef6488c64d9225850e0b7a911c08b00a202ba910c07100fe1b2c364805100a606ea90fc03d23ae01ec113870d002e1bd43db842a93f313344fc51ed898a13246e24703a43e48043b191d70e0632143de91eca43f1b143618cf71aae18a41f68b53186210ac0bd921d8f7e0304383872aa3af1d6c3b186f50e061c343de91d6a437002c90a808b24160e2444282b31a9235ac63984c9242e039490d80dd13f235b41f6842b0f6e1ef437a87030e1a1d8c03d8007044d486e0ed889b19f246d403883c301be0cdc26882291ae648663af81cd2375485e3638674a42b022c0ed86c3059609e41e18293069a096a909c0c10e421c9437a86fd0e1a1eec8ebd1d700f5484641e87baa413076c44d83c107860f1419b82e30ef61bd4390875b018208a4904520f852609e2906c76310021ef2905c06b00da3552904c17b19ed480e0f8827ca40307dc11351fd8a7e361a8f6c3ed085547ae268897f00d61b144fc8d810bd6481429e91e99afe46be30f83ed085d288e19b8a2293f3022c36286c313f1327e36586970d1a0d841f283bc910b2214045838912fe002c6a582bd00d6327c0df81db03ae336c67d808523d5327e442808b0016352c1c491fd2402358c90180d501ba46bc64f91eca35f07dc4bf82bd00d61b14361889b19f646bc113861f1afe453c8f48d81018218a439186f90f8e48146c4858f08ce481e1f38432a40b1b148f251af92fe0af4035875f0dfa1c948d780c0a407002c6a58389110a48046b181f7011647f44bf82bd00d6) (q (ReplayFast.packedGroup 6 0x19d2944c3a125124a7c95083a5252a093c94a824b252a1b2c34b868d0d860f7456c823906b94a5634b868d19ea0a0467d825525461b2c3619294a5430e843618b03254233d41408cfb04aa1a5c34692a3847e0d72950c3a10d961a5c34686c3049e0d7467e823319f60f741e38ba4a53f4a2436183ad07462e94627824f07421b2c1ee8cfd04660ce467b4c4f8d2e1b0c67a914d1566082c627528987421b0c94483ad07462e9494f86cb04aa0f8294fc6cb07bd4a7612383e0a5371bb4623528991360e8491e83a525114a6644d86cb0d2e1a343619296a513226c36586970d1a1b0c944929786be4a5656c929385f20f72944c89b247a1b0c94492918dce2c02944c6c307021b9c5d1523d8d2e1a343618b0306be0e0491e8ba4a4ff0e341c78307060646e693f92892372319c9468c93050a0a0c67a824919f54a3e129824d19f60a0467a528d80a20384945c06f00fd4a2667f8c7d1136337c9448ca1250633040a28d1aa5130a141418d37049235e293fd27f250f33fc942cd1b1136053466f489b83aa226a941c08d0d8a03ec0d48192a4ff49dc8dc927f0782076c940ccd1029a33ca93fc6c324f249f667e927b82ca33ca93cc381070629628dcd27703ae49d48dc83c0a4ef0b4c16280baa3730be4442c1d70d96221416991b8a4eb075c36582d701760b4c5155273860e0eb41c65271829a051c65a526f99f218a4682512da25a319a92eca310b9628a28fcd25d23f149b626e8662a4d71b0c3315269855a0abc6a4526789be179a8fcc2d701761b2c1f2918ca3ab01a46b98d6b23f207448ea526587da0062931c1db069a0f0a930c0e12445497e07d8a08996f32dc0a28cd4a4bb495c16986c3146a496e06d8662a4a701c40ed9252a4b31b0c33184b72359495e16b80baa4ab34840e18ce6a4a70d3409e4ca38606328a914d22919a207046695251837e344c0e081c319f2226c66c52198dde2842519d2191466326a927c6c50d8635b48a78d6aa49b023c16586c304f209f413f81f1232d492e36286c30902258c243803d013149260fb861f0455491e03591b10452187c6b552458182490e4c291b0a47720f43af523799b232ec0a38c72a4330a1c1418d2ea3c320f43874d398c52355a64fc6c50d8613142648d57229e3552511c0690182478409b40bb8176288a0f1c77b05c502ee05d800b193e093c0f14ca3863645fc1c64c1990aa1e6251ac3c110530e041e141e3946a02ec36286c304b2078c8a78ce7190a1bd60a68d2083c7096451a8389110a0acc36381e31a7a34ec264861f0cea31bc69d806b0d8a27e48928c971a72487a0f1c389110a28d403582b3001607cc0f18c8504be47b46e2822723ae0b762228dd683c707cc1c48885017628d4414800b05ba1b1c36286c301221bd430f867509c613344b1848501060a1c01a81e314120f4a37ac88503e601ac1c482b3044e1bd464081551b991bd61c484c90eb61bd438a8091110a1b143618ca3242e27e4266912518ba120463f8083050e012460c4ca38eb61bd438a804123ae110c21f814d1a46024436286c313f213348928ca30902020c1438c19890e026a414c06b05661b146738cd518ca33940f984c90c3e089c8eb8443087e33a48928ce285bb002c3468885146a48641de869701760d8416e83890d8648dc4148d6d1aae023c165827904fa0f0413f81f1037e077c0eb8dd91a0a132c0429196905301a41de833707120acc36286c3229e30641658d491ad6132430f82290dfb1d7c37e88290cb1306636186c5229e024434a868d0782036c0ef84850ac200dc13e8c191a9148de36286c319ce336404882cb04fa0f0401b80db0909486651a80bb00161b143619219246e339c66c8091248548de90c8a350176221400583890d8a1b0c91b809124763524921c2cb04fa00dc64f84850702490606d83c2a4771b0c362914f0d2e1a34920836124760b2c6b58d650c3e0cf457d52418d861b148a7809100d20acc1c0923b01ba0b2c2428d6b1a2600d41f384c90c3e070c5048afb026a10bc3dd91b5237548ee36186c5229e024434a868d0786036c0ef84850ac200dc13e8c199ad635cc30f8545183148de3618d6d1aae023c165827904fa09fc01981f1193e34845048381038634141e1808503be465c2658dd8a43302ec00582dd193d258e36286c30122453c2408ca5093a372216ec0bb00160b7466b89631a210b76442824f010e28d405d838905661b1436182dd0502335469e923b229e070c69d84c92431486e5d186e7174928d61c492370c52486c51a8a23098a022444282b32432070c16e82812477093c68742dd83ee01ac16e521980d60acc06087210e4a1bd437e877b0ebe48648d85237a43628d491b872d1a26053412c8c72a46f28d436586c7246e093c1505237a38e022c13f921b14460e242628089110a1b0c165827d006607c45049229232d48d612c8c6aa453070c0e48cf2a43728d45118389098a022405d88850d86486c66c808f059609e413e827f006607c46698a0919a207048cb521b81120acc31481f7049e335414091f384d2477e3b491f105bd28d605d800b193d28ce1408c96944702ec0058c9f0016344400580bb19ae258e12c814d18e102ee36581db245202ea12fcd570c3e371205dc1db11360e2444282b300161b1c36286c3236a477c12f80bb1aae) (ReplayFast.packedGroup 6 0x4aee2e18c3ea573075c95bc2c507814ad60438266a5670b0413e52978d864a5a958c7290e3a030425e84c3098e492c690479b90a21e6a957c82b0ed94ab68c980fb113649c465892ab82b2334a954c7df0f5e1c7a951c097253f1dbc94cc8010e390a5e04580e3052e482294bc1ff059209f2944c8010e014a1667786e319e148e694d8c58a3e71a3434a8556947b28f40f74d2790561c9a676cced19a6059c6324ced82aa05446354c1199da349c0a68c8a948f0f641de47f790a21fda421c8451085228639480c08fc733fc44d8cde8f03337444d8cfc8caf21443f1433f86060c72119c3030719064636286c304661a1c19f88a10cae226c5238d7919be01a468d81c30322036406d81d91b5a30446b3827d0f0200dc6a88485055e369404484c3247130463618c110cc636ba608c4cb2511064644d8a4719be346c0e180691af2228436586c90d8a1b0c0ca8191006600d407d81bd250a359c8f98c111b5e4a2425b84c5090a3692944c2ad010e03048f387231b1a213c3b4824304d207dc6a84c119a36337c364868d0d861a5493584d309be13746d38dad0c02368c2b085f50a8a30428f9cd791ace0ab404388a10d8a1b0c06e84851b4a4a241688d5103ee47ca944cd791ace0ab40438daf05aa13148f382431b194a1644d8cdf038601a436286c324fe09f405680dd05560b342408daf1b4a02242629239a3ce05346c6914784b231f262ac27d1acd291e44d86cb18aa291c45086cb0d2e1a34363836506be08bc3c0823507020a845064c5591421b2c34b868d0d8e0f145068a5906ca0d7c1178781250929661e286c314b1195e19f86c319fe195c62a83c514b3296491c91348ecf1d9c8a382da98ab1b2c343833f19fe195c523c3e111ef1b0c94446578cae03643438cfb067e33fc15882330d2e1a343618337045e33dc1ae836500d60e0462a82cd1a1a33cc0e283cb11ee2e948d686e30992342c1328d02941b1b0c4ff8a47074a283262ac06b19f246d40fb8b0398aa46c232bc33f0d0e08cc581865719ed2c0e67f88a10d961b0c3c08b03252e27fc52383a5141a0e041ee52978d961b1c947c23905412c0e67d8cff0d961b1c3618b03054208d467e83dd078e4a2652c8b1696071b0c58189fe8caf1a1c19f86cb043e0f8432b48a18d961b1c361808f01160a94450465799e60cfc67b806b0d0e33ec67f82b104661b0c0e283cb162e23dc5d282db235a0eb43bf84b7107a1d7c114926b0cae343219fc687067e47e467d5285846a0a82343c2330d0e49dc94282330d0e4a2417c83bca5130be4119868724ee1a5c34683c103b64a2412a8360a51349dc1e081db19a233cc11e928893e308fc1b04687a51e1a5c346868719fe27c41768a5904aa4a8a4f8c68719fe4a3c34b868d0d86291c1d283ad141a27c41c092a29607291c1d689f094b31b0c52c83a3075a2e9252cc6c316060e9456c468784aa226c36583df0d2e1a341af928f0d861a1c56c8ba5075a4a5c66f46878d2e1a341af928f0d861a1c1d283a316051a1e34b868d06be337c94b824b0d86363436586870d2e0cb452c837716014a5e6c6833d047e3542947c6c305de27fa942c1d724eb0be41e0523d907a1d7c8d85239874e2b12119c2330d8648e489a51b987c22c5a515c4f70ce922160ed8360867f49dc36581d7145508ce34b868d046649dc19f91b911364a440eb927506c20f0411f8884a3730cfc67e8cf302d234224b8c82b0f331c9c060433f846649dc13f872d146a498c0eb8cf319a24a3c67c430986060c6a119c971061235e412a8971046633fc44d923d0dd64a62184c23312e233fc13f927f1ace0c243cc88550f0a0a048dc830306360d9c94c83d11a3508ce4b883090f3a21143ca827f066e0c1c119889b2522337c93f8d67250a354494f8d8d067e4a5a94fc235047634dc1408d78a50b0cdc948827f24fe359c44d8cdf067a363494f82811af2094c9428c7ca54f337c952c14d1a354a866d284c51b5d49fe04686c324fd4a7e6c6808d04fe1b0c69b824d048e31f46bc929f19420a0c6b381f904f54a7e44d8cdf250633060a38cc0a52f0d0c44d83372522337c0a78d1aa52b1b9c5585291a4ee49e60eb83c284670c1c19b897106121e7442287950f3221543c2827f19fe1cb493b83bd078633e40ed8cd119e608cc3599279067a33f4947d28f25130534633527999fe0cdc1de86cb068645361b38c4f85f20f92119c6cb189e081c8a68367067a0f941198cf6a29b1b0c67e831b07062aca4b8c27f0d864a248a68337075a25cc4b8927919f209ec13c803303fe036467b8341027a334293cc6c312e609fc44d927924ff09ec13c803301b2464a93cccd906820cec6a482431ac9453694483a10d961a5c34686c324fe0e948a6927911364a5a93cc27f0d8633e494a808f24f149fe94483a104fe1b0c4b9923d113633e494a927983e209ea8a6c6c3229a0e0490d514d8d864a4458143098d2e1a34361927f07424a241c88309060e0c0c94a889b247a0e948a69299046a49e41b28ad8a29b1a5c34686c3253e49e48a6835f14b14a7e36586870d2e1b0c53c8ad906fe0cb294ac27f0d8a1b1c3618cf9011e09ec13c8021006e07e40ff80c901ba0aac16082cd090a33d467b8cfb1a1a3414143806b044a02242628c930ec602cc40084870f92118c1f58d01094a)))) (q (q (ReplayFast.packedGroup 6 0x9fc4698ca6a65f021406c80cd0d86359c13c829104fe234c650532b837e17442f88d710476036436586c90d8a0a440dc81e913a94b7e06d80d9019a019c36286c308a6121401b83e707e209f46b48d49264a493a8ffc4cb037e019c04280c10e4e20ac3d48725107a1d7c3dd8721109a1c5467181db01b6033436286c325be453c2408485090e0f9c8ff83f109c627e49959331265e32940cd924aa66302146a98c990086066c04c532f80ce4cb630f9200a657019c6888d1f1a3a4c9630f92e0a3ff033406d86c50d86338c0ed84cb037e019c04280c10e4e20ac3d492df090a0f9c8a78725107a1eec9928d111a46347c22191fea64b1e9c67186c90c021b0c06686c501b6076c26581bf00ce0214060872710561ea496f8481090e453c390884d0fae1c5499286e3070e0ec45ab8b4d03d617d4925861f1ab14c966d38da30bea110c27352df837e1b1436192df262a4c946d253158dc60e1c1e783b0a5bf1b1436192df1a354b963148b44a5bf34841c386290b1e2d12671c7a7262a08ec0df80d9019a019c3618cd119ae33bc04292e525be338c66c827d006e4a9467882bd264e036c069868d0d2a187c672855b08714ca606c8662a64f46f41134ce3a62a036c06c86c319c6198c6784ce3a62a335c15a87a719de4b7c11d8cd10d8a1b0c6718ce7264b163c90ac6292429338e97280db019a019c36286c3229e121467283e707e2187c671843f08561ef4975c8010ec6089a3d3d31503ba077c66f8cd30f4e0f2466e83cb04aa336a3d3d31503ba335c972823b19a202140ef8cdf05761a5c3468365037e036c06c80670d8a1b0c3d38227264a198c66d8cf10c3e33948a78ce7098a03043908723109a213c38a876925d633641c3862904d94c9611d8cd1010a337c0df86cb05ae0f8447b92a519e2194499052e581b2033436181f103ee09f466c47a780ce4c540ee81df19be08ec6688cd725ca0aec3ad884d0ef61e9c17192d88f4f077498a823b19a2021466b81df19be0aec0df80670ec6200439480c10ebe20f43d3876b0e3a4bac66c81f7070e0ec413686550cd233c2975c23b03ba33440428cd301b203343618279052209fc4698c90a5cb021415d81bf01b6036406686c50d864bac3b1875b0ebe2004426883d0e521dec3d380c1075e0e1c66c827d04f200dc13f848505b6339c66d84c509724b92971c6c50d86131426492e2a64718a46b35321857a019c974531f85e61cb298ec64d01754c6e4288835906a1a0a98cc2ef04f14c5e04b9299a5321d8a98ac13300ee3042989c1f7070e09fc13352ed8d8a4bb41d183a716914c463628ad117160eb4587530f870e0eba986cb1b26171b9c58c4c5581b2033436181f103ee3152983c44b1b554c1625280b099db14f42f685e291a700f40cd8096876735d49558d468477234c1d992ff0766076444d92c5260a24bc8d0823a925f1b24362868d0d861a5404380830112344c64d8d6d249e453c4fc85450ac218046b785f5125d08ee96283b325ea0ecc0eb889b037e033403386c502a633b40a68d191a364c1c65a82b7007a03ec06081930e42065c4268715012e0a0c11d5309856e0ab46bc5307992a4a0c65a530583b20ecc981c14d1a514c063148dd8a5ff053468851a189964a948d052fd857e35d211dc23b1a294bee6b3833b1ac94be61e582e2a5ef369419d8d94a5eb053468943b391a605b40c8889b19ae4b1466c83b3066e4bd46738629254a33c297ac0db01b2034c06686c50d86121401b8230a5c310fc21543b39136076467792df03ae337c4698cd7258a336415b8cd3037e019c04380c10e4e20ac3d492a519e21b8c1d983c90796337411d8cdaa56317d427652a581b6036493548d383b2075c44d81bf01b2019c46992a519be33bc15d92df25624b840608725107a1d7c975c0d9019a1b0c8d8822524063362958c89b03ae4a9466f82bb19a6234c34b868d043e0d9403386cb07c2336c1e588c725d54a9646981d9113606fc06d80cd00ce1b1495282bb19da053465a8d29250603ec64a81930106065c979876310024ac2979c0d9019a1b0c8d882252406344a978c4cb23414bbe4c28228a54b075c95252ed8d8a2bc41d28abca5c734848a78d1ea5bb20ac3d448d3a5ba075c44d80670d96334c66f82bb25c60f8496c83cb25d6234c1d68902a5d7226c66981d719be0f2c0ec8cef25be06fc974c0c125cf1c840f1c84d03c54b8e44d81d919de4b7c0eb8cdf057605b40c881bf01b6036406680670d8a1b0c97080c10e42213438a92e3192200f46768cb101f6064c0cb8099012e121c13f848124fe339c66c848b0c524b96674866b19e14b8e44d8cd32506056465852e1810e020c66c829119214b7e36286c30986131c673914f19c94b760eb834125494b6e26180c0a5b335e41a08cdaa5af0b1493c52d594b22c5a8b6c019018245b437b52d390021dba968c1db06b946a63618d331ac6023c8d4434d869a291a967d2cf1a194aae0fc92aaa59f0e1c6ba47ab839602143d547b5907a1ed2966c2c11a914b2e07c92528f7f1ebc3df429181161b0c14882788f570ebc0bf87ab10021cf2964d22d018144c606084ed22621c82963cd63070e35e2962c08f252d4aae361808f051e09ea676c147255530466768c10a587478438c52c1870e099a95fc6ed17914af628385c30b29) (q (ReplayFast.packedGroup 6 0x134c9bf526580ce1b0c25c80c10e46198c42784dd0dee49946e753818cce01c49bc938526be0b4c11d83c124c6163c0bd808527024e1c888c09109b2037c17e9110a70f374c25e9386a7034e1403893790b1e05ec9c0935d097a4dec6e953858cce05ec2c7807126f2131c9c280850d921b1436386c3270e024426c8481090a121c1f383f1096a024c9c482ab05a64ddc99d53898d8602140bd858f098e4e1c26c8662a70f08ec0338da505a60f0c19b83532382355a9c2c66727014e0e27d80dea70301c411d86c90d8a1b1c361938101221364240937b090a359c1f882d324c612d406f80e322214e06042823b0d8635b46d2808f0596465e94b8279078209f46ab827f03e2465c1768d80a6f3163c1c3937926ba0b349bd926ca6ff037c335937d81ca0aa29bdc08f0d860b3413e80370d8a1364242526d8d8649b46e25379870e05ec9bac667098e163c042823b0d921b1436386c326e6024426c8481090a121c01b83e707e212d4049937526ee4db4166827ca6ef02148cac44323294dd636182ab0562037c13e80e31ac54dce03386c31ada374c0479297059a09f42218d5703f20aec69e9357818201049ab53719bda15146784c0d8d2a1a3420f85610d8a359c66c8d731aea15143718c0ca6df32bc4fc8de2a67736b46d38ca10b1e4cea9b6cd73193635bc2c789f91ad94dae6788daf01e60e1c0c253699ba2347c66e84bf0336258a9b3ccdf19ce22a49a353018dc64c02395c72b0181484e1c386c324254d96677858f19cd4d8e67884c519cd4d8692784c51ae9467e36286c3233d4d7e36286c31b4636b48a7858f1b494d76927858f1ae54a168da86c526ba2d240c280f325094d76967838719b235cc37185450ba94d6e37183b4a6b303049abc721109a1c3403d5355890e12029a9cd13033232ea3d3c48709cd08ee3d3823f04754d46033803b00f54d3e34a85c10d1a107c2b086c516922cfc2c7934d8a8a339a9a5c19124de34329a4cca7195e163c9a3c62908cd4c1606380cd26094d1636286e30b1e275297ec2b725f94d0e06093418e4221343868067267f010c21f807aa26312146b64a0d8bea44c211dc7a7141a08ec6bc92a5001508ee506823b12fe4a946c5499f8336267a909c6290dbe2d6a454c2b7070e005400b818508be09b211dc23b0f4e4b148da8a0d1ac60adc0df806701821c9c41587a90476283467d87a7037e4a946c58d15242636240ee88a8a4274b146b182b7070e1b8c1d883c9048635da506d2a5141934760339212941b28343d3800b1a364cfc3d392c500164cdc506823b236a06fc03386cb0d8634ac97180c10e4a33cc68983e1107a0e1c58d8b170f7618a468e533f8f4e283400583cd1a35347697180db019a019c36286c30c9e34848a784851a3e0f9c1f8842b087e3472947d14f1bb147b63758c38a34315145114a0d8f4e4b1436586c723424a9400583e1266e4a3c5064cdda3da37442608dda941b08ec3d392c5236a06fc033814d02ce4cfc6b88a0d0502337299fcdad03ba337a506c3cb13ee28348d68a110caa343299ec721018133763d3816519ba07746a282351b394cee4fc8da499bb05340b28cd5046a337299cc00700f527de1e5838713ed46868d0823b0f4e4b148da81bf00ce4a94005933701824cd4390884d0ef64be417183d1046a363299bd3090562359a99ac0c123321c84426877b25f2359c1408d36a65f46d467c932b83ee4c9a8fbc6c50d86130c26391f6a5c303041e592e6a5bf110c27651ff870e2d023d3c0db01b21b0c33187a699c71b1436184c3098e36948a78da28f4f338c0ed87a718ab315415e82bf1aa131566b082bb1b5d1e9e3d388d39a56059c6f547a799c6076c3d3823b0d8a1b0c4698d5f1b5a342c62a8d73070e47fc26284c923c7478c6ec51ff98aa35cc0fb823b1a1602140df80db019a019c36286c301821c8c392884f107a1da43dd826d0c5237648a784851b9e0f9c1f8861f25c2370262ac23b1a1602140df80db01b2034c06680670d8a1b0c13e803703e212146ec84c5264e187c2198dce91a7338c0ed81bf00ce1b2c36284cb11a60f848ff932b010a0304392883d0f764b7c62a8d111aa2355c6a586e3265d4c861e58b8a98ab4c8436581db07c2036406686c50d8607c40f98c5504fa46a43718d131ada4cbe1e5858f17154c8626581bf00ce02140608725107a1d7c390884d0ef61b2c0ed83e1044a0cdc99a86e3265e4c84690858f25d94cd606c80cd0d86359c6bc8279266709fc16f532f8dc64c841e5932f25d94c8604284cb0d8a2e2c990932f8b1e3602995c6cb19c6076c1f084cb047606fc67b8cff19e633ec37183cb12064c828ffcce303b6234c265823b037e021c8ff8cf719fe33cc67d83cb2641234e265823b037e036c06680670d8a1b0c469819119ee4cac8da8cf924de0304314914f090a1c941e98d0307ce0fc441e8d010f764b82995c23b037e036c06c80d3019a019c361827d052200dc0f88c9301064c9c30f84331a05234e2658ce303b606fc06c80d3019a019c361808501821c94393883d10561eec3af87ff23fe4b7c4698d111a36348468986e30b1e09f42ea803325e614f419b814091a7132c0df8067010a0304392883d0f7647fc96f872710561ffc390884d0e2a338c0ed80d9019a1b0c99786e32656163c6b682790522) (ReplayFast.packedGroup 6 0x315403380c10e522004416935d1a92197630f865c82fb0244042823b0d8a1b0c6ba827904fa09fc01b81f90906351c24391330082026c65741798b1e05e49cb80250b1e376c6da8d6d02f20aac97881cd010a019c060858f039a1c9c41587a902f936d601292f1010a07340bc82ab00ce163c0608721109a1c3406792971bb60b2c6d286e3262a4e0412f912b1b6a010c03d844b1bad4e060608729100220b432e4179a62a00942c78ddb25e20734042823b00ce05e46b682b927124e046d283c301821c94393883d10561d7c3d49387271d4e066b683870dc623ac47480df01d64e029c4c0250b1e376c0bc8d6d05724bc40e6808500ce0304012858f1bb605e46b682b9262a08ec392883d0ebe4e2c9c48da4a7171c9c41587a91bb60ae40e683870dc60ec49c58d81079634829c5c4cf047e4e546ed4179804a163c6ed92f1039a02140bc938ca62b00942c792f1039a0214033938b05560304393882b0f524e4c6b69315272f49dc6d2539584be2d5a9c9d2f1010a073403382ab01821c84426877b05960b046d29131a26236029c5c58f004a376c97881cd010a08ec033938b271a35b415c80c10e4a1c9c41e882b0ebe1ea49c793931b4a4e1c1e153939bb60e1c3718dd30d92180469093918bea2d329c7c2b90476355c9c78da507860cdc9c2538f857207340be538d80ce1b0c047929704fa355c014803703e20af4993843304bd4e2e2c780251bb64bc40e680850476019c270841f02f235b415c80c10e4a1c9c41e882b0ebe1ea498a935f27130f0c19b93851aae4e1e1a9834b26ca054c6ca538580ce46c298ac58f262a376a9acc23f0ce94c560e682b90b1e05f698a8d2082f3035c06880250b1e376c97881cd010a08ec03386c3252e09f46ab803303e20af40608725107a1d7c1128337027a0f0c9b283411b490096042823b00ce1b14361802502fa05e4048914f09b24dec2428dcf1ae60fc46e08043087e4d646f089f9195a444415582c705a236246af828303ee099c03d91e10ed5444604884d90d8a1b0c8885359810a019c25d926b05560b4c6d681cb26b105e6333817d1bb202140338de1097205e415582c705a636246d681cb232d05e60bc926a9a8b12e403383ed1a894e0e0338d45888610aa0bcc17d1bb2378406880cb09ba373c1f68443270a36b40bc8d731a8a47060e08d2883c746c40f1875a9a8b08ec1e0844302fa3764012808500ce351415682f91b11351625c938282f308ec1e183370782021403386c3252e09f46af81f103f23514020807b0e1a2134379801902f247029c2c17d09ba373c22180cb01a212e4012808500ce072c9ba8d73056e4e0e06087210e46213442787d70ed213a4243845b0912122c1358dc1195a48be13f922ea6eb019c361929704fa357c0fc82bb26ae35120bec66702f94db603384c723764d3e03387bb0ebe10ac21f92011aa5498e2c781cd010a019c9b6924f1ad200f4263937482fb05f416982ab01ba033c2c786c50d86498c9af8da51b4e1204242848707ce4dda931c17d058e0aac06e80cf0b1e073404280670d8a1b0c931914f0902121424383e707e24d3c6e48db9098e4d0a9bac43f26b14d3e0e6808500ce12f49bb80c11b661c842249339909a1f5c2745303887e3472931c0671ba6360425e919781821c84426877b22630f34171417d8d864dfc0be4b3b8d8a1b0c898417da4d600940be91970b1e073404286c90d1a1a5426e84d91b8a4e1c2b09365269e15142e386011675465e2c781cd0d86198c042823b0d86034425b84d91b4a465c6b6417d8cce05f2898c09122231214015937499c71b0c047827d00524ce20bed13102fa0adc981858f039a009404280670d864d946e980f3097a03043908723109a213c38687d70e721da40bf86631ba6034406584dd1b8a110c931911104cd05f62c781cd010a1b14361817d19c6024426c802b09094c0e2c7802504761b2c36380712606134c335933926ea35b46c0938101be022c65382a50506220a9c0cd811ada0e8436586c701ca34841f0937d994e0a949bcc28313ed4dd636286c301224e0c24053398d961b1c361808f04f209f406f81f926f94c0e038802519c60adc89886c30cc602142c78dd3039a019c25e80c10e4a20f43dd8723109e1da439c8721109a1f5c38680710476034406584dd1b8a110c9318267222205fc077801524db10a4932c53d027d498e0339338a223065c36486c704fe444405780b500ba12aa888cdd3097a1b2436384b1194e025459885c709cd338e2c781cd010a05f49bd9375249d05f66e984bd26e649b2012c17d004a4c0c677402582ee05ec0428067004a4444271926305560b1c16982cd2676359c6718d79007a0a0c9648096a32b00ac06f5111804a021436486c50d8e1b0c888809109b21204242848707ce0fc425a809324c60aac169933b232a4d7a931d1112263136493551118b1e05f437a9364804b163c36286c3070e4de401480250056035406b827d226105f60be817b04761b0c038938124ca36b4169926307860d4c6af911126ff134c331511184760b4c1e183370782019c8e091111bb147066f0808509724dfc8e08d72a6ff378425c80850d86023c13c924d05da3622932c08504761b2c36386c3070e35cc0479297059a09e49bd827d1abe37640f881f90576351402092651bc2))) (q (ReplayFast.packedGroup 6 0x187c11588e1085a0cdc1a0853d028633ba394c02502f237b436186c508b2453c6e784c9012202146b992971abe0af430f87291b5a072c6e086c30d8a453c68e8dce9b831b0c362914f1b9e10fc2218dc1224a37826dac61f16a50a46160829088b300940bc8ded1bb2131422c8dad1b6a49166af800b236e36740b28d289b6b00940bc8ded0e5235cc15c80bb010a08ec03382c5078634a419b81c124891ca6042823b00ce1b0c04792970596357c13e83c3057a07c419b82250ec6200439491c10181116601281791bda116496292131ae5116601281791bda131404281cb00ce0afc0608723109e1da46af84591ae618a41c381f704d911660bc80251bda131404281cb00ce0afc06084591b12197615f919688b3023c391884f0dee1c84426871502f2021403386c305820a4413c827d195a09fc0f8803d076b4e2404b845902fb05d400c417982fa00940bc865d076a36bc15c809125e2073404280670d8a1b0c06087210e4a213441e87150fae1eec6da800b1af24d7c5018da7264a4cea8f9c283260536d601292f1010a07340be81790cba0ed46d782b900ce0304392883d0f761c8442687d704760b0c8ca8db523e608ec8ca86c30d8a453c364938b2722280e048806714051e9e221809100ce1b1436187a69b6b08ec1619195010a073415c81771b6a47ce6d391b711d236660b28d989b6b0b0c03380c10e4221343a486c30d8a453c11d926300ce367e0608721109a1f5c392883d0f760244501c6c50d86110c27684e90b86121c21483e709050ed60e68085070e47cc16182b704ba4bc403380c11b3e1c9c371882b0f524e4c1da83b11b6a27e436586c7054a280c11c824316ba28cc1b88d76a3e70adc978823b00ce0304393882b0f5208fc6cf86e307624e4c8f98db59b060f1c1218d988f4f4e0c21683e70b861e9c2414d9fa5e20adc03380c10e4e20ac3d48725107a1eec390884d0fae1c5436186c5229e37446c593311b6a0ec41e382431b3d4cc604886c50d864dbc6f1932585061334981d35527111976012817902fa19749818daf01221b1436180dd090a0fc41f382ab229e4bc40e6808500ce03043908725109a20f438687bb264a0b149c0936d0c3e4cfc6a95325804a36bc033935f1aa24c946d0530384ba0e8417482d491d34654691465d82fa00944748daf05721b0c3628179229e024497881cd010a019c06087210e4a213441e87150ebe19749c09393260627e489284cd0902121424383e7269e187c9988d10a7271b1c2718674a70302ec6d1465d804a4bc404281cd02fa23a46d782b900ce0304392883d0ebe1eec390884d0fae1b0c3628179229e08ec364919527024e2c32e8b5727264e4668f860127214e4e221861f271f4ac4688465d810a073415c8067018205dc32e9376a7171b0c362914f047636d49c3cda307820f6468f81651b254e069818dc88cbb1c84426874904761974931d2630bea347a9bbc23b1aa20f041ec8d1102ca353a32ec729100220b415c865ca6870cdc1e1519581221b143619194a6070ae411d80671ab2369c0fb861f07860cdc11552639b460f041e281ef1a3d23a6012817902fa07340428387056e498c37186c7047647cc33a92f100ce03043908727109a20ac3eb87a911d20ed28f9c4cd167523a637186c30d8a23a4048823b0d921b1c8f98481090a037c59d92f587e2038c25a51f38dc61b0c362914f16ae4bc426692f50c3e47cc6ac52f59aaa0ce412a8d92a3e7110c27685c323e62cfa931cd6103ee0adc36186c5229e0244978806701821c8439187250e4e2134427883d10561c343eb87690f761ea413392631b164d0414183f1195e127c24152638d861b148a78dd101224bc411d92631b6a378c8cac4cd01d646542424db580ce110c6da5263876a0ce412a8d9e9b6b024436286c30b96171c21484e707ce121c241417d847605f46da92c51ace0b3c1e1835323774bd466c4db5804a05f46d7817901224bc40e680850d8a1b0c6da91bb01ba0aac165848526be35441f8861f260636828ddcdb5004a05f46d78179012208ec36182792376315415982bd07820bb46a551bb8d8a1b0c048827d006e120c2438485099a09e413f914f25e2073404280670d8e0304390884d0e2a4e1a6d7c3891b5d36d60be86c30d8a05e48a7802525e2073404280671aea35246b382bd24c646ec6da5263804a35d46a482bd26ba05e404886c50d8603742408485090e0f9c1f8937724c536d63af82bd04760f0c19b924682fb05e4048802525e2073404280670d8a1b0c0be80dd055612141f88db5258a4d749a18d689b6b05e404886c50d8605f406e8485006e0aac6da82c104f609fc012868d0d861b140bc914f012212141f8848125e2073404280670d2a0304390884d0e1a4d04371921709c627e49c084f7169a170c2ab8b3ea703021403380c10e42213438a86c301221b14240848702ee02749258c990c3e4e029a0c0671ba24cfc6e14db5804a36d46ba417d82f2009497881cd010a019c362817d258a4d7497e80c1271644949a08d68a7171b1c9ac417d804a0e8462a86c30d8a05e48a7809125e2073404280670d8e0304390884d0e2a05f46da827904fa09fc01b84850906133424393878cea0a449c39389807a026a9c3cca91932329422193158c3e34726dac6e3004a4bc404281cd0742) (q (ReplayFast.packedGroup 6 0x17b42f5853d04520adc04281cb00ce0304392883d0ebe1c8c42787690e4221343eb838707421704365918f03ee09b422d8459241e0b1c89d913109ee0f845988b09074e46c2898d23319d10b1e1639130a41f37441328cf088b3072c0428458a26344441d0823b0d2e1a349358dd100ea099464b836519e20d04462511189b6137c6e847cb84520e1c3e5921305ba1b7c5934ddf80ce354e004807a99db097c99547cb804a1b0c3e58ced1bb6137c9984ced84520adc04281cb00ce0304392883d0f761c8c42787690e72009411d86c51152483c06e82d11aa617aa3e5d11104520adc04281cb00ce0304390884d0ef644c411482b7010a072c03380c10e4a20f43dd8723109e1da439c8721109a1f5c1c3825d0742009411d86c5115233b41e687cb0bd60b5429e8429088a199c6ef511184520adc04281cb00ce0304390884d0fae009411d86c522220b0c9078ddb09be199c2f38dd30bda4b7a907c229056e02140e5806701821c9441e87bb0e46213c3b487390e4221343eb870d070e009411d86c50d8622a43e58443076a10a4243845b091614f49a888e304d617ac13f80cb09be02cc6575111a22219a46ed511184520adc04281cb00ce0304392883d0f761c8c42787690e721c8442687d7070e009411d86c5115233b41e687cb0bd60b1c6a9c53d267610a2676c23b00ce1b1422183b50852116c29e826d0bd607dc26f8d608f9708ec03386c50d860f342f5853d085211143318dea879b134426f8de2876b019c3628443085233b427342298396009404286c50d8608a42298091229e135c2408485090e00dc1f883b513524dec13e827b058209fc6a9919f1afe36cc25f804312c61f2c1e64d538d861b148a784c90976370c9b7934100864b0c04d49a981221b1436184d7090a0fc411d8453074205b436586c9249e35a426484bb087e35d46b789f92222326c0dc82c71a260f840cd8d63079626a21dac6c50476135c2f5853d01221b0c24283f107ce00ac01b914f0742019c1da929726f609f462a82c101821c84392884d107a1c343dd93411aa6338c6aa4d5380ce10a4217843f0c3e354a1dac6c50476135c2f385ed01221b0c24283f107ce1204243845300ce493c6b483b5087e1edc3dd884d107a1f5c39284e7018235bc155911125f908a6012823b1b82483c1148cdd098a099437a93628453483c15f81cb004a021411d806701821c84392884d107a1f5c3dd8229258a35b497f8d6b04ca46ea97fd2c500ce1b141f683b509a235bc221922b89da33b421443b58476019c36285eb0a7a48ac2144229a41e0afc0e58025269e05f41148025039602141da918f8476355413292ff19ad0ed604782bf00ce0304390884d0ef608ec36183b501aa338c1328d3b231e4ccc13d518f806e463a69dcd8702aa336a671c08f0e4a20f43af8721109a1dec15f823b00ce1b0c6bf83cd04fe09ec01981f1044a0cdc1a0813d19c90f3615f82db0796347a1dac08f04761b2436286c304f209fc1da84db0bce338c30243b58e4221343bd82bf1afe0f3416d4229811e0afc04281cb00ce0304392883d0ebe1eec11d86c3083e0ed46ab825f044e08a40f88017066e0d0413e842f19ce035429e8142876b021403380c10e4a20f43dd823b0d8a0fb41da937301ba17ac29e8d3b08514dce0478721109a1c3403386c304fa07e4696804100f634ee2228d5c876b0fb4047806701821c9441e87bb04761b14361861f085e14f42f580dd04fa07c4993417d811e021403380c1004a08ec36182c125560a4413c827d04fe00a40f8817d192e0ed46e24c978d921b1426d85e701be03ac30243b58e46213c37b8721109a1c5404280671a76329402083b482fb021403380c10e46213c37b8721109a1c5464b804126da355c64c83ed02f94db60338d1c992f1c8c42786f70e42213438a808500ce34f464b83ed007a05f60be8096a69f0afc04281cb00ce0304392883d0f7608ec3628d6d1a924d546b5826509b64d3c66c53558476019c36283ed0c3e10bc6a2853d1ade13442f5520f804a370411d8ddb241e3374132889319e1483e6ba808f252e35841d08c550396021411d80670d8a03043908725109a20f438687bb241e374413284db19e24d3e2f580f306824cfe29e8a22a41f0fb4907933b888a37aa907c08f0476019c36286c3085201ec29e803d008217ac6578d4701ba483a1d9c725107a1d7c6ba808f252e35841d08c550476019c36183b3058207cc13e8225005200cc19b8341027a33c26e0c6c309be3704998c2d10cc5370611d84df0cd2498c6e0933104ca49148dd5331a64a371425c86671b914c9626084bb2607199c6e9526385620aec6a54dc18476137c0e5808500ce1b0c0608725107a1eec6e09263238235aa931c6c509be17ac29e81cb010a09949228d4908b23362922c6c323830b343314dc18d8a08ec26f85eb0a7a019c361872907da10a42228663059a35c2394c66726e5116607981798682288a012c6c50d8600940bc8459229e373c39488e11b5a47046f6924505721324042806703ee347630f932691c302140e583871bda0ae436186c5229e373c264809100ce0304390884d0e2a23846c493931bc227e426691f31959238636186c5229e37046f68dcf09920ae403380c10e4a20f43dd875f047e37b415c8dcf099208ec0338d5f03ee) (ReplayFast.packedGroup 6 0x9411d81750e2f368c13292a685bb1b0c4d2417182fa05d40b882dd2276002c6d581671a350b760b8817d02ea0094042806705ba36bc26487030e2e1eec41e87250182070405d8d1a85bb1f2c0b886c5047605f40ba86c3164623a42608981088a10fc16e8dab0122121416983f1167636e24c0c17d02e21f2c59188e9098205d40b686cb0d921b1c93582d3059a369c6bc8da51ace27e465082a50372346c0cd828313012c8e3338d59055e360a474c17d02ea1b0c47484451b562696169866291d30094362823b02fa17ac29e808500ce23a406087210e4a213441e870d0f76354c21448e982ea070493582d31a351f2e0b886c5004a08ec0be85e70bda17ac29e8175272613be22184bb00ce49ac16986f508520f9c1f68b2d1b4905c611f817088f70d4c1e1417182fa05d401280850476019c3348daf099211ec59187030f7620f439280c1038205c46908d1b058a23a20b8c17502fa19a46d784c9010a08ec23d8b2300ce009438187bb107a1c94060817102f607043db884d0e2a05b436586c90d86114c3e584ef012600f404c845b03722692381c4c9083e1b1411d85eb0a7a019c38183e707da2cb412f82dd08592cb636286c3165702442424b2385560ae415e8c55078235246ac83d9011e03ac45380de8e071324362823b0bd614f40338429085e111430f8d5c88f705d40be86691b5e132436280250476179c2f685eb0a7a021403384430e0611ec591861f16560ae406081c11a212c8e033817d004a1b1411d85eb0a7a179c2f681750cd236bc2218b229657107c36286c304be187c04884851a9200dc9594b2389921bd4216447b8992107c36286c30e421c94426883d0fae1eec2738429085a121c1f3847b04bd1c0e221817502fa19a46d784c90d8a009411d85e70bda17ac29e806707da10a437ac7b7109a1f5c276417d82ea009426d84df02fa368c05d823b01ba05d401284db270e05f60ba802509be13440be8da7017608ec06e8175004a13440be8da707820f646cc8d2282fb009426f84d10d8e19d40ba802509ae037411d870302fa36941e191b706a636540a98ce682fb1bd40ba802509be36bc0be844316451bd6381802509ae03740ba823b165636941e183530de92cae25b808502ea009426f8daf02fa0ae4033817b01821c9441e87bb0e4221343eb84430d8a0fb4915470382ea009426f8daf02fa0ae422184d709b612dc042816d00ce01dc5958b2d04be1c0a596c02509be05d46d78b238d8618a45914b2b82ea009426f8daf02fa0ae426b84b701ba021411d806702f60304392883d0f761d7c9bb81f70c3e351411593431b4905f601284df09a21b1c0be86748e2f0acc15e8d4a82fb03740ba823b02fa4b146b383c3236e0d4c6b2815319b105f60ba802509be36bc26b84d1096e037406880850476019c38b8b2d165605f41488d49057a4d54928921c82fb05f40e08c9496571b243638093091612c45954b2d8d8635b46d291d104f12cae3618b2d1662193c595471782ea009425b80dd010a08ec0bd8177241e1c5c0be82911ace0f041ec8d1302ca35920bec175004a137c6d784d7096e326c0be8c98a41f05d401284df1b5e135c25b8d6d1aae05f615e817c8e2f00f41f6848b01321c6438b883d109e1eec3ec83b4a3730d04899c629158936f626884db1b91296603982c301bd1f2e36186691a4234ac68886291b6908a66e98de30c5208a2277cd1305223252163cca9052235ba114c6c31b6a35620bac229070e0b1c0ba87cb09dd267e36184bf2662467a277c0910d8a1b0c01284d7090a0fc48a78db30476179c2f68481090e09740b686cb0d921b1c4cf86691afe13bc4b1809305060a9468f81b9033625f2277c04300ce112403d870f107a1f6c277499f8d86024436284d70902453c229919f097e13dc6e447cb82ea009416384d704520e1c15b86c3099212ec3e593310de7024436286c309ae12141f883e7006a00ac11d85e7090213dc15b80850476019c6ac8db903ee010c21f807b0e1a2134379875b003246c40798337027a33a23e5c0910d8a1b0c01284d7090a0fc411d8481010a05b436586c91b8644cc9b7843f1a5606e44cf41758d8a009411d82c709ae179c2f685eb0a7a0244361848507e20f9c2408487229e08a415b81cb010a019c06087210e4a213441e87150fae1eec3e58db3008605d48c78a591afe36f44b18283013536f622484e694b3024436286c3090a0fc401584810d8e0b0c8ca80df01c644da0bac2c701221b14361802509ae12141f8914f0476179c240848707ce17ac29e8229056e02140e5806701821c8442687d70e4a20f43dd87cb1b66010c391884f0dee1c542f681f7003205d49258dcd089a139a3e5c06708521156222843f1b790b1e012823b058e1f2c961802504520b1c3e586c5047612dc2f383870d86131425c845508ba2cb452c913b09ee378a52cc6c304760e8434b868d14b219a466e920f1ac209941a08365158929661d0823b0d961a5c34686c325fe09941b28a5923714bfe1d086cb0d8635fc68f83e125bf0f2c58b47cb883e130425d930319b90b1e114802504761f2c16392132587371413286f58dea339a163c7cb04520adc012823b0d8a44442f5853d112644ec8c782c708b237141328ce6a2771b0c99848938476224c90742c78d8a009411d91110bce))))) (q (q (q (ReplayFast.packedGroup 6 0x6e43aac19b26890ece0e5808500ce0304391884f0f8e1da439c80250d8a378c1d9919f01d60e1c0fb88a908c2236c0c18267090e02540cb827f016a32ba37ac02504761b148db86f50c3e24ec5a18c35070e1b8c6a98d728e2f072c0ba8025010a019c36286c301a203743348c5501821c8442687150eaa1c5c59d84cf1bc2378c3718b49070e35bc16392ab04fa09e401e8d41004200cc0f8827f041e025c18b8111032e049c66347178396021403380c10e4e20ac3ff80250e2e357c6b0817d82fa175238bc1cb010a019c0608725107a1d7c06e80d1004a1b1436187170c3e2d0c61a8387075a1b8c6b9920304551c5e0e5808500ce030437ac0250d8a37b41d983b5870e1b845a4417597ba0ed46a8817504761b1465285eb0bce19a429e85ed0e2e110c37a8424994b009404284db09be135c6d18daf1b4a187c1f68d45194a1ee46dcc84f0f8d0ed61da8bdd897612fc25c8669233d0ed60ba84e304761b2436283b5166318142f34b23811e0b0406f47cb81221202212c067088610b21dac1cb02ea0094042806709b6137c26b8c5501821c843918725109a213c41e87d70f8e1eec2128d551aae35841f687cb0769109604281cb00ce0304391884f0f8e1da4390884d0e2a135c26d80dd01a200943618b31088644446e2842508ca1184314800916452cc604281cb00ce0304391884f0f8e1da4390884d0e1a137c26d84d701ae00945988dc5084a377c2304b31810a072c03380c10e4a20f43dd8723109e1ce4012823b0d8a2cc41c38185168603bc00a80f30c3e10a49328cf0966302140e5806701824c541d94175804a021403386c50d8605d45988c2517ba36b46d181cd00ea453c6d2866918aa36bc0608723109e1f1c9038ca4984b1b1436184bd0972478a5eecb3102ea009411d866918aa46dc36186c5229e02140e5806701821c8c42787c7004a30942268db917ba0e1c5a48de71bd52f76393882b0ffe1c8c42787c7039600940428bdd076536e603a9206984b1c8c42787390e42213438681cb004a02140338c251b720e1c8e8c185000a01ea6f3d3471bcd36e636186c5229e01d4393882b0ffe1c8c42787c703960094042823b076636e437185d10bde354c6b851b78d8a373c6e886e31692251c1c38d6b1aa70b046a94d9980ce0304390884d0e1a01ec00393269aa71b0c04782f584f20bd406f4b3182ea009404280670d8a1b0c06880dd096e2cc46d68da3039a453c26e8da518aa36bc06087210e46213442787150f8e32940048d53242a359a6a9c6c3052209e4650827f0916026a652d34708c2359c245829119412cc625b8175004a021403386c50d86072c5988c5501821c8c393884f10561f1c3ff8b3b229e32946a98d9917ba0e1c9a38b491bcf1b8c6ec4bdd89c61b2436286c71b721b8c2e884e508c22f749278291096136e66ec8d7308c20a442458cac9b3305d40338025166212dc04281cb18aa03046a98b3b0e4e20ac3ff8ca5089a035c1f38d990a7a10d26ccc1cb096e17546f34d538e46213c3b48739039602148cf83b31152354a652c6c30d8a453c393882b0ffe1c8c42787c7039612dc0128c251aa632943718d5d8be61742652c1cb096e03740688025010a32926a9c723109e1f1c39c81cb096e032c0688025010a467c1d98461070e121c244848b0306370c657819700ba02c2652d3751bb24d1c6b945d58dc61752612c721109a1c346ef4b3b81ba034401286c50d86373c6e886e316920e1c98c8d6a9663072c25b80dd01a2021436184d909ba37146aa82bb01821c84391884d109e1c5439c87690f8e1094230800911522c8e6b5829104f2329413f809a884b0aec06580d1010a121c244848b1b663294148805d1ad64c4c0594175804a021403386c50976110c0ba866918aa10946d68d511b5e073430f80c1186a1c84392884d107a1f5c3dd84ed0b9210b2212c1750cd2315425d808500ce072c21280c08f974d1c2458d4905223262394c6e31869109603384bb088619a4392883d0f7610b4391884f0e721c8442687d703961b143618729084a0244240848709d1109627186c90c02110c25d84252706187c9c78d5e8e53138c3648601004a1b146f68d2b076617d48ff4425804a0214362801507da10940c08d2103d23092216c41f085210b41f383ed165a097c6ed4175888612ec012808500ce1b140ba8dad1aa207343348daf18aa187c0608c350e421c94426883d0fae1eec27685c9085905d622184bb083e138c0428067039619a462a84e101821c8c42787390e5214f43e580d7004a08ec0ba813e8f9702140e5806701821c9c41587ff0e46213c39c80dd01a200940b686c3250a4dc49ba827d0a8a07c49b68cd68e531c9441e87bb0e46213c39c8721109a1f5c0e580d1088612ec012808500ce1b143618429085a0f9c00a8483030a0604243838709ce0ecc0f4861f1a2105f629f8d5c82e3019c3918725109e20f439c87bb02e210a20bac1cb01ba034404286c3006603bc07c827d030a06041c3935282e3072c0128085002a0fb40c283870e510096361817d004a05c43e582cf0cc6002a0b8c025047601dc16187cb07860d4c608402582ea1f2c98e87cb02e21b14012823b02fa17ac34b868d058a0f041e183d906c2154c4c0cd1f02ce37320bac17d02ea36bc16e87ca91d3199c6d747cb82e2) (ReplayFast.packedGroup 6 0xcdc042806709be13746aa8dcf055e073492680c1248635aa07bcd7f09ba0b7207ac143004a1b1407a92c52276137c26e83b481eb050c233823b0d8a13bc07a81cb039222a46d191e519bd03d60a1846709de009404280670d8a1b0c07a8da31aa2453c92282af1b4a359c0608723109e198c39c87c7019e03248cc827f05060a046508d3700b602cc0578487032e1194130818281eb050c233864d004a021403386c50d860ac40608723109e1ce42f98387168a2d240c280f701ea2d0c30786af0c57188498d88148be7050c23382b109de49146b585f300ea112421983ef1ad113be012808500ce1b0c06880dd09be13744548d551b460aec06087210e4a213441e877b0ebe4664171827f25da09e419b91b11ad5119e3268175004a021403386c50d8635e46bf81cb229e13749228d812276358c9639263168a2d24060862b16861c8c357884f0c421ce440a818510a203dc07a88348287138c0ba86c7028619d2172c6c51af2352c6c58d8902e31b8c30f8c34828705c436189a502e244ec11d86c50286072c45485eb0bce14f42f684ee828705c42218175010a08ec03386c308ce4c2406087210e461c94426884f107a1c3439c87bb0ebe0b941c38d51236201ec19b80090cc610a406a853d026a050c66f472f810a019c0ba930901821c9441e87bb0e46213c39c825d004a08ec36292c711b20614077801501e610a49328cda88cf05d4233872f24c60abc6a8472f88ce05c422186c3238217ce042806701821c9441e875f0e46213c39c8721109a1dec38680251a92359c03d8005000e061411283a305c5119e0ba8d791ac64dec6e085f31b1105c627181750d8e05c433a42e5804a021403391d082e30b9406e823b09be05c4454847b23b105c626c84df05ca4b1406e8443083e05d4012823b00ce1b1434686c30d2a05c41e083c3078a0cdc1a583530ac21cd423382ad112630241318b3888cf110c0ba808500ce0304392883d0f761cbc4a0889308ce36740a98cee88cf119c9a648939b12151466d4735883e35cc6b68cd907da47542a287350f7e10a20b8c4d909be032c068844302ea0094042806702e24c2406087210e462134427870d0fae1ce49a884ed09d2121c4498dd91b5a122c1c38cad0306065c0584893888617bc4498daa82e3136426f82e5258a110c0ba808500ce359c6b981711ac50b9627181750d8e19d406e81750476019c26f82e5017a07344548d5f1b120f041e183c5066e1edc0f18d728f6f037406886c304fa09e40f8827f23990b9626f80dd02ea021411d8067194a0f0c19b82e51abe362415780c1248636f2172c17505ca09743db893ba4d20ad46a547b785ca08ec06e8ca507860cdc1e083c509b205d4042806701821c9441e875f1ae2119c9c28d5688cf021403380c10e4a20f43dd8723109e1f1c390884d0fae110c01283ed08ce10a429e925904c213b42f6893a85cb037411d8ca507820f1426c80d1088605d404280670d86354c13e827903f209fc6de87b7055e34b4020807b0e1e20f43bf82e48f6f03740ba80671b0246a41f6804100f61c3442687b723fa10a26dec6c301ba034411d83c1078a354c13c827f00ce0304392883d0ebe46b46b8c23b01ba0f0c19b80d123a6352a6a9c0671ac6352415792e8994b137c06e80d10886009404286c5194a36b49ba8d73070e2c7a652c0dd01a2110c0ba808500ce1b0c6a98ca504fa07e42f98d511af234dc15793568be7110c0ba808500ce498c0608721109a1f5c2f984ec9aa7136406580d1088605d4042806726120304390884d0fae13b42748893090e36946bc848b09124664650922f1b41329626c8175010a019c6b18d6702e30ac406081710a7e35c25eecdbd170a2f746528d531a4626026a9cda7099e368a691c6c5070e1b8c5a44ca5970a378c2678dd097bb35bc2678d6a970b134c26e8dc89677137c2698de0964715742f549bb9ad6154c8dd49818d8a1b0c6e78d731bda453c1c392e51bb1238601280851bda35cc4708dd9128f0fb49a34941885200541f6813719cd24ee3628b491682172459c4175847e05d21dacda31ad60ed46e748a9839607346d64893804a1b140b883870b922d220bac1750e2f0b1411d9274885b4bbc06043b3856a46c2163c6c50d86023c991894082eb05d416386731b4d0b1e0ba802504761b1434b868d0d860b1c1d98669085a1bd48a7826506ca4d8c4498c9f06822bc432a8aec8deb1b1425b802502da1b2c3648cdd1b9227e489281b91b664da46e6844b137510b6362823b004a05b420f84c919ba378c8ca9125058211549678b1e876712dc36286c30cd24bc46f684c9098a4a3c8db42c7858e05d41d981cb010a019c11d866918aa0304392883d0f7610b4381807713020994608442d8d8a08ec2f5853d00ce224c99d842c8767009436286c301a2037426884d7079a36f46ac8dd30c3e30c45a18c350c520e949a78b8505e609e2163c175004a08ec36287170cd20b1c6af8d591ac21b8c0758b49128e252406f838725990b1e0e5808500ce05d438b866918aa030401286c50d861bd420f914f07660b1c1c38b4526022d22163c6c30d8a453c20f80750396021411d88a9058e493c160938c915337846b980eb16450b1e03a802504761b143718949058e037c16086731add0b1e0b686cb0d9203ac07182c71a46)) (q (ReplayFast.packedGroup 6 0x2af2172c015096e44ec07a84c1098e374c3798de083c74bb4988417d802a03d40ba802504761b2c36286970d1a1b0c0be92f1030a234c26484c526c2023c94b81e30dea0f84971914f04ca0d946d282c787964c420f1c6c50d86478a0c2c97f1b1505f600a80171ace05f49278453098637046b9417d898e4c944d48d72802f12dc922401582ea005400b80ba81ef019c3db4017802a0b4c07a823b078603dc00b82ad02fa199c19b80851ab20d4c89d8ce9170a2cec07981c9234105f607b8017055a08ec00a814385a60f0c19b83c1078a00ee03381e2802f005416980f701ea199c11d83c3066e0f041e280670d8635bc04792970e5a09f46ac827f03e20abc8e6401581ee03d40ba8025010a08ec03386c50d8613bc01d92c5266e0304391884f0e721da43e3814302fa0b940c28da71b5e368c8a78da5058e18a49a38465002a005c243818104d2065c13f82831942039405a418597ba4cdc27780850d8a1b0c1c38b4511b606140c19217002603c4079819704ce09fc141828112c6119c9b38d230c5226041328dc485cb05f40a180f509de021403380f702ea00ec962933701821c8c42787c70e42213438a80250d8a1b0c1728da71b5e251c6d2809113f213348f98ca085cb05f40a184ef010a019c07b817500764b1499b80c10e4a20f43dd8723109e1f1c3b48739004a08ec36286c3070e2d145a488db030a060c00a801301e2065c133827f05060a0490b82e508ce348c32788e1085e14f42f54467999e32bc6a3805f0e050b963628025070e236c5a480850196134426688e126921b8c0578ccf00be351a0bec14301ea13bc042806701ee05d401d92c5266e0304393882b0ffe1c84426877b004a359c172817d17ba35ac2338073086d119e6ba80250a7a26ec2ea898085cb359c99b8d65078e0b8a0bec17d00764b146b3814309de03dc0ba9337004a08ec36582e5069f4bb41f0931085cb4b1404286c5066e0d3c6068cd90bd603cc99f417d80764b1407a8d6f1ace050c6ba84ef010a019c07b8175266e0304393882b0ffe1c8c42787c70e4221343bd802509a2238437185d10de20b8a0a1c0f509de021403380f702ea00ec962933701821c8c42787690e721b0c168814302fa4dfc6d3417d81ea009404286c5070e236c0c28183002603c40cb826704fe0a0c1408667198e32a46a0913b00be032c057414385a24b14361937f1add00ee07a84ef01ee009404280670d8a1b0c0a18c5501821c843918725109a213c41e877b0e721da43e3875f02fa00ec1728da71b4636bc8a78da5268e0fac8958da085cb009407a825d17ba315427780850d8a1b0c1c38b45030a004c133828312c60b941dacd391ac10b962778085004a0e1c0c280ef0d8a23645a4823b00ce46c49008337076a04f49b5403b82fa03d4277808500ce050c62a80c10e422134386803b1b4e368c8958da100864c1c03d403b82fa03d4277808500ce050c62a80c10e4e20ac3ff8025007635846aa918f1ab201d426784671abd00ee0be84ef010a019c0a18c55018203dc0ba86c3242e1cbc04782e501aa037401d8ce3233209fc219803704f50ed636286c30c9e0ed45a2403b81ee021403380c10e422134386919f1ba200ec895807b1b86112c6f5472f82fa050c07b8175004a1b2c3628d75249e114c9a789810dc60f849908d1285cb023c07b86c305c905f6277808500ce050c62a80c10e4a20f43af8723109e1da439c8721109a1c3407b8175083e485c0be872f070e35449968dae8e5f009404286c50d862d145a488db030a060c5a1801301e2065c3278267199e4d0413f828300c232bc381c0e5015d05f60a18c5509de03dc04280670d8605f46a88d671b5e023c30f93270be707c413d827f233105f6012814309de02140338c5501821c9c41587ff0e4a20f43dd85f31ac23524397870302fa357a397c0dd26e517ce012814309de02140338c5501821c9441e875f0e4221343bd80f70d8617cc047919905c609fc976827b066e07c411245f3883e1b146ba92470c3e2d0c1d68c3485cb09f4172827889df072c0e08d1a828713bc3338175261203dc07a80250d961b1434b868d1ab2369c0fb81cb070e050c1408d41049e0d741ee92ed161d13be33380f701ea1b0c6ac8d6f1b4e0aec04782cd04fa09e40e582e583e209fc0a140f782ea03dc05d80f7074203d40ba8d830c9a23a207bc0f502ea360c04280671af2072c2778d8b057e0304393882b0ffe0b946bf84cf00ea35e46c581cb004a03dc6c484678baa14f421b42e582ea35e40e5808500ce13bc6c582bf01821c9441e87bb01ea009417292c508cd0b966c58d8305ca134438144ef82ea03d43338d8288cf358c39784451b0d03d6012823b0d8a1a5c34686c301ea12dc25d84bf097230948cf899f05ba13bc8a782651b4a355c2338dc089df12fc25d84b9233e309425b80250d8a1b0c6d18dc5012212149bd89a907e20e1c6d98449163d119e1b28ce7070e0d0455e40f589c605d436380f50ce90ed61d282e28077021403380c10e46213c3e38739004a00ec0048005000e00f42308181028632bc243819704fe02da0a1c08500ce0304392883d0ebe00948d68225066e4bb207bc23b0d8a17ac2a98d3a81eb050c11d80f505a60f0c07b913b06960d4c26e8d9302a6339207bc17501ee0b7411d82d30786) (q (ReplayFast.packedGroup 6 0x44ec16144ef839e071466942c382f21b1411d8175058613bc046889b032a009c07d803508662502277d263002a08ec3628d051a0613bc2f58553250113be00a808919f6019c2338d0b23ee465a161c179227605e420f82c3113610940ba86c5011a08ec0ca80fb24d60b341a784e0884b005411d86c50d1a1a545918466869f0fb4260808924c61b14046823b032a03ec44d806701821c8c392884f107a1bdc3af834f084a120666b814719711096362808d0476065407d80ef1136019c0fb8019007e32c41a091b0869f1b14046823b032a03ec44d88d885870054684801502ce33ca0bcc17504761b1406884dd02f2226c0ca80fb128205d406e80d10d8a08ec0bc81950066226c06b834f05850ed698493371ac50d3e34b868d0462090c1af42c381a21b1411d817502f2065407d889b09a60b0c172c6f519d10b0e0ba926301ba1b0c06886c5047605e40ca803304fa226c07d88d9010e1a5c34683650d960b941a74179802a137c23384d309ba12dc0338cfb1a0a341c6858d030562022422180c10e4221343eb84ed0bde34220bac01504761b140ba8cff0fc602340ca80fb198105d6334823b0d921b1436386c3076a05d496282c30de613bc4b184e30122120424292f514b105d61da801504761b14361817502f202448a784851a0600d40ca417982ea19a41da8015032208ec3628179011a226c0ca86f3004e00d407d82c110a2109431484331b8910966b686c5011a08ec0ca80fb113600540c8862911b10bd6362808d0476065407d889b10a105e600a823b0d86340c4b18075011e0b0417a41758cd231541da80150476019c36286c302ea17ac29e817908a602442428037006a0f9c8c98d0d19ee0f4c264842f0f7a20043b192b3002a019c9008cf882f30ed4362823b02ea17ac29e841f0cd23154346869502f2226c2ae4179883e337400a80671a1a33dc68289630c3e0fb4955842f19ea1ef40f992ea82eb19a462a83b5002a08ec03386c50d86119c0ba84530122121401a83e707e2464c6808d0d1a160f4c21f84c90dc610ac4b5921c82eb1a34334841f18aa0ed400a819104761a5c34a8cdd02ea109444d86f306ca15841608729010e05e4314825f1bb2339c371894682f31b14046823b032a03bc44d801508ce33c49b881791ac1109600a823b1a0e343467b8d0b12c603ac371861f011e0b044b480de82eb19a420f8cdd002a119c62a83b5032208ec03386c50d2e1a340ba808d11360654379836501f60b0439487c7010e0304392883d0f7610944288545239105d620f8cdd002a343467b8d050c3e05d2379c6cb0d921b143794963802a4d2a1dac23f076913be00a81910476341c686919524dd0ed600a83b5079a0374068866904761b1436184ef12c6226c0ca803301f609f4470914f232a37224b1cd07099e340a1e6c0dd01a200540c8823b0d8a1b0c26883cd09ae341c6e981950c5200cc13e8d6e89df1a34334841f076a037400a823b0d2a13bc8ca8de31a0e35646f0861f11361b8c6748561128f151460e44ef802a119c3348c5501ba034411d86c50d8613bc44d8195006603ec3d3c27d11c11ca66b987b70f4d13be25b80dd01a200540c886c31a1a33dc682926f011209f40f8936c876b08fc00a83b509de119c3348c550e5113be06e80d701a200540c8823b2222325c26b84ef0c523712394c0dd01a208ec36286c30e52226c0ca803301f609f4470914f128333940a38cc291c300540c888d910a218a427048d980ee48da394c4b701ba034400a819100ce1b143618d031a1a453c9378d0525560a4413c808919ea324c13f80c10082122c916809a876b19a4394823f02fb037436180d10d8a08ec0ca803304fa03ec44d8015032205f426b83b5039e33c4673872f8c5233621dad2fd002a064439787b7076a187c428ccf1106b051c667472f896e05d4270cce7028e33120bec89b0d2e1a341b2841f01ba1b0c06886c504760654019827d25fa03ec01a844309c612dc00a806708ce138424184870f8e1cbc606808702f91f1e677814719991cbe97e80670e5e1edc0438d9e8f6f35d430f8d488e5f4bf403387a7010e1cba3d3cd751a923364371834115fd1ca625b80150322019c68682bf0e524b148da926f09ae119c68580c10dc61c843928727109a20f441587d70f761ffc5018d5c8e53005468682bf088612dc0c886c519ee187c3d3926f09ae342c39a87288f4f00540338291243e324a39ac0151a1a33dc30f841f057e138c25b806708ce138468586e312d61cbe06087210e4a213441e87d70f761e9a381c2bb1a911bce0468a2f032a009c07d86f301bd1bd60a38cc685cb005426f846709b212dc068823b0d8a0b946828dd91aae226c0ca8ce701de0d048d046f381c606f22eac429233a1c32277c01504761b143618d031ad647ec0ca42e5802a064422d82e488cf073c0e98cef1136342a172c0890886019c0bec0c126721c820bac067011248746a240f59aa236bc36286c31b46009630f8c30802b05d401280bb002a009436184b71349009600a8175004a1b2c36286c302fa0b940c280f5070e2d145a4865507c234ac232c3cb161d03d600a82e501ea1b1436192a11b5e453c26486f485cb199c0be8015096e03d4012823b0d8a1a5c34686c31b4e44ec1c38d5905ca37248a78dd3098644c4919834106ca) (ReplayFast.packedGroup 6 0x35846f691110bd614f422c425f858619a434b868d02660d9400a86c304be31f46d28d511b4636bc66f861f0c52050c57d425f8d1a19a4161934b0d2e04cc1b2838705d2355c6738ddb04be0d0456142e9858619a49a586970d1a04cc1b282e885eb1b14346869516450ba61c3825705b90b969098d6085bb00543618c7118ca46e464742c38cd24d2c34b868d02660d9407b80150d8a31cc6b38d4919b235d403580f306820b0c20f82dd09b617ac29e81370e6220ac3b082491a5e07cc11242dd8d8a35cc9ae86e315e10b0e6ba8d6b0f6e1b7c57f4143867a094c6c64133826619a40a1934a847717d4613417d9bda1b240be41d185d2037a0bec60102fa378a0a1c257028505f636283871a462d042fa8d2a8287005436286c318e231f46428c8f070e18a45a2912d04ca36d46404133802a095c63940f781ee0adc15a8d5081ef1c0c6b340bf84ae31f200ac23b017e0b0c00a82cf07860d4c07b81332452074426b86f2826703dc00a817d017d03de05f801504760b3c1e1834b07821b2c1f280f7017e005411d82cf07860d4c96286f305ea074426f838881ef02fc00a823b059e0f0c1a992c50586476c0bc8962802b08ec36286c305ba024400a8195006a121426b81d0802b0b740488133058602f405f801504761b143618cf719f6050c67c82cb07820f0c13e83c5066e00dc07b8484828704cc00a8cfb19ee02fc05d82c3017a02fc11d814285bb0b9409980bf05ba02ea17ac2c3002a0644928862924a90b7605f81d109be0b720e8c89b05860bd40a681d11a510bd666981c719dd0b9609982c3017a02fc00a823b00ce1b0c67b8cfb05ca023c39682cb04fa09fc1e083c303e24712172c015058602f405f823b12c6050c67c417d82fa002a161c2e5047602fc21282e5058604cc05f801519ee33ec15782f5017504ce05f801504761a5c34682c507820f0c1ec83610266226c93d878085870b9405f82c30476109616783c306a60d2c00a8cfd02a633421e9d2b925ae0f641b042c3817e08ec36286970d1a1b0c16182ab07820f0c1e9808d113606541b0803307b209f449d91ba87a702fc11d82ab0782005467b82af19f60f6493e42c385860b9611d92ac85870b0c05f83a1002a33ec6828cf705ca131425c88e91a0d0b9600a8d05011202fc11d806701824934392896319f220f4169875f0df20f0a161c717017f005405f928682f3137c89d4175896e44ea05fc175002a1b143618179229e02fc03992c5076a05f416181c508ce135c212889b19e50b0e36186c5229e024400a823b0d8e0b946818195006a0b0c24242e58d861b14048823b00ce10b41e98195006a03ec2428483096e133426b848705ca03040438cd9125e35ca172c721109a1f5c172844309d10f4e00a823b00ce1b1466891b51a1a13240608725107a1eec1e98b2d07ce0fc4680843f085214f42a285eb1a1510b600a823b00ce226c8da8d0d09920304392883d0f760f4c596803507ce0fc4680843f24d90f4e36382c3899a19d20bec4d9227502fe36186c502f2453c00a823b00ce05f405f846709ae17ac59684250a7a0f9c1f8889b1a02340c22a80430baa01ea0bec6c30d8a05e48a78091002a08ec0be8d031136065407d894082fb05d40bc926305ea1b0c362914f012208ec34b868d0d2a0b0c44d819506ca00d4242817d099a135c6748d591bc637842b083410dc6151457542c3a4c60bd4229801500ce343467b83d309924cbc1618b2d07e2340421f8d9923ae003c11342c3802a3434264845307a633dc36284cd09ae0b0c683873512790bd636186c5229e005411d806709b24dec596803507e2464c6808d03236a010c21f807b0e1a213439080c10976199c683417982f20bd496289630d8a023411d819501f6226c270817905ea4b144b186c5011a08ec0ca80fb113600540c892c508590bd617a817902ea3154240889b09de05d40bc82f518aa1204362808d0476065407d889b09c205e462a817505ea120437a85d3098a234a2e9d27f0d8a023411d819501f6226c2e980890ded174e66d81471979120600a823b1a1a258c67d8d051a0633dc04484c50902073c233826519a11206047801500ce1b0c06087210e4a1c9c426883d10561c343af87ff090233441a085f30449120600a823b04ca342c371848101f232cc0b08d088903005411d82651a1601d4033813d027e0cdc29e82250ba63424003858500f50bd60bc82f5258a120237ac0150322226c1e686c5011a08ec0ca80fb24e112064b186c5011a08ec0ca80fb11362382216c3cd085a18a441a442d828e32ea1e6c72f19e10d3e6c08d630c52362a17ac41f02f2005462a842d11360bd4233842502fa0f3217ac17918aa10b4362808d0476065407d80330d1a226c20f86950dea2c8c0bc8c55085a023444d86c50476065407d848102f205d462a842d11361ca4362808d0476065407786970d1a0d9420f8cdd05ea0d3c93f86f784fe1bda394c6950d1a107c2b080891bb6339c6ec825f0a8a24ca37bc06723310d3e6c092d919b6224c0448a2285eb10b444d841f19ba019c1a7872905ea021c67646f58d8603743d3442d883e337400a8d0d1a0a33dc21681c519e510b630f8089002a019c993842d03e60ce467a824f19f90b0e047801500ce1b0c06e827d03e24c9c113846723ae110c1e6417982f2)))) (q (q (ReplayFast.packedGroup 6 0x21432e42dd8c3e1b7c5d041eb80d6498c0e580851bda4bc42c780c103d60b1c3928337107a1d7c126822503e6351a161c0150d8a323c635912d191a0f2c3718b8a826f1b2c1f092630396021436486c51a9634540c28d8b00d608a46c482c305ba179c2f5853d0c0a0ba4212826519b64b6407986db026d109634686951afe157430f91eb241a089a174c08f0d8607c40f9827b052634ca113c06b044d0b76035808f0d86037426d827d1afe07c468e42c380d6072c04286c501821c9441e87bb04ce03742f5853d08b2336c13291e884cf023c36586c70d8646ac13c4229a4c6072c04286c50b1e1b8c5c581ed0ba2030469387fe82fb1b2c07a83e102661b1c16a82dd02fa08ac03782290116038412fc0df09a219d2114c0f502661b2c1f082dd0d921b1c15281b904be12040be86cb01ea0f8493186c5045213442f385ed084908a607a81330d960f8416e86c90372097c0be86c5166207dc035838724c6072c04284db04ce213c39182c304523722133c387010a1da49098267050632ba12fd2631a92344c64d806b0796066c23286e9137108ae00a86c3191e31cc6358629070e4b7a0bec0f502661b2c1f0822b085a0ba40bd926304be05f46af42dd9ac6484c6c5413382660b34361808f04f209fc07a92630396021416e8d571b02348403583cb002e46b216ec0f50d8604cc166925b0d8e1b2c361808f059a09e413e81f9055200a413f92630396021400a801705ba137c06f80e109de31da16ec6cb07c2498c0e5808509c213bc07080df09a6137490580850396498c16e8721109a1dec17292f91a5113be00a8c7118d601ac1e591ac89c3005436486c518ee34546c480e10b1e037c26986011b0617d45c18b41074a30aa099d2a5026512066889379193108ae36580f507c210b4115413381ea04cc2404485897a0302240c015190a01bc36583e11a420d2c070805100fd119e3628b0f16361b246ec85c70bfe2c421a5cd6d1b021b2c363937c826704cc26980f524c6072c04280150d961b1436183e1069631c46a48d4b1a2201bc07483870796234458b8b0f08ba163c0608d5f0e42179c42685ed0e9207bc0cc819b1972326402c807e86971b2c07a83e10266134c93186c5085a179c2f585ed0a7a1094233838709020d2c00a86c50d8631ac64583cb162e2c3c22d845d161211642528c6518fe2c1c132843d1901120607a8133085a498c36583e109a61b142f385ed084a00541a58c7688cf00541a58c72884b01ac0e580850d961b2436386c3054a06e4232838703ee119c2128481192a0a0c4ff826708ba469a240c48113ee28cc02a912689030054635937918b9119e1c3801518ee345464e819b12fa267414283c91a6609346bb44658396021436286c31ac6326c689819b079611560f789b5135e1d3c22e8970885b1b2c07a83e102f60ba41a5c051224d0ba636586c90d8e0a940dc82e9070e0d2c212858f1a524de465644258d8a2c3c4fd83cb050632521a5c6c51a2a32746c4819b0b1e268a174c6c51ac6326c6898d7303360f2c2c789ae82f700543628c7318ee31ac896838708c904ce0bd8d49070e03d46a586cb0d921b141f08d1107962c3c2c781331abd0b962c7825903d71b2c34b868d06ba0f740f1417b81ea05ec93186cb0d921b141f081eb0266097e070806b03960214115838703ee0b74391884f0e721da4133827f2446097c0cb818302fe03cc9b242dd85864b6c6f042c38972030212fc0e1240908ae36486010d8a358c6898d731ade0f2c2c785f5170507ae36580f507c21b2436286c7096206e409986cb0d8e0a9436486c50c02097c1c3822b0b1e268c5948b41161e27ec04a81eb1929097e36486011ac6326c6898d731ade122c1e585f516d505ee00a8c73070e1b24362817b0267137c59840f58d8603d406680d9026619a498c934a826704cc00a80be826700540998257190904ce3348c550d961b2434b868d04be0d9409992ab052206e412b8085002a1b143618c7118ca323c6358c6f18ba01ac1a084c5008e066c4cb923108b62652099c6970d1a097c1b286690265097e33480f503ba095c00a86cb0d92323c8968c8d18d6348c639829103721d5462e417d8b1e348c0be422b995a34a46f0819b091626820bdc6c90c020054362912d191a321c63585f5168104ce12b813282870e1c8994133802a31cc1c382dc81eb005407a825718cd03d600a80bf010a19a407a86c3011e0b0413e802904f209fc14892ab0396050c0758257002a04cc64240eb81d6133c06f4133802a323c2628c7100d604ca0a1c0f50d86023c160827d00524aac148827904fe19a404281cb04ae33749058015190a04cc0a1817181d6134406f4143802a1b146388c8f190244b40b88c8c826700546388c8718de317415d8047091603de964809a81eb1b0c07b86692696072c0e488a91b4a35446b38daf19be09943148da301ea187c0bd8b5281ef03dc00a86970d1a04cc1b2866926960b0c12f822b18fa36946a88daf19be18a40a180f300d6107c36286c315da4d7c26d85eb0a7a20dc09b422b8d2e1a341b280f70d8a1b0c1c382e51aae339c6ed806b03ee03cc1a08ac9158a1b8c3278dd90456136c2f587630a7a2004399813685cb1a5c346836501ee107c17482e50682484c67842e9870e1b143618abd158a11742c783cd0c52) (q (ReplayFast.packedGroup 6 0x1a5c346889b06be064436583dd0d8e078c22e845b032a4b1411b83b5054204cc161919301b209940bd8d191a1e344c1e3833b050227ba0bdc1cf00d20ed40b686970d1a226c1af81910d960f74133928302f5099668a8d771ac60cec13242c3876a05b434b868d11360d7c0c886cb07ba03ec161817b1a32052465a417b839e01a41e582d5235a0cec0bd92fa858735dc0a48cbc8267022444d8cd319b60b0c1e58132832b03d405f823d04a2065216ac3cb235a2adc130814519750b1e0418287008e025a120c0f5017e0b1c00a8c850482355c1268d3d03e63694931889b19ce01a41a082250eb621343bd86970d1a0d946c0816d03221b2c1f08d2107962adc16d826104fe49fc6b642c784b208f20cac6cb07c2226c11486970d1a0d94044816d0322498c0f1845d08be116c16181cf032a03641638d11068246f497942c7839e498c44d822904ce4a0c163426784ce0b541e58a3323590b5664e8d331ac60a1402380f6832b226c114926305860234362819501de03ec16a8d111a1e32d41a081f30096089416ec01925121d8a16ac6c5011a065407d81cf24c6226c11482c7858e0f2c8d6827f24fe051465b828119750b1e0a28cbc8587226c6698cdb19aa07141e591ad04fe0a0493f8cd8847b02240b681911136023400a86cb0d2e1a3463e8c7718ca0ac403481cf07c231ac11e83cb24fe4a5c13f8365235a11741634133a58a1b0c03688f519ca04cc1e6423d9136005463b8c6518d60f2c11e814518c108f600a8c7318ee1b2c363928301f6317415291930506076450886e1191902fe07a816d017e1a1c11e80bf258a0054642817998e619a43148c8e817f005405f80f511361a5c346836504ae05e2132c3c9156e09844f7422980d201ac66b417982da064444d808d002a1b143618c71190a31ac632806b057602240e283410cd2323c262862918e649fc9558291058209f413f8c6f18ba00cc02380f72326116c0ec8af10dc6323207ac01501ea05e41228c6682f70a0469a417981ea05e400a824518f905e6365822907c203d496286c302f636046908d6d07960e1c58d8b1708ce05e46ed864f162908ae11b82a082f703d411486cb07c20914962801518ee05ec0bc822a845303d400a826501ea0054114866901ea08f49628015191e484c6394265847a31f2114c23d190905f68d3826c8267137489d40f5826633dc0358d05011203d467f926319f61b2c1f08cf3038a05f41148d0d098a4b8212fc1dd04c908a667f8cf703221a5c34682290982117468182c706ca4a9413242298112071403592e083d7023c88d417d81ea04cc67d8cf319fe071467b806b1a0a02249318d0b23ee4b820a1c057224d04ce09980f51b4a050c0be4185802a451a0becd1b038202146bc8d5100d60abc95080c10e4221343bd801518fa09646c683d105c5050e6bc8d1b03821b2c1f08d51055e01ac04281431b1a0f440be8dad03d603042608da3254a06120f5c2af25cd05f604286c50d86130c2c791ad11de2c3c5c3827f04c2446c6b341439af2346c6a886c30286137c0be84c11b464ca40c2417d89be1b0c8e0817c830b09946d5815119bd05f60e08085055e01ac00a817d18f9050e333814282fb093499a41439a3635e46d6858f0d960f8436486c51b4e18042fa83d5170504de14391ac826704cc07a92630396021436586970d1a1b0c1f08137019a03640a18d571b02376c690806b0796097c6ec81dd06ca339c47b8341156e2b741c38655084a35b20a1c13701b2033436580f507c204cc00a86970d1a1b0c0be81dd06ca050c13c81851a2234546358d2b19a60d0417483c704b234620c2c27f0d2e1a341b281e324c6072c0428185079623dc22e914119ae01a48d641858d2e1a341b28d4b1b164b641e782e882871a5c34683650d960f8493186c3030a07ac6888d131a56334c1a0814283d7078c0e58085079623dc22e83cd00d20304393882b0f5207ac314842d1a9107ae0e58d611aea0d0498741858d860d3c96392d482fb1b2c07a83e1026607ac6a58d15030a362c6c4806b045104de36580f507c204cc93181cb002a04dc6428d571b02376c690806b079605f412f8dd9251a348404286cb0d921b143618ca70372099c0cd80dd137226d42f386550bda28f212fcd211bb6072c04286c525e21b8c0608b8b16361c840bb884d0e9207bc2f88dd682fb360469083cb002a321403786cb07c21b1c16a8d6d06960e1c04580e104be119a09bc6cb01ea0f84099817d026e07ac16182e505ba0f1c68c801524690b766958d110d2e1a3416e826506ca334c216c34105d31b7c56e42dd9a56344416e8d1e85cb498c00a82e5251a31c2172c2e5251a0ba2212c27904fe46b2174c1cb010a01ac26280c10e4a20f43dd83cb002a1b1417485eb0a7a11646328265235e3202174c08f002a1b0c06e84d104f209fc8ee42e5802a4a3464742c38b82498c0e580850d961b2436281b904ce03742f385eb0bda14f41618d111a564b8c03580c108b21c94669883d04ca1eec8d78d1e8587072c04283cb05ca32640cd886705850b960e5808500d60b0c0cd8caf098a11640608c910e4a489c41e83ed0c3e1eec21742c38d8a1b0c22a41eb8d9603d41f081330d8a0b0c17283cb03d6358464f8d5f0b1e23b411442e585ca34a20f5c6cb07c207ac262806b0396) (ReplayFast.packedGroup 6 0x40647698387033600f41418178818303d406083899ca640940b390bc818303d4060834d9c9e0d3480f434f8c2200e21a6c167214d0d2e32186d884cf20c43ba40c181ea03ac11e80c1030738ac099cfdf02ce4022060c1f700d6021c158807103960e1c136876b0ed21dbc41e884f10021c3c391877d0f4a1cf4099826701f204f40a081dd030603041a583cb209612142639047208244ac824903d0086112c03d434b85620b8a0c1c1dd018e03e402c81cb0562022c6418e371d020f2c24280c1076239f426385cd1cea060c2a88197025202c4982879682670ac404381f7070e09b43b4884f0e461dac41e875f0e1e1bec0e5806b01e204cc0cc8e37007e0304900801900f612dc1f3842108664102133c2b1010e07dc1c3826d0ed2213c3be92f91e8108f6723901902ce42220dac395054103d60da8ff920e6423415d808503ee0e1c1368769109e1e940e5825921560ce407a930e836b03ac11e826705d106ce0da86d703650ba680f825905ab423c148c169214d099e158808703ee0a441338eb51fbe0a0c120c2690ed2213c3be824084cf07dc04382b1070e09b416a826685cb0a0c0cd82e484cf1dac41e875f00d60ac413391b105060ce477342d583ee0b541418281049a3b2a16ac2b1010e0e1c1368769109e1df43b5883d0eb2090476282e5033a0b540298f4085cb021c1c3826d0ede200438e8133000a025a120c2b104810b560cb8ec5033a3d0407c8127062e0ca48088047041d0a4614882c39fbe09647ff816920110a460fb808700d60ac40e5838704da1dac3b4876f107a213c400875f0e461d2c39e82910266060c077825905860ce48d842c3856201c481683cb03de04f406081dd0b8a435a148c0e1032e488c13f825904cf1da4427877d0ed620f43af806b056246c419c902d04830f2c16d4133810e072c1c3813302fd08f68378fe9047740641e58387056208ec83d8169211108ee043824d20a607d4140876704d9073e8f8876882f34a8c13540eb82f203ac7de903502a243b2075c0eb1ff241cc8468faf010a072c1c380f3057607dc1a0826d0ed21dbc42788010f4a1cf4987817f03ce4092075c2b1047608f40758fab1db60d040e79057049a099a0e7c06b03e60a1c8a5822481d70ac404381f7039e03ac7c741cf868207dc043806b0562073c75a82831605073e1a081f7010e01ac1588387039d08f6158906f1fd23e9c769808703960e1c079828304d61dbc400873d047a05fa11dc23b04823eac12c8267a11e055c8534241856209047c7834103ee021c03591b10ebe20f43b5826905023f8c1268fff029e3f7a120c1f7010e0ac4075c38704da1dac41e875f00d60ac48d8825901d508ee7f48fa701e6072c8378387010e0ac411d819702fe1cec415876d04da07d4829824d01d641ec1e387aa847703841589223048209fc3b4884f0efa0b6c1e3825920f505e60bc8e6904763ef2132c037043908ee0aa90ec82f305e411d4241810e022c136826b03ea09fc904905282f30aec0bc83411f1e3ebc7d58085070e07dc1368769109e1df497c8f9c82f305e47158f8f029a3f7a11ec19b203108ee7238fa70457055484441e380ea10e20bcc2bb00d602140bc838703ee073e136923d0ed505e60bc8faa826704cc13641799c9e05d60aa90a682674abc39d40f5878e0f2481240eb81d63e9c19d907a81d70d0419c8fb6804b02fc34b868d004a226c1e94025817e00941de931f017e0b1401283c303b6291c36286c301d603d45768257002a319463d833d18e103d60758191017e0b1401283c303b6077c52393650b1e34a40a78d9c81d7095c099402584ae02fc162868d0d2e03d41b081db07824c7c00a8c7100d6319c05f8c6b03820b14346869701ea0d840ed88a7066e022463982b5026605d404580e30cd2037c1c484b7004a325c64080c1130a4922012c0bf0712005463882c50d8a1b0c896817901d600946404179802a323463586c90d8a1b0c6438601047505d605f801518d6319c16286cb0d921b1c36181b918ba05e40cd912d10ea05c464384b10916270207ac25301ea02fc16283d90782077c00a86c50d8644b40ba4179802a31ac0c886cb0d921b1436181b918ba066c4e840f581ea02fc16283d90782077c1a69229011205e495582910e5a09fc129801518ce31ac8968c6f18ba03cc023819b012e060438a884d0e6d05e61298133802a05e207ac0bf058a0f641e081df01b60d3436286c319a24d9409980f502eb47b45c34133817e0d3416283d90782077c668936519a61b2c36486c5052206e4648819b135e1bac4ea40f58d86198c1e640bf802a1b2c34b868d0d8e03d40b6889b017e09041ee835f032204cc6428da51b02365467392f7078e2adc0e792c51ada09841158174839f04cc6908133017e36041208d570d960f7434b868d01ea226c1af8ce725ee36946ca83c715ba2adc46381cf00d20ac40b68191032a35b493f827f23ce195400b8dda832b46c4130914882f70abc8d88283262d05d64f789ed074a27d2099c08901ea05b434b868d113609041af8191017e1b2c1ee823d02661f8c68d8d8d1af201a40e1817b1aa24b1411b83b51ace34dc31482811b5e05d48f3417b87a205b43f181c300d202240c886c5067a0abc5688ab708ba479c13f826124fe359a099c0f5017e090411e808902da))) (q (ReplayFast.packedGroup 6 0x1e3e0b2878e8f2f40b40b390d48ef31e9c3bc47758f2e05643ba47978f2e3d023d7c6150d3d030603f80c10f5e38da3fec5bd0db11ebe12a87ae86730ad40fb8338847b030411e43f987f60fe434f42b787360cb20bec087056e0e1c0be47f38b6e12aa3f4c4cf03f91f8e09685bd03710d6e286846686730e1c19c835a8fbf0c2c19647d3897a1cca3e8c07103b6037a3e3c1dd02791f1632185368ce319c436c47c3858a077c0b847b183be1ec23e0c129026203f419647bd8bee139a3ddc3e908510a4632f80de8183095c03fc07f018242ac81281692179030603f80c105211ede1d784188523423c148901e8f670d5c1a8869e8f630b4c89f476389b6154c21b47618c8214da060c0c103ee1d8403f87630f623b9c0b48efc8f631d8c03f928d0f5e059c0b290d48f5f397c0b48e7e8f57440c26591008f2b0c0c1c54175891e0262060c0c120dd01fe03f825902ea394c8128159029a3d9c9658fae8cdb19b436c417584b201fc3ca8e4f0f563d8496581751f551eae0ac901e8f53032406383c0894f03940d884a701611e9e0b3814d1f991e8e01b84168f2b1d8c060807f0f461e523d2c14d1e251e8e0fb87a3259605343d2824f1f411e96140875c8f4705643cbc1671f091e5603f87630f2a4b2c12c8e2102a239fa3cac2591c12057473f4781866e288a3b1c7630f1e1e04816478f82d641223c0c07f0ec61dd47a092cb0ef33e740aa90488eeb0584824476f8b761b623b6c0c707851da68f0807a8ec703040fb8763251a38da215c3e908551d9e32282a08ec73b143b0c2830eb91d7e0ed82a381f204f214fc2a30daa0a7a3aec2ad23be09a238bc7d709cd171638b85f28183406403f80c11c8e1d7c0ac8f57259605347d344e981ca129405943f387de10620bcc6450549030680c825920f60f440608087050207d40bc43af87ea0fcc34f4363839a1cca174c4bf09d10b0e3c887848457011c143875a83070ba409f40f58ed648ec1d9407f845601fc19b836305860d3411582c300fe060c73480f52069060e0fb82af066e0ecc3ae8a3f04da0e1c0c142e98d760d72161c22b00fe0cdc1b1822b00fe0cdc17482c303ee0abc1d9875d147e09b41348387050240d4833824d218605a48764363a1623fe484682b7070e07dc1adc26d0ed648ec112426b86b61a4c1b1423b84fe121c059422b80fe0cdc7f4908520de41cc1c382b704563b4c141826b0eda4b742e283cb203108ae7f49085039641bc15b838720e601fc19b808b0476391c1158fa700e240641e583af02b21e947ab8a3f00b203e4136826b03e207d413f803920a60994194875f82ca41ea11dcfe9210a41bc11d9072832b01ac0ca4179855a05e2132c02304c91d6e04191f482f7020c0bd4137810604da07bc08301ed1d66035932680770abc01d4757810e4b023aac4bd25611d3e15892f88e9712ec9c1474981064e223a3c015225901ee033807a82ff02140bf422580d6089204dc083013509a60438268830302140c0442b80da10aa04bc083012d118e0448462885301b4214442f80da10ba230c08908c102660418098813b020c04e426d810e09b2135c08704d51d1642291788e77211440b4739908a1e5239bc8451015173641e85cc8e6b20f43ac4733909a4cf2398c84d104d1cbe42687c48e531ecc3d847278f661e8a392c7b30f1d1c8e3d987788e431ecc3a3471d900a1ff238bc8050fe51c3e40287e88e0b20143e94703900a1f0a380c8050e891bee41888208df320c440c46f790621f4237ac8310f811bce418880c8bab21542ea46db90aa206a343c85510251a0e3d7882e8cbb1ebc40146558f5e1f7a31fc801105918f641587fe8c7720ac3a74639909e1d5a319c83b0d0517ce41c86828bab20cc34140198e0a00622e9c7010031173637d80188b8b0e1c0e582b7075d0ece03583b28b5749dc51a45a9811e456a2d3c08f22b9169602f91508b4701d4891447d812211f205bc08b016d02ce04580b286631a8c19843338d460cca23fc09108fd120e04884828aa31b0c31d423180e608c213ec08f04f909d6047827484ef023c13b4279811e09e229dc08f223109ee047827a8a6b1a8429a45398d8a169229bc6c30c7d14ce36285a689df1b142d444e18d8a168a25bc08f0c6504f6038813c8163022c05840af811602ba05ac08b016905060388140827f01c409f44858d4214ea240c6a10a6d119e350853288cb1a8429c445f8d8618f222ec6c30c710cbe351832e866b1a8c19a432d8d460cb222cc08d221d063e046818e831b02340c64193811a064a22ac6c50b5510d603a8434886f01d421b402588a60092218c3f7086110e6039910888670054646442d802a322a212c015190d108600a8c8487a7005464043cf802a31fa1e6c01518f50ed600a8c76876300546384389802a31aa172c01518c9090600a8c6681d7005463e40c184a2414a03fc0eb018242148589005212a0abc04281f7206a01fc7778283033609a43b788010e3a025c01e80471cd2419c12690c307a205e203fd03500fe03d473441798ece09a207ac16721d901fe02880e100e201fa060c0f501820e2415881791fd23ad47f88fdf01060a0c0fb824082f305e41a6808505620e1c0fb826d0ed2213c3be82e507620a0c16f43b19d8a059c77e42e5856238dc1728df882f30214158906f1c8e) (q (ReplayFast.packedGroup 6 0x22340968581022a0c743c2878d0f221c3c45b88830a5121d61c1887d060e0d9c43a888d118a16045a2487590ea152622b8895070621f4046885d0a9204440bb8f05026a22443768861113122b637388ac918b024404685010a0a13bc44a48af8c8e3092441c50511221bb459448758fc62c8a439c61910e31bcc3c5486f80fe220c436c3950116023c1798b3a90cb0c04088831c90c70c0418e4549805a00741c1812680ff0eac55e807f0a9223123f1c39715f5164637388ea8a931ab41b38091005a00740478383115e0c042c8812710ca044418e87850f1a1fb438786ed11ba1f8c46a845711b6218446b8575026a141c2a48f0b1e26163c61348618b6a21523f1c0910b0214a45c2850511ae0b5446d407f870601fc2c8c3970fc501fe016801d0706049c1d58367157a0244047808d12e6218c43086ad060e291c6188261070e21d4439820b06121e143c8834506861bb409a821f10e221b403f82d510de16442ea86070ec130c6016801d024e023c6188f351e1605447b14c31811e30c47ca814b204130c60a2815d1f59291e430827f003a00bc046821d10e6082c78d8fd1028a3e324b9c02d003a0e0c0938abd011602344b98a47184e30c475081451d49291e1c1802d003a049c4b980cf019a022c5234c359e66066c7484a47870e0f0c5234c3185060a140cf8fd7048e3f42613c08b011a3a3414182851e42091c78d4c258122022c27b84b0961f182c30c48c992e6098406780cd078623245874973811e25cc612819b033a3cd2612c9730116023c74a81991d79303606780cd01220f0c05f4c098c1609843174bdd88b6164a45bc30717b9115e048808d0b5e115a435c86b0226044445b486b90c204544354bdd8d7204d41a28f0b070e3c125c3c6b922f52e1628185690a510eae47383ab170a21e40bb8945170e16b44a94b8791ce0eac5c2887902ee251446680cf019a0244045808d09de143c5c383c312f60eb45234b87805a00740944b85872e0e0c3f14b838c1609845a9c45b0c612d26282857b168b04545a1c52916830c7442cc7250fd51f8e045802d003a02343f143ab811600b400e808d075621e41cb83830fc71f8c0d944578a1e13ba1d5c3ab08ae065c045802d003a023c0468383024e230c0888e8d1e360a1478f4457832e022c016801d011e02341238383024e230c0888e8d1e420a0c78f43ab919a0c1c4528b4307520eac452808b011e2d044528395032e21641e2809101160204016801d011e02341238215054a049c46186450c9604444b789191e563c8422b91ac96870d9c045808f071a1e743c482ed053e081c184838311852d06176829e92a7254c374897a967719241524b398df61e7a598c6f30c2d25ce045808f011a3aac7ea819f1e3d232646483ad12e52ca6048889505aa2262591c6ed113129665238a58961f022c5878a47948e3cec0ce8ec0961f022c0468a5890f71b9c43d4a5994b23f6a385c70b109521463518850961302440468b078a2a13ba161c6ad060e0db418e82c306892c0e1cb83de95f7022c04685b90371241637786e71209233e37388ce95e31b5c1f24aed9dd6066c8174ac585f20f8a55ec02d019a04f252ccf25033e3aba523c19903363a6a51ec19d1d8d28d602e80b29467136c2f242018402080c34f48a1810e0ab44504a2f91d20e740584a03a062066c80149ff8be217dc74249fb83e6083a4fcc1d7031927de865844921b127d626e843693df015494549ed8dce1bbc5d049bb80e226ea4eac5b91017143440549d18c16186a4e0c7e5103d26ee03a855e936b0abc1598f58935f18a406049a98b1e11824d0c2831341268e02f812c9343025c94f92b4933f18a432d499d811e0b2c06f49978c8615424cac28303ee4ad24c2c0630071260617883950c96029415241cf855a0b6c0e792b492ff0ab40fa828104d125f626d843691db1354476497186160e6c197496b83ae0b2c1dd429b8536038c0594969858a0f0a4b2c3e50f8618124b1c6090c31251e343880692831824910493d8b7217fa49dc5b50db124ce2da8466925f145429c413181f60632095c131003e04aa47bd1750349205e40b896491eb143c23348ef8c821b62476c3f703f920e630b8737103d107641c84948827104c011841c91d3039405948e18e4a0c6a46cc5d70bfd234e2d7850f0a69234623982d4918f195c40486170cfa149a454c50f08c9229e35d856091271aec1af48678a1a120242ac50d0a6921461c986d8909f0c2c198484d8db61dc2422d17f067d20f63f2879c907716c423984e090731b6c3e6483785960f0241ac50f09c120ce09183329063045c0d2482f8e460a2a416cc190e8120ae1798674904f0c0c1c8482183f209da40dc089010e203240cc2ed07b9205e373896a9027134427e80de901b182c318480b824614d2402c5050b31200e165927890031b5436b84aa8fff16c427747a780ba02c23cbc7cb16560fc489b478f8b7206f23bccf010c3e3be23bac05101611d760ea81010319116632584b28673167c22c4107820e063216ac5150b5a175c270423d831a289408484e081830a040fa875c80ff01fc060834d203e094c16a4133810a01ac15d81cb237d0306060813301821dd411e878f0ef108f603f823d01821e5c81a833904aa40b21a7c613069d1e5e0b282550f2d1de63bc92cb0f2d) (ReplayFast.packedGroup 6 0x1964222843f00e2019481f814d1f8d0196459849a800b01c40d78ea300e63ea415780d501a6019401481ab04ea3e447d681c1033605ec002885b066e3f041cb83ba9937082c1908c9990e2187264acc9d1b751966647849b05ea01d464a8c990896113432c90f0993301d487d84490cb243ca64ac2f500e201d448582f50896126c6478c950bf622cc03a8071207605347e149258ae215944924c9580ea43fc225844d21ea326487e42f58936323c03a806f05ea325473c8e77088e19647364c9580de3254741843b0cb239c264ac06f088210f473786598c0a18e6015801b0a6210be2db841485eb126c6478c9b193e0bd4652842e891b18e43be442f80e201bc2178e1d02a238ca217c06f00ea01c421e8e1f02a238d217ac0d70bf60bd4069807500e601c40378065005639e46448e251c9238ec0e18c951bf6020c6528e7107d219cc3338e57184e3a2415784c92346469439592111b721a0c21786590a7a189c2f5847f0b1639fc2468460994b00ac00d8416992b031400d8c949943192436c41af818a006c0d742f581ae034c03a807105e9009603780250769327e27b849a993b00ac00d86a10831326e03a806f1d0e39ec220843d1d0a39cc64cc5ff0056006c250853108292556013801b0d461a84096402581ae01cc037802b165a0094210449b8936253c3738954992f3e042268f82991f01bc03a8c8f1c0e01c478881551f053256517866c99271114648c4431f0d323e647844500e23c540a68f42991f01bc0388dfd1c0205447064c8d8d82175441f4c8b9c1a11047054c878d321a3c2ae4c85804e006c096812915f71a8c57d4b238e06212224dc6ed093528b603889b5829a3ec244ec0710f4b3f3c0a6904c89371ba44bb40f78c96450a003c0d7018a13fc3338b2301ee01cc7aa8f7f0c3e0af4264848701aa00a424d8f7b07da001c313862904fa3d7a24dc0731eaa19cc7b28f7f057a121c06a8029093612743368e9d0106227413a8f5f050628b494c874881ef121c3398499094a128433680f71f0a022426087a5113b034c032802704fe0e740c6889d1e6e3a5c7b58f21007a0af4918489d80e20194157919905be1df438387491d1e070c74540f781a601cc0388065004e3d447848f571d2626d4260803d113a09fc1ce80f7031a07240e18fd2913b01cc7ac8f5701aa00a413a845f1e9e0a0c314889c8f4b01c43d28f19029a3d123d2c071190a1e947a04c858c3e0af426480d500e200a41f680070c4e18a413b8f0b029a3cd2641cfb9029a40ba0d7c1af015d151e340867b0a8d32060a68f1498ff01d40388f9b028e3cfa63ec47308b931ee1f6846098ef082c30e4c738056006c323841698e3182430b4c6f8a064612635c39505e60f92633ce0708763812632c70d233a10a2630c70f18bb04542964c5580ea01c4221890b9f96053482249079216158c2bb89069217242c2b2892c986321c430b43ab8756258a613c07500de3a2430f8e78984b30944968585120d30962b7857312152d16286855c82af38440ab8e2e9687380c0a78dfc9677051470c4b29965205940a681591e192ca65948f3902a63c1a594c14702be3e5a591c0d7018a191c27f4afb87364472523c5b30db1272608a833f13431e343878b84931b216419f45c58d6a17148c2497b87d210f4214497383e6254e15e82268f9304b409385bd08cd1d5e27387690fb51cf6011802b006200dc88684808c7f13740fe447b859e11ea2cfc0cb0192198a0bfc3f108f9004e2cf9190800f118c32c863f0f9100161c38283000e05fc002801312a5001e39e91cf25a61c6c3ab8007012d255e0e982bf26b5254e15689a09293145c48dc3ff0d3d1bf630f862903ee1bf411341ab835604c2475c39d03721e3c07d91908ff71bec3fd48e18db61e12425c72510961b0246ec8dd022204544e448dd931a044c54b48b38056006c434c60509ee105a42fc8b310be045443448b382260444459487b812a21ea46dc50d11af1aec34f48d58a22105a467c409119b182c30b48c98d76156a33cc6790cf62d0a462c5b90c0122de2038616915f11cc25944918c12185c24888ad8e0a203a44cc6bb0aad20e630588390c5922561ce864b015a0a9243dc1a722ea14aa2c8c60b0c320eae470881086770cec2c888e6867722543f1887b075601fc452887910de2af406780cd0116023448c809511320cec4a2489992ba246406780cd011600c400e84571252106c1e1897b08160eb4776433b82ee3a84756833b07863aba44ac3ab12a522463208662911b0fb48b6487b919a0eae1d588ce90df16dc45743ab957a01fc45686ed075621fc43d86e708ae21bc2da895690df1b9c4ab86e7019e022c017808d115e246c04a888d11210eae03f88ad0dda21fc437887b0dce255c03f8abd019e0334048802d003a023c04683ab09de0f0c34c83df0daa0e4c29b812f11910eae37388af1292246c0bb80cf011600bc04683aa912308c47568ea1067a3aa2446c17712910eae04a83ab1d420cf41188ea891071b9c4ab486f8dae21ba43fc397189d21f638785268be71c3c2f948758b7e12c2437c07f019e033417c83c307b9152679c8f2303363a621d5c091011600c400e808d1d5a3ffc24684151ff501fe55e8367075601fc437886d10fe0e0c43a887d0b7a152243ec87d060e00b400e808f011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5620b8466869b10ec486820b110d0a6e41180b9069a0a6c07286d30c020f5432480890106021c38890a9214a407c2fa8897105e252a14dc649109a121c059805900a20224043829b0f050d3641180b9109a121c3698777019603943e5847f006e008c1f883fd0a7219241a680b703521194411821d0ee11dde42684870da6192451a80b30042008c02d88b908fe037426682770ee3213436980870ee21ddc82d90590c0240342fa894b0816247a3bbc777121a101449047778416222a3b8c089010612543e687d518321c8c46f888087ab213436980890106021c44f895904160a2c3b887770fea1c1424a84930802102c271892307aa2224233850d0a1e22ea46fc085010e209a45cc02300b222a424143d58da617f21a6c0c9019609dc01b847e8173208c42686d3010a022404180870b8202e444f895904160a2c3b887770fea1c142cb8495127e100420588f5124502e641180b907aa1924044808701063b6c45c80e1069922e6043808901063b6c0428ff1109a121c05a80b3035201443c1d01f1ec2056472743d58c920f54388c0c904f10f56411864901720f540418089010e199440b8f010c1e193c31888250e4622e21eac84d0537121c059802104f502e6411884d0c92121c00180b9010a020c04384d708fe1f2c01b802307e20fdc2d088df1d563fb47f780b311d20a6c0708ff31fd63f54713843b00f61c443c183d505c5237e04280830b5209dc06482cd01663ae47598ea9117f187c40b489f8c92227a445c40b111522ee0448935220e24fa45cc083010e22ac45a895e9103020c04388df110222d6105828a9113213436980890106021c4a68645112e252c105828b0ee21ddc3fa8705092a1004205891f08ce021404485010a1e166449c484d909a191c48a484d8c8e2132417c81b041620bc412484d8c92020c04388890c82082c48b828b109a206a458c1151709208e45d8641117e206c40f87370c16191c458861710461c7436980850112100420588b508ce1404287859911710cf619e81aa96471a741b04a3d81ca02d22f3c4df03be179a485c90b147a3f82517c5b50a6928b635a86ab0d62315a4ffc37b06f229a215dcbd1080e2f9a084cc0108162f92009c109002508960f982bb04491dd6070877493f7014c89c49f98a1e14e24ddc1d90261168e1f785a292a70fac24484608b5307fc2d4494f8202494a49bc6430c2211c422e49078b720e7465047a580460fc44a4830b0f9110be02e80ae818b015c945403f8c3e254a002c07100e6241c3d28005085e24dc2228fa900de0b942218fcf087e3f1c12a8fb1018a3a8c01f8f9f049e067c38c8fa2926f01c40378e2512630574708492d8b761192384c5050a4d089e38482269257065c4fc49258b42063a450d2b525a62282062cc9d0189247604180891da5242e0cf81991d6d241e48381470009241e002814b00de00140a28e3a885f0014037842f028e052c731442f8f4a01c40378e19088a3ee2062cc7301ae031400d84a509fe28bc21786d88e6b087412d4719850e07cc157822b120e0f1438c8735247627ec1128317066e0e12483c287012d1e9600287a5120e042c63f4907800a05643d248b38b6212c244ec19f0131223e2de8854885f00ac00d85b5085d1e96002806f00ea01c470f81451c6919663608b2308a118e67198e39087638d22fdc43b1c4515062e080d701a601d4038806f0056009c34a868d0d8a0b9459691930ac215143a3892a85eb0a1c04d41af9e1e053479e41ab83e608920bdc261221501967018f7108863dca003c0071cba112c8644007888a10f472d4005800a01942e089bb0056009c00d80070b6e16e42da841502f604a40d5417b924a24742be8936800f001c00280650b8226ec06b80c509fe12840bd8c25035701d40378e0d1f0610fc7be417b800a1b24369800701ae031427f85bb1909001e00280650b8226ec03a88b30c06001c0bd81ab18aa43ea0d5c07500e2241c225844d21e23f2429885411239001e2e08603137601bc0038907088a110429f843d123a14c4737400780e20bd422187a4800b01942e08005000e06ac0d785fd05e906be0d585c1137601bc220853f0bfa196449641ab80ea01bc2e089bb00e239dc73c8e1f0bde15042fe892c800f17044dd807500e2001c0d5844d1f92150449b86030b0624b20d5c07500e2242a003c44508862272002c63900ca17ec64185c1137601d40388931121617044dd8931002a03540388029087e32543368007129e01e40d581af04ea223c7cf8ea31f5a0a0c002488f8b8226ec2a2814d111e3b1c1419020929f28b4813493193fe15ac2b8894e8c7301942e089bb191e24c431c853f13fd18e603a807100de18e2498c5c1137601d4038806f1cf238942a2806f00e639243338c271261323e64180649917495c1da4c838b8217fa4ffc92d0b0624da459c0751166324c64b48b380ea01bc6458e068cb317c471c46399c3e38d42a085f1125917ee038806f04aa17ec70c8e6302a238ba2fdc07500e217ec86781551f6917ee03884451905126e22190d88777113486642f58b8226ec038806f1c763a0c71285f50a8a24b20bdc5c1137601d4038806f1c6a39e44ff8e1f0a8224b2032cc8f09360bd432c8443087e11140bd80648357009c00d8399073a049a0bdc63921f217ec87b406585ea) (ReplayFast.packedGroup 6 0x204269cc20b0b212d26180836b169119761058cd48033197400c491f88161c2448f861c975f00840198bae9a6f01640964d358b0a2eca699c0db09fd34be08281409a5b135c3e54d1b8a2e1a7a5fdc453080212aa5f6c7f50b292ebe09681b695a71f9438448b1822a22c254ac4d708fd2a16202915684ef07e413b4a7386ee2b32529ca7306e2294a536d14f0aad15ee2bd857f178d29365fd85831769135626a8a89154a15dc54c44d5949a13542c18a80949b2a142be8a9493ff27fc544837516c915b654c8a6d06e229322b5cad31a35158e5d785630ada15aa5d7cbaf1a5e34b25d7cbed17f215c45d74d2f8ace15f45dc4d1d86f20dd468e4d2d978e1594609456b97e215ac5d94d2b8d4e1ab43548afe9a534a741ef4d278aea16245dc4d23811a022c0dd4d1f8d5a1aac5674a35a29e1f2c51a85609a3b0dac56d4c25984a12ca68dcaf306d22e4213bc2c104ed34661f8847e92731404340893908c92b4e1b6837715a5078e26e81e29a2b0fc42414d1383d20682688c87112c5301e2e38c0691eb16bc47a4d0f8cfe0c7a686cc290dd230ea67dc20b19f5342e02c80e3015d34262e585c71825303e2e58c0e99f71e2439b831f19f6186a683c30102220dac8b581a49a0b445c3604d038b5e143c23388d31a030fc4030841699ff2dc404a8a1099a7334c4e84cfb8802042c2324cf98216234a39dc81f0e76188a67bc5af0a1e33d6031805f08c92dce3778b72905719244154cf385de0aa2678c50310fb1024467887d101d33be282850318152e3637686ef171933b63768c3e99d32f5c673c6e9178d32162a08c8499cb31443758b9899bb133466e4ce380c61062463c40b118d337e3778b70988b48e43738c4499bb13dc3e54cdb8812336a4e2c9c50dce270a66dc117194e2742650cca1101d336654886e7151d335e18086b70ba9222e307864f11153356180831a99a721c41904c8f8a2a22625a0c6fd191d22c65a088b083a30bec0e84ca9995229f2668c495115a2332667c4e30c9a19d202dc05b016d333617c8674998f0c041b6831a998b2644373898e92370ff448d4cc394921ba451b4cc18c1e193c3164cbd812a12522a0c6ed0a8132ee3738aaa9973082c04a828a8dfb1bb437e4cb7881623325efcbdf0dd22faa65acc510dd230f2659c05b0161124e2718492996321c418f4caf992a236e37788da994f203c40887250e1e329c18f4cad85de0a82654c64f14ed329e340852a994b03940584ca18e1e14b264fc6ab17011c4638886e90dda301264ec40b0c2d0ffe1ff8614988b1ba46224c9791c218c264ac9e50dd626da649cb6f0dd62faa647c9e50dd2275a642cab50dd22a9244fc4cd113d320e266847e98ff102c8aa4c73a1de43ac21d90e498ab0b4c33a4c398b76126426684670a22143c5954c2785de19d249ac3951269309659584cd0969301e2e48c0697cf0fc42334bd1903e1cdc4664bad81f6049a559cab30dd61b9c5c44ab397161bbc61d4191987205dc0c8478195661bac3c04ab396ee1bbc6024a3581b604f2426c5b7109927de91f921a92a7254c4acc6ed0dde1b9c5c9495392a61bac3788c4892a72e9c3748b909297252c4a6c6ef094d252e55a86eb14f5245e06c80db122d24fe0eb83c09273042c18e493585da0aa2491c517007124868bf8794923f1c3c407491d89b20b3448bc27d006e2caa48ac841121b1e1c32b831d0d0214a22b6c56d0b062eb2475c5190d3d236e37389b89177146409c88a6917327dc73148af8d0a1b62455c4f3113f136433a42f185e20aa244ec6eb0dde2d7244bc82722fe0c22445c4230c4122261d28b4e8a7714ec55386eb14e5221e3f2852a91030db4431484d89ee1802411d2951565205e5a686e716951e0e2bb857917951e063738b748ef32a6c3738a988eef1b9c5cd477185e61dc20ffc1ff059209f23b8c39507c1158e2bb85790ac62ef2388cbf90dce2fea37ec6e713b116a655285418dce2a9a29dc6f1096d13562bb8579151112de53d84a78dce29f2248c2ad0df9072e2dc88ea82fb072c0be447b880e124217ac04705e9107e2d888ae87a71a8446d41c98972254a06bc045113903560ed847a80eb021436186c5011234148a78d03010e33e49628cf726f622fc686402b8d8a064c01a86c3144a036c59581d7017d009601486c301aa09f401380d3232646d4038806f05ca0904079807507a600ac36280d716561084260802500e60ec41578541086617ac29e81c9017e1e041e1401383b2004a19cc1d906710d3602c84a685370b2429d40b9a146427c21f8e508007190414d80830112000c0438edb0c921dc405c829b00060d3432480830112021c76d8eff104600dc01182770b4e08741668eef1d963c04371895f041622aa1a6c08301120d340fe8ef8869b020c04380891db619242d4841f123a0224041834d0ef2205a1a6c6490106022404384b71db5003e3e5847f0a1e0fc42324003904602e4324829b109a121c369800f0006020c0438711069a133426c84d51dba3b8476c87771d9209446f9844300f61c348e5803f04723b3a3bbc083010e3b7476f8ebd0c0217d444b820b12950d3614d808701061b4c411884d090e192438886d50d9a1b1c23f803700460fc41fb821d1dae3b64764866d0106021c1a68edc8e231c443b8c0dd04f11c4623f803704f5)) (q (ReplayFast.packedGroup 6 0x3c4c5d680611e6d21462da8f350bfe01840cd81971e2626ec12088511e6f066c0cb812701f2383e79b816702a2383a79bce2d029a3e4279aca2f1e26067c0cd81970b6a17fc19c8dff02ce3cb268cc4cd1a313c960c68f19803e3c62791c30707192d0e0ec818c82b7056c5948b42839f07d414081ce9e3300d420b4f138b6a3c22786c2ad05c53c2e2da8bba9e13050c3024e4f83ba44a2080c1011c9d3c16029812c9e033c045c981e913713c060f681e713b11ef622087bc952b0fc454a4819872a206277fd28d04b506d632481b49dfb11cc3ff4ef981f20502777c11710c522c6180836d11613b7676e8a1a9dcf018c10e4ee1821628ba76fc12312e13b763738a1c9db3135c23e4ed7a21a119a769c89f0cbe1172767c65f0aa13b2e36b85349d930ee41f14ec187263b02763c5190ab93b161be91829d830df43ef4d75897a46b2536c60b0de61bec6ba8618944f289c5364ebd80c638ca75cd1710b293ade57e8b9f06d22ab24bdc4bb0a8625ea164c08f0592037a75ac4c107da10a2101c27904ea080c22e452587d210f4292840c80530394266849d0162008c23e401b80e601bc00d802905f21cd24fcc5af13f13ace0a68fa29d5f05b411942238446188a754c63708fd034e0bb92bc804f16f48af4025804a034c01386d91d4b0e5c0c64e03860617526bacd41040e097415042dd81620aa2112c1f305ba089248ec2b305c5116605684588f4b0e4c6ba44af8c6e247220fc643083d0ff62d68e0284c70ff43d2419584c60652256c4af0da612b2751c5b50c093a86029928a9d3b045c19f4e9b87321b6274bd1671ad61b5433a441580c2105274ad18922d20cfa56cc6ef15b10bc605082f09d27022c04884b29d23023404884ee95a304e42ae84db0ab529c609c836091d737244754a5194a229c41b68ad094a30ddc1b88a5091fb357c37388fd06ea230a746c0e101650f261e490b307a240e2745c6e71abd35fe130879494a715ac5294d1d9afe292e68e8a4a94e729cc2b64e859742183c5d24bef8d361a3c1af456997de1b9c2b44d8b8d4e362a740c3970f1d39fe282852a9cfb077c1e04e7b837a06e407d89a2981734246058c289bc7378c5d34d1b8d76346a6d2ca2d1b490b9e15382a905ce09f2717c6610aa10a2613082889c07175c4974b3b965238bc59d8e029ceb47e41da4e739b6602fa734c4231841397e8459055050e3b5272dd091215a0a0c7754e33812238ca72ac3b523f202fa729c4d10bd1235e28a88d685830b0413a4e5184c20e2a699c0c71a65393e0ea813e82eb01240ba4e4983f209ea723c1d5020204f271bc1d7232138ce1f880388f5b38cc341cf431902383232dc65b0d061eb2719ce2b1c4a05647cf4e2b828a051c71d4e27a07e39c40ac8f7c9c47038c6e64e2185e60a841f08e1d859609f2704c6e7149937ee55889e89bf300dc01986c52322282406d8b2d965a02fa6f6c3fd08f937ae1b0835d03b604fa6c5ca2d1b15379e27b88e889b7136c0fe4dd39ba629226f1cb5d07462c126f0c30b11ad060e0c1826a9bbf395485b843f2175376e54a84ee9bb3061c29c4db3913e1f2a654cdb31951349e58d82611749161e2c38d269baf0d84082c1050d3d2ac653282611561374e62c826116b923ae35d88ea9ba314dc33082748233046401c4dcf861a0c3c01c4dc9862237226e6c59f0ce913a602e84e88aef285451b85771441372618980389a6b463405f4ca996320eb456d4c0b8b92302a2bdc57b1a6a2fe253ccca914f137165ac864f16a9370e09183349b7b1aec28c83130d3d36d628385cb230929366de8db51499370636c85b912a521d605688749b1b1a741ae4d5f9b8236346af8ab49b832e9c1bc8a7c9b1b0ddc6c64abb874a0e9c55d4dbd97ae30142bb8c489b6b15f42bc8bc89617431c85683cb205d0f261e383c9204d2b3658583ad159936ce1d383a5158d36be09d88a69b5b03f407f869e9b57191436186d888b316fc22c4abf86060c0455f4da7814206e22b0c5df027615826d2c6a918393686322839d0d86367e2dc86d897e7191436185b9228515a65f9857f0ad12fce5f98573176915a62b48bbe97e32d9c2b88b8097df2fc42bf856917792eee27b860494e729cc1b6856c976316042c48a128acf2ec42be856717752ec65d8857117dd36762bf8bd697e32fc42b98bb29933326418d4a5d86e629726cccfc51c3a110c7e14d958aba1f1c2ab4d938c1622da6c6c37b14f9292e1bd8373149518c612e86309b171abc60d4d898dd62ad2318c4530c61361e520820b15591d5e24487569aff34746bf4d838c1618b26bfca7b06de296a487c005121d35e642086c09aef0e0c1ef4d758706313a27cc40b09f135ce50786eb149135c65eb8d6f8dd62d9269dcd3b051935b62dc860489f310245d444f189f213c406f47fb8ff6444a52ac37906e6295231ec63d063534b61058cb113a128d66968a349ad7459c1f24d698c5a1fec2cb4d67881e11926b1c6810b2935861c092929abf0dd45d34d5d97120da45774d598426086401c4d578c8e12d26aad2a909cd354e397871497a32f446a048a1855a22826a8c45310192fb642c852a8f332fb43c2463d90e227422f9c5f30a55173e3cc863d0b9d352e180836b022a0c726a4c16d036d351e2de835a9a83182c3174d3d841631dc1458d3b8e46) (q (ReplayFast.packedGroup 6 0x3d7e259887581ca02ba1a0c64b10e908961a082249eb30e5c1f0449d893a23a40118c829d8b0e4c7624e9f8086112403d4e99888601ea215c4bb087610aa747c3ef0c7d3846166863704f928360e38a0c8eab19543aa47bb88761eea6f7c6551c2105a674f8f591bde3a3c0b482591d313d6674f81671d1d3d5e2da84649e93234c20c4f4185a618fc26e803101bd04160818104941b12f45064d098dce34220e2c1c505621cca4c2c3af130934660ee813e89d7126468c42df908a08ca11dc4bf09d608ec16f4f338f6217f2783c39d014206f2741ce831ce2110c87b4e83887610fc741457b9c1215ea5abc32d2306017c0944b1396260de41ba8b6e962729ac1bd8a8e8a9319241778f40837f06fc2a4488991122e62428c85116ae0e8c57f4ad595f22e6c1d18b5095832b0456a83ad16252b061d383a515812b0e42883a7074a2b0a0abc1571c7640bc0a98f9e82af055c0aa816b1f2d378e6548de282c305540b081671e0d3c6e6618edb8dce37663768a3887f70fec1fb863e96172dd44db811714f5224609d88c88cc716cc6ec43c987922c2a1fdc2d109ba224416884dd0cc614dc1fd81fc9c2312ec2fb844109d934fe69f8ddc967f0164097499f9e360a9a15cc2b9133d166e0ec859b14492cee08a811313212cde0748ea096532b9c59b83a316ed056e59f8aeb07462e020a4cb291676056c70081491c21348e2de8d2292171414089852891c70984048808b011e023404a8edb1d56116c0bb88e28653242c19448838dda220a78dc01d005e3c6a4b0c6e712c105e6045808f02f13c6e177821c9d7716c42994285850a0a0c7a44e3f8c9644826fac095092d37ce814814d1f6530d661a8f1a911b3aec7e8819d1e6505ce260888c82df05bc0b9916c9be3022c04782819be638fc6f882811be938fe14182851c7d3d562d684ee9c97024404787608e371efc38d407f870201fa71ecc19046537ce6f98e3d050e392a18ac037006a0c525a1c0350a361ffc5a184e09ea311ac2ec84e09e9f0a9c07180b09e830e6410a82a09e4f087c12d433b90da0cea78bc6e7170134fe2218dca9a6334fc3398d309e271b9c5ff4ed7892e22b430e4ec38cfe0c6a68bc9830c2d058e0b1815d02c2345c12c8c689d7f082c1d54db7889611346db4e2f894a104a572c4a50f4d29ce3048cd68adb29cc2b68ae506d22dd261ec6890d9a38ba3c1c117137915de0ef85fe89ab1a8c35084d50aee082c5fe878318793ace4e58115131d3ac63758c208a4b1ba462b404d809a14926b4c45b1ad13ab6181826107211ff6350839d0ff93a36350835d06c2076c6eb83d3027d395e3ff8e4d9376138258ac3a107151e8e01087a2816f016405b48eb91d600e2246c5151bd90b6e5058b9d04c22c52107c2ad03ea010414082db091a083a721c5f503dd389635086c50b5e1b6270cc5bd1dad01460288e8c82fb1314314817c9c2f2cb41f880be9c2b21842da8e1380c2119a58ec3ad060e0e2a0dfcb1d037e06747ec4e0f850e452a6c6c0fb01fe14e2640c5bd08c92c7e1bf87de8fe713dc3f94b1d833e06fa4dac6a3065e1b2c34f485d8d223632428cba1162a0eb456b472b84c22c7422d8b1e8e3707143954681859a09f22d1c4cf086d128e340854a87b70f6c0ce81991d850f6e758819f1fb90ca674f8f2d03363d0a163cf2703363cf20dfcebf03323ab205ec95d114a082c4614097878a16d42f686a11e2621442d18c811822216c04b8123072e1b640df822b058e0f6405e89b4858f3c4c64085b5012e304435083970c0a216c1ed83e0837f1814030864909463c5a04bcf130b46320442d8c110b6a21441e285ed0d420b1c13f91430c96025c7a0822a812f011c04b871b0c7607bc0df81c10262383a163cf131902216c16383290455216e7a7885b02a2053c731485b9e9e38640b48e24858f0b1c64085b50b4617fc30288511e2617b435083c5008e216c1428c1100c219c41ed8393024e00cc1608f4f1c25216e42d885d012e1f0c38d863b03de07140e18e1b02ce3f02163cc8110a23c4c1e285ed136a0b1c2d1806106520f941c98e148653168c03083291c2b049c0198ee6936b38540b389b49c2b390c70b4e139c9a053c70a42c7817a08ae70981671d6502f6163822b0e3602f431d81ee9c87054472b4e139c8605447094f4f82ce05940a68fb89e8b00cc0934f4180c20ca45d64f2f8062105a78bc7a31dcd381e1f88416990316d42d18f130d4217fc0ee80f90c0a04fc2eb91251c0e05a464083cd259602fa640c0f903ba1f1c03080931901381e30285ff01f2077409f85d70f8e0184049842d190346cc3b4812707260df433883e48ed30e5c0dc45a39e2616d42d1815d0bfe3ce43d645a38b6a168c302474d89ae05fa2d1cf1310c23d0464085a30382071c78b81011e5d168e78988510b463d0401e83c50bda07bc3b4874c9903053479c81671e29168e43085a31e26320470381671f0532067898c811e833cdc79c8f40990316d42ff84451e7232027a0ce0d1bfb05446fe4f3990c216d40ee85350a2604fa79bc5b50bfd3c5e0e381c31e2d3cd61fa84168ea308042d342e185c21d425d6c417006a049a1edc3db0ce124ae015824090a3214436a8bad1aee3cd45d6811d1d46214436a86c70b6a066c78986a10ce20f9449592cb1c1d2eb679a8061032e) (ReplayFast.packedGroup 6 0xe540fa8b77174e15f45b341f5872a3514559839503ea14143c041f5872a1e040fa817d0b820e741cc8395195e1b9c0bb8b0b09ee16545b28b6f0ff2101444341f5872a4c2a0f0ceb91e45073e0bb8d6282fb1b5c3024173a25e37b42ae416f8aba3dc41678b22821b018c1f940f18dd63eda038cab714be0db458c406f8422085c01c4069865232ba014c39d07321b5c014891d10c2375c09380f901f601a47c88605028638b40a68fe080d300a41ce83991ba20e546eb86d70c0a44ac6eb860511ae218448e812701f22d1435d8d1d070a2bb2014cdd11a8a0e741cc86d704fe04ac6b385df0bba289403480710aa601bc7968f83010a01b430283291e8600a414a829d0532235c0e08f851ec63d347b48f7d09820fb415681f5009e05bc450406f873a28941cc8a61131605dc803806d07320e74530898b02ee21ac512812b0dae18141948029052a0a7407280df05563f848048ff51fca012c0fa81e1021a05ca034cd45073a359c2ef8a25073204ac6e8853d072a1b5c03483bd07820cdc15582d30c0a0ca4014806f14c208940bb898a80df3d0c7968f151f163e1404281c101e6131451140699ace177c2ee8dd10dae18146a2839d144a0e640958329011600a414a829d0532235c072806f01be03c416881cf1e5a3de478a8f8b1e9a3e147b1806903ea05f20e7c225033240e4810838714c103c60e780f1044b3f840a28f9081e302140cc80f11f3e40e48249013207e406c03483eb009608920e7cf431e5a3de47a68f63039e3da2037c12b00de217c3414a618222044c5304dd78a1a24ca6b1c1a10e861d043c487f51ac60c726e8c39d072a32ba6d2c37b14c9368e3778d5c931b26348be4d678dae17fa6aeceb30226044454c4d459a8a0e741fe875d0bae0b54476855e9a8b0e544a945598a2a15642704ad58bae2132497c23f03fe0a7a2acc515125e1d742ac48598a5a21647d74ac195822b52543ca8709dd2bae35686a715d531ee3748c208fe3141c2e587f09687302c61d4995855e265215cc4c5057111be2378b429783190476942f1872e0bc25dbc4c118f503de2db80f68f7712ec3dd421b8732086a572c5bb1acd29462d68f508fe7191c3f941b585e606d2164c073059125ce3248934906b16bc41a491d8a1a38520eac1d52365235e0728ae4917f368c36280bf0d86453a455c5b50909098e35d82628f7f192471047658626375a3acc6411ba1132632482e689231324248414b829638aa3a5c6a31bc11c3636288d68c3f1a9c6d245618d7615822e4c647115510ae5db8bc50b922f0215eca511aba2a8211dc05f230107ce093812b00c223d20f2c5b70c0900fe01f81e51dd500fe0f9803f23961c3415e80471d32398c7078257215907960f9803f0eca1efc30f842b219648ec3bf82bd040e087c0f290d5093e25cc856825b266601420f2c1f3007e1d943df861f0856432c02e88bf24761dfc32a82bd09920fb46a2874b1cc642b4070891d04761d640f2902e9cef01741f8849f082d25ce30f897323961c343a580091d3239da3a5c61f12e61d943df874b1cef095c7314e6f83ae2672591c691164539b67368e83088a110421e8e6e9cdb3cd4736844b088e39da736d0f1089a39b279acf3521e522ce32487fc835b16fc27781ad11653f561d08b869fa70e5c17b4fd19f8645527e7c26705193f361838b8692cb16e41cb8965160535260858d489f8f104c7be4fc58c92450a49dc6a112753f0e59887e69f831824310487b8816140c089887a9e6b3cd487d4fbd822e06827dcc61910e23eba7dbcc3b02ee27926f9cdf31cb13ed65bb81171371107e2398e570a3a04a40308059083d3ece2dd846689d7175c16a84eb0c053ec62ae80f91b293ebe181831e9f5b40547d2814d1c8908c61678230905b05dc0f383a3231220b4791462d88b61fec3164fab860e4c6a687c20b10121e1c68786189f4f082c40487871d873b0c30c4fa386661a6477e4955a2ce3d622f3c34f0ec1009626f82d30bce077c7d18fa7072e009404688291ad50bde17b83e4804b0b4c0ef85e71f463e9c1cb81bd12aa19940124fa785a639f27d1c7690781179e2d985b90bcd18ce30486b50c6532661818c989f43143c2398e5708c92a4e26b8a92950f06340c981d909c12a060108033025129fe5438a7f08162a027cec05d0f6d2cae25a85b1165612b20e7c3cb070e073a266c4cd08f926a626189a898cb3a6425d8c649f3706e402c81b682e702240b9492381fe248a317c62f16720e2a7cbc3950c923892726ce4d160d063e07d818e994b01646524f9580b202c2567c6ed17c1294e55d8ace8ad7294c2b54f8f981631222b5c56b1549198e2ed866298fb190c63e40f78d0a1a3407b4937806e09d413d82cd126d34ee69d86189f1b191c88a4cf38c92085c67948ef8d8623ba148c661052124b6208892c9f0f0e740db4f818732085458f4f7f896a12c4549c3f11655271e01a8023024d262e4c589c702222a4a4c5c113022a262a7bdc6d707bd3dce0ec91909ee31a4434e835e9d13098472f473b9982183c39d4e879d0e3a243718e6a9e6b3a0c2248e7890b7190479a845c82af216c0ab4ead8606082c7568261116a067418f4f6b822e26342964e9b8d463a6a7b3d277078120ce1cd88329ecb098458e4f6182da209a199c4730f89086e10d81250665)))) (q (q (ReplayFast.packedGroup 6 0x2ee26f6c6e71bd932b6324839d195937b63778b6698730e7405685bf0371004e2d7850f1e6e004c30284ef1a0611cc61c48d191a213aa49ac2ed1dfe24d26f0c6e715c1373e3738bcc92cb1f8c4b2893c84f7080413d42fd85fa45da249c4530925372608881ce804f1a840134da58a023b823fdc7fb17051e660bb87989b472d9429a41f39b1a07ca6c4c261101935ae71b8f589ad32c946b18ca2950746443b449bb8246130246aca890aea2a0a097c5bd024604bc4dd8a2f00c623526b1cd6315112bb61ce8aec9ac7082c50a486b83ae06da002c00510d5146e002851a90d3001443440f1800a03c211dc005047501be002806e9ab300147374965800a25920e8c00503a1179e00285e6924700144914955800a2552148c005052135160028f409a3700148f74985800a2612676c0051d79333e0028f32997b001470c4ca9800a3a5a64ac0051c6531560028dce89e300142784c3f800a372261ac0051ad5303e0028d58933b00144ce47b1800a1ec23e1c0050f8505c6002817097ef00148b340df800a037a01cc00500712d96002910c96c3092c33a49c1938214aa5afca3d016a038c33a43f397522ef45e789bd0d6a18241f94b458d460e6c477423d847a14ca59dc207109d231e4638d7896631e6c75781b68de32cc45b286f1178d2cc637786ed16c12c8e2db8bba91ef242c08988f6961704541b5898c907b05dc485883d1e4523ae4758b0e95db192c05682a691d723ac4084aeb88b620e21c6c3a107192b4e5d984f917952ade2298cbc952f1a7c1a7c005069d1e0e3c18bb2869716c41a5485f88162d7a262c00504263564308885e889f1314227483b8b6211cc321883b0a66447c28e818c951b191c89b4995881e3eca07ac0f513290466002811f0231244e07c813e820b041409f440d87d21032487c6470be520ce1cb83e4825f048c419869d0a69006e2c08113092100160028367025e31ac3d2801a800b001448786e7122529fe34e8a2e94c316b447748a98b5e22a252fc69d08c9288e32582a893d7182459848f99cf2054c7e5412f825e23e2480c6491d3523e647c86e712012736403881118321c8c3928eac937716f4242498b8dce33b2446c88d1869260e53f8a97080a2a32446c88d033e066475349778da20f92475c7230511228651b86e7147116762ce84d71bd90f0606683c0910f1aac575409b8972122c27392a9013521ae886846490d3346c475485f8d8a1a7c28dc51d0a35212e2dc8f868a37146c01c4837872a0f92409c4a90f4d0ad65528faf169509a627e867483ef07dc15a82688ff30a6c37f835c8fd313647544363810a0d8a3b7d0591d9a0a0c82e4683981e30fa316c5c70b862efa2f9c6a10edd0d9668c8364859f0b3c89e459b86a608c2142c28502d116561bc89ea836706cc0de85b31c6d15be04382ad2345131629e85870ade2f1a01fd0dd20c64364867803f20fd13061bf897087070e0c43f44918816328464e444f8b0e2ef42c28c128027004c4dd859b0a6910be258842f09550fce08b8503081617ca1d1c50702ee18b21c2c3690c12260a1b4c609116d0ce61ce839519290b4621186b50daa201c40786870e063f04667844e8593184c10242ab88123f0c2964029872a00a214ec6d70daa3dfa014c02912a5073e425833e82e71e742048ad281e3372401c861307a501c600e8f2e80530e741cc839500e200a437780f082df136423e40f1821621844a586eb180a045c4f24029805201c414e83a3060e35141ce839902de36241b4831d0f0a30640788f2282df1bbc038402980e200a437586ef160904be37586ef12ed01ce2ef8890805301cc16886d700520e641ce8139055621841ca85ff053a01c46a281cf07320e7409c82ab10c20e12039c073053a35141ce8395156605dc65740738d7604bc2ae869d072a157c2ef816f00e60d941e082d3058a20dc6a285dd07e613dc0b9839d06722d141cc812b05923c847988f1d1e523c7c2488f2a859304bc35d8b45070905be35d855d1ee205bc1e04073825e157c2ef85dd0d7615741f984fd05de0b241178073102608d41fac08b053d0fce34e83950daa0fac1b282431ee10fae1e082c518a904be36b86051a8a0e7401486bb07d6177c512839909fa44ac6eb87e9004604bc945838502c237fa1f5c6d70bfa156c28b87e8877f1b5c26783be839f17046af81cf139a16044f241cf83ce073c2c08c3b044a2ad20e7ca9b039e2fda1c3cb3b139a044454d438580e20e741cc8da285ff00b409342d18dd601c2155c12b123a049a097c035004604ba14ec89d00e105be35d816e83eb0dd46d24071873a0e641ca86d10d9607d448e886105560a7417f82d100e10bfe15586cb0da21b5c1ca8399073a35140fa82ff053a1afc01442ff9bae1004430891d136e2e245d3817705a217fc56d8ca90b8249cc0f0879d0cfa1cdc30b8b98853b1b2c1ca81f5053a0aac17f86d10dae0e641ce8d4510c2042c6eb891d0daa0c743c28c19261a0e1c4db838517110e1e18e878518321fd437389b9171605dc41385ff0c0a09742e091250b2e165429b867d174a18a46b484f716e10bfe17f830106060f4c55b4385974e05dc1198ca905a336f409342ab855607d2167c4db190d0aae6eb891d0dae0fd4434429d87320e5425b41f583ea359a112c1771d3a45a47de41f58052) (q (ReplayFast.packedGroup 6 0x20fc49c8cd685b72db43f982db1aa127f6324821505de0e6415485b512760ef405f8de113f9176e2d685da85fb191c17e434b8d8a0d2a6d3c3951b4d23662d688d89caf262c65a486586d62192726c1d714492a3627b8a8c88df16c42374ae58a222b92131c03504c51c6601e8718883f16c420f473b8c9e1cea3dfc3950f7d06b636a81ac98cb110c6324e438b623e823e9c5151c991ef60e387d28ea316c472b472d8e5a1d42318c4bb0f7918360e38e4286e30dc475b445995da18c422c44038806183430b4e978d5a0c048c386c09d07192449d492f80b2014c497825a89af2c9c23f80db0262135a598c0db166139e634e85130a22303c1984e6f9bda1bbc3738781177e38845b8857d0d5a0dcc4634e598dce370c4438ded0dde2efc4fb8b710c16341445b4dc38b1237b2682c3731a09301e1cd8dc28783033c1e044a3826a128c5c34bdd8b723a0407d876895873eac420480b8b7a202a0c3c0c7030d06260c483fc94c7050477c8513145d1a0e6038682949f396481481591ed90b761ce80a719e50846010821105b92146561885093cf208c5378a6313ce05ec5274a578a0a2f721bbc58117fd0dc61bb836d06e229da1bbcad706ee295a693cadd17023f3458d411f9a4e284208cc11f0432084c08c4e3d8d3a0c3c6ca457995ea15e4573411f87360adc19a811f18a904661cd811918aa0cba4c9c0c9018e032c1e1895486f70dcc1bd89929c67017c01c4e2d8cfa186a715c6ef1e2d38863778e198dce2b726dec0951b79385e2eb8f36979b2f3415048d791ae0aa270acb2711a5384e43089c712d1383e32585f29bc324042a4937b017d177e2ef8f369b7b044c0b44dad82da024c3b44d778b5a2a1a6b4c3c307c1358e37386ed15e934b66d6812899ff029425845198a322b42673cb6508cd323e1c08964990716e48af4c7f85da20ca3e1c3e507be17fc3e18604987b0e6c6cf4c238dde33fc46d4c118b6a137c2fe45db8bb618025f6c50d00e52f5627e84f50fa10ca6080832895a31aec5684bcd99660a925e2ce631eea056481744f389f613cc06f4bbf8dde1dda5abc30b16ae2ef68b18dbc976716b436c4bab803e02ca5d4c6e70dda310a341c6831845135e4fc84d7164d061e1cb85b3030e2e167cd80b30ed1080e101845e966322a479289f8964f143c2d78a8701f613ba585c9bf00712b8602c82a88ec304943b04ad58bd2076427744ab89563e7425849bf9c2614d24b4c91d082e375a488c589177d23a607d819291033d9c59647f786fa3b7a3ccc6c301e11e0e2eb8c8e8ecb1e6419f4761823a00e23a1c5d909c22944462847508ee320a3a0caab06ee2e6a319c6e713b90ca607c83288b3303e41b045978eca37aa1f9c3b901bd0e4e07d8128870706845eb8adf05860e0c67389bd164a2f5c5e5839307e6004c5e143f3860e0eb40bb92730f421c0404b8bbd0b96141c8b9409790c2375c0858096872726f418383ad1766165c5e1839315121e0c2cc8a151ac60c7c3c28c1924e61e540b6825d04c20ff45e98fa307e516662cc85dd86ce31aa2ccc59717860e4c54483071dde1e143928c1924e605b41fe8bbd0a0618cc5e743938b2e2f0c2d686c50d460e4c7c6890111de2ea450a8bd304c2182c58e879d0e6e32722cbc3070d6605dc28292730f3a1d143048bce870706845eb8ce705860e5c0d08adf164a2f5c1d68bcb122216e4474836707062a242cc8bc30b2e1a844778bd305f23d642ee8a150cba0984490472b98321e522eec6a111de19243fe9291233602ec8e38f9b25161ec40568db30e8d16665eb8b2511d20e0c54483670b720e5c56f83ad0b3235a40b687691f36379c30245998d8a2c94474838315120d9c56f83070ee2241c345866307860b2c0da8c3d040e16445e9459783422ecc59282c311d20e0c5448367178616642cb8b2315a516660d082c30706045454445978a0a2fb419f42c39ae206864b486e7034107861d08770834337846f682c3164e2b5495f86a1164e0c1c4df85b503c206841d08575177e21845708dd711b2042c2ff8bc50b82177470b80970e861d043c487f5183222042cb839115160e4c48088ef1f1a285c3958bd483c326fc59381a1074207844308ae11bae042c04b87430f1222042cc41e1979a2efc0f08013178907864df81e1164d16666088a8a83c31ab40bb85071af20c1c3cd87f71f560e442cc86070c160974229876117a906864df8b2703c221845708dd702163c8c3d08701012f068404b81a483c32c9c4df8bbf1e6e004c2e08bc502ee141c0f04ad5a57e2ed45e68581137e2ed459883a1022630445458eef16163dac3c68bc508161c3c5d58ad5170a2efa608c3931aed2cc65da89bf0d5a35e43c3879b0cae3bbc7918a8b02ee2b843518393178a2efc3628c7f1f1a2eaa570c16d02ee0ff45e242c3858625a6373837315c123a61cb85b910662c0c635896903be075c462884d0ed23e6c47442c3858622c637392be858737b44588de10dce2c9c5e68dff07420c1c1cb85b90d4223bc5ea838315160b0c5df88611bae042c08d893d0c0a10040a187c71a5a30444598a1685870c1c09a8b8705861e4c0858b308e171c2c36048b19bda37843738b27176a22c41d08dff85f23d62458c3070b020e0c54588b1161604545df8bc5063a0ff43c2816d1c792ee621585c70b96) (ReplayFast.packedGroup 6 0x15fc296430f843208542dc869d0d260c3c1928b0d036e2d8c0de420f8f4a0ef40e98a030b721a8c4778019065a301c34e86970d26241c7c6827b1bc6083c332c413058615a43e2420f83a6280c2dc832d0d2e301c34987a50d4623bc00c8de31f1a367c483869d077a2c341078ab90f020cb434e86a30d2e1a4c13d8c070f4a006420982c309f2419484990e10cca19bc55d89af215d2d8e05980c723212ca659b8604961b16e474882d50bae04641fb85569577439c84c840911e1251e6e28b5c8c43182431089470c3123c660188f1166924de3088471926e11c2529c6110eb1056e0ad8a53075a2aec5864a5994b23bca566cb9f0dd6315a55ec6e71add202e7a782a08c5b18b44058bfc957300646724a7f8dd6314253ccdd314b332bc3758a0f012a2dba527cde30afa0e9e5948acd074a0e9c55c47c5a1ca1f1484b49b38c5a24e64b189d118a51f164d9862d101624e213ac6430f8a09d422e480b880a10245f1462d880e10245ec447595ca16bc53b8a8708ea003a1b7c1e903ce2e4219ac6991c962d920e9c1d3101601f419a82510c590cd650181d3101603a475141d383a62af40ab41d383a61e945b18335065e086462a8697042629fc50186a31f1a052419a805b065e0c3c1de8e47028229e400c8de3149e29641b74b6394fe1f04503815714fe1f045b18a0309ea21f477c80f90d3a1a4c0fe8d9496c71e941618e6d14fe1f0450184db0c052d0e3628bb294ff280c5318a7f065d298e5018b4314c6055a5a1ca0302ae177c1514b339a062c9a501c7a512a5053e1b7814f0876280c776414fa066053c7dd4b17a18a3efc0a7903682a737cc0a98165029e386a0a9cf9902a638c20e9c21503a52b660fe863f11da03741014a79806a1844094832f0d261d641fb8e3c8be71b0c2f947598c821d6422e485b992a1d6442d4a77806a16bc1bdc479150d0dbe1bd899906de26da53ace6b087e43aa537d2bb185d20f661d8b05107a301243dcc2117d63144602887b13c920f64f2883d16b928d6725886888e311c43e24a1997be1b9c56749ef8dd2310244dcc0b1f1e2d0c2e18c20901727bc945805306690fe61fc855c8edf101c2048a188bc3375c1d789688a3300d428c45598bc2156231cc1df078508c611883e285cb07040e1824111360b92216c80b0af610b2140d14f1b2a00d4513420f946a00d424141958d8a39ca0a2c1450329051e3d88674828b051c31c81450edd051e0a3820f05011dbe6338e0a85033cf421f8f3e841f05640a68f0f087e3c4205cc2810172112422190b52136083c83440b98502377c05c820f0edd29a65d8857f144126b601a8418836706cc1f043bb9b9e2f2a166c3bb05991616767847c832b36644d6858481eb065407a45fba4ba29222c2c5fb1c3d113e22785870b09291e2dd84b2893716d48a1416b82d641fc0aa8fa482d705ac0a98fa8859b433c24d8e6284eb0b3413a4a1f8aa2117c048834e941701846964a0780c21062458c8b119d1279e82f844320c126ce601840517d1159e2b38c1f180615945e947c1806a008c094462d8f820cd213bc28f04ed10ae5dc842b0c5a2f224d6c449087e3f22315c5070c55267e2b98a288b0b16142b98c1287770eec73084411cb90eee22283ba90bf217c86549399666098450f49018812328446748f3982607a44e748f184c22882468c0dd248118ae211862a90fb0cb4197805f2271217e731843f219d207630484908a4715d460b44eb89d6375a277c809103a23345fd8d82878f143c29183f109dd0a261e382888eef19f429546f9811e022c15346f591a2375a378c50d1f6519ee59189528cb31924047808b133e0a92329c40710bd19461de80be8ba300a4712454d8d8a291a2a5c57119e1148e2878ddb13f1128e29188cc8033370c00c445988461962213c31b0cf61b021f4c6c50b5a240200cc6ef0032386216dc3e918c900664fb8bbf00320dcc35686c11082202446781a084431b9c5b840198f021bbc1b980190eee1ab4360884110120882111cdd712a5088646684011bae25620e9c2ef0c922db200cc1d315b2221c0e9801916e61bbc1b986c110822e745be8b970c12140c7d58b1683a71bbc3738b8100321e042818ded10fa2efa027c6a3187900664fb801906e6388200cce21110e1b0442088090de2088c6f68bbf119a100444386c1107e1fb43c888470df2210440e88090dce1bb43778b0f119a364c201804f003227f416d40199036182c4fe8019140e2da43f984531b122c3200cc427084618940358221026a128c2a5854d0a16141c0e980190ba1088e44386c1107e1fb43c888470df21bd442088090dde116420088cd16c62dec5ca88f311e229d421181350c1e088c2138cd709461894228854d0a161424110807903a645b222cc8870d821bc42da88410f0e1bbc329860b08b2194449c8a7710ca26ca49cc8470df224e44d68a688ca72e543298a7488b3221c36086f10b6a21043c386ef0c1611641c189e714ee197450549e7908e1be4420879b1272279c4d6c42314f2188222cc809161e081c305881d08b23962378c83f0fda210440486ed0dde1bc45c68b79171e23346c98135084610045b5854b0a023eca329c60f1271194653788651359109e3078651084e1882111c60f0ca6088a5b6c2a1055210e477f407780ee3c9a49cc8410f0e))) (q (ReplayFast.packedGroup 6 0xe4c1ea86670cbe1a6411787c115020dfc32083fb112627ec0fe87c1082a02e21fdc3eb1cfa0fec6d743d58c82117c266935887271904361874b0eb2154432f848c84e70c2c15b836125a20e4a0f1c6d70a2a08bc38588930eba0ff44a94183909e0474092834f163e1b5c18582b70f4a143c53b8761045a0814139818283bb056c0bd884f03c6047409287a50cca0d3c1858b1f0dae1b0c3a28037045a3a3434883d483071c2c0c1826b03ba1d744fc474582b605ec42781e3023a04943d28665069e2c7c36b833500722f9c3ac40b99bda02dc33486e70dde02e450841e382b62c7c36b830b02f60adc42786410f4a2a043e0837f082a1d1400f80530f8e08bc0f186670aa2117c26686990e162fbc3ae8d190a711f1e3208deb04b61a3c334855083c719049ac81e30f8b39b46f6474582f6056c427830b056e2a041bf87c1163e19043d287c50e8a1334333845e8e8b1b5c3a247c582b605ec427830b056e04a407c80ff15020dfc58f86d70c821e943e286670aa21a3c5f78361045e1c2a3e2c15b163e1b5c3d287448f2f13dc4a94751806210647494471869e11c401c47458c0a25621bfc29b0b4e0b041bf826a8e1724fc73e8538830b0614725466f8cea2cdc12d4665819a0f04725813f17dd188e76591828be7047409286a300720ebc234439386160d743d2884f256e0e4a2afc46f0c2a1c322a4c58116ed0fa607f8ad086f7084c28d837b181d0e4e1b0837f93f6096a196c6d70d961b54193861500721a7c2978e92800b39e400289b522c60cb2193c6d5081e246c523887510010c8e28784730ea2234a13ac60704e90b0e3048622830b1a64748417b86fe056a0b9c6430be5056e3d281731bc61bbc3d281731bc62b04373815b16e20b0c203832282b71e9456e8b1b073205cc5608a0300e2378c00c88510c1234ac36183670d4613dc7c6832702b62e2c8ac840106460b0a0adcde302f61e04430839302b61b042838ac282f716042828c8c82e7280c3d283bd00e205cc2a4817b0c920fa44fe81850dd620f46ce8c0482f715240b98a030f4a0ef403883670abe2d746288b05149219942dc8185168a191c6e9817b18b22fac3ce879f0e721bec7e6880d1706308422982d5187519960388b0516ba0d9c3d289e50cde374c0bd8c590f3a1e7c39c86fb1f9a203461084530cca0b54559466f80e227940f38b0516ba1e941de83670d4619043328ab316860c9c79d811311a61e02332c82d021620b40bb81131e461e043ce88610e723f346104185830a013a2afc6eb02e51526377817394061e942af8b9915b62c6418386650a920fa44fe825d17122dd4161838b0afe05ca332ca030cde1b0c320804f0cc919be3d2855f1732283c56d8b19060e2e9c5d1860b04c218bc3278b9e8ccb157c3d28071136e2e6458c8adb14060d9c3618641173e18243328ab30cde1e7439c8fcd11b22dfa337cb19174e2b6c5cc8b1d1e4609740b683fd1f462dfc5b78fcd0f2620241b482c28ccb0c1c5d386b306ce05dc791879d0e721d147e6850516fe1e0449d832710c1157e501807106ce1e9400c86c30c82013c3738b9b15ba1ab44dc8b1b1742157c3ce8f2302da05dc55983fd1702349c2ba870a8abf2b7435688430e6e1ce43608c711a4e160420083a79bae1e021b7cd031c2907b61b783a703da275a25ac59f04d110ee49d8952877f157c2b443a786de26da1cccb1b060e2b721c9cde30aea056a198c9e514922e9c0f3887a829f23b456c812f806e294a038c07102332c8c5014071825e053c08c86d700e2104c73c8534865b1a8c4c28330825f0e4c0a787a502320ef41cc839b0586254c1d3832d09ee1fcc476812e865b0b0c1d38953065a498416183bd04a2095c21d90e51dda4194857828714d10cb616183a7077a0cb447683bf03fa00dc52980190cc910ee1618e6f0c590e9e1d38ac108120c8a1c9c14f02321b5c242414f82320e6c0a782ab140610f4531432390a2378c5608c711a5616246828e2085571f04503414f940604641cd83230f82042c3d283bd07321b5c16184b524c2014c59b89fb0726180426d82ab162e053c85f843b218112d63d281190586280c191810b077a0aac0a986d701f21f1c2ff42ab90a20e9c5278ac10c120aaa191c11d1406375c0a081190f4a1b5409283bd064600646f1866f02a50c8e50181190dae2ca45018dd702321e9436a86d70586049408e8323077a0e6436586a3096a119c196851115b112d60a086bd05861e5c1a7869f0a222b6425a4797920a378a337cb3704ae3734945435b86b6113a332c62d1cca42fc0af8f76865f0cbc232821304320cd20bdc0191492006462c8b5d174e05ec5824469824a339a196c469065a29d225ac85102b6108c2b988f9219d11a686f8e65088a439221ec6d716510cbe52f8330865b112c21e8e66861f2d3c1308a3a842b0cd4232420fa4c22cdc25a41d39a16096a097cc73025e438c22090de825f10f422390e8801f345454a8b31001d04665018b231406074c2dc86a311de083c10a81191c921e941de80191bc604bc33241198f4a074c50185b90d4623bc00c8de3077a0c3c3238f8d10de13dc5a180bf01d60464234928d0f2d0c3e3d28a03041e0b0c0e985b90d4623bc00c8de313aa08547248207077a104c316909311e20c3c197810b0c5a2ae44d9880f0e1e) (q (ReplayFast.packedGroup 6 0x1b5409987a5007e03c41b0413383a605ec03881530f4a0c2c3518132800b0c2c8c1884f0d961b5c10982190009074e0bd807102a61aec3d2830b0d461b0c2f0895282a700fc0a981d302f601c47c0826b02161e94672821f0f020b1c67789c082a71e9401f81d302a633940bd80711f02081c10f83279272201c36d82c7959a27dc5598c9308b633046e9880c82a700fc0bd8071163e1b5c3d28153043e0b1c44d85e306b643e2163c03f02f601c47c081d3058e09ac0a98b1f0dae0c9c1168468864f09ac092817b00e22c7c36a81d305f64a2c36b83270c09087e6728c93080e35c20a9c7a512a605ec0388b1f0d9600fc0e98f81058e09ac3d186d7061617cc35284010f4a10f43028327043e0d641aa8153079232bc56689f71566324c22d8cd1012a1cec524426b83a605ec0388f81109e460c36a87a5007e09ac1b0ce4900b6104c1978953065633743e584d916c10cbe3168ad2865727dc5598c9308b63bc453c909c84d705ec03881d3007e3e04163832c83a705ec19783db03a601c47c0832b04260c2c3e0887d047219041b0826b0d1e169c1a743db82f601c47c081d3065e0c2c01f87a5163e0f6c010801f0046014c1bf86d515b2104c3e383d50cce39b46b843db82f60cbc0e98071163e1b547c087a515021f04094837f01f20d3c5f787a92516055a1a7c5850eb1074e0bd80711f02213c3d2803f065e016c0e986eb06610cbe0bd80710d861e9418586a303c604740928665069e19041ed832f065610ea1edc6c31d1a1a7c1168334865f05ec0388b1f0dae3e040f181250f4a0474332834f0d220cbc42d846687932224628432f8f46119a0f1c17b00e23e048c1884f0dae084c10c81e3065d0e4e04a8ed6861f0c3c626435d8b36055a194c4d712362c9a163c96f10f2239c452891911c62512155c51707f1083e1ed82c702d108160bb8b4a83a7283c4db8b6f1b7a2dd20adc55108be184423e403f807e3e040ad411f8072248c07c855a81a3010474c40cd8a621b62057c2851e8d00fe01f815b061605ec3d2811f03a6083c057802f00620334068861511020f4a057cedf0b761aec323830b0d460aac092811d015e2cdc43a8205006e103c19484b3163e252433982391cea0d72102c039181e08b419340af8556047409285bb1dbe1aec323830b0f4a081401b840f0652355c58f80af04720ade3d4835c840b1aec18587a5007208b41ae820506c10aae5728392841f047c591815b03a6047c323830b02f6083c15b8afb04a210b2107c1d3023e191c01f815b02f60f0410782aa87831a8c36486d716ad0aae35d830b0d460aac8c1884f07260f04365821912920ebc7af42ab8f822a04155855f07d2309402c812887831aec18586a323060e4c365894909550e4e3519183109e1b2c5de8c0e841f00743a841d3823e074c2dd8bbb041d0cb673c862286531a8c092811d06590c9e339825a85f70bec25a428b815e038c25a420f8f4a2562099c13312a5081609d83ea82671aec46c8dd717da34542f08f67017d047e01f87a502b605ec1028edf177e1b9c37789f71846047c7428b7114222d9c45b840710223344391845302660a2c5938b3a840b00fc0ad87a5041e130408582050dce1bbc2a442158e1a0ffc16a420f807e1e946578bbf0dce1bbc3c08e8500362dc2102cbbf0dce1bbc3c08e8509222dc20e9c03f0f4a37b45df86e70dde1e044fb854b1701061638683ff0fa504ce37386ef156627dc22d8b7082330f0428d870a81e308e405c406986560814094403f823200fc109821900d2056c0bd86410d861e940f1820f065624ec4ac406982f6056c01f80f100d202e610c82130d860c2c3d286a30d7628d41b0835d0c2204e41e08c0e80d305ec0ad803f00d2190419586c30f4a1a8c1288dc1061621f40ab4069807e03c4103864102b61e94125814f0ad202e40bd91830dae061410987a5043204cc12881d3042605ec8c1897100b615a436b8219026619043d2837b042a15444b8830b0d1e0d843ae8068842b016c2d3826b07920ca44d88e270ca626aa107d1830dae0852102d1830d460c2c3618a350c220fa20f8c2910aa1078e20b8f1903bb325452941d38cce1f12099d153083633b452940f1847200fa05cc6e7177e1bbc5598781123e2dc201fc6410d86056c185817b0d46213c58f82b70dae02e401f86bb0266049408e832701e2023c0b2c08b0122287c33384b082671aec18582b7163e213c3518a8104e60dfc099866715021aec36b86c30726024431a8869141601646ab4133845e19042a8845f26b213ec68d814f0276321a01fc0b902b62c7c36b830b02f60adc42786410d861e9435181d3024a0474332814f030611c41a788e903e208b41028597007e12bc334866704b64984258403f866e19bc33982570c0a178c2c3803f02ae0d5c0998f0102ca3a1a099d0451fc2406c81c904f098e04ca0e9c0b902b62c7c36b830b02f60adc42786410f4a1a8c540837f03ba09cc34789970cce0aac10781d31aad077636b81dd0d1e078c31a866707271b5c32086c30962200402c87b683c719043cb935883bb1f0420f851f15020dfc36189970d3e0d6433382ab1aae49840ab40b982b605ec427830b0d861e940ee80b9024a04741e98905069d02e60ad81dd0d762c7c185817b056e213c3d2831715021f041bf827303c6) (ReplayFast.packedGroup 6 0xbbc0148ded17e22e045d0840705a20da21d9c01b0dce0ae65bb83eb0afa37b2109c01b0dce0e7c15c83b314fa0c0c10943b38d861bb4588864112750ae600d86e714fa28445bb83f90816326a0f8c01b12b2006c0028a4b03e10ade373801b19bd084e5d08ebf142107c600d86e719be006c0d08005129a34ac0f886ef06062e841b4838510221404392833f021628bc7da41f1913a2c6a03bc64101b20b2c0f8401b8036262c03b821300361b9c1d982b9036a3e5c63582b704ba0e043768be113b230ac6238af508b6182c64b886487670014553858315150ade00d8c6b070225cc0da8213056e09bc24688670b0d0b0e0028aae80ef0ae403b801b168231ac1b3838102223a5c6b142b980361b9c56786e7003601dc1e286ed168228e410580951792101c63b8d3d100e203c40886870e0a1c8c3928495051a331c786877f0ef648ec3988c4307660ae435482c287ff1bb455342c18dda2d043888237058d084e00d857b00ee0de403b801b000a1b9c1c382c10e2101de0028c850037084c00d8ec105f20ffc248836706f201dc2c488d480ef187c3738a8b15222a7c2558aaf080e108c403880f0c121a1c381862500ee11421ffc01b04263b0470983ff09230de465d43ff86f21afc373838715362a4440e8aae85ab0b5447687828037084c760801b1c26187c1ff8cbb0dce27742918dc916a10ffe1098ec10036384c195861f0dce0d7e1ff842d1af1006e10983811d8204ac00d88dd08263dbc4c186e706bd006e109832b07023b0400d841302561b9c1c381e51e963dbc160820b0ede284a00dc2131d821b9c54d8a910036264220ac54b10450efe2da928b1e12014c4544213800a084c373822e842710540da8973077e199c24886050b6a084a248c3bf0c9a34ac1ca82f90d820784420879b0f0e2024423825d0c9200143738491095e29b43ca913512760e1c4318ac8877f4a341ca886d0c920be4415826909ea3294058802303fa12d43b880bb059626745ea893b03be0efa25ac3e105962f543d643c78a6a26fc5d68466858b16bc1e3425f8a22265211fc6c50d86453c05f81df058a39f41ec869704be1a344f883c280171b0c7b380db134a08fc00544b380be24ba0f9c5af03e6234a216c80909563e9c2594415800a105421644b3948612cc50b44159a56001420a86c1108220243c381a10dce12442578fa7148612ce1b48a1c895f0014255c4ab155d10561098e13082910b60d08589085912ae0028a9106d22a2a248c9dd1556219457c443f887e36ea1b0c6e7070d09ae0de80fb1c6d003e2da850f04d6003c1b0448d9f2a1db43b844838c9a29b223ec64d17a10dde35086c30c8a126a1afcbff06ee0d7a23bca3d1d4511a64388c7688af102c30e443d8e3610a221dc991012a2a421cdc39b06f50c5618a891a885b34ac36088410f0e1b9c3768d63190a395c32e8a38883f0014745441b8bb211dc41a421580b2085220ac6e707ff15d448843fb8dce48621fccfb514f90fae4a58781058e236a1f4c0dd23150f6e1c0881887ab385446988f507e2135a1e4c3b907bd0f062de812103790e6e71b837f97560cc21bdc5b9072e2e121b0c26b11510d7e08a82c086b317a472984df0ce90d3e2868855137e0d3a1aac861123a14341a7c9c715a2049a198c5b917ba2a0a196c5e321b6433c86c8e63088610aa195c2ed070220da194c36712c90c9e17680ba858f045c160c679122a1b0215bc39505e625cc0da826f0f4e031c6b4427d81ce0aa2139cfcf0f1509ae4e384d6846f2a9c1b68af4845f0de452e421f84021cb416083e28433134c217421590163e54064827c84271b9c0f241f7816a167c5af41e58b1216045da41e38afa1c2200dc01b0b0219dc46341d38b5a14e20c2c6c3152d060e5e080de82f70ebc0924153805e00c430a413187662c840fb412997c630b422d8c4c824b07ec3d7411d823a2ba435a8afc823b1adc35c8c1a8233017417340b982ee23da038c4f103c900163d2867b000901a67348bd6807f08dc15b928a800b1a8c3d2803f00d205ec0388f81061600141cd89bb0982042c58f82070426392419780b9023208544a94119864e3392078c0c3251502e62098569065e4284478830f194224e2034c7a512a600141cd86a30b7223ba002c06902f601c407880050172046418586a315020f040c2411982f601c47c0806901e202e428a87a50c82254c0a783fd0ac204c205cc6a300e20c2c38685150d8a460c42786d7042602e45de83ff150d02e603891830dae2c24427821904261aec18587a50d4602e4262822f02720464449400582f601c435d80690d8a0c2c3518457000a04740928129065100160bd807103c60012099c4230c4103c601f87a502f601c47c080f10ad2104c1978331026602dc52c41338f4a03c40bd80711f0200fc198832f082615a4427805b14b103c60348b3301e104a622b85af00e20dec0c140f180d2115c0bd832d00e1003e0078f191aed01a601f813308260cbc03487a502f601c47c081530d760c2c3fc80f1016e1f04241832a80d304cc078817b00e2054c5408129043201a2094c7a502f601c47c081530d7604cc07887c115020c2c139837f07aa199c3208a810f820dfc1a786990cbe08bc05b86bb07f60d7c07c813b13f604a400e829103a203b2078c17b00e23e0442781532306))))) (q (q (q (ReplayFast.packedGroup 6 0x1a84362850f082209846a0894b035a207a0c5c005087e10ec35a81f5031610b428389ff03a23c2c58941d188a20e120c5c005087616d4350850f083623bc0e882d103162c4a0e8c00505de0744331839e85a300144ff8369080e15cc16844518606252a208c375120e19244ff800f111613dc20841ad860633ea0c5c4f708e6062c0d6839e86eb283c1ba89e883eb07d458c443f953a0dd45bf443b973e0dd4556442d95420dd45c4442590460dd45d1441596ea0dd454c42b984160ae2208c4ef10290ffe7588b7e87eb31045a586091f710e6e5448b25142a26f410581171f5d0e6620486091fa10e1e30882ce86ff13d460886748587191c27982c30b3e3332161c64709e6037c2e4842e858327bc62b406980d2315a145cb47154235fc61b4275956a208c5568ab1073501c6145837f00e209d400e802f000a08743f1886f00290a2e441807084eb2414038c0050d7e09d41cc80710dce0de44c88aa31536242c3f386f315161024246407187ea0b5420f83f5073209d41bf83790dce04ac2ca8387153e2a6c1458071082a2a2a145c01500b610ec0b442758d7e0de41fa85b5083e0dfc1b382c106aa1b9c54f85951322299c35582f904ea2a8c0bb85070516208c3fd8a9109ee191c54586750c9a2abc2778423102a3f02145c2f9153e16d435082c311de190420884f7199a197c76485eb109909d653383ff04ea003c4118647057609843268bd105161004546427585f22a7c3508a6105862a2c20882751c8610041684411951612ac548840705a10ffe011850f19ee005452884f70c8e1044721892d00b22caa1fac00506f232121e0c05f04390e6e3278bd08733107c160c36710fd07363538c9e814f029c1e040758c96333443682ed072a0f1413f8f971c1e05cc51291c700ea167c1af928d0f62482c495842508660ed41d881cd05810dfe2ee841e86bf08e40ff81b485c7023c1fa4299964606820f8c7870f360a620d0c95900830014020836710fe00aa020c02b034201040f880ad072e0bcc4b9890f238e0b720f8c02b0342028c01581f100810b761278818808300ac0d08041015a16fc3b482f30ee2200c44a40a98d1a22ba020c1a10c8e0b7401580410b7e0e5c17c8c4f1c120f844688241134a333405d82590cda33ac644807b829a3492020c1a105ba00ac2df839711de0f140cb82f91c12366c6c2824f048609646a18d5b1912010438c82af19560b8c054877f23c201ec321893715b21064178c43f1b950b7601581a10147213427b86470fc60be46668f590f62028c01242c1855e35d214cc33f1a9208ca120d2cb129e06da0f2c37b06fe46420d0c1a10d4200ac1cb85bd11de0be40f28f970c9222cc6d98237846e02fa0f2c02b034207940f8c6a1072e16f447781f083cb00ac17c81a10d420e5c2de88ef1eb207944598237817623444d241e58dce068401582f91eb21f8c4c9837b03ae0e6c70b888706bd0686120802b0af6104c0f282dd046e0e5c32c81a113264a2c14c882b117239b412784dd238206d214cc99309fe0a564688770848308dc0f2802b05e63d6443f83970cb2264c468824f05e63d642dc8397036a1efc6ac8bae846f00ac1cb81e50cb234ac11786e707fe358c11b8e090d8108de42087871a961c42117c6c30c920bcc1cb85b91eb2241c3448bc1045e0bc40508e7a845f16e403b857701bd07c637383ff1bb20b0462241e59a561b9c21681e51af100ae002802b0dce1164376823683230e54257402b800a00ac4a98451045e00ac00c86430d86062c69581911c1e00a40d081f10c9a2acc37386ef17420e645c086090c5507c627b8c26832300ac37381f0831721bc27b85b70c8611cc2579159096201740528299052a19d47d185e703160a42015c0050dce08bc23584a30322192c1ca822f0b761a8437686fd0db238945a6802b048230aa0c8c191094e128c1608eda894f1b9c25183fe848305dc120825919f9128e1178f0b08d711640c8846b0e221b9c25a86fd06021ab43058eef058e1e2c3c286f309461752160cd390dda2afa0c8c6e7045e114432582c10b76129c4f186a116b631141ca914316860642253c2c108a208bc1ca81728583114437384a70582116494d42c18dce08bc24a8a4d058112d64cd8579058e2b9a257c64b0b6211cc1a5868b0d1213843ff8c7d03b2198414884f319fd129e2288823045e321424ac4f7105619843b88639109909d62dd850f08e6390c5438401006609d430b448d98e22aba228c45908d61b9c6ec820b08a111ae2a08459964608ba038c4f70bb60aec330807085fb1cbc38b42bb89ee176c43785b70c8e0bf433a842f08d62fda117c005045d078e20481e285732734587422f8dce08bc37382bb057111463768d6306020fe61d58c4287d71e8c77342bb802a081c1f58aff19aa1e2c37982bb0c390fae1d5830306022b2215cc6e705710ece4df821c85732abc00a82070d52258c37988470d8216245454015803600545df4215842a0b9a00ac6e7002a006c15bc0051abd084e205852a802b0adc002801483e31bbc15c40158dde006c0f8821307660fe43738b1b174a0c0c69c8a1112a619241f58ded06aa00542038ba11702187c5f8845887f31bbc3738b1b13722ddc5d28cb710e23a721d9c6ef0036129a109c6ef0d86006c109864507660fae37389531276) (ReplayFast.packedGroup 6 0x26b20abcb650901001e003885e828f38a480084431ff904fe7728df708863ba209bc9c7024e30fc2cc40b981f2055a00dc0b900360ee41db838105f20f241f286d722de051a00dc01b00770e5c1c08c4e80370e04007803b01720edc1dc844f205e4a3477583c505f2313c63583c90dae0d6486d81c7026e09e41618e5b04da094400d4137a15a053c867806d098e0914128907f20c60abc09b40b987022b1201dc44f07020f1400783371cc60be485683e3076e0ee48178c6b189e0f2436b8359017209e4161909103ee00ec72d907f04da08e400d40b9801e436c0a780b903e604ac5e240b988560cb442f815709e63c6409f400f800a003c05c88bd0172003c1bc895c8173001405c426386c2357210cc9c70e79074635d82188173074400780b90325074600780b902d32e6437581688173177405c41698e82314205cc0b9001e12420a3c0df09ea051c30040b9801e3394007836704d205a44b289db03a228ec5918be3012a003c5a78bcb17fa276c16a8c2d0afe02e20b4c00f169e0d9c134887f13b6305451d8aa905f23b245e58c4b0d6a05a45fe8503022e159429487e70fc21bdc3f68e0318de183c2e08c4d18a236d461685ad107608f45f1832f156d05a60078bcb182a0d9c625842304d221fc4ed8a3b155204442b9826308ee05a45f14275979e306c6008a8517c905a604a8169138e10d477d4269801e395a0c9c6e70e81062e653861c82bf278408b8c028267300408b89de817b13cc2e484ac80eb05a414282871eb501c6045801d005e023405e821d1119003e0028071001e23f4473807512de21b430588c3017a22947dc82b90216045443c8929072e348a03ac00511fa01d41ca82ed02f101d600288fd1186030c00e802f017a229410e82f91c96181c7dc928b02be37c202dc2af0eb5003e002807106ce062c02d82f910fe3b240078d5d0d4216d40998395103219241bb914305ee470c1af80bb0cce24d46a28075196504ce1b3818b00b621fc0028071001e35740e8819304ea09a418c811113ca277c4de89cf13c2362c327813284eb0d9c562818a845b04444c3419385f23b2456283b7082213f4751400f86ce062c63583670316016c0028071001e064c4118ac504d22a641168a8884d30be4764887f0b6a0edc00289e905f22a241618a8f080e09d2116c57f1201003e1b3818b00b601c40078a01041608b45ac887f134e2c941348cdb166909a65928b5d03a22cf46c5894702662d52116ca0116ba0be47648641158a2d541d083b70d5e104468782f709fa09a442b86d70c9a18042e086e4801f0d9c0c5805b05f23b24038822d158a0e841db800f05a23ebc3c587850de630643ca88f110fe0be449c84f90b6e0b0a007c3b707420c0c17c8ec9051a3ebc3c587850de6306411985b510fe0be400282c30592003c0bb828b14610a3643f81d10b6a0be476480050586003c14642d1841628545108a4514d22402164c96313bd0a361058d87142a28a42fd8a310c12267c28385c4845b0d9c0c5805b03270be40becec9158a0edc20882f709fa05f20c1c78b0f0a099c60c828d1b5a08ca02dc18b06ce21fc0c5836718d6016c0388183000a35746428cc304160fd437482c88307016c0c5807106ce060c43f8005025635740c9857b0609064e0028d5d025615ec28c8cc9032614541a585b108de15647528efc832715ec0028d5d025614640c98f2d18d600146ae8c851682330c686820b02ee0fd43748b5c84330c4c5384205819611b410c82028307062c1b382d1040a0e5c2d982f9252623bc7e9822d076e1a240c1420580b6062c2b1800500e20d9c0958d5d1e8623cc19185030a521fac3928c6b040a14941cc839a86472fe40f489ca860b0cbc7e342d180b6062c038836710fe158c002812b1aba178c44d8f88813f04148b1813e80b7016c0c5807106ce027a15ac9c715c9027e43f800518d60b246428c451682330c37482b91695016e0c5807106ce0b4402d8305013d08165528a3704160ad204fc3230c8616ec3508a2505f223bc1ca8937029e0f8c1db84f30822027c8a2820511761e62102c89b089e413c8059105168234342fc820484db28dc0f4898680b7062c1b3830506ea0b44350818b00e20d9c02d850d068231ac0c583b705f219040388005029e32145a08bdf198610448a288a70d86189c0c583c50f66181c13644118c82037c148889f04050f2636a83e486830d9c038818b05a20dd402d8f7b0681016e2278c6b1136178c0028c8516822f7c661820b012a41ac02d8f02860b0be4764426d812a082c30c8d3b10221c8c3928cb9055a3c343be8a3f02220c7c7d7830504d90dd6168836e868300141a742d183161a842de80ed872e23ba04fc07d013e03b20e8c00503a10b265248c5913ca2ad415c8b5c84c70be41f18ec9076e13c4751422d872e0f220fac6c3062208b40fd8201059107464b28354835b15fc62e418b80e2062c002843b082a27fc204894b18e2203c2bf8c608317254c0028071031606b421284eb085a07d40028d5f00e210ec3278dd708020d545758bd110722c4c130845309ee0d041ba41ad92a6062c48e88610b6a1a8436188ef005214643cc8263025d062e4a98071000a10fc21d860903ea357c0c581ad085a172c283894b060627fc2b985c4835b00142128d5f0c9e1ad430481f50b6a)) (q (ReplayFast.packedGroup 6 0x41f425e809b0fb61f648f08db90e0e091c0f5d07101ce07aa134c1671c89091e074907d05620acc83a82471da209a4129907684d307240ba858b0b1e065c7268fe684a7032c2f2424781c2391484180e920fa3a3c11bce9f20ed026e11780e920fa139c24584891da241dc07190710566026a006c00d1da2089607081ea819308bc07484ed20f90036006901481373a3c841400d810603a483e9081097a08bc06482250a7a08dc39787bd00ce00040068e4501ce41c4218907b0916026c231827f050e0a0c3139051104241b211bc22f01d241f43eb84e7091610c483d4225a102071c04180e920fa12f411782370e66173c3eb858b09ce121c2458224846f08bc0748603121108be074907d019641fc223844120ee179483c422b9ea603ec83d4225a25e41ea0ffce8f20f103ee0cb819b1fce03ec49240e981d207ae72281bda02a059e0b3907e834b40547228fad02b20a8c7a941918606082c587826111d6164440382d706ce306458a83dc826709747b04113837a3832005c6970d1a0c9c05d8f67077a002c12a888482130b941c440f7922e464a027c04f1599028e027800f000a0dc2027cb5506be013c62081091866028c08981eb0d8622cc60080f716922bf2027c0a3022607ac36188b30c8a259c027822e8227042461980a303d6312c07b8afd13be05dc0998c010a0a0b0462b92730f3a1f9424a8be50226084a099c0a303d60ddc1604109814607ac322839502123894600410986be028c0f58967062e064462b81090a42028c4b3822f13dd042607b8afd18ae2f9462585210212028c18b81eb060e04cc0d28225040e07fc3f5897304de1dc42968775078604ac0ed8268844b07ac07b8afd060e028c3928727063e0a6c58e41eb86be314c0f58c0118962f3c07b8afd119e20443928d4a83d703dc05182f30c923e5c0f58db305821a8411b849a83d714945918c4081470b040028c4b1b0e03dc57e8aad0602028c5918be5034a07ac1b78c3283d7028c52089df000a2ab407b8afd16462f9404a8b5502ee341a0d2c487180204cc084831f194e1e3430d870f0eed028e051835e81db0c1c7b283ad0f3a1ce45c340a38582028c0768c1b062e312c6c380f715fa0c041608a4106d604d432e87850f222e1c1d0827316063d64723824704a608ac7c940ed862e312c6c382c1034a07ac60082750f161bcc49c8be518960c5c6c382c1034a07ac6008275044a16e4076427581ee352c57e42258f161e34379870f0c3619f410981630a4d07ae1608c4b034a03dc57e8a4110c2042c1b58c9a834b10046eb810881ef315c4f78c8f16aa277c07b8be5000a2ab4181827b03d61e1460c878d0e0206940bb8c33044a290404a816d0e1e1e2c37b8c570dd231041fe8be504ea143c75184931ea909ee4ef800502222ab20f5c22514822d540028aad0606003c0f5831a844b2d540028aad060603dc5f289df001e044419f87850f1a306438081a502da05dc6198f971802272460d83fd058106961c681a481ef001407b86c313be2d540078aad04f60e5415d8c33121e30040998505044a26343b285f10b82213462042bb84f603dc4b38190853709740ff427b96aa2ab41818c4b01ee277c0078d8706121e1460c827b04ba0a6c44b838b02da05dc1d08c330b6211cc77e8b070a661a4434e851d06c909ee07b8b55001e09ec6198fa3066605b43ae8ca307420e045f7427b801e2d544ef83090f1a1c0407b8b5502ee04446898071188107fe1ca820705da1d9a07bc00f16aa314c00280f7155a07fc13d8c4b148209845568d871a822384184427b81ee1dc20ffcc5303fe0f6c52041ff98ae2d54007826103d60c243c286df0e5507ae1058c4a81ef0edc1dc80f712ce191c27981ff199a2d546298a4104c2315c4ef89670b3e26943d884d9085e07ac2d885b71866289462085c71fed07fe1dc8967076e13cc1d089df16aa003c4c081b51056037c10387b109b207ac651835e83d705b40bb8ebb186503de6298b5512ce097413b8aad01ee0e841dc83b70dfe1e54279879f10561bec3268d41189503de13b8aad04ba277c5aa800f03fe315c088833f0f0a306441386e902ee310461980f703d60aea0ffc1ff06c20bac1c083dd10ba206436586d104f50d861ed827884ef0df476081f904ee38741f141a5834a02543b88a4086bf001455642739eb22c0c2dc8397036e042c0dc809306ce0b5c1af8a411896082c139832086bf0bb47ac43598b82130c3d5434b801e15b21a0cb890dd630ea0c5c11703150cb62d08ed88647354c04c40af800a252a03ac075015d0c160108f4485ef0bdc1828e39088238ea182c443088a413217bd0431c6a113482240258f62022c01242d58b16178a0bec57b1ee901c617c838118d60e040be8005005e007401687e3024e0be416a821d10de0054038887885ab0e540bc42bf857e132c4ab86e30cb50b461bc800f06d62b7a164c921067d07a608881e91d290b0e1d6862e837b32447c140f1803a03c20d5c2af035504660de81b901f63c12031c06302310ae60ed8912854f010400c416182c21a0c60b428da526254a145c00f1a390a260fc8005043909b6105826c850b082c181826113a218f4403881118321c8c144838a84db001452d41618d0629ba0a5c7ad02c209a40a5893084d305846fe8e0083ef09bc15341f3803e) (q (ReplayFast.packedGroup 6 0x15fc38840f78d8a03da0acc64503ed029e1ce80a6819f16b43a14077819e01da0a3c50f028d039e35480e680ab003c15e403f80aa00fa0a7c397036505361ad857a828f00d423a41418c82053a061c0c3132504fe4f38e40826f003c020856a825b0c0c10583090f161e1437d8c1918121b7c72841199e0e369c085816d05bd041e3738af8820b286c23d8a3a8207357401588dc81a303444f94101872a36aa07fc00f0082027207ec7f7008103ee2728497115a0da2070c0e1013903ce4f089d308b6270a077d01d1daa067c7ae40e99046193c55a40e78d5e1ad46104065827e051c0ce806481c7280452483a5141d03461368af68193097c58540a3800a2aa404e8367158a003c8cd80a3000a230c04e8641019232142db84f7199e3332064c09d0146013c320800f000a296c55a8a65075a0c1c35980c901a20da41c2880710a630649398b1d04ba038c326845f199a114c271847a81c705b42808ab50dca32142e0858d03a62a82051c00f000a296c55a8a65075a0c1c07188231bf6182c317864f0145038e1b38c6b01390386007804114a9035e8cd83e281a30b4454440c9801e2a3c1b58ae2816f02dc1b58373000a263a05bc00f13320de40028988813b0014145409ba51a046204cc02f011e0074048821d0c8a14da036c60f0c9e01361308307058501263a781c50ef5011e56a85e2808b0e746d54043806a136a008c005024d002607c8053001100060009014801b04ac09380ff08cd000600880011ea6057483f400182ce391400080c501f2059c7228053000a049c78285bd1a8e0ae40a0885d08cd0026002812c8003030c06380090d2640540008ed101c23914021819702b206947a9830b00b204da000c00d21024054074907d0bea12f41178083009a139c3ec87d70fba1c1c31d80450c1a02640008047007a1ef48288e45049241c416c809c808b01147a990150092031c0cb819b01350136074907d091e01b483b404581d241f40069081202a17d425e822f008a067c026907700da355404c406d809203a483e80cb090e122c0bf907a8093010c0248fe700da3b440cd901480db0034004869d009214e42d886d70da627e422a8fe70086065c061901503323d4c07e8059016e2cfc1928c55061a11e410a40498086065c00480c7020d010e80a8009018e012483a8043002101362478d5502e90126006908101d241f4024860d079641c407382688093003484080e920fa08bc3aa87528087040c1a8813c801b41fc80a800d00121a6c34980c71a9a353c0a881051f4900360219015001a41e42a98011a0fe05447d2400d801a41dc0708ed1009203a483e848f0a7a1eec3dc8db90e0e0042021c53d001a41dc074907d1c8a013483c804305b501362a9816a801b03a483e800d097e12ec0ff9082801b003402680090d261a74061805700da15741f78c3f233501b60368008809b00340048e45009a3e94036c351233501360a69014801b405483a81671c8a015c83f81671c8a039c83882b1044a3b44041853d001208bc06380c302ba05447a98fa50aa60a8c83c8c3f00da0f9c21e4009a02a09a483f800d045e03a483e80c701c23b4480a85f7009a41dc2478009032e067c0cd8f531fce03ec0c7907b0b1612e417e81c88013038476880e920fa013483b848f001241e483f9015001a08bc0ba871f0caa0ba4841815113ea154c7d2404d8012094c83c400981c23b4480a907f001a03a483e80c31a9a013483b80570012121c245907b07e2167454a874d065a162c7f3819b038203240c080ef01e606147d285551a3103266f7873e801303a483e84bb202a0384768907f001a08bc06386310fb61f649088db90e0e035c7a98011001210a429e854312263e92008c0e11da2405406b8f53018e026400881970336162c04dc18f1fcd013680a80e11da208bc074907d091e012431887db0fb248443da870712f6103402680991f4a14847a9819713f5004606380d701322edc115400d81d241f4840800d0bde41fa006d081001a41e40088ed1202a020c03680e920fa12f4117809b0f7a1f5c0b384e71c8a121c245848f20f641dc02b8e068137026c074907d097a08bc0b38e4501ce41c4156906d01921f6c3ec92111b721c1c068907b07da122c75a89a908c215147f3858b03aa3e92068c0e920fa034417a905103f23842068c487091e1fa41f890768137420c0f5808300da03a483e822f0566283480a4011801a41e4840801120f6038472280e920fa420411780d1013641da068c4bd00861d5a04dd07b07da40540e380e320e201b4074907d097a08bc04d906d0ade4844214853f20fd026e02e80e101d241f404d80d105260a22068ce4501a24142008c01101371c4c32a809a802303a483e84bd045e0044276409b845e03a483e84bd09d9004680a80e100da03a483e84bd045e1f6c3eb921101361ef41b180111f5a3f9c214853d0201026e071907101960acc156908320da18dc04d847f006e384204dc0e11c8a03a411b907c801b03a483e9081097a003404d907b07ee06f476880e101c6391483882b3055a0324841906d0fb61fa48f08237893e08da0ded08101d241f425e81bd0e3e195406441bda102003404d907b07ee030c0de8e4501ce41c480a82b3055a420c83687e90c6e121c8a782f501ae16c48288f531b1a07e4719409b81d2) (ReplayFast.packedGroup 6 0x7412d83eb000d007603884390aa2184c118400d80de21fc006807d00c2007404c834f089d0076037887f0066003403e8057020201840a082f90156014c04f808d005e0074016808b012203c419a821d00c902ae1db83e2813f0034037887f00fa006c1a7806080cb19041018a870cce06cc032813f130e263c10589da80a701f40298060813301bc43f800d00fa0184029800d00de026400d80f117890266037887f0066003403e80570202018432086c30d76143410f81f507660054496809902ca11c204cc13903a209140a4407d85f22bc2030c12b04c605f2006c2f915e201bc019887f0706018417c800d00ae04040a0807d067614d41e383050172032203ec50d1a5e001c2978148801b2bc406b80c500190186095810302f9015e350857b1b35014e029834f0035014e00e82fe8067014c17c8977189e31ac57883e3072e00cc18283c106ba096a019c06f079a05240ed803306a60d441ab825b013e0994092854f0a1a17fc2bd8bc48067076c09e8033003e035439a405385f201bc128928d12e6014c0308c4f15e20f241f1839707421bfc02b801500fa02ac07781bf013237ec0b68a01045a0b7a02bc39700ae02ae8cd8ea080af4a34055814300ae12c414e83f11e9102ae94680f11aae2a34893814d004206940818f74813301bc72f807502222ac203ec9e1130e3a244d3406180de014c17c88d107c5014e94680f104a20be404c801f00ae014c03e80dd01b602f4055866709b2137c6278af1029e18047528015047a0182055c0db251a0be462783c9029e3a9433a81bf09ea2d0203ec2f9013201f407883e301470edc1f9409981e2449c94580c701960f8c4d28ca880df01bc1b58373014501be04c806f06f2013a04cc06f013a0d9c43f80b702220de40078af70c12003c57b809d158e45341ca80d11f7101ce3238a2a80df038405140639bae00a42da86a100b21bd442688ef1526018a02cc059044634044a98063802200a43288e8280c306fc07989bd1386275c27290d280bb064c0b4403f807e16f401481b7116600442868c0d0d8a1a343618fb1050202fc8cd875f1d42156c11f87b1191500fe177888f023600fc32481a9002200a4152896b0b7a1a846d587fd01ee02fa01fcf9705e635aa01bc0370c8a184c01f4043811e056201fc27102b100461958011049e0184008850d0b7a33d435086bb00ba00fc0fd804302f60f4c0a98cbc80c3004402e80430d761434350832b00c204940bd80050431018635d824f007f003c01f83cc80b321844a940118052017400880430a1a192417782a105524a3402c800f0d920f3423283811cee02fc69a800a80b31aec28686a107a6080430a8023075e2b9464080b101ca388a008c6490022017402c83d3059e017402c80110d761a84155405980220164286806e80b31aec286855d14662322008c0290df2017402186bb001e14343508139002201840c28059075e105c01c820115da001403140598d8a01641f88a2680df1b242334059879a494c05f40119a8e00a4021801100420164173401182720042031c11f024d017602e886700c6010c03782ef096501be1c0805d0445018e02e8313061614343e4405d8d2e00a43508649019a19240148e2500ba0c441898063011600e41f780290a1a051c03785bd036d01be037805d06220c4c031808b00720fbc207850d01621aec8a2855680df0174188831300c6022c01c840f0d2e0c2c28686a10b6a241c1e340638616010c286806300e613ac0e5835480c70c4402180290992192418583130d76143432c806f05de0fbc152855d1c3a0d24146405d8622010c02e80290a1a192c055892d00be0b9a02ec0290a1a26fc36985bd00c6219c2d282148087026402183130c8a001402e86c30ffa049a04cc05d00b200a4679405d8c8a00a4712805d0086026434d850d125a1914897845d1d1e219a02ec099042e026409d805d10cd05662a8816f0a6d04ee2868099125a010c0ab8015035621840028645005205641548867003a1aec007850d00ae06cc44c855d02760d240b882cc835719142e841578c8a1b0c3fe40998c8a1b0c3fe8098828f0c4c7b98daf232102660218311062600a432280990df200e40ab83ef0d36325422e8ae510c200140078015028e0cac0d981ed0c8a06ac0c282f6835719ac46b4185a51a09f4945415780860c44014864501321be40ab409980861a6c002809900860c440ab804306220c4c01c88610d3606140d681470356191435d850d192a0fbc22e855d0276499a0d6c645005214342de8c810376325414985368357010c0d5834906a22184014828c83571434464418d863616a20c2c50d030a0764448418580860c4c32286c30ffa06320bcc2af229606aa021c0430d860f4c30886130c8a1aec01486a110ce061409c81790df200e402e8cf282f31b0c4c2824b02f10616361838707a5010e35d800500860bbc014850d0d4205e40c28121035906ce5e18a89164a2f1c0f489bc835b19140bc86c3138e08ec57081268087143409c88c90d76010c763411f827200d400f8033005a1aec7638a33023d069624280571b45003624280530019067e234865c833b10140d6419b993a19f4109418f8826106402e8a228303126422e417f9c5615c46f64175800a006a0b5c23303320cfa0b3cb0f10450036006848482bb)))) (q (q (ReplayFast.packedGroup 6 0x21203acc2d1566000c0408b4700ea2bbc1d6803d0b7e0e5c4778c3700f628c4036c06d009d01ee00186470b7e0e5c36c80ad12e60bcc8e3825101d501d60018647007a16fc55983970db201d451880ad05e6471c1ed4075800600f42df8ab3072e23bc61b86470db2003c5a3826103222a8413b837d1ac900f655980990079015e1058d11061100f601e8057001230b468689d317ea01d4518820b031601de204808480eb274c08b8aef000a0e5432482f300de3bbc3c5878d0de61c3c0cd8bdb092a01cc2418c3680cf102c716821280af002401e800513a62bbc616805700de02045a38111000e0eb4164825d00bb093c0da40579a1a28c41058aef06020204359804f168e18247dc8da5128100f60028009154100864778c3680131b9c040400380ae002400186cf0d4203342bd8b2900ed002601080c90d9a000c33a8085007a0964350800904a21a243518d851b36350c664800f063234944bb83d100ea017453d8dbb054e0604209403d810a00846f480c91b0a0acc67580030d9a19d41288d4304b209146cd8d5b067a48ec3bf9225195600f46dd80d700e90086010805784b2000a010c0cd004100f63508e2e8043199c6cb8d9b007a00846c8403d9d1e363c2238084804311040424003800600843b1807a8043019c010808500ae1114226803d09ee371a03dc021010a015c22586a100ce01ec27b841302aa338203dc0c90d9a19d47478db680cf038401040578042015c0788c6280af00840a88c68806b102438840219912000c01080350aa601ec675403592fa000a010c0850d42008401a403d810a1a8401ac4130069008604280351b961a840f980850886121c00186cf0d0a1a2c6ee84d109ee12642528dd5195600f4023855d1c9e162c5438bb7032e0c8a001c6cf0d0a1a8434580ef01e6021407b80030aae00d420084130932129424384f709c2158c6e58dd51956131c1f680d502c2226c01080110e92210438a88090e5e2334231403585e2112c2228db080071b3c2ff80ef0b4602e407780f30cce015c07080f7099e07f41fb8359006a1a14033868b0ab6494c6d480031a4902e604280f301de138c06486d10d42361422280df1afa104c1f7810d1a6213dc05380b881ef379404280f301de1a842258dbf082613dc0ae4057819a1b3c2ff805680eb1a84351807481e71b3c34286a10d1603cc644855b0bfe158a079cc8901e3032463a86d10d421b34351816318be03e469b89a318b60aa4636828714d20212077c0ef191203bc6ee808501921b3433a80f301de1a14345844901e236ea079c0ef19120324366867513ea34fc04240f19d1e155a077c6cf0bfa0386350857a81bf032463a844b1af502e604286a10172135206bc0c912ed035644d81a102c10336351806e8193095c17c809d04aa31e43398d97010a11346cd40c58d620eb48bd4089a51a3a843c740858776021404480411bd902260448084817b0d9c1f2408587062f5c04280bd142902165928005151202141c183bb17ae22c455e812d00e22f4a05ec32b157902e62be8710816f04ac0a540b58dda0632055c39704d61da2053cce3031d01fe1cb8f5907be01fc5fb409f979a08443404049809e1b9c60e40118dce1bbc37680991726026400780110dde07340bf86c08023026437786e7009215245cd800f002221846eb8a110216100464d800514f9012600786e701321bbc02486c081330e0404ac005000d01263548ba08007000c02440918006174a046c0030b99022e00191ac80ef01dc6cd4089800a014c6f64087909a1ec40394085801e0e0a041c21b16c9020655980051876001c1c08041185d01f608a890c80ef058c65f401b800a004400d407580ba10241a540658b8224f2030c0ad1d0100e62da83c680672a3c4c7809513d1000e00186ef0072001401980538702001a01cc0030066010400186e712bd00ce00186e71205000e00188fb0dd625e2001c95b000600cc4b6881b104a1c9c02980391145014e03280528067014c01988a30106021c47288df0f3e099c45a895a806700cc1ca83770c8a249c03087a1007323941ca803900660214041808711be0e3c1c888c107420c1c35188cb16860df43ef8ec511d20f7414b828f1d55018601c88770066021404480830e021c7441888051182250c3518b4280730184019807512da2fcc3448005118237fc1d085b9072e020463582f306ce2f0447280390232042c03b886b01bd01d600288c112b6206c412872711be2392030c8a300c225b400288c112b601960418087105d018645180330b720e5c0408083010e256c00280711182232c45a87730f1219741b387c280a700144604039908a237a001c005000500ce4bc86e912a100be289850f0a2200dc0538038805b00143768136804300b45a080ff1752008401780fd12a500be2a0820b07561bb418188168043001437381a1001e15041058fa710822934010402d8dda1b9c0cb802b001e00142d4820b102e0c0c1fc4021801e1b04213867710e50076020898a801b18fc0a2400785f200cc0068071003a31ac003401d8676190433a8af107c618048cd87b0800f00cc0068071070621fc32082f909c6199c27a84f709fa001c1288015009e4a2c01080151d4202d41c183e30b4e117c0ad8453077e040c03a8104800f01bc17c80330c8200340a0866709ee) (q (ReplayFast.packedGroup 6 0x46020805300d602ac34c869d0a22143c0158011108220243c3802f002a081c30e8619080219fc04580430c8a00dc0ac808f01062d9402f831b115614ea021c02b002221044048053005e005410386190cfe1e1c002804281170014015801110822024029802f002a081c30c867f0f0e01ac020808b06ee02d2045c02b002221044048053005e0054103808a80870c6c0b3402f8082192402080ab0d2a1ff4035402b80d602ac28785110d32014c02082a700561914021802e806f23d401b40ab80d60104056801d015601ac02980ad002a16f4020839d01ba192417788b31c4a36cc05f8d35017502b610380ad008201ac0ab820700d600ac00888411012187420089330056004442088090c3219fc3c38005016902b600282a700222104404808b8f0e022a055c2ed05c6006a054c017116501ae020806b054e068404bc003005501ae04b878100222104404806b040e025c22b86ef00a60882035c0970022210432b8085015201ac00440a98082014c00a839d01a5025e195804080a72c8c4ac804106560a62020c005012e014c02040a189c2002204dc9f90011025e1fd8005012e00740078fa71299025e42080110039022e761816681130014555406b83c61e0201ec4050109009616288a8802f005c12c8c6a802f0094363839705da0a84962827f078a0ed41d8806b055e04241f09257002e022a012c25118fe0b7436486c50d8e1b0c13f8397078a02ac1ec82350482042405080ad05260ed4114926924ae00942198db30116130c210401986560bb47ac919b00320bb47ac832b18fe00f406b8397011203247cb86491b664a442d5800903be1d1a00cc3970b720cac002803d078a0064209809b065e0f3c06f407f8aca0212036c31700dd01963758d5e802729fc5cc8e5700260ca45a78c511cae29fc009806d15ee0eb45cc85b901520e5c03f80f9060607c43c9806517fa031460a85df1d46375c274833080cb395c00985b914fe2e645a78c5100da2bdc1d680f9072e02a403f800906061414032917302da02440db830f0185019672b8065002703e45a78c5113b6004c5fe8117012e00240bb8505004203dc3708764812f395c04b88d91829025e07c831700de276c07c801317fa045c5a789a11d39004e04b80130011025e07c831700de2d3c4ed8111067e1e3438087850fea395c53f8b9918a205dc16f80970dc2459460a40138026395a03fc005196a0f1403f819701e5030e08582c880ff2e6403686c5019a191c5548af7060201bc5f18187010a01fc6a5831d19f22ff203fcaf706021e143c687910e1e06745fe850f1c2e033c60a8fd500fd02a65a783c500da2bdc0028aa90602030c01e80d704fe0e5c2dc85ed032e037c324877105e603cc62883a11b6604a435981f11b0234843c983450686070c15782e103dd01b65cc832b17320e5c2dc806d019a02a4361830f07021a5c361800f0ff23592036c6c717320e5c2dc8091017201b45a740c386ce31fa036c06d189a28ec1308c5101b2031c06d818704f20dec09487cb03ae076484a86e1215101b66268c51072e25740658c15018628ec4ae81e501fa23142ec8955014601b457b40fd8b720e5c4ae84f5186a255405187a506ce0e8457b8aa903e20c1c3c980c48197032c46c81e481970e5c4ae80c38196030c1c08c3481f70e5c04840f9800a2aa207bc11705bd03ce19c80d38c92034a03ec64b0b6e01f2078cb0116b20eb462c40ef84160c82075cf1716fd000e0018da081c3000c18a40458006011206fc0031f8903760018daa81af000c5f940d580062d0a069c0030a9903360018c828193000c48340b980063e32048c00311dd02060018e3e80fb000c8a14075800619c2030c0030cd9012e00186d8809305dc16f403f8b52263c53280d315390086002806e803b1bbc00cc02103420214015801d003201240308075013a0a6400285890dce1b0401f88ff15ba2dc458d8a7d108220fc5c08301080e073c64c88090f222e1c09a840318e2012c087820907520d1c1138090807f00fc48e8189010101d600e841f010a008400e87810afa018414c88c70441018635386ad15b901260428021003a002402487810afa078c38788490dce0adc56e86ad0d81012601081a1010a00ac00e801900fa048c090811b013a0a6403085890102347c360884110121e1c03a8369116e19fc04e8d1f0d8220fc3c8804915ae21445c340819bae25a43d181dc80c3000c010802b003a01840d0407d800a000c042801d0042068401580191b4206844308d1f013a162436088410f0e202414c807506d227b203acacb14d6197450240619b420062010cbbf003b02143d280410042124400e85890dce2be45ff86ad00fa35e200ec0850b12007402087a5092200843738af906021ab417c86c1108220fc3c3879110c6219408589dd10c23d647ea8c1680ab0374102403d80062fcc1ca864b00c238fc0568c391bf2497c69482e680431e940208cba80130024002806f00aa02145598003007a00841ce8207185a0bbc32482a104ba0aa4049807517b6101c02780fb18522fcc4838f59186e11f405d4055800600840028aa100ea2f6c616803d010a101c1a08b47060618f461b8bf31a1900866868a31168e000c040803d0b7200145508c2d00aa2acc096839700410156002803d06ce21fc02a407b880e) (ReplayFast.packedGroup 6 0xb4030801300ea0014003806f0032116c04a80010702360c406803d01961e1436e87f5007100ce03a801f000a00bc04a8381006500b60308071000a001c037802d00ea007c002802f0067022c01983ad011d01d600f893c80c7001c002806f0032025c6628061138a018c0098001041601ec6694063800a3314037807100590186426801f800e02541c0800500de2c8c00f802d80020064027860900c23b74016807b1862218a030c20b10e603ba01cc0010c16189c002845b16a6295c2c9803901ad007e0008b23012a0e040028cd9003a022c017801f00260184059807d011e2e0c59c8f648073140401c40619646001404a83810116007c009802f003a01bc076808e803f0014031801d19b2000400c86c30c8203340278cc518e2203c382870f1bea007c2718ea30ef1014603d8c9a806f00040688fb9006d00f601a831c803f021401e852c8033001403c8263021616e41cb81b700320be41f28f59003e01846b6401f83b216aa00cc5b901f6042c1cb81b700323a043008de7093a007c0288075141202fa028c5b90c02042c7408019109a014407d849d072e39540304079821616d424286050bfe050c79c814a80b3002c02c406780f2028201fc0f1007e00d42ea850701e602d2020cd090082170c021406399b201ec000403380c6180c03384e3003a331427b800119b200cc51e807b1bea1f5439081a70346042c0b680930826083a049c16d013605dc04740678c060004031884d0066336404984b7005e007466280c509c613d451e84fd00f637d43e787cd0e6e1f9460c86db1e6e1de42098eed1dea028c36e808f01163bdc6049273163a19ac0cc8ee30182019a049c3c5129502162bf80848103108c042400988e6002203ec5d7001101e62d7800880e716b4004406d8d8a002202ac64300a9018e003894a80bb201c0b68c19104d015e01d8cd900ae3b7202dc003000100d61818301006d00a60278001010a11ec2718c26802f374474140038006254c042840108120e9a001c003000a252c036861d10221c94184889d2619000e4a98085002e1b0c320803501be00a4031800301aa02e43c08caf0012034c05781171cfe1f9c025c9eb009d005e009820712a6021401a80df0c9200a406a800905de0a84154825d0126005c06c80b900e64dec69a4035841602ba012c48708a6116c0048b270049008e2728084802f182c22d8b53080e1072003c2f310da001c00b807d09ee01cc3b891c7014a1ec430140178ee20bcc00b8023018e20dc17986490cea0b4c414402385e6192400b86750c9a002c20980db000e00643d28001072a21b45e6825d17a2004c1488c6b03b60964131812b035e381200bc00700320e5443682f30c9213f45e682cb17aa001c635800b0f4a006412c80b6800f002c1ca86490af6008c0cb80170102012c06d8413000e06c49468e26800f0bcc85c87a5000e02141e2827f12e63bcc12682351ce2421c03c805a80471e94003800b0af602141ca82f30c92098c0958ccb0096008c7be84130952029c1f784a112e609340894023810a00d4000400b8656002a006c6e90169002e0548f970f4a0e5443682f30c92002c2da8e83012200348cd80bb0f62213404f400d817e36cc44f82b51659002e3b880a90f4a02141ca886d05e61924003805d059602b44b9928d001619d4072809102e6197c8cd87d1102602c47ca80230019039617986490cea0a548e0400b8ee202b44b9928d01520e54324866701ca002c0258e0f069a34cc058801f027a052a056c7a5049e001a00dc06b0dd202b2009c01b13ed00060008012807f000401f40f3800231ea019c001006503c6000811c81a3000406840e9800203a2071c00101c5013e000804e80d3000403440df800235ca06ec00107fd036e000832e81b3000464940d7800223c2069c0010c59033e0008de2819700046e940c58002230a061c00112e902f60008b3c816b000460940b380022a72056c001172102ae0008b6e812f00044c3408f80022992045c00114b502260008a0e810f0004524408380022bca035c001174d017e0008bea80a700045ae404380023082020c001189100ee0008b2e806f0004563402f80022ad2016c00113e500ae00089b6803b00044f4401b988a000400d82f30f4a208c5ac801d00120e5400c89e1017a04440bb81e105bd007600d83950c920354622401b80022d6452280051046004c105801b06121e2c3798963009d006e0008b59148a00144118013003631144f08c5912de0d9c0078b0105f20f8c8cd8085010e2fa4203801d001205dc939879d0e6e31da00ec001002600145ac8a451046082c00d8c4505f202144b7836707c6003c8cd808717d2101c46c83d51806057c2b3885880373114000801b072e00144118a450026082c5ac896f0b7201b41848ca3030605b416b81b91f3620cc7ac801d01660e048cd401d9eb24584043401b80020e5c1d08d6101e100562b980848023143c0044001806e00bc0168ea309ee021400e838112ca01c419b8011078a00b4015801508ee39242c48eeb212208e412580011cb642b407a8130802300740088961003600b60088f13003a00b401d8036805b0104016801100560b1c31940418afa021201bc011177d00be0088e56805700ac1b6802d80221b9c044402b801e041c008c0410022003c0168097054d))) (q (ReplayFast.packedGroup 5 0x30c000802f01b201ec657802d0006037418180110c4e013c5168609193231c468b8209041a201c408850b0a1230643948725011a05ac3ca876b12fe0f5a008c649000200bc00380d900f632bc016800301ba0c0c009860b0c7a081c008864d009e00a463880250c520172008c2ef0c9218bc1d1825d00220a7c17d8f950f4e3d5a00ec89d003700140108007000200bc055801b00f600ac98684b70606044418e804b0f15006e003802d003a006c01780ab00d6000c075800b002a0e7401685bd0d620324048806d0fe2004a00dc00700350076003802f0156000404e8005096e01ec00e402f800e19ea013c02d0006010c1d280bc8047002c000802d0006013c0738620803f00ec000401d800e4c34044820b19310066003894a8017001c01680030032002c0754019805a000c3758068801b021c000820b0045002e040804e8013001c002802f096e0e940474007805a00040058019009e001c009860f000a008404c801d006a34e478d40078c82001c5918007005a002c2dd86c3004e01540018031086a013c004804105aa007c0078381001a434200fc005190a00b4003800b0d86009c0278005003d00262dd80030022002200fc0350002182401685bb00aa000c0378b4102220c7401b87850fea29cc01f85010013002402380090065001e361802d0016009c00c80210132000450c8005000e007a018c02d0062002c0974031805a00c43618005000605d435e80e0801b01a4040800c80670044033402d80921c440198115005900ce0028049190900b6002804900720d9c3888c85006600f43c6870f010a00b4296403380660e0401c4049803200ca01dc963009d00e604a8033807600cc002894b0f021bac01c8d5f0fc21fac60c8725113a254c0008e9d067e0c24657810b040e082c06f8cad0266212a01dc033000a1e0403584b7261a016c06e85030d62000401c87e11c061824027403980b6037403f915480671e04016c0770001008e002802e800f008c041807b004616a40cf88a08007000401680070005007e78d8a1900762d0403d839280070004001801f00de016401985bd003200e2003c5bb0002000c00f86f110aa1004085800716463c6c642803b18ee00d4658403b990a082c0038f1a80733c6c07d8c85002600d469c4033804200047098b410066044464240339e3632140288a18805b1e94001401d8026022c00e802f011e03a4026401f800202640014019803e0be400c83a11ace0f8200cc03300ea018c002800700de006401d809900721e2c37d802c807701cc00f85fe807321940688320805b00cc030807500c600140378019005a012401d402d8066) (q (ReplayFast.packedGroup 3 0x3c19b801b0016000c177800586fe10dc13f81e72056408c1278243201e05e480b4001800e0034067800f066e002400d8027000a00bc005800101c6082c0088627002a013c00f802300ae3e9c408807b0fde1c9464c831b057e151a008c00d000e038c00d80130dd60034004801b005e000402f805300f60a12006c007000a252c00e8007013a006c017800101b21bac03d8011001a3262008c011005e001c06c802d0b6a002c32480451166004c03688bf08b60fa44d280288023001400d8019113a001400d800700ca001c002802d0b6a006c017800101b21bac03d8011073e021c04882850025004600d80070dd6) (ReplayFast.packedGroup 1 0xe254c00d802f0016001c0168003001a0e840678337001e0004324800905de06540028016801300b400086c3002e00343248007019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39300 : (runProg 6 (evenMask 217) (s39300,get4 s39300 0) p39300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h8 h12 h64 h80 h84 h93 h108 h116 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u56 := (R u120 Z2878 120)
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
  have good : Claims4 f s39300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7357,(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z5233 u93 93) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R Z5781 u115 115) u124 124),Z1712,Z1712⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6733 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z194,(R Z4199 u93 93),Z7594,Z194⟩,⟨Z1077,(R Z5353 u100 100),Z1077,Z1077⟩,⟨Z1921,Z6004,Z1921,Z1921⟩,⟨(R u57 Z2947 57),Z6871,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4466 u127 127),(R Z7837 u108 108),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5504 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨Z3325,Z7026,Z3325,Z3325⟩⟩,⟨⟨Z621,(R Z4925 u100 100),Z621,Z621⟩,⟨(R u84 Z1425 84),(R Z5624 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u12 Z2258 12),Z6512,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3548,Z7153,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3806,(R (R Z7430 u80 80) u108 108),(R u65 Z22 65)⟩,⟨Z932,(R Z5275 u124 124),Z932,Z932⟩,⟨Z1768,(R (R Z5816 u124 124) u127 127),Z1768,Z1768⟩,⟨(R Z2634 u52 52),Z6758,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z287,Z4240,(R Z7663 u108 108),Z287⟩,⟨Z1124,(R Z5395 u124 124),Z1124,Z1124⟩,⟨Z1961,Z6068,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6901,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R Z4567 u114 114),Z484,Z484⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5527 u93 93) u100 100) u115 115),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2136,(R Z6328 u80 80),Z2136,Z2136⟩,⟨Z3382,Z7057,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4968 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5646 u115 115) u127 127),Z1553,Z1553⟩,⟨Z2336,Z6572,Z2336,Z2336⟩,⟨Z3595,Z7209,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z7468 u80 80),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R (R Z5305 u115 115) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1823,(R (R Z5845 u115 115) u124 124),Z1823,Z1823⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6796,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4307 u124 124),Z7734,(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1158 71),(R (R Z5425 u93 93) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6136,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6937 u80 80),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z543 u76 76),Z4636,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1358,(R Z5559 u93 93),Z1358,Z1358⟩,⟨Z2196,Z6384,Z2196,Z2196⟩,⟨Z3451,(R Z7076 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z707 7),Z5008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5680 u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2401,Z6620,Z2401,Z2401⟩,⟨Z3656,(R Z7261 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,Z7526,(R u65 Z70 65)⟩,⟨Z1032,(R Z5330 u93 93),Z1032,Z1032⟩,⟨Z1893,Z5960,Z1893,Z1893⟩,⟨(R u120 Z2855 120),Z6843,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4402 u93 93) u115 115),Z7770,(R u71 Z361 71)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R Z5453 u100 100) u127 127),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2024,Z6202,Z2024,Z2024⟩,⟨(R u64 Z3221 64),Z6981,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4692 u114 114) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1391,(R Z5591 u100 100),Z1391,Z1391⟩,⟨Z2241,Z6448,Z2241,Z2241⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z759 12),(R Z5052 u124 124),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5737 u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2440,Z6680,Z2440,Z2440⟩,⟨Z3707,(R (R Z7303 u80 80) u108 108),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R Z7384 u108 108),(R u1 Z7 1)⟩,⟨Z873,Z5239,Z873,Z873⟩,⟨Z1726,Z5792,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6742,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R Z7619 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5361 u100 100) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R Z6014 u108 108),Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z6880 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4485 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),(R Z5510 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2097 57),(R Z6280 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3333,Z7040,Z3333,Z3333⟩⟩,⟨⟨Z632,Z4937,Z632,Z632⟩,⟨Z1464,(R Z5630 u124 124),Z1464,Z1464⟩,⟨(R u12 Z2262 12),Z6524,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3566,(R Z7167 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3821,(R Z7444 u80 80),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R Z5283 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R Z5821 u124 124),Z1787,Z1787⟩,⟨Z2735,Z6769,Z2735,Z2735⟩⟩,⟨⟨Z291,(R Z4250 u127 127),Z7675,Z291⟩,⟨Z1128,(R (R Z5406 u114 114) u124 124),Z1128,Z1128⟩,⟨Z1968,Z6084,Z1968,Z1968⟩,⟨(R u57 Z3020 57),Z6919,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4584 u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,(R Z5534 u93 93),Z1328,Z1328⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6340 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3388,Z7061,Z3388,Z3388⟩⟩,⟨⟨Z683,(R Z4979 u100 100),Z683,Z683⟩,⟨Z1564,(R (R Z5661 u100 100) u124 124),Z1564,Z1564⟩,⟨Z2346,(R Z6586 u108 108),Z2346,Z2346⟩,⟨Z3610,(R Z7223 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R (R Z7475 u80 80) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),(R (R Z5312 u124 124) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,(R (R Z5852 u124 124) u127 127),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6814 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4356,Z7741,(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z6154 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3198 126),Z6947,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4648 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1370,(R (R Z5565 u93 93) u127 127),Z1370,Z1370⟩,⟨Z2212,Z6404,Z2212,Z2212⟩,⟨Z3469,Z7084,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),(R Z5015 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1612,(R (R Z5692 u100 100) u127 127),Z1612,Z1612⟩,⟨Z2407,Z6636,Z2407,Z2407⟩,⟨Z3668,Z7273,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,Z7539,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5340 u100 100),Z1046,Z1046⟩,⟨Z1898,(R Z5970 u80 80),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6850,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4418 u93 93) u127 127),Z7777,(R u71 Z367 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5479 u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6216,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6996,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z565 12),(R (R Z4706 u115 115) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1395,Z5599,Z1395,Z1395⟩,⟨(R u12 Z2246 12),Z6464,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3519,(R Z7124 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z771 12),(R Z5206 u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u1 Z1663 1),(R Z5748 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u127 127),(R Z6698 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,Z7326,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R Z7405 u80 80),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R Z5246 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,Z5798,Z1756,Z1756⟩,⟨(R u121 Z2550 121),(R Z6749 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4220,(R Z7648 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5372 u127 127),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),Z6036,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4508 u100 100) u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1276 121),(R Z5514 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z6300 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,Z7046,Z3357,Z3357⟩⟩,⟨⟨(R Z649 u93 93),(R Z4951 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5636 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2313,Z6542,Z2313,Z2313⟩,⟨Z3572,(R Z7184 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7453 u80 80),(R u65 Z30 65)⟩,⟨(R Z969 u115 115),(R Z5290 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1813 u100 100),(R Z5828 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6784 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4271,Z7699,Z295⟩,⟨(R u7 Z1137 7),(R Z5413 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1974,Z6104,Z1974,Z1974⟩,⟨(R u57 Z3030 57),Z6924,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4602 u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1338,(R (R Z5541 u93 93) u127 127),Z1338,Z1338⟩,⟨Z2180,Z6358,Z2180,Z2180⟩,⟨Z3427,Z7067,Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4985 u114 114),Z696,Z696⟩,⟨Z1577,(R Z5668 u100 100),Z1577,Z1577⟩,⟨(R u126 Z2382 126),Z6602,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3619,(R Z7244 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7491,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5319,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1842 u52 52),(R (R (R Z5862 u114 114) u124 124) u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2837,Z6824,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z326 71),(R Z4369 u93 93),Z7751,(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5435,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6172,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3206 126),Z6961,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4667 u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1379,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1379,Z1379⟩,⟨Z2230,Z6416,Z2230,Z2230⟩,⟨Z3473,Z7096,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z723 7),Z5032,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1623,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1623,Z1623⟩,⟨Z2425,Z6652,Z2425,Z2425⟩,⟨Z3675,(R Z7293 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,Z7578,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z5344,Z1056,Z1056⟩,⟨Z1903,Z5980,Z1903,Z1903⟩,⟨(R u120 Z2920 120),(R Z6859 u108 108),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4445 u114 114),Z7798,(R u1 Z392 1)⟩,⟨Z1222,(R Z5487 u127 127),Z1222,Z1222⟩,⟨Z2058,Z6232,Z2058,Z2058⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7010,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z603,(R Z4718 u127 127),Z603,Z603⟩,⟨Z1401,(R Z5607 u127 127),Z1401,Z1401⟩,⟨Z2250,(R Z6480 u108 108),Z2250,Z2250⟩,⟨Z3527,Z7130,Z3527,Z3527⟩⟩,⟨⟨Z811,Z5218,Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5759 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6717,Z2461,Z2461⟩,⟨Z3719,Z7337,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z7417 u80 80),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),Z5258,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5807 u115 115),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6754,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u8 8),Z4228,Z7659,(R Z269 u8 8)⟩,⟨Z1116,(R Z5380 u124 124),Z1116,Z1116⟩,⟨Z1951,Z6052,Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6891,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z472,(R Z4548 u124 124),Z472,Z472⟩,⟨Z1302,(R (R Z5519 u93 93) u124 124),Z1302,Z1302⟩,⟨(R u121 Z2125 121),(R Z6312 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,Z7052,Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z4964 u124 124),Z653,Z653⟩,⟨(R u126 Z1544 126),(R (R Z5641 u114 114) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6552,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3589,(R Z7193 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R (R Z7457 u80 80) u108 108),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5297 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1817 u115 115),(R Z5834 u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2766,(R Z6788 u80 80),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z309 7),Z4283,(R Z7708 u108 108),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5421 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z6120,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z6931,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,Z4623,Z535,Z535⟩,⟨Z1346,(R Z5551 u93 93),Z1346,Z1346⟩,⟨Z2187,Z6372,Z2187,Z2187⟩,⟨Z3443,(R Z7072 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z702 u80 80),(R Z4990 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1585,(R Z5673 u100 100),Z1585,Z1585⟩,⟨(R u126 Z2390 126),Z6612,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,(R Z7253 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3966 u124 124),Z7507,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5323,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1876,(R (R Z5871 u124 124) u127 127),Z1876,Z1876⟩,⟨(R Z2848 u56 56),Z6839,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4390 u93 93),(R Z7759 u108 108),(R u71 Z330 71)⟩,⟨Z1184,Z5439,Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6188,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6975,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4679 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1387,(R (R Z5582 u93 93) u124 124),Z1387,Z1387⟩,⟨(R Z2237 u108 108),Z6432,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3491,Z7106,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),(R Z5041 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R Z5715 u124 124),Z1637,Z1637⟩,⟨Z2429,Z6664,Z2429,Z2429⟩,⟨Z3690,(R Z7297 u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4116 u124 124),Z7590,(R u12 Z156 12)⟩,⟨(R Z1073 u93 93),Z5348,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1914,Z5990,Z1914,Z1914⟩,⟨(R u57 Z2940 57),(R Z6865 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4462 u124 124),(R Z7812 u108 108),(R u65 Z415 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5498 u114 114) u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2071,Z6248,Z2071,Z2071⟩,⟨Z3320,Z7016,Z3320,Z3320⟩⟩,⟨⟨Z612,(R (R Z4731 u124 124) u127 127),Z612,Z612⟩,⟨(R u12 Z1410 12),Z5618,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2254,Z6500,Z2254,Z2254⟩,⟨Z3534,(R Z7141 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R Z5226 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5772 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2474 64),Z6725,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3737,Z7347,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,Z7362,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5234 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,(R Z5784 u124 124),Z1715,Z1715⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6738,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4200 u93 93),Z7596,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5354 u100 100),Z1079,Z1079⟩,⟨Z1922,Z6006,Z1922,Z1922⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6874 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4467 u127 127),(R Z7839 u108 108),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R Z5505 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z6268,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3326,(R Z7031 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z623,Z4928,Z623,Z623⟩,⟨(R u84 Z1431 84),Z5625,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2259,Z6516,Z2259,Z2259⟩,⟨Z3550,(R Z7154 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3808,(R Z7437 u80 80),(R u65 Z23 65)⟩,⟨Z935,Z5277,Z935,Z935⟩,⟨Z1773,(R Z5817 u114 114),Z1773,Z1773⟩,⟨(R Z2635 u52 52),Z6759,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z288,(R Z4247 u124 124),Z7668,Z288⟩,⟨Z1125,(R Z5396 u127 127),Z1125,Z1125⟩,⟨Z1962,Z6072,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6913 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z485,Z4575,Z485,Z485⟩,⟨Z1320,(R (R Z5528 u93 93) u100 100),Z1320,Z1320⟩,⟨Z2138,(R Z6332 u80 80),Z2138,Z2138⟩,⟨Z3384,Z7058,Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4971 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,(R Z5648 u124 124),Z1554,Z1554⟩,⟨Z2342,Z6576,Z2342,Z2342⟩,⟨Z3596,(R Z7211 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z7469 u80 80),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5306 u115 115) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1825,(R (R Z5846 u115 115) u127 127),Z1825,Z1825⟩,⟨(R u126 Z2806 126),(R Z6802 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4308 u124 124),Z7735,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R (R Z5426 u93 93) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6144,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6938 u80 80),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4643 u124 124),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1363,(R (R Z5561 u93 93) u115 115),Z1363,Z1363⟩,⟨Z2198,(R Z6386 u108 108),Z2198,Z2198⟩,⟨Z3454,(R (R Z7078 u80 80) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z710 7),(R Z5010 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5685 u100 100) u124 124),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2402,Z6628,Z2402,Z2402⟩,⟨Z3658,Z7265,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R Z7527 u108 108),(R u65 Z71 65)⟩,⟨Z1038,(R Z5331 u93 93),Z1038,Z1038⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z6844 u108 108),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u93 93),Z7771,(R u71 Z363 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R Z5462 u124 124),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨Z2030,Z6204,Z2030,Z2030⟩,⟨Z3231,Z6984,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z562 12),(R Z4693 u115 115),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1392,(R (R Z5592 u100 100) u114 114),Z1392,Z1392⟩,⟨Z2243,Z6452,Z2243,Z2243⟩,⟨Z3505,(R Z7114 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z762,(R Z5053 u127 127),Z762,Z762⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5741 u114 114) u124 124),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2448 u127 127),Z6688,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3708,Z7314,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R Z7392 u108 108),(R u1 Z10 1)⟩,⟨Z882,(R Z5242 u115 115),Z882,Z882⟩,⟨Z1729,(R Z5794 u124 124),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6743,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4215,Z7633,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5362 u100 100) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,(R Z6016 u108 108),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z6884,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4486 u100 100),Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5511 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),Z6284,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,Z7041,Z3339,Z3339⟩⟩,⟨⟨Z638,Z4944,Z638,Z638⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5631 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,Z6532,Z2295,Z2295⟩,⟨Z3568,(R Z7169 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7446 u80 80),(R u65 Z27 65)⟩,⟨Z943,(R Z5284 u127 127),Z943,Z943⟩,⟨Z1788,(R Z5822 u127 127),Z1788,Z1788⟩,⟨Z2738,Z6773,Z2738,Z2738⟩⟩,⟨⟨Z292,(R Z4251 u127 127),Z7691,Z292⟩,⟨Z1129,(R (R Z5407 u114 114) u127 127),Z1129,Z1129⟩,⟨Z1971,(R Z6086 u108 108),Z1971,Z1971⟩,⟨(R u57 Z3021 57),Z6920,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4590,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1331,(R (R Z5537 u93 93) u115 115),Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6348 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩,⟨⟨Z684,Z4980,Z684,Z684⟩,⟨Z1565,(R (R Z5662 u100 100) u127 127),Z1565,Z1565⟩,⟨Z2347,(R Z6588 u108 108),Z2347,Z2347⟩,⟨Z3611,Z7232,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7476 u80 80),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5314,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1833,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1833,Z1833⟩,⟨(R u126 Z2818 126),Z6818,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4363 u124 124),(R Z7744 u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5432,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z6156 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),Z6953,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4651 u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1372,(R (R Z5570 u93 93) u124 124),Z1372,Z1372⟩,⟨Z2213,Z6408,Z2213,Z2213⟩,⟨Z3470,Z7085,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z5019 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1614,Z1614⟩,⟨Z2413,(R Z6638 u108 108),Z2413,Z2413⟩,⟨Z3670,(R Z7274 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R Z7561 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z5341,Z1047,Z1047⟩,⟨Z1899,(R Z5972 u80 80),Z1899,Z1899⟩,⟨(R u120 Z2914 120),(R Z6852 u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4420 u93 93) u127 127),(R Z7778 u108 108),(R u71 Z370 71)⟩,⟨(R u120 Z1217 120),(R Z5480 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z6218 u108 108),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6997 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z4707 u115 115) u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1397 12),Z5601,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2247,Z6468,Z2247,Z2247⟩,⟨Z3521,Z7127,Z3521,Z3521⟩⟩,⟨⟨Z774,(R Z5207 u127 127),Z774,Z774⟩,⟨(R u1 Z1666 1),(R (R Z5752 u124 124) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2453 u127 127),(R Z6700 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3715,Z7332,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R (R Z7407 u80 80) u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z5248 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5800 u124 124),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2551 121),Z6750,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z4221,Z7652,Z247⟩,⟨Z1108,Z5374,Z1108,Z1108⟩,⟨(R (R Z1948 u46 46) u54 54),Z6040,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4510 u100 100) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1277 121),(R (R Z5515 u93 93) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z6304 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,Z7047,Z3359,Z3359⟩⟩,⟨⟨(R Z650 u93 93),Z4953,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1539 126),(R Z5637 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6544,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3574,(R Z7188 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7454 u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),(R Z5291 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5830 u115 115) u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2749,(R Z6785 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z296,Z4274,(R Z7701 u108 108),Z296⟩,⟨(R u7 Z1139 7),(R Z5414 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,⟨(R u57 Z3031 57),Z6925,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,(R Z4603 u115 115),Z493,Z493⟩,⟨Z1339,(R (R Z5545 u93 93) u114 114),Z1339,Z1339⟩,⟨(R Z2183 u108 108),Z6360,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3428,(R Z7068 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z699 u80 80),(R Z4986 u115 115),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1578,(R (R Z5670 u100 100) u124 124),Z1578,Z1578⟩,⟨(R u126 Z2384 126),Z6604,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3620,Z7248,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7495,(R u65 Z63 65)⟩,⟨(R u84 Z1013 84),Z5320,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,(R (R Z5864 u115 115) u124 124),Z1871,Z1871⟩,⟨Z2838,Z6833,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z327 71),(R Z4371 u93 93),Z7754,(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5436,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R Z6176 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3207 126),Z6965,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4668 u124 124),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1384,(R (R Z5577 u93 93) u115 115),Z1384,Z1384⟩,⟨Z2233,Z6420,Z2233,Z2233⟩,⟨Z3475,Z7097,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z725 7),(R Z5034 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u64 Z1624 64),(R (R Z5703 u100 100) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2426,Z6656,Z2426,Z2426⟩,⟨Z3677,(R Z7294 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u114 114),Z7582,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1062,Z5345,Z1062,Z1062⟩,⟨Z1905,Z5984,Z1905,Z1905⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6860,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4447 u114 114),(R Z7799 u108 108),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R Z5492 u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2059 120),(R Z6236 u80 80),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3317,(R Z7012 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z605,(R Z4720 u127 127),Z605,Z605⟩,⟨(R u12 Z1404 12),Z5613,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2251 12),Z6484,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3530,Z7132,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R Z5220 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5760 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2462 64),Z6719,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3722,Z7338,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R (R Z7419 u80 80) u108 108),(R u65 Z19 65)⟩,⟨Z907,(R Z5266 u124 124),Z907,Z907⟩,⟨(R Z1763 u114 114),(R (R Z5809 u115 115) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6755,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4236 u115 115),Z7660,(R Z270 u8 8)⟩,⟨Z1118,(R Z5381 u127 127),Z1118,Z1118⟩,⟨Z1952,Z6056,Z1952,Z1952⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z473,(R Z4552 u127 127),Z473,Z473⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5520 u93 93) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6316 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4965 u127 127),Z654,Z654⟩,⟨(R u126 Z1545 126),(R (R Z5642 u114 114) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2325,(R Z6554 u108 108),Z2325,Z2325⟩,⟨Z3591,(R Z7195 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z7461 u80 80),Z35⟩,⟨(R u84 Z1001 84),(R (R Z5301 u114 114) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,(R (R Z5837 u124 124) u127 127),Z1819,Z1819⟩,⟨Z2767,(R (R Z6789 u80 80) u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z313 7),(R Z4291 u114 114),Z7713,(R u7 Z313 7)⟩,⟨(R u7 Z1146 7),(R Z5422 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6124,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),(R Z6932 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,(R Z4630 u115 115),Z538,Z538⟩,⟨Z1347,(R Z5552 u93 93),Z1347,Z1347⟩,⟨(R Z2188 u108 108),Z6376,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3446,(R Z7073 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z703,(R Z4994 u100 100),Z703,Z703⟩,⟨(R Z1600 u93 93),(R Z5676 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2391 126),(R Z6614 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,Z7258,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,Z7509,(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z5325 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,Z5954,Z1879,Z1879⟩,⟨(R Z2849 u56 56),Z6840,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4392 u93 93),(R Z7763 u108 108),(R u71 Z331 71)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5441 u124 124),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u71 Z2021 71),Z6192,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z3217 64),Z6976,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u12 Z558 12),(R (R Z4687 u114 114) u124 124),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1388,(R (R Z5583 u93 93) u127 127),Z1388,Z1388⟩,⟨(R Z2238 u108 108),(R Z6434 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3498,Z7107,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5045 u114 114) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R Z5730 u124 124),Z1643,Z1643⟩,⟨Z2431,Z6672,Z2431,Z2431⟩,⟨Z3691,(R Z7298 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4120 u127 127),Z7591,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1074 u93 93),(R Z5350 u124 124),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1918,Z5992,Z1918,Z1918⟩,⟨(R u57 Z2941 57),Z6866,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4463 u124 124),(R Z7823 u108 108),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5499 u115 115),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u120 Z2072 120),Z6252,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3321,(R Z7018 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z615,(R (R Z4732 u124 124) u127 127),Z615,Z615⟩,⟨(R u12 Z1413 12),(R Z5619 u114 114),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u12 Z2255 12),Z6502,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3545,Z7146,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R Z5227 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z5773 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2482,(R Z6727 u108 108),Z2482,Z2482⟩,⟨Z3738,Z7354,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7364,(R u1 Z5 1)⟩,⟨Z859,Z5236,Z859,Z859⟩,⟨Z1723,(R (R Z5788 u124 124) u127 127),Z1723,Z1723⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6740,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4201,Z7599,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5356 u100 100),Z1082,Z1082⟩,⟨Z1923,Z6008,Z1923,Z1923⟩,⟨(R u121 Z2949 121),Z6875,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4468 u127 127),(R Z7843 u108 108),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z5508 u124 124) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z6272,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,Z7037,Z3327,Z3327⟩⟩,⟨⟨Z625,(R Z4932 u115 115),Z625,Z625⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5627 u115 115),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u12 Z2260 12),(R Z6518 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3563,(R Z7159 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3809,(R Z7438 u80 80),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z5278,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R Z5818 u115 115),Z1779,Z1779⟩,⟨(R Z2637 u52 52),(R Z6760 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z289,(R Z4248 u124 124),Z7673,Z289⟩,⟨Z1126,(R Z5401 u124 124),Z1126,Z1126⟩,⟨Z1963,Z6076,Z1963,Z1963⟩,⟨Z3018,(R Z6917 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z4582 u124 124),Z486,Z486⟩,⟨Z1322,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1322,Z1322⟩,⟨Z2151,(R (R Z6334 u80 80) u108 108),Z2151,Z2151⟩,⟨Z3385,Z7059,Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4975 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R Z5649 u127 127),Z1557,Z1557⟩,⟨Z2344,Z6580,Z2344,Z2344⟩,⟨Z3608,Z7217,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R (R Z7470 u80 80) u108 108),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5308 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1827,(R Z5848 u124 124),Z1827,Z1827⟩,⟨(R u126 Z2807 126),Z6808,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4316 u93 93),Z7736,(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5427 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6940 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4644 u124 124),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1364,(R Z5562 u93 93),Z1364,Z1364⟩,⟨Z2207,Z6392,Z2207,Z2207⟩,⟨Z3456,(R Z7081 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z713 7),(R Z5011 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R (R Z5686 u100 100) u127 127),Z1606,Z1606⟩,⟨Z2403,Z6632,Z2403,Z2403⟩,⟨Z3661,Z7267,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,(R Z4068 u93 93),Z7531,Z88⟩,⟨Z1041,(R (R Z5338 u93 93) u124 124),Z1041,Z1041⟩,⟨Z1895,Z5964,Z1895,Z1895⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6848,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4415 u93 93) u124 124),(R Z7772 u108 108),(R u71 Z364 71)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R Z5471 u124 124),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨Z2041,Z6208,Z2041,Z2041⟩,⟨(R Z3237 u61 61),Z6994,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z4703 u115 115) u124 124),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1393,(R (R Z5596 u100 100) u124 124),Z1393,Z1393⟩,⟨Z2244,Z6456,Z2244,Z2244⟩,⟨Z3506,Z7120,Z3506,Z3506⟩⟩,⟨⟨Z768,(R (R Z5056 u124 124) u127 127),Z768,Z768⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5745 u115 115) u124 124),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2450 u127 127),(R Z6690 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3710,(R Z7316 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R Z7399 u80 80),(R u1 Z11 1)⟩,⟨Z884,Z5243,Z884,Z884⟩,⟨Z1734,(R Z5795 u127 127),Z1734,Z1734⟩,⟨(R u57 Z2515 57),(R Z6744 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4216,Z7637,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5367 u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z6885,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z4491 u100 100) u114 114),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u121 Z1270 121),(R Z5512 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6292,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,Z7043,Z3351,Z3351⟩⟩,⟨⟨(R Z646 u93 93),(R Z4946 u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5632 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2308,Z6536,Z2308,Z2308⟩,⟨Z3569,Z7174,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R Z7447 u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),(R Z5287 u115 115),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,(R (R Z5826 u114 114) u124 124),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6775 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R Z4252 u127 127),(R Z7693 u108 108),Z293⟩,⟨(R u7 Z1132 7),(R (R Z5410 u115 115) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1972,Z6092,Z1972,Z1972⟩,⟨(R u57 Z3022 57),Z6922,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4594,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1336,(R Z5538 u93 93),Z1336,Z1336⟩,⟨(R (R Z2162 u46 46) u58 58),Z6352,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3422,(R Z7064 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z686,Z4982,Z686,Z686⟩,⟨Z1566,(R Z5663 u100 100),Z1566,Z1566⟩,⟨(R u126 Z2377 126),Z6592,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3612,(R Z7234 u108 108),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R (R Z7479 u80 80) u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5317,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1836,(R (R Z5858 u114 114) u124 124),Z1836,Z1836⟩,⟨Z2825,Z6819,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4364 u124 124),Z7749,(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5433,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6160,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3204 126),Z6954,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4659,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1373,(R (R Z5571 u93 93) u127 127),Z1373,Z1373⟩,⟨Z2214,Z6410,Z2214,Z2214⟩,⟨Z3471,(R Z7091 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),(R Z5020 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u64 Z1615 64),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2415,(R Z6640 u108 108),Z2415,Z2415⟩,⟨Z3671,(R Z7279 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,Z7568,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5342,Z1049,Z1049⟩,⟨Z1900,Z5974,Z1900,Z1900⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6856,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R Z386 u80 80),Z4437,(R Z7783 u108 108),(R Z386 u80 80)⟩,⟨(R u84 Z1219 84),Z5484,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6220 u108 108),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7001,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z599,(R Z4715 u124 124),Z599,Z599⟩,⟨Z1398,(R Z5603 u115 115),Z1398,Z1398⟩,⟨Z2248,Z6472,Z2248,Z2248⟩,⟨Z3522,Z7128,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z777 12),(R Z5208 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1672 1),Z5754,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6708,Z2454,Z2454⟩,⟨Z3716,Z7335,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R Z7413 u80 80),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),(R (R Z5256 u100 100) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),(R (R Z5805 u114 114) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6752,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨Z267,Z4224,Z7654,Z267⟩,⟨Z1110,Z5375,Z1110,Z1110⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6044 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6889,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4531 u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1282 u93 93),(R (R Z5516 u93 93) u115 115),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2121 121),(R Z6308 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3372,(R Z7049 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z651 u93 93),Z4958,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1541 126),(R (R Z5638 u114 114) u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6548,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3575,(R Z7190 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R Z7455 u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),(R Z5293 u115 115),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5831 u115 115) u127 127),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2757,(R Z6786 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z297,Z4275,Z7705,Z297⟩,⟨(R u7 Z1141 7),(R (R Z5417 u124 124) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,(R Z6112 u80 80),Z1976,Z1976⟩,⟨(R u57 Z3032 57),Z6926,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4607,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1340,(R (R Z5549 u93 93) u124 124),Z1340,Z1340⟩,⟨(R Z2185 u108 108),Z6364,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3430,(R Z7070 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z700 u80 80),Z4987,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1579,(R (R Z5671 u100 100) u127 127),Z1579,Z1579⟩,⟨(R u126 Z2386 126),Z6608,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3635,Z7250,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7502,(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5321 u114 114),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1873,(R (R Z5865 u115 115) u127 127),Z1873,Z1873⟩,⟨Z2839,Z6834,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z328 71),(R Z4384 u93 93),(R Z7755 u108 108),(R u71 Z328 71)⟩,⟨Z1177,(R Z5437 u114 114),Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z6180,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),Z6972,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4670 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1385,(R (R (R Z5579 u93 93) u115 115) u124 124),Z1385,Z1385⟩,⟨Z2234,Z6424,Z2234,Z2234⟩,⟨Z3488,Z7099,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z742 71),(R Z5035 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1626 64),(R (R Z5704 u100 100) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2427,(R Z6658 u108 108),Z2427,Z2427⟩,⟨Z3679,(R Z7295 u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,Z7588,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5346 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1908,Z5986,Z1908,Z1908⟩,⟨(R (R u120 Z2928 120) u128 128),Z6863,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4453,Z7800,(R u1 Z404 1)⟩,⟨(R u120 Z1224 120),(R Z5493 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2064 120),Z6240,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3318,Z7013,Z3318,Z3318⟩⟩,⟨⟨Z606,(R (R Z4729 u124 124) u127 127),Z606,Z606⟩,⟨(R u12 Z1406 12),(R Z5615 u124 124),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2252 12),Z6492,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3531,(R Z7133 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R Z5221 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5766 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6720,Z2463,Z2463⟩,⟨Z3733,(R Z7339 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R Z7424 u80 80),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R Z5267 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5810 u115 115) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6756,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z271 u8 8),Z4238,Z7661,(R Z271 u8 8)⟩,⟨Z1119,(R Z5388 u124 124),Z1119,Z1119⟩,⟨Z1954,Z6060,Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z476,Z4554,Z476,Z476⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5521 u93 93) u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z6320 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7055,Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z4966 u93 93),Z657,Z657⟩,⟨(R u126 Z1546 126),(R Z5643 u115 115),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2332,Z6560,Z2332,Z2332⟩,⟨Z3593,(R Z7196 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7462 u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R (R Z5302 u114 114) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1820,(R (R Z5841 u114 114) u124 124),Z1820,Z1820⟩,⟨Z2769,Z6794,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z314 7),(R Z4292 u114 114),(R Z7719 u108 108),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),(R Z5423 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z6128,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z6934 u80 80),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4631 u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1349,(R (R Z5557 u93 93) u124 124),Z1349,Z1349⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨Z3447,(R Z7074 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5000 u100 100) u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5678 u100 100) u124 124),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),(R Z6616 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3649,Z7259,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,Z7517,(R u65 Z68 65)⟩,⟨Z1023,(R Z5326 u127 127),Z1023,Z1023⟩,⟨Z1885,Z5956,Z1885,Z1885⟩,⟨(R Z2850 u56 56),Z6841,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4396 u93 93),(R Z7765 u108 108),(R u71 Z332 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5442 u127 127),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2022 71),Z6196,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z3219 64),Z6977,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4688 u114 114) u124 124),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1389,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1389,Z1389⟩,⟨(R Z2239 u108 108),(R Z6436 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3500,Z7108,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5046 u114 114) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),(R Z5731 u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2432,(R Z6674 u108 108),Z2432,Z2432⟩,⟨Z3692,(R Z7299 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4192,Z7592,(R u84 Z179 84)⟩,⟨(R Z1075 u93 93),(R Z5351 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1919,Z5996,Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z6869,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4464 u124 124),Z7824,(R u65 Z421 65)⟩,⟨(R u120 Z1228 120),(R (R Z5501 u115 115) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u120 Z2076 120),Z6256,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3322,(R Z7023 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z4923 u93 93),Z618,Z618⟩,⟨Z1421,Z5621,Z1421,Z1421⟩,⟨Z2256,Z6506,Z2256,Z2256⟩,⟨Z3546,(R Z7148 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5230 u93 93) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R (R Z5777 u114 114) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6731,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3739,Z7355,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R Z7379 u108 108),(R u1 Z6 1)⟩,⟨Z864,Z5238,Z864,Z864⟩,⟨Z1724,(R Z5790 u114 114),Z1724,Z1724⟩,⟨Z2507,Z6741,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4207 u100 100),(R Z7608 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5357 u100 100) u114 114),Z1088,Z1088⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z6878 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4478 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z5509 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z6276,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,(R Z7038 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z629,(R Z4935 u124 124),Z629,Z629⟩,⟨Z1461,Z5628,Z1461,Z1461⟩,⟨(R u12 Z2261 12),(R Z6520 u108 108),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3564,(R Z7163 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R (R Z7440 u80 80) u108 108),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5281,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,Z5819,Z1782,Z1782⟩,⟨Z2719,Z6767,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4249 u127 127),(R Z7674 u108 108),Z290⟩,⟨Z1127,(R Z5402 u127 127),Z1127,Z1127⟩,⟨Z1965,Z6080,Z1965,Z1965⟩,⟨(R u57 Z3019 57),Z6918,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4583 u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1326,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1326,Z1326⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6336 u80 80) u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3386,Z7060,Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4977 u93 93) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R (R Z5652 u124 124) u127 127),Z1560,Z1560⟩,⟨Z2345,Z6584,Z2345,Z2345⟩,⟨Z3609,Z7221,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7474 u80 80),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R Z5309 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1829,(R Z5849 u127 127),Z1829,Z1829⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6812,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4319,(R Z7737 u108 108),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5429 u93 93) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z6152,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3197 126),(R (R Z6942 u80 80) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4646 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1365,(R (R Z5564 u93 93) u124 124),Z1365,Z1365⟩,⟨Z2210,Z6400,Z2210,Z2210⟩,⟨Z3458,Z7083,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z714 7),Z5013,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1611,(R (R Z5691 u100 100) u124 124),Z1611,Z1611⟩,⟨Z2404,Z6634,Z2404,Z2404⟩,⟨Z3663,(R Z7268 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4069,Z7533,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5339 u93 93) u127 127),Z1044,Z1044⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6849,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4416 u93 93) u124 124),Z7775,(R u71 Z366 71)⟩,⟨(R u120 Z1212 120),(R Z5472 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2052 u8 8),Z6212,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6995,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4704 u115 115) u124 124),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1394,(R (R Z5597 u100 100) u127 127),Z1394,Z1394⟩,⟨Z2245,Z6460,Z2245,Z2245⟩,⟨Z3517,Z7122,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z770 12),Z5199,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1659,(R (R Z5746 u115 115) u127 127),Z1659,Z1659⟩,⟨(R Z2451 u127 127),(R Z6692 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3712,Z7322,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R Z7404 u80 80),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5245 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,(R Z5796 u114 114),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6748,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4218,Z7646,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5371 u124 124),Z1103,Z1103⟩,⟨Z1937,Z6028,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6886 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4506 u100 100) u124 124),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 Z1271 121),(R Z5513 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z6296 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z7045,Z3353,Z3353⟩⟩,⟨⟨Z647,(R Z4950 u124 124),Z647,Z647⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5633 u115 115),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,Z6538,Z2310,Z2310⟩,⟨Z3570,Z7182,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R (R Z7449 u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z5288,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,(R (R Z5827 u114 114) u127 127),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6783 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4260 u93 93),Z7697,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5411 u115 115) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1973,Z6100,Z1973,Z1973⟩,⟨(R u57 Z3029 57),Z6923,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z491,Z4595,Z491,Z491⟩,⟨Z1337,(R (R Z5540 u93 93) u124 124),Z1337,Z1337⟩,⟨Z2171,Z6356,Z2171,Z2171⟩,⟨Z3425,Z7065,Z3425,Z3425⟩⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨Z1574,(R Z5665 u100 100),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z6600,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R (R Z7483 u80 80) u108 108),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5318,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1839 u52 52),(R (R Z5859 u114 114) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2836,Z6823,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z325 71),(R Z4368 u127 127),(R Z7750 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5434,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6168,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3205 126),Z6959,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4666 u124 124),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1375,(R (R (R Z5575 u93 93) u114 114) u124 124),Z1375,Z1375⟩,⟨Z2228,Z6412,Z2228,Z2228⟩,⟨Z3472,Z7095,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R Z5027 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u64 Z1616 64),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2423,Z6644,Z2423,Z2423⟩,⟨Z3674,(R Z7283 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,Z7572,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,Z5343,Z1053,Z1053⟩,⟨Z1902,Z5976,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6858,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z387,Z4440,(R Z7787 u108 108),Z387⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5486 u124 124),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6224,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7003,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z602,(R Z4716 u124 124),Z602,Z602⟩,⟨(R u12 Z1400 12),(R Z5606 u124 124),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2249 12),Z6476,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3524,Z7129,Z3524,Z3524⟩⟩,⟨⟨(R Z782 u8 8),Z5209,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u65 Z1689 65),Z5757,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,Z6713,Z2459,Z2459⟩,⟨Z3718,Z7336,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R Z7416 u80 80),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),(R (R Z5257 u100 100) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5806 u114 114) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6753,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z268 u8 8),Z4227,(R Z7656 u108 108),(R Z268 u8 8)⟩,⟨Z1114,(R Z5376 u114 114),Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),Z6048,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6890,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z459,Z4539,Z459,Z459⟩,⟨Z1288,(R Z5517 u93 93),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R Z6310 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,Z7050,Z3373,Z3373⟩⟩,⟨⟨Z652,Z4962,Z652,Z652⟩,⟨(R u126 Z1542 126),(R Z5639 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6550,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3579,(R Z7192 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R Z7456 u80 80),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R Z5296 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5833 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨Z2761,(R Z6787 u80 80),Z2761,Z2761⟩⟩,⟨⟨Z298,Z4276,Z7707,Z298⟩,⟨(R u7 Z1143 7),(R Z5418 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6116,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z6928 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R Z4614 u124 124),Z519,Z519⟩,⟨Z1341,(R (R Z5550 u93 93) u127 127),Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6368,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3441,(R Z7071 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z701 u80 80),(R Z4989 u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1584,(R Z5672 u100 100),Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z6610,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,Z7251,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7506,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5322 u115 115),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1874,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1874,Z1874⟩,⟨Z2842,(R Z6835 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R Z4388 u93 93),Z7756,(R u71 Z329 71)⟩,⟨Z1182,(R Z5438 u115 115),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6184,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),Z6974,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4672 u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1386,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1386,Z1386⟩,⟨(R Z2236 u108 108),Z6428,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),(R Z5040 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1627 u30 30),(R (R (R Z5707 u100 100) u124 124) u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2428,(R Z6660 u108 108),Z2428,Z2428⟩,⟨Z3689,(R Z7296 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4115 u124 124),Z7589,Z141⟩,⟨Z1072,(R Z5347 u115 115),Z1072,Z1072⟩,⟨Z1911,Z5988,Z1911,Z1911⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4455,(R Z7808 u108 108),(R u1 Z405 1)⟩,⟨(R u84 Z1225 84),(R (R Z5497 u114 114) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u120 Z2070 120),Z6244,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3319,Z7015,Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4730 u124 124) u127 127),Z609,Z609⟩,⟨Z1407,(R Z5616 u127 127),Z1407,Z1407⟩,⟨Z2253,Z6496,Z2253,Z2253⟩,⟨Z3533,Z7137,Z3533,Z3533⟩⟩,⟨⟨(R u1 Z823 1),(R Z5222 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5767 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6721,Z2472,Z2472⟩,⟨Z3735,Z7340,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7428 u80 80),(R u65 Z21 65)⟩,⟨Z917,(R Z5271 u114 114),Z917,Z917⟩,⟨Z1765,(R Z5812 u124 124),Z1765,Z1765⟩,⟨Z2632,Z6757,Z2632,Z2632⟩⟩,⟨⟨Z286,Z4239,Z7662,Z286⟩,⟨Z1123,(R Z5389 u127 127),Z1123,Z1123⟩,⟨Z1957,Z6064,Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z6897 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z483,Z4563,Z483,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5524 u93 93) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2131,(R Z6324 u80 80),Z2131,Z2131⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩,⟨⟨Z663,(R (R Z4967 u93 93) u100 100),Z663,Z663⟩,⟨(R Z1547 u93 93),(R (R Z5645 u115 115) u124 124),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2334,Z6568,Z2334,Z2334⟩,⟨Z3594,(R (R Z7198 u80 80) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7464 u80 80) u108 108),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5303 u115 115),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1822,(R (R Z5842 u114 114) u127 127),Z1822,Z1822⟩,⟨Z2770,Z6795,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z315 7),Z4299,Z7733,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5424 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6130,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u64 Z3090 64),(R Z6936 u80 80),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4635,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1351,(R (R Z5558 u93 93) u127 127),Z1351,Z1351⟩,⟨Z2194,Z6382,Z2194,Z2194⟩,⟨Z3449,(R Z7075 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z705,(R (R Z5001 u100 100) u127 127),Z705,Z705⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5679 u100 100) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z6618,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,Z7260,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,Z7524,(R u65 Z69 65)⟩,⟨Z1028,(R Z5327 u93 93),Z1028,Z1028⟩,⟨Z1888,Z5958,Z1888,Z1888⟩,⟨(R u120 Z2854 120),Z6842,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4399 u93 93) u114 114),Z7769,(R u71 Z333 71)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R Z5452 u100 100) u124 124),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u71 Z2023 71),Z6200,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3220 64),Z6979,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z4691 u114 114) u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1390,(R Z5588 u100 100),Z1390,Z1390⟩,⟨(R Z2240 u108 108),Z6440,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3501,Z7110,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5049 u115 115) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5736 u124 124),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2434,(R Z6676 u108 108),Z2434,Z2434⟩,⟨Z3696,(R Z7301 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4196,(R Z7593 u108 108),(R (R Z189 u76 76) u100 100)⟩,⟨Z1076,(R Z5352 u100 100),Z1076,Z1076⟩,⟨Z1920,Z6000,Z1920,Z1920⟩,⟨(R u57 Z2946 57),(R Z6870 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4465 u127 127),(R Z7827 u108 108),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5502 u115 115) u127 127),Z1235,Z1235⟩,⟨(R Z2078 u100 100),Z6260,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3324,Z7024,Z3324,Z3324⟩⟩,⟨⟨Z620,Z4924,Z620,Z620⟩,⟨(R u84 Z1422 84),(R Z5623 u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u12 Z2257 12),Z6508,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3547,Z7151,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),(R Z5231 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5778 u114 114) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6732,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3754,Z7356,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39300 ok39300)
