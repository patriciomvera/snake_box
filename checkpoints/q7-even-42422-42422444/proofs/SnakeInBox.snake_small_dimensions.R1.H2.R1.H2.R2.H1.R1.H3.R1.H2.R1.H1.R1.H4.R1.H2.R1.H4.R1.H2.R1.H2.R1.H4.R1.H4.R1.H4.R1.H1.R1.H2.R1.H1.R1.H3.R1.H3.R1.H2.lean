import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s21324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 92369177608216) (lf 90117) (lf 90117)) (node (lf 335881) (lf 102261024423994) (lf 335881) (lf 335881)) (node (lf 16040714443) (lf 999903577189629974) (lf 16040714443) (lf 16040714443)) (lf 3227907)) (node (node (lf 1695889) (lf 954848889352650780) (lf 1695889) (lf 1695889)) (node (lf 11879702697) (lf 112158239883340) (lf 11879702697) (lf 11879702697)) (node (lf 66526426882121) (lf 8191327255104513048646) (lf 66526426882121) (lf 66526426882121)) (lf 3375457)) (node (node (lf 2214797335) (lf 100067101294636) (lf 2214797335) (lf 2214797335)) (node (lf 104466155389082) (lf 15704391786) (lf 104466155389082) (lf 104466155389082)) (lf 15504007363) (lf 810740301231980584)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 7969876220142187741192) (lf 48933703852103) (lf 48933703852103)) (lf 130857655943338) (lf 128652189450312))) (node (node (node (lf 1597587) (lf 8633895965198249279512) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 12483231802) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728595) (lf 7969786158045244817434) (lf 1728595) (lf 1728595)) (lf 3277083)) (node (node (lf 3288473609) (lf 819747498674798632) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1053958868151566420) (lf 12282388627) (lf 12282388627)) (lf 119311374647448) (lf 3391859)) (node (node (lf 118757994471560) (lf 112161729380396) (lf 118757994471560) (lf 118757994471560)) (node (lf 1564833) (lf 666607513118081032) (lf 1564833) (lf 1564833)) (lf 7449927719) (lf 94567329103916)) (node (node (lf 2886000675) (lf 98964100481076) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (lf 131407344877774) (lf 1026937272601968724))) (node (node (node (lf 79790579942186610048679940) (lf 963853891194765336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 119854821228616) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 7969876235535350530084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3359035)) (node (node (lf 12013707411) (lf 954855487496159272) (lf 12013707411) (lf 12013707411)) (node (lf 4228309015) (lf 14362280022) (lf 4228309015) (lf 4228309015)) (lf 6241869909) (lf 756688309610414104)) (node (node (lf 8043618172539944263818) (lf 128654404042796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1613893) (lf 7231817306008113594376) (lf 1613893) (lf 1613893)) (lf 7584145509) (lf 837769595309211702)) (node (node (lf 99517413499043) (lf 100063611781174) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058123378647646346) (lf 8191264172823892541452) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 679987) (lf 14630871130))) (node (node (node (lf 42334217805837) (lf 774704902646890524) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 128650914381896) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 7969903263730184568880) (lf 119311441748167) (lf 119311441748167)) (lf 3375445)) (node (node (lf 99516339658901) (lf 11275206696) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557105689) (lf 8053981280) (lf 3557105689) (lf 3557105689)) (lf 122610177982622) (lf 83572212760600)) (node (node (lf 86321998758028) (lf 963869282075738164) (lf 86321998758028) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 7010510420318724866056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121098281) (lf 102263910105146)) (node (node (lf 127005875314855) (lf 981884780768084022) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968260748) (lf 720660604922314774) (lf 114362968260748) (lf 114362968260748)) (lf 7986667575) (lf 128652189565034)))) (node (node (node (node (lf 155659) (lf 94568200896536) (lf 155659) (lf 155659)) (node (lf 97318121808009) (lf 102262635036730) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 1071965570347876374) (lf 1712209) (lf 1712209)) (lf 3260681)) (node (node (lf 1302663) (lf 85769960816668) (lf 1302663) (lf 1302663)) (node (lf 11879653521) (lf 1053954470507790412) (lf 11879653521) (lf 11879653521)) (node (lf 66526963769429) (lf 8191327260602071187536) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 1677893641) (lf 102266124582956) (lf 1677893641) (lf 1677893641)) (node (lf 4094124061) (lf 936823497538797576) (lf 4094124061) (lf 4094124061)) (lf 8634112179769926238370) (lf 918826692289069096)) (node (node (lf 53328528777241) (lf 117659824472116) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166964745) (lf 8191246156226359771144) (lf 48933166964745) (lf 48933166964745)) (lf 7315742821) (lf 9329115208))) (node (node (node (lf 1409359877) (lf 963853888912949272) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 963886874261880904) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107586579) (lf 7969885237237047148570) (lf 6107586579) (lf 6107586579)) (lf 3178785)) (node (node (lf 9731940489) (lf 837761897721184296) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1035944470044786772) (lf 1482805) (lf 1482805)) (lf 52232909840411) (lf 3449251)) (node (node (lf 85231410240267290920763402) (lf 117659287601196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 720650709317632008) (lf 4765294659) (lf 4765294659)) (lf 131407143526567) (lf 837768496066019380)) (node (node (lf 15235063971) (lf 8412553067204515938358) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 7969687071156861091852) (lf 120410416455883) (lf 120410416455883)) (lf 131407076245678) (lf 14228185172))) (node (node (node (lf 83572548509830) (lf 10201333784) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318390292621) (lf 7516979272) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 7969786164642314584102) (lf 117112149942421) (lf 117112149942421)) (lf 3178821)) (node (node (lf 945853788618653843) (lf 92366493712424) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 135802505322663) (lf 126458467762266) (lf 135802505322663) (lf 135802505322663)) (lf 6510321741) (lf 819738704125280280)) (node (node (lf 18143888236557) (lf 819754093060210740) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 8781343808202534502408) (lf 55531042086981) (lf 55531042086981)) (lf 7584145481) (lf 954863185889493046)) (node (node (lf 125905692598437) (lf 8633995060882726027318) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388921869) (lf 765693303332192276) (lf 44535388921869) (lf 44535388921869)) (lf 2023603) (lf 1106016))) (node (node (node (lf 112710479126669) (lf 810733699665920028) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 983112) (lf 11879702695) (lf 11879702695)) (node (lf 999917878962176198) (lf 7674737351848366751806) (lf 999917878962176198) (lf 999917878962176198)) (lf 3490133)) (node (node (lf 810733705035423890) (lf 8633886968994110799916) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1405152774043533336) (lf 1035953266674679908) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 12986944728738600517712) (lf 10201686040)) (node (node (lf 2214846487) (lf 1053941275965325364) (lf 2214846487) (lf 2214846487)) (node (lf 127007486173379) (lf 7969741112153366380552) (lf 127007486173379) (lf 127007486173379)) (lf 1925227) (lf 1053944576715079738)) (node (node (lf 8486285992611741450374) (lf 100063075106870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465227) (lf 972865486348091414) (lf 5436465227) (lf 5436465227)) (lf 135805122822326) (lf 1138800)))) (node (node (node (node (lf 1138823) (lf 810731502253277208) (lf 1138823) (lf 1138823)) (node (lf 96768366002312) (lf 8634058113476532584506) (lf 96768366002312) (lf 96768366002312)) (node (lf 62128917192777) (lf 999917870841004054) (lf 62128917192777) (lf 62128917192777)) (lf 3162383)) (node (node (lf 1695903) (lf 774711499716657192) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 13691191372) (lf 3959857203) (lf 3959857203)) (lf 66526426865689) (lf 3359083)) (node (node (lf 5972893705) (lf 1053936877918814252) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 765696606900404250) (lf 1564735) (lf 1564735)) (lf 125909316706469) (lf 92368305848360)) (node (node (lf 10805829785) (lf 98964100350004) (lf 10805829785) (lf 10805829785)) (node (lf 44535120437257) (lf 7969930263337716285448) (lf 44535120437257) (lf 44535120437257)) (lf 7584194637) (lf 112159514951756))) (node (node (node (lf 73735) (lf 83570937364504) (lf 73735) (lf 73735)) (node (lf 8633913990596238000266) (lf 1053958868151468104) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 8191327230915257237530) (lf 14295916691) (lf 14295916691)) (lf 3309863)) (node (node (lf 10805715081) (lf 1035920280117641256) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025196665124454420) (lf 1053959967663194198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122610245066907) (lf 3391869)) (node (node (lf 120407194837147) (lf 94565516967980) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 891787497707847688) (lf 14161584323) (lf 14161584323)) (lf 131407143297191) (lf 981883684142137396)) (node (node (lf 12013887651) (lf 954863182198407222) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 7969732107153134878732) (lf 129207314784459) (lf 129207314784459)) (lf 7583965233) (lf 14362402902))) (node (node (node (lf 221195) (lf 1035911484695953432) (lf 221195) (lf 221195)) (node (lf 96768634470564) (lf 1053967664244621384) (lf 96768634470564) (lf 96768634470564)) (node (lf 117112082825364) (lf 7969885243834116915238) (lf 117112082825364) (lf 117112082825364)) (lf 3227975)) (node (node (lf 46732801155093) (lf 1026913081534218280) (lf 46732801155093) (lf 46732801155093)) (node (lf 135252212596902) (lf 14630715482) (lf 135252212596902) (lf 135252212596902)) (lf 6241755165) (lf 83572212432920)) (node (node (lf 85837127663780156267462668) (lf 819754096281436212) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840311491) (lf 7305631303900850290696) (lf 125907840311491) (lf 125907840311491)) (lf 6912811049) (lf 100064887046198)) (node (node (lf 1026915284316102818) (lf 954863183003811894) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 100344827939107644646129676) (lf 7969687075554907602964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 135255098540210) (lf 125353386180708))) (node (node (node (lf 918820095555379338) (lf 819740898920677404) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16040452267) (lf 954875279242330188) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 8781587032269226901566) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424599)) (node (node (lf 954862087519273109) (lf 819749695013699628) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 94905178124558541550665770) (lf 125352379547748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1859683) (lf 819740903416971292)) (node (node (lf 6375596059) (lf 8043699249423435006004) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 7674638242969750470664) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 109412288176133265261609034) (lf 12483387450)) (node (node (lf 1384489) (lf 125356540198966) (lf 1384489) (lf 1384489)) (node (lf 6375989323) (lf 936839987327189014) (lf 6375989323) (lf 6375989323)) (lf 1007707) (lf 8412417942723020161048)))) (node (node (node (node (lf 1204363) (lf 98966247473176) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1026922977675739194) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 7969732114849716273178) (lf 114912791199888) (lf 114912791199888)) (lf 3277079)) (node (node (lf 1140957193) (lf 810740296735686696) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 117661971955796) (lf 12148170915) (lf 12148170915)) (lf 66526426767385) (lf 3285391)) (node (node (lf 119307817394313) (lf 918828888426643500) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819292319) (lf 972891876976427088) (lf 12819292319) (lf 12819292319)) (lf 125909249589412) (lf 94567328907308)) (node (node (lf 10805780625) (lf 125356405981236) (lf 10805780625) (lf 10805780625)) (node (lf 5973352521) (lf 8781623031379431981064) (lf 5973352521) (lf 5973352521)) (lf 7315497005) (lf 112159515148364))) (node (node (node (lf 1122439) (lf 954846691403137048) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 117654187327560) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 8191327234213792120864) (lf 14698569923) (lf 14698569923)) (lf 3424565)) (node (node (lf 14027071633) (lf 11274879016) (lf 14027071633) (lf 14027071633)) (node (lf 99517749035156) (lf 1053959968602800214) (lf 99517749035156) (lf 99517749035156)) (lf 122060489179290) (lf 3506557)) (node (node (lf 120409073901723) (lf 8634112148975479734316) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 999873890375352328) (lf 15235342531) (lf 15235342531)) (lf 1071983720075411622) (lf 1053941278180196404)) (node (node (lf 55528894275589) (lf 1026920777310076982) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314768067) (lf 7969759128750899150860) (lf 129207314768067) (lf 129207314768067)) (lf 1007699) (lf 1053962168901124186))) (node (node (node (lf 1269899) (lf 10201530392) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 126451354222664) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 7969786166841337839658) (lf 52232641372183) (lf 52232641372183)) (lf 3440973)) (node (node (lf 117108257235091) (lf 1053934679298490408) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120623157) (lf 15435874400) (lf 8120623157) (lf 8120623157)) (lf 122610245099727) (lf 981868290979348504)) (node (node (lf 88521223348365) (lf 837768494790950964) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358017388738) (lf 6125057697579801018376) (lf 125358017388738) (lf 125358017388738)) (lf 8121000009) (lf 100064618807350)) (node (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 7969714097152671875092) (lf 112713566560397) (lf 112713566560397)) (lf 958517) (lf 126453166243942))) (node (node (node (lf 1187979) (lf 1053928081825792028) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 981896877006602316) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 7674755369545411149892) (lf 66526426882133) (lf 66526426882133)) (lf 3473755)) (node (node (lf 84023517546408279848181766) (lf 819749696624312364) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911211163) (lf 126451891175526) (lf 105015911211163) (lf 105015911211163)) (lf 15772459235) (lf 85771236081692)) (node (node (lf 10805829787) (lf 112162266251316) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 7969849198544423469064) (lf 44535120453701) (lf 44535120453701)) (lf 131407411765419) (lf 9328918600)) (node (node (lf 335911) (lf 128655075131446) (lf 335911) (lf 335911)) (node (lf 14966989007) (lf 972874282441244694) (lf 14966989007) (lf 14966989007)) (lf 1007677) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 155653) (lf 6715389545532692463640) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 1026922976333332538) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 972885277557686294) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 1302667) (lf 954848890963263516) (lf 1302667) (lf 1302667)) (node (lf 11879686313) (lf 13690994764) (lf 11879686313) (lf 11879686313)) (node (lf 48934106505241) (lf 7969930299621600002122) (lf 48934106505241) (lf 48934106505241)) (lf 3408225)) (node (node (lf 1677910025) (lf 837764093523214380) (lf 1677910025) (lf 1677910025)) (node (lf 102816283967642) (lf 15704457322) (lf 102816283967642) (lf 102816283967642)) (lf 15504007331) (lf 819747500486737960)) (node (node (lf 14966841503) (lf 963869282746941492) (lf 14966841503) (lf 14966841503)) (node (lf 5436416071) (lf 7453376393276635529224) (lf 5436416071) (lf 5436416071)) (lf 129207784521898) (lf 9060614216))) (node (node (node (lf 1597603) (lf 819738702581776408) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 112157702848584) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839167571) (lf 8191210137324945391642) (lf 5839167571) (lf 5839167571)) (lf 3326235)) (node (node (lf 5435957257) (lf 100066832859176) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 116556286394452) (lf 12550824099) (lf 12550824099)) (lf 14564376728) (lf 3424627)) (node (node (lf 972865490711117960) (lf 954857685445673004) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1450145) (lf 5903624711100845686792) (lf 1450145) (lf 1450145)) (lf 6912794663) (lf 11543830572)) (node (node (lf 11208532131) (lf 12080513076) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 765688905285681164) (lf 58829979623499) (lf 58829979623499)) (lf 131407344877742) (lf 1053958870366240852))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651620) (lf 14630469704) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632852) (lf 7674737337554715590692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3522875)) (node (node (lf 14161191059) (lf 954855488033030184) (lf 14161191059) (lf 14161191059)) (node (lf 3691307031) (lf 119854821277786) (lf 3691307031) (lf 3691307031)) (lf 6241869901) (lf 774702708119928856)) (node (node (lf 8043618172539877081226) (lf 94566053969964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 7305604282303086018568) (lf 46734412161093) (lf 46734412161093)) (lf 8121016421) (lf 100064618414134)) (node (node (lf 125905692565667) (lf 12214403126) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 8191327223218675843084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 111830139851395718072385586) (lf 125353654517856))) (node (node (node (lf 81000833945388945089052676) (lf 774704905331245084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 15704342600) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 7969930285327948841008) (lf 122610110881991) (lf 122610110881991)) (lf 3391829)) (node (node (lf 117108525703317) (lf 11275272232) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120606761) (lf 917600) (lf 8120606761) (lf 8120606761)) (lf 122610177917086) (lf 83571944390680)) (node (node (lf 87971467526284) (lf 981883680853655604) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217785703672605851654) (lf 7305658325498614562824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7583899689) (lf 981886982677020730)) (node (node (lf 127005875298467) (lf 981884781841825846) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713499443340) (lf 855768595756695574) (lf 112713499443340) (lf 112713499443340)) (lf 16577781975) (lf 15704612970)))) (node (node (node (node (lf 286739) (lf 6715425574329711493144) (lf 286739) (lf 286739)) (node (lf 792726454291169416) (lf 12482838586) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53331750395977) (lf 936859778536783894) (lf 53331750395977) (lf 53331750395977)) (lf 3293449)) (node (node (lf 1433735) (lf 1035913683719208988) (lf 1433735) (lf 1433735)) (node (lf 797232803100295312) (lf 1053954471044661324) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332287332377) (lf 8781623070961850581072) (lf 53332287332377) (lf 53332287332377)) (lf 3424613)) (node (node (lf 5972893717) (lf 918828887084433452) (lf 5972893717) (lf 5972893717)) (node (lf 4094074925) (lf 936825696159399948) (lf 4094074925) (lf 4094074925)) (lf 1876069) (lf 1026913083346157608)) (node (node (lf 10625473221738958618640) (lf 981883682330198068) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4899528713) (lf 8781541966586139164680) (lf 4899528713) (lf 4899528713)) (lf 7315742797) (lf 1105992))) (node (node (node (lf 2483101701) (lf 83569326751768) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 116554675683400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 8191246166121964421146) (lf 14430150867) (lf 14430150867)) (lf 3211553)) (node (node (lf 10805715085) (lf 918826688061177896) (lf 10805715085) (lf 10805715085)) (node (lf 4094074917) (lf 1035944470581657684) (lf 4094074917) (lf 4094074917)) (lf 104576584825608357357961290) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 981879284820557868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 738665108095549448) (lf 5033746499) (lf 5033746499)) (lf 127008828350631) (lf 98965375221812)) (node (node (lf 11476983971) (lf 837769593765707830) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 6272613637970259607564) (lf 129206509478091) (lf 129206509478091)) (lf 7584211025) (lf 14228217940))) (node (node (node (lf 92368641532038) (lf 1026904285441196056) (lf 92368641532038) (lf 92368641532038)) (node (lf 95119232770189) (lf 8053850184) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 7674701309857208188966) (lf 119311307415701) (lf 119311307415701)) (lf 3227973)) (node (node (lf 1220629) (lf 92367030583336) (lf 1220629) (lf 1220629)) (node (lf 104465887019174) (lf 1053962167626055770) (lf 104465887019174) (lf 104465887019174)) (lf 6510321693) (lf 819738704393715736)) (node (node (lf 15944730714125) (lf 819754094670823476) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 6051252706886319079432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584145449) (lf 963870384875814966)) (node (node (lf 125906229469349) (lf 918834387058524214) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 972858889278242836) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 1138784))) (node (node (node (lf 112711552868493) (lf 810733702350274588) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8043735291414593568844) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568621101266) (lf 7969885257028256448574) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3539285)) (node (node (lf 954848893111279762) (lf 810742498443296812) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1405189058061565976) (lf 1053967664647323748) (lf 1405189058061565976) (lf 1405189058061565976)) (lf 12986944728738600517664) (lf 756690508633669660)) (node (node (lf 4228128799) (lf 98963563282484) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 8781397851398063046664) (lf 127008023044291) (lf 127008023044291)) (lf 61030076801099) (lf 102263910432826)) (node (node (lf 8486322021408760414342) (lf 100063611977782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465223) (lf 999887084514967574) (lf 5436465223) (lf 5436465223)) (lf 991351) (lf 1106040)))) (node (node (node (node (lf 1204359) (lf 8412526029114077249560) (lf 1204359) (lf 1204359)) (node (lf 96768365985928) (lf 981886981401952314) (lf 96768365985928) (lf 96768365985928)) (node (lf 101553901283135817486237712) (lf 6272613645666841002010) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293455)) (node (node (lf 1695919) (lf 774711502401011752) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 963886874932985940) (lf 3959873587) (lf 3959873587)) (lf 66526963769417) (lf 3391851)) (node (node (lf 88520954912905) (lf 94565516771372) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325111) (lf 936853184352747582) (lf 12819325111) (lf 12819325111)) (lf 15369781444) (lf 11275395112)) (node (node (lf 88521223381137) (lf 12080382004) (lf 88521223381137) (lf 88521223381137)) (node (lf 5973286981) (lf 8191291192222633558024) (lf 5973286981) (lf 5973286981)) (lf 7584194605) (lf 1026932874555457612))) (node (node (node (lf 188423) (lf 10201137176) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 116555749425224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 7674737335355692335136) (lf 14698602707) (lf 14698602707)) (lf 3244331)) (node (node (lf 11879456905) (lf 1053934678895558696) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 117655261151318) (lf 99517816152213) (lf 99517816152213)) (lf 122610245001371) (lf 3416479)) (node (node (lf 102814874558611) (lf 94566053838892) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 909801896485765128) (lf 15235326147) (lf 15235326147)) (lf 135805189808295) (lf 98965375418420)) (node (node (lf 15235113123) (lf 963870381587365942) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 7231889365801174908940) (lf 120410416439491) (lf 120410416439491)) (lf 13577312605488510795824) (lf 14362435670))) (node (node (node (lf 352267) (lf 128653061865496) (lf 352267) (lf 352267)) (node (lf 96768634470540) (lf 125351842578504) (lf 96768634470540) (lf 96768634470540)) (node (lf 118761551593620) (lf 7969930279830390702118) (lf 118761551593620) (lf 118761551593620)) (lf 3293511)) (node (node (lf 46732801187861) (lf 1026913082071089192) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252682399910) (lf 125352379449440) (lf 135252682399910) (lf 135252682399910)) (lf 1826911) (lf 918817896196046872)) (node (node (lf 88521223397525) (lf 100067638165556) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 7674566185375712411656) (lf 125908377182403) (lf 125908377182403)) (lf 8121098341) (lf 1026920779927552054)) (node (node (lf 1026919682362613922) (lf 8412670160794827784246) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 100344827939109294114897932) (lf 8781343814799604269076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 991349) (lf 125353654616164))) (node (node (node (lf 918828891648401546) (lf 819740901605031964) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819226791) (lf 8043744298613848326220) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 8191327250706466537534) (lf 1777753) (lf 1777753)) (lf 3359067)) (node (node (lf 47832447000599) (lf 7527091331768779194412) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178115550791936065562) (lf 15301738596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7181475939) (lf 85771235688476)) (node (node (lf 4228112407) (lf 8633995059783214399540) (lf 4228112407) (lf 4228112407)) (node (lf 1035945575395639430) (lf 7969786148149640167432) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 109412288176133265261609002) (lf 112159514787912)) (node (node (lf 3288670247) (lf 1035927977370370102) (lf 3288670247) (lf 3288670247)) (node (lf 7449731147) (lf 972868784883023894) (lf 7449731147) (lf 7449731147)) (lf 1007675) (lf 702645112269930520)))) (node (node (node (node (lf 1335435) (lf 819738699897421848) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 1053944574903140410) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912791199888) (lf 7674593216869081333786) (lf 114912791199888) (lf 114912791199888)) (lf 3293463)) (node (node (lf 2214731789) (lf 810740299420041256) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 981901273442500692) (lf 12148170899) (lf 12148170899)) (lf 119311441764505) (lf 3408241)) (node (node (lf 87971199090824) (lf 8633995055385167888428) (lf 87971199090824) (lf 87971199090824)) (node (lf 860289795624386718) (lf 999913474740699216) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369535652) (lf 1026915282369413164)) (node (node (lf 725166411895472272) (lf 1035926877858742324) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 48933703852041) (lf 6272559594774731063308) (lf 48933703852041) (lf 48933703852041)) (lf 62129856929895) (lf 963886877550231636))) (node (node (node (lf 1368199) (lf 954846691940007960) (lf 1368199) (lf 1368199)) (node (lf 33538124898341) (lf 1053959967663112264) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569875) (lf 7010510435711887654948) (lf 14698569875) (lf 14698569875)) (lf 3506485)) (node (node (lf 14027202705) (lf 918826689403387944) (lf 14027202705) (lf 14027202705)) (node (lf 12148048020) (lf 128657222615126) (lf 12148048020) (lf 12148048020)) (lf 120410617757850) (lf 3539325)) (node (node (lf 120409073868947) (lf 1035922479812231212) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 1071931485487022088) (lf 14161633475) (lf 14161633475)) (lf 1108012517094375590) (lf 98965375549492)) (node (node (lf 95119098552483) (lf 1035927976699035702) (lf 95119098552483) (lf 95119098552483)) (node (lf 8043708269824413548682) (lf 7969786150348663422988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007667) (lf 119856096477274))) (node (node (node (lf 1400971) (lf 756690504137375772) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 126451891093576) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 8781650071668893925418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457357)) (node (node (lf 99516339626131) (lf 1053934679835361320) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691323417) (lf 128650377511008) (lf 3691323417) (lf 3691323417)) (lf 122610245099679) (lf 1026904287253135384)) (node (node (lf 720662262378037388) (lf 102266661453876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125358554259650) (lf 7674584199774221926408) (lf 125358554259650) (lf 125358554259650)) (lf 8120999977) (lf 100064887242806)) (node (node (lf 88859811120685952419553286) (lf 963870382258569270) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724033677) (lf 8781370836397368541204) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479) (lf 126453166309478))) (node (node (node (lf 1187975) (lf 85769423749148) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795094032) (lf 119860458373196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348809) (lf 7969930296323065118788) (lf 53332287348809) (lf 53332287348809)) (lf 3490139)) (node (node (lf 1253401) (lf 8412535047308448284716) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 15435956326) (lf 102816351084699) (lf 102816351084699)) (lf 15369789635) (lf 10470088732)) (node (node (lf 12819112095) (lf 954862083492184116) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 8781505937789120135176) (lf 48933166964805) (lf 48933166964805)) (lf 129207851638955) (lf 125353386082376)) (node (node (lf 335909) (lf 100063612108854) (lf 335909) (lf 335909)) (node (lf 16040730831) (lf 891817184522125334) (lf 16040730831) (lf 16040730831)) (lf 893021) (lf 756688305114120216))))) (node (node (node (node (node (lf 286725) (lf 774702703623634968) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 1053944574500208698) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714439) (lf 936857579513495574) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 1433739) (lf 981870487116922908) (lf 1433739) (lf 1433739)) (node (lf 97318390276241) (lf 1026932873280389196) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426882073) (lf 8191291228506517274698) (lf 66526426882073) (lf 66526426882073)) (lf 3440993)) (node (node (lf 5972893719) (lf 8412553061706957799468) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 983152) (lf 4094124085) (lf 4094124085)) (lf 15772442819) (lf 837761898727817256)) (node (node (lf 999903581619609754) (lf 963869283820683316) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 44535120453641) (lf 7674737322161552801800) (lf 44535120453641) (lf 44535120453641)) (lf 1071985919098699946) (lf 9329049672))) (node (node (node (lf 873787397950750854) (lf 100065759117336) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 102816082649251) (lf 112158239719496) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 7969876230037792391194) (lf 6107603027) (lf 6107603027)) (lf 3490077)) (node (node (lf 5436088337) (lf 837761894499958824) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 14227865684) (lf 12550824083) (lf 12550824083)) (lf 14564360344) (lf 3506547)) (node (node (lf 1269787) (lf 954857687056285740) (lf 1269787) (lf 1269787)) (node (lf 12752126112) (lf 7969660047360073564168) (lf 12752126112) (lf 12752126112)) (lf 61029808136231) (lf 11543863340)) (node (node (lf 11476967587) (lf 12080578612) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 6272586616372495335436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1076488969238724782) (lf 116557293224020))) (node (node (node (lf 92919001391241) (lf 119856968712216) (lf 92919001391241) (lf 92919001391241)) (node (lf 90673421238059478307602444) (lf 125351037239368) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726246480931749908) (lf 7969930278730879074340) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3350935)) (node (node (lf 12013756563) (lf 116559507521576) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 14630518874) (lf 34638307581975) (lf 34638307581975)) (lf 6241869853) (lf 810731504870522904)) (node (node (lf 1286173) (lf 11543642156) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 7674539163777948139528) (lf 55530505183301) (lf 55530505183301)) (lf 6913040457) (lf 100064886849590)) (node (node (lf 125906229436579) (lf 7822338321638029361206) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 8781623033578455236620) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 9060679776))) (node (node (node (lf 81000834017446539126980612) (lf 774704905868115996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 8053981256) (lf 7449600047) (lf 7449600047)) (node (lf 135804653084887) (lf 8191327243009885143088) (lf 135804653084887) (lf 135804653084887)) (lf 3424597)) (node (node (lf 117110136316053) (lf 810742495758942252) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120606745) (lf 983136) (lf 8120606745) (lf 8120606745)) (lf 122609909481630) (lf 83572212826136)) (node (node (lf 1302559) (lf 98962489540660) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 7453232278088559411208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8120770601) (lf 1026922978682372154)) (node (node (lf 127005875364007) (lf 119858981978166) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968211596) (lf 999883785980035094) (lf 114362968211596) (lf 114362968211596)) (lf 16577781943) (lf 9060679792)))) (node (node (node (node (lf 548883) (lf 810731500642664472) (lf 548883) (lf 548883)) (node (lf 96768366002340) (lf 8412634134196832010298) (lf 96768366002340) (lf 96768366002340)) (node (lf 62127843418185) (lf 972891874627551254) (lf 62127843418185) (lf 62127843418185)) (lf 3195149)) (node (node (lf 1695879) (lf 1053928082765594652) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 128656551526476) (lf 1466419) (lf 1466419)) (lf 66526426865737) (lf 3506533)) (node (node (lf 2214797321) (lf 954857684640268332) (lf 2214797321) (lf 2214797321)) (node (lf 4094074909) (lf 936825696562053132) (lf 4094074909) (lf 4094074909)) (lf 6778560549) (lf 1053934681110429736)) (node (node (lf 88521357631641) (lf 119858847760436) (lf 88521357631641) (lf 88521357631641)) (node (lf 48933703852101) (lf 7674755336560062316552) (lf 48933703852101) (lf 48933703852101)) (lf 7315742765) (lf 1138760))) (node (node (node (lf 4630618117) (lf 1035911484024619032) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 1026937269984591944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 7969930273233320935450) (lf 14698586323) (lf 14698586323)) (lf 3244321)) (node (node (lf 11879456909) (lf 954855485617012776) (lf 11879456909) (lf 11879456909)) (node (lf 4094074901) (lf 1053958869091172436) (lf 4094074901) (lf 4094074901)) (lf 104576584825608357357961242) (lf 3219847)) (node (node (lf 85232590957989897410068490) (lf 119858310889516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 855758700152012808) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 918833289358835764)) (node (node (lf 12013854883) (lf 837769594302578742) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 7453205258689818394636) (lf 120410282221763) (lf 120410282221763)) (lf 7584210993) (lf 117656804655190))) (node (node (node (lf 92369178402950) (lf 1026904285978066968) (lf 92369178402950) (lf 92369178402950)) (node (lf 97318390243469) (lf 786504) (lf 97318390243469) (lf 97318390243469)) (node (lf 118761551708356) (lf 7969849215037097885734) (lf 118761551708356) (lf 118761551708356)) (lf 3162439)) (node (node (lf 29139004497941) (lf 11275075624) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 128657491050586) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6241820749) (lf 837753102903230488)) (node (node (lf 18143888187405) (lf 8412535051706494795828) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943860034904068) (lf 7010483398720960593928) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 8121016393) (lf 963870385144250422)) (node (node (lf 125906229502117) (lf 112162400469046) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114947140) (lf 6272586620770541846548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1859763) (lf 1035953267949748324))) (node (node (node (lf 112711552966797) (lf 810733702887145500) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 954875277631717452) (lf 11745452199) (lf 11745452199)) (node (lf 1108004270019068102) (lf 8781541996272953114686) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359063)) (node (node (lf 954862087250813074) (lf 810742498980167724) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1531963) (lf 1053967665184194660) (lf 1531963) (lf 1531963)) (lf 12986944728738600452128) (lf 774704907143184412)) (node (node (lf 2080595991) (lf 98964100153396) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 7674611221371986198536) (lf 127008023109831) (lf 127008023109831)) (lf 61030076604459) (lf 102263642062906)) (node (node (lf 8486322024707362447494) (lf 12214599734) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6376005711) (lf 747687700647411734) (lf 6376005711) (lf 6376005711)) (lf 991321) (lf 1138808)))) (node (node (node (node (lf 1335431) (lf 810731503327019032) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1026922976333529146) (lf 1400875) (lf 1400875)) (node (lf 14027440332) (lf 7969714100451206758426) (lf 14027440332) (lf 14027440332)) (lf 3162391)) (node (node (lf 7600842271574581133446) (lf 774711502937882664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 8634040113371674230868) (lf 12282405043) (lf 12282405043)) (lf 53332287234073) (lf 3457387)) (node (node (lf 119307817394325) (lf 94566053642284) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819325103) (lf 936857582399258694) (lf 12819325103) (lf 12819325103)) (lf 15369781412) (lf 810742500255236140)) (node (node (lf 10805813401) (lf 1026919678603984948) (lf 10805813401) (lf 10805813401)) (node (lf 48933166948361) (lf 8781587002582412951560) (lf 48933166948361) (lf 48933166948361)) (lf 7315693645) (lf 1053954472319729740))) (node (node (node (lf 319495) (lf 918817894384107544) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 116556286296136) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 7969885240535582031904) (lf 14430134467) (lf 14430134467)) (lf 3457325)) (node (node (lf 14026940553) (lf 92366493515816) (lf 14026940553) (lf 14026940553)) (node (lf 12148162724) (lf 117655798022230) (lf 12148162724) (lf 12148162724)) (lf 122060489244874) (lf 3441021)) (node (node (lf 120407060603027) (lf 11543511084) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 936823494652641288) (lf 13624729795) (lf 13624729795)) (lf 1108016365720846534) (lf 1026919680415924276)) (node (node (lf 1351717) (lf 981884780365283382) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 7453250294686092181516) (lf 129206509461699) (lf 129206509461699)) (lf 958563) (lf 119856096346202))) (node (node (node (lf 614411) (lf 83570937692184) (lf 614411) (lf 614411)) (node (lf 95119165653132) (lf 125352379449416) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 8191327237512327004198) (lf 1761367) (lf 1761367)) (lf 3342667)) (node (node (lf 86321931657363) (lf 1035920280788975656) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421737) (lf 15301640288) (lf 3691421737) (lf 3691421737)) (lf 53332690034775) (lf 954846693215076376)) (node (node (lf 88521223397517) (lf 837768491569725492) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 7969714090555602108424) (lf 125908377247941) (lf 125908377247941)) (lf 7584129097) (lf 1053942377691824182)) (node (node (lf 1026919682631049378) (lf 954863184077553718) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 114912724082885) (lf 6272613642368306118676) (lf 114912724082885) (lf 114912724082885)) (lf 958565) (lf 125353654681700))) (node (node (node (lf 918828892453707914) (lf 8412553052910864777244) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16040452263) (lf 117661435084876) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348821) (lf 7674737355146901635140) (lf 53332287348821) (lf 53332287348821)) (lf 3391835)) (node (node (lf 84022336846697872777953286) (lf 7822239236948668891180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 15301804132) (lf 105015911276715) (lf 105015911276715)) (lf 7181492323) (lf 954848892238331932)) (node (node (lf 6375596055) (lf 918833287546896436) (lf 6375596055) (lf 6375596055)) (node (lf 1035945575865442438) (lf 7305766411889671651336) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 109412288167125515646877738) (lf 116557561364552)) (node (node (lf 26940786663433) (lf 126456051843126) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 936842186350477334) (lf 14027448523) (lf 14027448523)) (lf 1007725) (lf 702645112806801432)))) (node (node (node (node (lf 1597579) (lf 7822239225953552613400) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 1053944575440011322) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027440272) (lf 7969759136447480545306) (lf 14027440272) (lf 14027440272)) (lf 3195163)) (node (node (lf 5435957261) (lf 98967321215016) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 981901275053113428) (lf 12550856883) (lf 12550856883)) (lf 14564376788) (lf 3482023)) (node (node (lf 118757994471572) (lf 918828889500385324) (lf 118757994471572) (lf 118757994471572)) (node (lf 12819243169) (lf 7305541231908302716936) (lf 12819243169) (lf 12819243169)) (lf 1892455) (lf 1053936880133685292)) (node (node (lf 2617548835) (lf 1053941276368257076) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 7453151215494289850380) (lf 5436416009) (lf 5436416009)) (lf 131407411994831) (lf 981901276328181844))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 117655797940296) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 7969759141945038684196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3522869)) (node (node (lf 1812127763) (lf 918826690477129768) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 117655798153302) (lf 1499191) (lf 1499191)) (lf 999919527894007962) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 1053936878321745964) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 6051225685288554807304) (lf 15235375299) (lf 15235375299)) (lf 1108016365720617126) (lf 98965375615028)) (node (node (lf 99517145063587) (lf 1053942375476953142) (lf 99517145063587) (lf 99517145063587)) (node (lf 8634004080183119200394) (lf 7674737324360576057356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 811091) (lf 119856096542810))) (node (node (node (lf 1663115) (lf 756690506821730332) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 15435874376) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 7969876242132420296752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490125)) (node (node (lf 117108525670547) (lf 128654135607336) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623145) (lf 128650914381920) (lf 8120623145) (lf 8120623145)) (lf 122610177982670) (lf 1035911486507892760)) (node (node (lf 87971467575444) (lf 918833285130944564) (lf 87971467575444) (lf 87971467575444)) (node (lf 125358554316997) (lf 6272640657369000624136) (lf 125358554316997) (lf 125358554316997)) (lf 6778593321) (lf 12214919222)) (node (node (lf 127004935774371) (lf 963870383869182006) (lf 127004935774371) (lf 127004935774371)) (node (lf 114362968260804) (lf 7674755343157132083220) (lf 114362968260804) (lf 114362968260804)) (lf 8121147447) (lf 15436144742))) (node (node (node (lf 1302673) (lf 918820093407363100) (lf 1302673) (lf 1302673)) (node (lf 97318524526761) (lf 1053954470105055308) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769431) (lf 8191327254005001420868) (lf 66526963769431) (lf 66526963769431)) (lf 3244383)) (node (node (lf 1677910037) (lf 8633895976193365557292) (lf 1677910037) (lf 1677910037)) (node (lf 104466155454634) (lf 15436021862) (lf 104466155454634) (lf 104466155454634)) (lf 15369789603) (lf 10470121500)) (node (node (lf 14966595743) (lf 954862084565925940) (lf 14966595743) (lf 14966595743)) (node (lf 4899528773) (lf 7305793433487435923464) (lf 4899528773) (lf 4899528773)) (lf 130857656139978) (lf 125353654517832)) (node (node (lf 3288670217) (lf 12214730806) (lf 3288670217) (lf 3288670217)) (node (lf 13893198023) (lf 936853181466918934) (lf 13893198023) (lf 13893198023)) (lf 892989) (lf 756688307798474776))))) (node (node (node (node (node (lf 548869) (lf 7822194189957278826520) (lf 548869) (lf 548869)) (node (lf 97318121824393) (lf 102262098165818) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040845519) (lf 972886377069330454) (lf 16040845519) (lf 16040845519)) (lf 3227913)) (node (node (lf 1695883) (lf 85769423945756) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 1035940071998275660) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 8781587038866296668234) (lf 53332287332425) (lf 53332287332425)) (lf 3490145)) (node (node (lf 2214797333) (lf 837764096744439852) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 720650715424620552) (lf 4094124077) (lf 4094124077)) (lf 15772442787) (lf 92368305455144)) (node (node (lf 1318945) (lf 963869284357554228) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 7969885227341442498568) (lf 5973286983) (lf 5973286983)) (lf 7584194667) (lf 9060679752))) (node (node (node (lf 872488965) (lf 954846689523990552) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 13690830920) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 7674737332057157451802) (lf 6107619411) (lf 6107619411)) (lf 3522845)) (node (node (lf 5436219409) (lf 8412553059507934543912) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 1026937271326900308) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1794139) (lf 3252619)) (node (node (lf 50031738724379) (lf 963864886311043116) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 693629111150755848) (lf 1597507) (lf 1597507)) (lf 131407143526599) (lf 819754097556504628)) (node (node (lf 12013838499) (lf 837769591081353270) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 7674539165976971395084) (lf 113813212455107) (lf 113813212455107)) (lf 131407344681134) (lf 116557561659476))) (node (node (node (lf 756688309946753158) (lf 83570937561112) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318390292645) (lf 128649974775880) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 7674638259462424887334) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3547567)) (node (node (lf 14161240211) (lf 119858042454056) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1035947769116541018) (lf 105015642841255) (lf 105015642841255)) (lf 6510321749) (lf 810731505138958360)) (node (node (lf 18143888236565) (lf 11543707692) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 8191047997842755108872) (lf 55531042054213) (lf 55531042054213)) (lf 8121098343) (lf 954863185621057590)) (node (node (lf 99517413531813) (lf 918834385984782390) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 720657306387398676) (lf 44535388921925) (lf 44535388921925)) (lf 2023635) (lf 9329115232))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 917576) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415303) (lf 8781623053369664536624) (lf 135804250415303) (lf 135804250415303)) (lf 3473749)) (node (node (lf 117110136348821) (lf 7527082324569524437036) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120508441) (lf 1035953266137808996) (lf 8120508441) (lf 8120508441)) (lf 1004422578034032798) (lf 10201653272)) (node (node (lf 2214846491) (lf 1035926877187407924) (lf 2214846491) (lf 2214846491)) (node (lf 118211393151171) (lf 7674593206973476683784) (lf 118211393151171) (lf 118211393151171)) (lf 13282160192310947151912) (lf 1026922978950807610)) (node (node (lf 6715398561535624495238) (lf 1026920777310273590) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 765699900402040854) (lf 1695823) (lf 1695823)) (lf 16577650871) (lf 9329115248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896017195049270280216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919873962120) (lf 8412697184591615311930) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192781) (lf 1071971067906097174) (lf 62128917192781) (lf 62128917192781)) (lf 3260685)) (node (node (lf 1433759) (lf 10469965852) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 112158240014412) (lf 3691421747) (lf 3691421747)) (lf 48933972287513) (lf 3309929)) (node (node (lf 5972959257) (lf 94564443029548) (lf 5972959257) (lf 5972959257)) (node (lf 4094009373) (lf 114357464334358) (lf 4094009373) (lf 4094009373)) (lf 107598678076771388835266596) (lf 92368305782824)) (node (node (lf 10805829789) (lf 98963563479092) (lf 10805829789) (lf 10805829789)) (node (lf 5436416069) (lf 7969903241739952013320) (lf 5436416069) (lf 5436416069)) (lf 7584194661) (lf 981896878281670732))) (node (node (node (lf 4630814725) (lf 83570400493592) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810634) (lf 1035944469373550664) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 8781587012478017601562) (lf 14295916739) (lf 14295916739)) (lf 3260711)) (node (node (lf 14026940557) (lf 1026913080728682536) (lf 14026940557) (lf 14026940557)) (node (lf 33538661720085) (lf 14228062292) (lf 33538661720085) (lf 33538661720085)) (lf 104576584816600607743361050) (lf 3375485)) (node (node (lf 102815008792731) (lf 1053936877919010860) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 882780298318888968) (lf 13624713411) (lf 13624713411)) (lf 135805726941351) (lf 954862086377865268)) (node (node (lf 15235080355) (lf 918834384642572342) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 7969714092754625363980) (lf 129206375243971) (lf 129206375243971)) (lf 7584194641) (lf 117656804851798))) (node (node (node (lf 106507) (lf 125354526933016) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1035953265466703944) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761551708308) (lf 7969876236634862157862) (lf 118761551708308) (lf 118761551708308)) (lf 3211591)) (node (node (lf 46731190542357) (lf 8486529186987256873000) (lf 46731190542357) (lf 46731190542357)) (node (lf 135252682399922) (lf 14630649946) (lf 135252682399922) (lf 135252682399922)) (lf 6241820701) (lf 83571943997464)) (node (node (lf 85837127663781805736280084) (lf 819754095744565300) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289283) (lf 7231844327605877866504) (lf 117111747289283) (lf 117111747289283)) (lf 8121016361) (lf 981884783653765174)) (node (node (lf 810742502202319010) (lf 8043735279319965663286) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 100344827939109294114947084) (lf 7453178241490100633620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1728691) (lf 1053967666459263076))) (node (node (node (lf 774704907479523466) (lf 98966515908636) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819226795) (lf 954875278705459276) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568621101254) (lf 7969930293024530235454) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3408215)) (node (node (lf 954862087519248530) (lf 98967589650476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 128658162139236) (lf 34638576050203) (lf 34638576050203)) (lf 12986944727638820388896) (lf 810733704162213916)) (node (node (lf 4228112411) (lf 12080185396) (lf 4228112411) (lf 4228112411)) (node (lf 963883583311200390) (lf 7969759126551875895304) (lf 963883583311200390) (lf 963883583311200390)) (lf 58830516477995) (lf 12483354682)) (node (node (lf 8486322024707295297670) (lf 1026920778115612726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 855774093314916374) (lf 5302214727) (lf 5302214727)) (lf 1007723) (lf 702645109585575960)))) (node (node (node (node (lf 1597575) (lf 810731503863889944) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 102262635233338) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912791199888) (lf 8191075029336124031002) (lf 114912791199888) (lf 114912791199888)) (lf 3227927)) (node (node (lf 1187857) (lf 6715425583125804515368) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 963886876543598676) (lf 12550840499) (lf 12550840499)) (lf 66526963769369) (lf 3506539)) (node (node (lf 119307280490633) (lf 11543314476) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819325087) (lf 936859781422514250) (lf 12819325087) (lf 12819325087)) (lf 125909249589412) (lf 94567328710700)) (node (node (lf 10805813393) (lf 1026919679140855860) (lf 10805813393) (lf 10805813393)) (node (lf 4899512329) (lf 8191327221019652587528) (lf 4899512329) (lf 4899512329)) (lf 7315693613) (lf 112159515082828))) (node (node (node (lf 581639) (lf 112160387203096) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 14227767368) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 7969930276531855818784) (lf 14430134419) (lf 14430134419)) (lf 3309873)) (node (node (lf 11879587985) (lf 92367030386728) (lf 11879587985) (lf 11879587985)) (node (lf 12148162708) (lf 1026938370838528086) (lf 12148162708) (lf 12148162708)) (lf 122060489244826) (lf 3473789)) (node (node (lf 120409073885339) (lf 1026915281094344748) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 972852292208476168) (lf 14161600707) (lf 14161600707)) (lf 1108016365720846502) (lf 1035926879670681652)) (node (node (lf 55528894341157) (lf 100062001168438) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314800843) (lf 7674611223571009454092) (lf 129207314800843) (lf 129207314800843)) (lf 958547) (lf 1026940571136852058))) (node (node (node (lf 1155211) (lf 10201464856) (lf 1155211) (lf 1155211)) (node (lf 96768634421388) (lf 15301640264) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106488855) (lf 7674638261661448142890) (lf 48934106488855) (lf 48934106488855)) (lf 3375437)) (node (node (lf 99516071190675) (lf 1035920281325846568) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421721) (lf 126451891093600) (lf 3691421721) (lf 3691421721)) (lf 12913148743045081579550) (lf 963853892201398296)) (node (node (lf 86322065875085) (lf 837768494254080052) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924366530) (lf 8191075019440519381000) (lf 116561924366530) (lf 116561924366530)) (lf 7584129065) (lf 100064887177270)) (node (node (lf 1026919682631073957) (lf 954863184614424630) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912724082829) (lf 7453205263087864905748) (lf 114912724082829) (lf 114912724082829)) (lf 958549) (lf 15301959780))) (node (node (node (lf 81605370723245044590002182) (lf 1035913683047874588) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 981896875395989580) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 7969885260326791331908) (lf 48934106603593) (lf 48934106603593)) (lf 3440987)) (node (node (lf 84023517438318590189256710) (lf 8043600165833586163756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 1053968764158951526) (lf 105015911276699) (lf 105015911276699)) (lf 15504023779) (lf 85771236016156)) (node (node (lf 6375858207) (lf 918833288083767348) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489704943750) (lf 7674701293364533772296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131407411962027) (lf 119856096297032)) (node (node (lf 2751782921) (lf 1053942375879884854) (lf 2751782921) (lf 2751782921)) (node (lf 14027448519) (lf 972870983906312214) (lf 14027448519) (lf 14027448519)) (lf 1007709) (lf 6641584554839210524696)))) (node (node (node (node (lf 1335443) (lf 8412535036313332006936) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 102262635364410) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027423888) (lf 7674638252865355120666) (lf 14027423888) (lf 14027423888)) (lf 3244315)) (node (node (lf 2214731785) (lf 819747495990444072) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1026937269984690260) (lf 12282388643) (lf 12282388643)) (lf 119311374647448) (lf 3359091)) (node (node (lf 118757524668552) (lf 918828890037256236) (lf 118757524668552) (lf 118757524668552)) (node (lf 1564849) (lf 7674476113383164837896) (lf 1564849) (lf 1564849)) (lf 7449927751) (lf 94567329038380)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (node (lf 5973286921) (lf 7969660049559096819724) (lf 5973286921) (lf 5973286921)) (lf 131407411994799) (lf 116557293027412))) (node (node (node (lf 1122313) (lf 963853889584152600) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 14362001480) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 7969786163542802956324) (lf 1744981) (lf 1744981)) (lf 3277113)) (node (node (lf 10403094675) (lf 112161460944936) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 14362214486) (lf 4228309031) (lf 4228309031)) (lf 6510321755) (lf 702645114081869848)) (node (node (lf 8043492070650799079562) (lf 1053936878858616876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 7010456377123196321800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 12080701492)) (node (node (lf 125905424130211) (lf 100063074910262) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058124478226456714) (lf 7674755338759085572108) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 811059) (lf 14630838362))) (node (node (node (lf 1155085) (lf 756690507358601244) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 128650377510984) (lf 7449468971) (lf 7449468971)) (node (lf 122610110882003) (lf 7969885249331675054128) (lf 122610110882003) (lf 122610110882003)) (lf 3244369)) (node (node (lf 117110136283283) (lf 92367030714408) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623129) (lf 15704342624) (lf 8120623129) (lf 8120623129)) (lf 1004422578034032798) (lf 1053925885017407512)) (node (node (lf 87971467575436) (lf 954862082686779444) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630279) (lf 6494001586253917896712) (lf 1630279) (lf 1630279)) (lf 8121098313) (lf 12214951990)) (node (node (lf 127005338443943) (lf 117659958689846) (lf 127005338443943) (lf 127005338443943)) (node (lf 936861435992506508) (lf 8191327227616722354196) (lf 936861435992506508) (lf 936861435992506508)) (lf 7986798647) (lf 128652189499498))) (node (node (node (lf 1433745) (lf 8043735265026314502172) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 112157703012428) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348761) (lf 7969930297422576746566) (lf 53332287348761) (lf 53332287348761)) (lf 3318163)) (node (node (lf 18143619768329) (lf 819749697698054188) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454618) (lf 128650914431082) (lf 104466155454618) (lf 104466155454618)) (lf 15772475619) (lf 774711504212951080)) (node (node (lf 12819095707) (lf 954862085102796852) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 7674728314962298044424) (lf 40136939708425) (lf 40136939708425)) (lf 130857656139946) (lf 126453166161992)) (node (node (lf 401449) (lf 12214796342) (lf 401449) (lf 401449)) (node (lf 14966972619) (lf 972881979022753814) (lf 14966972619) (lf 14966972619)) (lf 14020074998952721350716) (lf 756688308335345688))))))
set_option maxRecDepth 524288 in
private def p21324 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad269dc5a90b4e34e627f85829a6f1a741ad4d35804e05243034d33880e1aea662c2771989344e27f853a83b70b0c689861903b534c61fc84e48c5f00942248cca834318bc0d04d198c821aba666c32d08c60dba4edc32d06ad1af601183588d7709dc2d446b981b61ade0de80248d6733740e746b199960752270c40509c11aae19483628c5f18bc31f82e88d5333340ec46a78152012a351c32d06b51a7619983310ba1181602086051a251a6635a868709d10b4e32e86b485970b2c2e482d28c370fc468c4575807a186a07fc16901fd01060188040808700c402145738bde15d22b8c5ef0ae5143e2f78570895717c425541d98baa143a094c051025100d601a81d880cb013c032412b80a204aa096c05102590d8e01b836286c300dc1b04365806e0d920edc03503b503de01980f681f300cc07c40f5806603d21d2c0550749018e02780628d2b103c4ed42b18bb20ac2223c5d7088d11162eb84448887175c22142f18be60bc2257c5f1095d12b62f884ac85e717cc17944418bae1102345c6a90d4519c635486708d131aa434546478d661ac2007c6a7001d01de35580768c87191c321463d8c8e18f2313c6470c4d1a1e34486868cf71a2433d46698d1219a232ec6890cb9189634486248d231a7434a465b8d3a196a300c6bd0c011a3e35e86908cff19fc347463f8d3218fa2ffc6bb0bfd1ad635c85fe8d631ac42ff46af8d5e17fa352c6b70bfd1a7e35a85fe8b871a942e146018d3e170a007c601001d181e04f80310c0d068601a81a09a2702f40198d129a4b00ec6924d298be234a2674c05b19d1338e02d8ce299cb016c6724cad807a32b2695c0b919710eee02e83ba80eb015c03a407380ae01ca0f3c03b03cd0ef602e83bc878301741e041ef807607ba0f5c03b03d507a601d81e883db00ec0f6423380b608ca115c05b045508b602d822c845f016c1174ca180b63282118c05b04610dc601e837080e3015c0384c9580b2325209fc059027d04f602c813c86e700f41b94375807a0dd21b7c03d06dd332619a8cc8992300ec6484d17815201225ebc4fb067d181e3038040975b141401246358d3a18d25cec4f90b0529ce5398149028e2e72539cbad02962f5a1bbc16f006a0b1469541f5807a0dda002c1f50009195627184e5014310cc25d400581420012322c6450ca9012e01c804a8d43068c0e846318162012230dc0bb07ee025230ac3f90129184622c8a7284bb187432741a184ba06821dfc05d077d0f0e02e83c28c1700ec134809481ff00c407f80f680ef184403b400582060012005c6b30d42170a002c0310c1619fc31881d90016001430a460b8062182c30d8d168c3f185c30f464b8d4e192a697c1a504a534b60d281ce8c0f181c0c54d2b817a03d2694c4bf084e13542564d098076342210cc053043101be02b80ad049a01ba693c19502b9349613481e69a1309a468446758d6619d2309c61300ed198e35986629a4705fc18d415981560562690c40709c5347e0548d1a9a3b01f4041806e8c0f18b435386068c831af432046ad81220c6a306c6ad0c19328e2e185ff19461a7a68dc05700dd194635386509a330cac22c83649a2f010400180f48c6f01741fa80948c2f1a9c30b46038c0618da0acc05702b201ba310c6990c41345632686289a2705b407a404980720122023c039008d1876356861c8c9b1aac3264d0f831601dc6878628828301640a046198c321a64317461581ea0104302c6150d561812663c05d198d1a4e35986929a2302940c541a183420762687c6ab0c21343603f831a9a1700ec1398d098346079a026c0390099341e01181ce9a0b072c15a414380b2050a0d7c1ad035e1742681c06907c93406093814e99ff038467bc295056d13b62ff84ed19ee1ac267ecccb004933ee0708cf9852e0ada67bc6b30d0533d6071815c99e710ac24d80e3089d33c614b8cef81ca0ada351c6a30b851996354866499db1984339c6bd0ce519b635e866c99d70bfc18082a3045918e6354863899d306cc138822c99cf065c034815e88bb178423f80f308b93396137822a99c709b41164ce186aa0f7220fc3b107b9105620a8081083d337e010835699bb069c0d2830299b70bfc181805b034a09bc1164c3780ba0ff419a83c2986b336c61a8383186d336e1cc83871865336666c8b9107062e1a66cc399070e2e1266bc0810122066a66ac03d06e2178c1b74cd3807202c4089804899a30a5c15a4ccf810e02340124ccd8bfe1a2c35486b49997069c0d485d0999300f41fe836e998f0ffc1e14cc5880e0252661c0c3087933062e285cb08d5137e0be84de997f0084198833301de0acc2e84cbd816200e408c8048997704542524cb987f21072104c03901660824025446f84d616a2234c46f0b8e11a265bc3f9083a01f42714cb588d611a42f18cb387ee138601e832d06e11376270809109b932c601c80b5009532be01c80b5009132b61fb836e995710d421b85cf056a32a60e28024994f130c2f883a30b16329625585ff0ce6328e35e86ae994306ac1154c9f848632762ff86350d3a1ada64dc1e105a132662e785c702fe0b3a64bc5f109860e8c2574c95818e04fa649c42f08620092648c1ab04da07ba647c4bf0be2135421384aa93b7164426483cc9367323c4d9849313b5323e23e8481136d323620684111501) (ReplayFast.packedGroup 6 0x37943ca8489030e170c334868709d6134c02e805700b20b7c0b084b90196110c21286d88bbb015c02c8de8829f166439740d1860e174c2f9805700b2379c378814f0ea21d2426386b50cd21a1c0688de90d95034602b805901a2061c0af40d1898e13ac26984c700ba015c02c81610972032c068874e829f015c02c815f02c2065407386cb05ca1c9a0a5c725060e174c2f984cb0c86052c6f387490bfe1abc06786270ce61d3c0938d290e9a1d142ee84cb028a020c03c80590d96066c0c4814f01fa2f822eec05700b6016424d8ba9183a08e411e8c2118320c8c10481208297190c3d580cf0e06033c3e087250c86177426583070ba617cc0a585970d5e19cc69487b3019e0b7c043808300ba016c27186e9093633042c145dd8ba6132c0a582930bba180406787e3060e165c149821716221c0e09387c08c030c1c2f985970d5e017402c87a3042e13cc5888601024e108425d879c82970a4c26585d3010601e402b805b05b20b7c381871b0e3a1e8c0a584930ee91c7616f82dd05b2033c38e87390dbe1c340728d888e3b0a4c26583070ba6020c03c805700b6163410b814b1622124c09387768e370c1c3d087cf019e163410b87b7024e2c42381c05d00b62e743d086db0e6a33bc2e685828c871c9432187030ea6154c3ab47038912132c2e9808300f2017402b805b0e06052c3e787d30a8e34e43e6414b860e17cc2c68d1902951c0e2a987e88c87132c24485c30cd210fc0a2805d0032016c02c8b9d0c860aa406980ef0886108416c84bb0ea9190e32182dd0ebd190e26584890b8619a418385d30be61c742ff86430e361c0c3938d890396032c15a84470b9a0d0428b471b80b6132c2e9808300f2015c38d814b85260514183821705e20bcc1608ba317ee05240a58be7179204540cd471b80ba016c5ce850b0e721c3438d81cb0f73173415a471d80ba016c5ce8df48b870c1c2e985f300ba016c02c86b51bce16342cb85dd05260b7416c871b0b9613c425d85c3084a1ee45ce87b68e37017402d85830f9e1c3439c81cb0a29165602e805b0b2a162c38d8b9d0e392f5626884c50f1d2f362ff862702a12eae10b8b9b80b6304c5cd814902962f525cdcc1300ae016c5cd814717551d5602d80590de21d243a787550e4e049c069821717991e5636a82df0e911cbe02e805b0b1a165c3ca46f5874612aa068c48b084a110a067c05d00b22e9a066c0d1019a1b1c06986d4819b033c066872e81a31afc37780d10de937e631e866a974f10b425d4041804e010220dc7e70f8e021c03c805700b21e6420d8ba6962317cc02d805905e62c4468c4ba7881e01845d34c1380ae016c02c8ba5182605345e64d659aca15c2178c5f3060e0bc26fbc05d00b6161c2c8858f0f2b1e545ce87929beb37d43ef85930e3937d62c3858d0e3d37ce2ad85530e1d37c62f982f09bdf071c12a4ded9bda1c9c17187029bdb0b6416e87008e8b124c3a24de780ba016c2c685971bce1d526f5c41d07c1028602e8059014137a60ca815e9bcf2e743a947518e9212243a84de580ae378e02c815e9bc3015c02c81609bbf021c03c841c9adb35b434f4ddd9b2e11025d7c14b175d376e13681ab03d10bc62c682170d5e190417841b1836206cc2e84dd982fe0be409e4dd782fa02526eac40506e9374e13382471ba306941154dcf804236f464980ea808f02c40234dcd8ab2154c52c4dcb8a8e15342a18a529b9310cc6b94dc789e607626e2c03d08d1370e1cd83911805370634386b49b7f016c1378094825305b4094861f01ed36f62808dbb8bca17426dcc08100fe169a6dbc28700d6094a6d2c3fd1b4936d617c8ce49b6702b40394db186260a7417e4daf80da058a4adc40708dd24264ad830b12112fce1608bf29b5b108c23a84429b57038415b4da9817e04f26d3c5cb0a25369619a83709b4701b412b4da187ae10526cfc0af00e536761ec8d9b865e0d5a6ccc5cd0a31365e33486b49b2b10b42274d238b12348a6c9c2970605364621684509b1f10b46c6c35508a1362e2f384709b13072c15d4d878d4a1a442b94d858b96144c19883569b0710ac2274d81876212ea6bfc3550a3135f62f382ce9af707346684d7989f215f26bbc3b1096935d634184e89ae704dc25b4d7189fa00926b7c6771adb19942214d6b838e35026b4c40f0b220f3a6b3c4fd09f600926b2c68f0d5d358e21684b4980313046004d6181ce0ae26afc2230afd357627c85149ab71abc148864105e5356611182fc9aaf196c33c4d55852e0bf26a9c29105e535460d2822c9a4701540298c2299cf039c15d4c2389e615ca600c425095d2f9613782f91a450fce02a83f300ed2f8e673809500ae057a0b7c16f02da30020b7c16f17c605d4611416f82e605bc0bb8be4980305c40b78c008c2b05f405c86149a9f13fc2be4bad89b210cc25a44b18962325230cc08100fe1aec27f85a681eb0b0407a4527817e05e40a9813c83af075c0e88299056d019604e802d079601920a0c13d0282031c25a43778a0e2eb20fac0210182030c0fa85270a5a1742162c339066e174201ac2c506ee186401a4d4d87ba01ca6a5c69d06ad35261fb83709a8f10ac2264d458d1619dc2554d3582ce34d26a1c4250955350614a82b49a7f13e428942ef85de05bc0944d3d862e0252662c183198903c607580f10182)) (q (ReplayFast.packedGroup 6 0x124c4af40159cc60ea409b8e0d096e172c2e78cdb05fe146413783d9045a057c0c980150e9139e62f282d09bbb175c6ee4e779b620c4c739419380d2057c0c981609c6f38dc1584e758bce11aa739cce31bfd385616c89d887a30d242c585d70d6a1a7c70a865d0d120f4411e88389ce30b644fc4e6f85b223ca473c58d0b16239a708ce111c1204dc0af8161032a03b2736c28f056139ae14e831305fd39a62f28dfe9c23007c0108e109ccf07241284e658cd2111a5edc33d0a112f4e1098dfb04ad2e865e98bdb02922e82731c43b027612da730cd97088d397e19a83fd077939762e782fe9cb70c0c17e817f027d39661fa841c9caf02041e14e5585060832729c0dd004939462a9855912d5393e40c82df12a539361e183f507c9392e2a9855514c1092612483249c930b644f749978ba617544cb4e47803e00841198093078535d633a8d749c8b00840764e4385ce2062720c01f028516d600b85b49b0f0a0c12b4c23886a00922dec5891845064e0c980ec8b6f04bc0af45b5811a0f0a2b9c5bd0b6a16dc2b98755095d16f63578d870ce616f271fc1b3034a1452166c5e5059938f6244848d149938ee244848d149138e61a085129c6f17042214e3581721072719c4010b4d38c633282ad088538be2088d389c5b0a0c0e48256945311f42498a2899db10dc2e84c01884a300467684409aa70c146a94e2b850e095a714c1a50a31389e2438475147538962e985d712fd361e2f78d869c47161c5784e21890e122452a4e1f85ba202a70ec2d905ca0b8c3fc4e1b8baa385254ac47b152938660d5826d0465385e243848908ea28f270ac5ef0b1238526adc3051ab538562798d869ab717cc6ad4e1395fe163c5764dcd84e2169a392c487091225b213dc4d10e49098612d827a806b098401a41f5880a07d2002c259000920e62c488389a030c246804bc987162f225f3c38b17cd04b60b8812c82e7150c6e64129817a04a207ac17301e9186e01b861a9b3706046cd4ba983022ea2381c5870e0536b62638dac8b2b16642ca44b1830212c2674c57719d132861368ca09c1338240394e11845a024c1de45bd8b7a12ba707c1370971383609b8e0b896e173c1814e0980fe020411680230779381e1388094999b100c6664e05881e13a2701c5c905f9380609b8dec9bff0a74166426984d207b26e3c1a303d534262e6853a982b173c1684baf852e0bfa592c2031a112c86203818309c520e61a48dc6828f051c5d78c148f8f1f1c59b80fd1649042e0858b20906b212c41a83491071372e2aa8dca95d315542a4855f15d133662f284f70a69296e52d85470ac222c252dc8b70a96296a416c8310a8e20b25f0ccd907162f826fec5e705a122be6e58a550ac222ba6e5c5630abe234a2a0c5410aaa154c52d4a4f94aa372c5274dfb815201c26f6c42d096d34062628d009bd7140c0124de9865a32b26f3c82510320b6442c4de586060c6a671c1ab19c53706017838f0a1a0d2a6cdc3ff0966138a5e5c505075e15f22d1c1a303dd16862d080930b451eb611182508f3f2c940818bca8f371eb43cf847d0f351eb624484790f5936662608425088134e66e084ee975312cc09f4147829a051c5d44d19807a11a404680891b2a138a687c397073a31d264fc5131877172c2284c1d894a128c60cc42b08a12f261c18bc89827178c2384bf7807a172c2e2847097eb173c2e4847097cf0e5c1cf8c7697c30e741cf8c7e97930df45bf4bc789ee14525d1c5cb0b8a11b229ec4f70a3114e629e85c50a712c8e2158d8c96230ec42be47e380da0f923e5c0390f951f6e21184408f9f00f4215846c88af00f401c8b971672115c5c447cd820a2ca23e5c7c70f96041c0808b208f971f1c01c8b2901fa2c8a3e3c10d0212040c5e347c1826e0572336c66d08b91ef61d183ce8f6f07343d9cd9905691eae01e803b0d0313dc29d466d8cda1a023d3cccf06e11e8e1ec832f07751e860b58d0e8f3b06bc0f3427b83fe09ea096c4a902591e5603d80790ebf0cbc012475b87522eb23aac6910cf11d4e2cc83cc8ea310ac3a7c5e70ba11d3621984b51b4a11c23a4c17b1b7d1c9618787248e8b01cc0af473d87620f8a397cd9b0a251c962cc80610e3b1a9432d83d28e370eac1f047118536037c15c42d389920b4c34a47038b3613d428746fd80da094a378c05d00b634e2372c6e50fce1d5c16e870e8dcb034437285530ac21c2c36a8dec8dcb03443ad87110aae1f5436a82d50e791b6614182528dab015c02d81cd04a9190e0e3824e8b87015c02c819502b513c632385b908850346068877088370b0461d429389aa190a068c0d10b860a4c17880cf0f7a1c8402b805908361be40b080e301ce1b9416b873c8837049c20d42f1810e01e402e80571bd50a4e0688721060e1f1c2e182930be61e9c2eb84c70daa1f9c2c984f10fc21f9c3e3808700f2107402d82f108221e222efc5df09ea328a278c05d00b6160c27884ff1946177c3ed46d580ba0164210842509761ef235fc279193d0bc6149821705e20b045fa464381e62fac0868b388c4f103c34c46019b8213aa2e1c75b01a303443e5414b8b02160c27f85a881a31c9402b8059029603442e186011bd2052c37e46018c020b7c35f460180ae01640b080e705be0b6436345c381a21bf42ee85c3098e0b7c36a45c38bba) (q (ReplayFast.packedGroup 6 0x25bc2af89a492eb0a5c07382b692c725d44c5899d12d60e8c6b84921931a13544c4485392e225744b0892112c5203e112880f085633cc22880e7134a393c215829d0bce3a241fa885300b23a3a44dccf31c9d214e215845101ba13f427d8c13199e0224408c4e317ed1c9e16f8726901f214c0718da71645022e045822c890b203c40884851305203e24b847d101d214e2298853094505ee0bd815c90a7214c4a248999136157c2b088989137226c2b2896a92cf157c4b34969933a157c4b4498f92ca157c4c74945832a058c4a2807290a73a2c4298ac91647128c2264ac98b96173c2178d7f19b6055c41049738b3225ca4b8c4c9097e25c2544c2ff0602016c49a4a7b80b2016c1804a75892e11f4249882893f324d401281331d1d20fe41f8485093228e241fc82b090220fa4a2c0a9023524d615182a5004924b661b84709243103c49049298be217bc565492187462b22429cc1d08a5208672683e28ea70f8c2b9c0af0839117617e8ce90ba10896112842d019e380409b84bb07fe19fc272845519e61c0c226845108e6119406e83f51d1e0a742b9875308ba21623a9c2ad0742033c4048025075a1d4c2f78821061625142af891690433a442648de690130b643ae46278992189a371c75905ae1b8a3a9c2d905ca2082381c355065e0ef22b9c84905ca2b921fac2a309fa1742112c225055b2a242c685871289089649a82ad044a0d5453d8ad10bb210242f8835506821a9432d8b031522251c53483a308161d4a112c2ad044a29ec56885d907ea11cc22684530856038c2b98703061624a423f88088e0711cc226842b08421c0c4218495147d1c0e26a847f194e20da2b9cabb08fe214a1fac4090be21764352869116060fd454883a3160a2b043818cf315fa21644fc845d85ae27fa1fac5f10d5e19cc34f867109aa323c2138d290c020e8c09281871cd605744e680e308ba20da112c2ad07ea2b4411284098616251a112c4bf0be20f8c02b85d90bfe1ad431e8687081213543f58ac1182608945918d7f13fe032c0da8e6c855b0fd46cd857306aa37fc20a8a75061625144968921081e0e8c641844b055a2f7253ac35514f629d4567855f148529d62ec85ef0d4a196c1aa83411cfe29d41d182d3079a102c5334dff88fa125c249883319e628fa2b9cd9b1bfe394c53d8573061625144968921081e0e8c564892919e60b944044ac989aa35d464745738ae62b3c2a38ac913f23a8a2b9cdff0bde39fc53a83a30ae6379e2ec86a50cb60aa4754840f1a720f3c0c3805f02c6038c1728de694eb29d46798e9185ca20da73fc5ef0bb21abc33984d51a52109c653812505b239ac4e64e5387ea0f8c67080691ca6023420e4e5380ae304c2894dff88e611f424b844d08a610ac07188429b372c042af8a629237246c2c5858d0b0e2472575ce9915d524fe49f858b0b1a247a49fc93f0b322a2a204cce107c610242748473089a114c2e585cf02ae336c6bf4d718816321256cc0e31cfd2b162f281e109ee14da49ac5d915be24d456285ef0616163456c834106aa29ec5418a4d0d4a0e8c32d8753081a2b8a56ccae515be24d42c6830b0bde2b141fa85d915c6366c53d8a830d4a0e8c348870315b20b6417189ed1ae223326cdc7c907c6089473b4ceb862637fa609c5cb09fa13ec7298450939f0fec20e422580ae39ac6d88157139e11441128c928ae739ac6d88125042a15ca4fac53b0a6e277e202836e87eb01741fa83ff1b36138c33fc08f030633aa1fac2a907ea38044a3867f120124f616c88fe87eb24f47488ea10b1a0c2c70085ef0bb20e8475386a50d5e1a4433983f5191e3a921face01186e0e84754870307ea0f0419d832f08a2038c4ef82d71bcd277e4ef8c1313e90fd61aa83f50a253aa64fe8b05157e0b7c67988569d4f12fc752cad11d470b644f24ea19c0219fa748ce010cfe2b9473bc2d913d919fe6d88e77077e19fc1e043f58b960fd273bc3550b6a39ac6d88133139e01fc049822507860cec20e8e909ce70c4c6d885e71ce52b362f88acc9cd317c47344e11881e01841e74e0d9c1a00547084aeb95fe164c49f4a8995d62c024fcc5e51ced24f658182d91d3a27e248dc91b1512166449e4aeb8b26250248dc5910b26246a33bc45b0ce219da528caeb0aa6157c5284aeb95d6156452f4e9f86260b2a1fac35508a216d42e684fd067a3a3c1e180bf01220fd4748813e9d3b36c41898ce305953a0618581b71d013a6e07184a29d3316344a34e978bca140c2e84e95815a346a749c5e309453a4602e8025065e0f940ab84509d1f0c0c17f826f0459207e172881e94f73a3c25f84c914f53a3e54184c315893a3620584e883b317040ec4e8b81c6327a744c29d0ea10e1e1cc8393070e31d2743c5cd05f93a0634f81d98c721a241588e8103b13a1627e81bf0a2905660ac83e49d07178c2e84e818682032c2284e2988e6113a4e7ce29045922064e784bf13a121fe43f84bf098a220243fca9b099621fa442c4cf1109204e16f88129cff06540b14e7d85b227c2714c4fd1c5139ee06582b0910b130426388849cd310946ee4e319c6219641e64e6585b223e247bc2d911ed35c618981e11cd1240616c890094ef130426684c714ed19fe049802304590f462f783d08ca719fc329468d9cca1a321e8c4cd07a11d266b885148327) (ReplayFast.packedGroup 6 0x159446e45fd9606089622082971a0a08942fe88c705ce36ac42245fd95a2089622088e7044a0a5c68285fd0dc6157c47047ff886a1742371c29705ce36ac37386e28bfb0a5c47442258882239c14b8d05044a17f454188cd149a2a941d18343091a1ffc0928e6b05ba27b22fec91b044a17f422088e7052e34144798837101e23141738dab107920de45f82e71b5620da479c2971a0a23a645c82e71b5620ca473c22515ca29a43f58aaf15d612fc40786e31521228e2748411151d1b8e14b88a30266261c37185130a2a0d4465443cf8cca0f3c22144ad852e336c66844098ce612b21e7c0cb056d08660d1853a802b00544d280151346157c4b74015802a0894220821909a623a457284090c66176448d8137155e131c35a865d160a2a4420788e709da11d40c38ac102be10cc02f84bb07420f3a474c225088204dc10c84d31cd6005447488f306162402479c1371cd6176448d8969044a3854263848911e617bc34f86010cca061c0ae80cb1c72111a479c1371cd639c2474c441026e39ac73b48e78c8e1a0c09b8d3909d2061c269815f1c16382425c46338bde2c0a278c4c709d21a0c33184f0877b0ffc1de4219826e383425c419f886627d2007c19f001e18cc10c45fd94ee2462220c5fd002a0894474872511e626344b888e712f225bc212897b088123ce2fe892e91d3263c4c845fd9d3a00542fe480f884a0e8c24384418686102c22083cd0ffb196c33345fd844a274453b87fd101e0c2c4a3830b11ee122418585fd084a23a448b89410686102c1d18e3091d30c2c737480f901e1764474893f0d6a19a44798a4114f2121c1a1840b088e34e438e80cb030e017c0b148f3952229a424383431cd123a647482d911e616642c588fc91e727242c688f291d30b644f2848905b239a44e6834313851ff611289d10ffa23a41858e65126523a6572880f12da29dc2ec86b50cd20b644e389b713c20d0c6cc48e791ce25cc474497b8746267a497c225130102ae0ae8161015601ca494c02306ad246648c84c9097e29aa48cca6d09862a6a451c96919b61452408c4f71b75203e2f78acc8ffb1ff42c5858d12311ff653e8599125d1b8e27e84fb13f11ace1a885188917122c083448f89121234248882a811720243f5401585e2123c00a89690a2614541a88cdb011624d418f8702891f00544b486b30a29005600a822500b204dc0978133102214542898351091e06fc66789f90786138c03d8dc5083a12943fe83e0891f123c2efc8991349123e00a81371022016428983510dc636c428a8ac31a160c544078341044a228c5758929155e20ec2ef8ad1084a123c4bd48a3802a204402c851306a21b8c6d888a2901f178c29d8537186e0db469d45df925217644f5893315ae203c56e828f0616177a247c48714d1122e245848f149525ee41d897a95932a942498a36958734b40e78a9d85460bf251cc9eb090e27024e8ce15155d228e17182d9114525ee2048ddc92db0b64244880c902304cc097813700b213f427d8ccf102227e24b4c5cd09fa3a3a41dc4c709822b0a045c2ff06022f74151808a901f2b0c2128aa28e4b1c944b68991090e25fa392c80f03271c940c9480f92ca12344bd480d93a212344db47fd80b2055c0aa811b00721a9c0df89f8820f211c4188487107500560838137044a005433f84e5010e02341d487fd09760d442e7843b004a38fc181467f810619fa3fec3f907520f7200ac0151c1d121619082fe87eb0ffc272429388463772083c225101e1274083835115920a4c00987fc85270d44564829300b2020c042808717c50a4e1a8893513f2007c0768749024206fc4b48e570095041e112880f145212741a88de107ea1b8c6d88de11326248426e8a39020e0c8454e8484820f2f7c0b18c3907b6345c0838c89052610444064bdd80b200445444ac9832a0c840a980ed00262a223ffc4c118011ff601c812101d91b3e01c812087eb3a7440783511bc21b8c36783211c060fd2367c80f1d3a089424e835114720fd423c85c50d9e1452371ce3f01151b3e6f0835102c60f6c68b87c70dc627e401e8be10d9d1b8e3e381bf0dc61f2e3ff88310ac62152371c6e3105e15843fd46e38aca16d62af87fc87eb089424e8a391bc20fd44fc808b002601ec04685b50f5610f420e86e307c21f2c0aa832106010fd600f843d07e92a7601d8ce312c324d417e46e38bd20fd44fc86e305b21b2223cc96108f12a4e25f8a9c9473065408e408b811627e2514c4791c2e28a4557447988f22a4c5518481145511e65728479091a28e24c5c36f0a71261e02c801b1d1d25a61a88cdb00b2055c4fc83e1037e32c2405c0b91a05121624284dd132624845ef8c55182203f4161880a92c712fc40b49619c2e29d454b847b1469200e16c8802901f203c429c4fb0a25203e410805700d2214c1ee841d011a203a429c82100ae16d4407c9f909fa144a381c03900760842112c975101e08942168e01026e12ec1ff8702844b0894407835306aa0f044d2885319e639cc7274853934a105426e8993124225844b189690abe214a4b0c961092611ec4c3496192da11f44b048179a5213546ba4485890a26444c3847f102d261627a859b0ae10a4e4c2898b102a0a4c4a7499d889a3a6c228480f844a203c216845101ce260a4c4c53b0a6a077c2d349839346)))) (q (q (ReplayFast.packedGroup 6 0x1741f14be780b2017425d49e197ce27845c04ca799020e2c5cb4981853e260241bc5c9106d320e1aa8512819324d401280d5026610dc0644c598bca07844fa4c57815201ca61fc4fb187b0d4c2894c13865a144a600c51b0a2a13ec1ab4bf7898239a25f1c52f0ba12f7625a84bb175a060404a48578bca14ea406c80d10ad271e2f28c93138d2ee627e81c30a292ec671f8232974f05e40a14b5f82c62b760af80bf01d92b5e012813315112b3621a833e8fff179c3ff4ac9834637f2561c2171ab52a5e0b1815f01b62a5a552c2951b79090e10b824295370d4c21784509533178c6764a9780b2009253ec05900b60c0a3afce41045509062cc840b099234e211ec05d0ebd08e60c182fe846f08dc62c8bbb047a30fa11bc239046e09045dc4239976208e461e4a79853e1d3a53bc4fb06a2144a0cfc5c7033d1e7629c879d19911eae09a87aa8e9f10cc3a7498b8f3a262a133c26704d615fa53ac2670455105e03e84168f3f06941184109834e073a07ec79f021203f459b4a6d93860b7c4194a6b82fe050a51cc01f039d25b651c896c94830c1c18288ee94730b8c1728800939b039c22885cf056d2036406849313991b8e4f289810dc5139e03e84e69457176471249fd9bfa35f413981e887eb0fd425d49f988060dc24d0c9a1128d27c61d683dc93cb0a543a749e186fa2e1a1dec3bd0975274604a813189b604c425b49cd936226dc24489c0933f32a4415899e939317944e3c29f0ba12716196882a907f29d441f49a19606085c510499f81b60ada4c7c45f08ca332a4c0c5e719d91ee63dc851492f314542e684fb09fa0ae44a9c0db0049243648784891219250627c85831a5a1452415c2990536009214fc29f105524fe48a8933090e2492415c2a10049203e13a81e88917122c41384971455122e24884891055041e2458107101e2a8a0c6c4dd09ca04c40c6815c925b1f243df84d50f6124662f3843705421742480cc93004a03742274845908a38f456448cd80da0f8244ec0e10575226e6c5849c910317646ad48579472275a422ca69155e121c5724843908a1354421483d826212ea0ffc20103fe07e45af40c18182030c2e844f18bae13c240fca5b116a29642a78a64900f019c0af47ab887612da00bc4f9044615fc2c1805d1af6200c00b81371c160c04662881f0fd5005e00b822309f2160c2bf84011006201c2e4805d0dfa0ebc49a87ab08dd207e4018db1026e382c1808cc5103b202439f4017844613e42c1857f0802200c02e83bb002e204c180812f012a09fc12981550649204e18a8d3c900f017418182fd025e04dc18a8095002e0eec18f86fc9007019c14382528933126441e4409884a1304204479d8bc614da3aac13709751d1e19683728e4713cc2874693809208422a2c54515f11a362ac855b0aa622d233fc5e50a6d17f635b82b4847f0d2411f45eb928606dc4d0440988121aba273c08109cd08fe1a38a24847710942138a9681431d5464b40158142005411f8919053a0a5c11d43d187a2207c4a643d185b2204a11fce9d0142005448c823b002a028448c8dab13e20b7c427423b9cfa2662050c9c704760284572423b8142215c14e8e768143215c050823b047e0a74738423f81422c0a11dc0a110ae0a5c4cf40a190ae0a7414685cf123219fc05089c70476263c67988028477271c050891910ae0a7414b828d128213cc2c485ef0baa0c2c16c88810bd624fc651842513b1064e2fe892c814319fc48c8857053a02840c982d90ab2270a0c9c29d052e226a050c8570cfe372426c84db09a6028448c829d032608ec2448e14847704dc2e784bb074216242f7829d052e0a9411d819502ba032c48081370b9e12ec14e828d0baa06dc18582d9056218f42ff84c709921d1c46689c484771e740c38197047608fc27584c7100d08fe34186930b7a085418083150e46025211dc5890bde17541858601098e0b64172881c8327215c14b88ef10ae246414b819310ae0a7414b895310ae0a5c14e89190cfe1a2c72780a105ba04dc0ca815d0196057c2e784bb07420a5c39f8981113a23344bc80731b3e38244d183d10d1a0a24207823b047e315a345c4c7130119fe48c8857053a0a5c14685cf0cfe271c3458941131f13cc2c485ef131e12fc49f468b938e215c2e7867f12320a7414b828d128213cc2c485ef0baa0c2c49f84bf0d3e17ac65184250d15271e42b8919052e39424c7c5d51d0126360718d26930f178c2e8897b8a0237aa330c6610885077628181dd0a7525ce74b802492e30d3c22848f580460742403c80705be23d2401c2e5100525b6721889c902b0b7c40a493f8aa60b644f148579232215c74e893e92d30b644e14941920223ba49fc553125f268c16c89fc90af246474e8dab0aa627f416f88569233005447bc8f715e9245e5708555149523f621a85011d051a361a4868d107123de58288f38aaa29a2474c4351b79239e1a48347144523766ab83cc919b0eb449a468b95322764213828f0bc21a2a463c40f1a71220626388808cff04dc6b984bb0cfe0fd2462c137174d22fe1d183cc906f11ac236840309c51e76076815c895b09d43ce42258102139200ac015044a04dc256480f892a28d220bc091082d1b8e21a8ca88cdb19b427445fd87fe0efa220c3410396145a112c5fd044a110414b8d0514c6) (ReplayFast.packedGroup 6 0x54436f86d300c21b0a36fc59503121b7c03087d30cd61c2236fc6d50e31156e38f8e010ab61e5a36ec05700b2056c37b8e0117351b6e67b87d28da3085c2adc05d00ae016c02c8061176a2e941d181270ed1051e0a3855a8d9b1c34569870a8d97017402b805914e62f3a363c30b0dd91b0624887ed0e66157c2a386c70ac2015c02c815f0552006407486f315a60aa402c8b9b0d960b9473586df0d821b7436684f7042e2f64361459586aa33a2248c7ed1be61ba43708df30b2a1ba436c87ed0aa615842af854709221b6c17287ec89232b4c36887070efe1e043bb84f70b0e144c5ec834106aa1c5c3ba830b09222fda374c7ed0e76157c39546c78fda1b843f685530f6116566f986d9030e1fb42e9878f0d8e1ba439687270b2a1d9c18287350aa637dc36d87c30f26125c46347359be61b1c39387338dc21fb22cacdf30d8e1c9c3f680571c5a1654370c2e50dc116563f685610b291c9e3f680570e76154c2b087351c5a1c02374cdf30fda016439346c78fda37cc02c8727029e1b643f68df3030e1ba4363472d8be217cc3b146e985ca1ba2363c78f0ba61ccc363873b0e621cb438a8729092e17c420783071a711e3e3da8791097e1e3a3dac4c309921ed2393ce6b0d971c9c36382d90d951c9e17287268f630b9436d459585ca1b020a7c14f0b2a1ec23b3c7ed0ece154c3b54df38fae1fa63e9866b1be51f5e3f687e90aa61f5a6f9c7ed1be61c3c2af87069be71fb42b082e70dc11f4e12e87ed01a237bc36a8df30e1615843e94df39be61fb230dc08501060c6c30d4e05819e004402b801d0032006c54bc0eb152e03b2701c5c90b9a14d26f7c25d00ae016c6f780d08fc3078410847d58b1e161c3ea8ad30fc10f4e03083d29a1f0e2c6874b8b8a462e2a6c9c05700b6094a684c5c91a112d765ae856d16d51b6602e80590972021c041805d00b2195230dc05700b629ec36c80d084bb016c02c8d92825b186c12e812c9c031c7c3ef82170ed512f621984bc9bff008c01082a698770d5461d8d7e9bd7008421c80538976014c25a48839106131c4444de7832a038c6d74ddd89f2008411182a51abe2e74181840102760eea569c05b00ba2e723d6c2230f5a09540568070953f13f40e18d7e948b071c128464d84ee15fa324c64d0c9128b65538e2115a5210e2468842909329147108a2c9087124c54f4123832a048a258c8431091117617d84b108b9373e14282569b9b118c6644dc981820092121c307048515a62b483a3078231e26d8c21f0605344e0e68bc697b3072428a4bd186aa11324c0c981004908e60c0823882cf05b40b3817117d500ce0188033006e2cc237ac4270de92ea6111830105fa17340628ba90b0507762f181dd0f5e00925cfc2710465234e0f0820c919f169c68985a88ab72e7c5e8814917b1150e469855b0a8623442a388ce8a87150c2a988d48ab7153c2ad856115cd234e6d888b711a6155446f4db19b6229946e2c55d15e136c62b18a5a9b3f09dc2d3410f820204340878b3699d700741ac4c2b817a03da5f6c1b1045505060bf82f90281010e253813e804f009c0214053830204f2028c05300a22e925a3c02300420a9c34e4ac9857e2fb24fec51303a506ae0d5826d03cd24b6103804a923b0a0c128490b9a2e082a40bc4b709760ffc19788131511202607282ba8f631ec448f44138f5e0a7c6fe43e987d2104a3fec82b004a035c15b47bf852e17423d8c91d0abe242a3d7c50106d614ea3c5c295159227f23b7c0e719ed1bee2e785c908d51a560f082ca8cd7072c6a04527877212d224fc195064906360718cf303190fbe26684750d2a1ff43ed42af855e11121b0c22704360052195c05b04da0252117c3ef06560d820d9c22f045606cc2be44578af237321ebc0af07ae01c2044c4f90afd004e3f580130e7e0b9401d803910120b2c37383210235004e3d887eb00261ea439f82e505b20b8c06587c908e6023404484e5007a00ec01c86e70eba1c4c67582d10ede173c146830508ae127c0718d9f0f161bec25b84cb125a1efc0938c2b168e0e1440b4457807600e4335863d056206d410742d389fe357a009c7c90072004c08f82d30f5e1b9c23f80fc85a700e408f82d30dae125c07e42d38072047c23e80fd0dcd022e2c882d280271ec43e4801308fa1faa009cdc50f621cfc046808909ca1ea43e4803b0026115c62a8c111b620b0c373875d01c60b446758d9f0df6173c293876f1862049c3df401380261b9c17287ea802724b4046808909ca10b425b803b0026038c09e8ceb0115371601c801301de03b46dec195024136ee09b8e5c9b6311fc0818c109b3f022401c80131b360c4c09e819501c6046a6cdc03b05951f762648e048f531cfc3f582d90eba17946cd87dc893f1f2401c849f0f5236b406580d30236065437d4d9b8a9a1e2a293c039023e048429384b69afb133c2234997807617342e282d0910b30ec28c47c59abe088c74347a588aa1e6c3d284750f8921fe67b81d2800b0b0c00247238b121c8a309c88510fd180e2ec899684c3008c6e7425b84b6184c3018260850f0a1c13f80949aeb337c0754d7183922f1a6adc1c7056934f60e38cd0951734f457f8591151534f62c3858b151d34b612b825504fe08ca694c0671c55349e04780910b4d340e133828a99db072c3dc4ce980ae)) (q (ReplayFast.packedGroup 6 0x228c5124603807a15bc41586028bc30a7c2b5456f851a0d7c01e800b801624d4119456b8bc227fa005c4270be2135422d866f0cea002c647856b0ade316a33bc4270cee1bd2360c4d508161b023e6c49b06de332420187c39ac61eee5218ad10abe2b3a3dac0d90049124626084908f5f0eb46f546f589861bd20cfc5cb033d1c2e2f1870a804f026401344578bc61eba195c40108ad014601d832a809f013c0284261803a09823d8c43317b90a8615082d08f47132c708419f8872067a3afc4c91ad11bb66648de907c10e562be8583080a381a0b6c16d18550e360c8832480cf0be403e807f14d61d7c05f8066870309c42bc8d5086ff171c60a437b871a0dfc1c4838106f62dfa1c6c6ed0f460e541c68b848f4731d41cd8b7c8ddb1bb463b471f8b8a173438f40cd89920332079c0f318191e5e2eb8d6c8f2713dc6bf4791861e164c34f46ed8dda31fa3c7c2831ccd187e0698d7c8b372bf4582859b16050bbe07a861f05dd096e2f1846c806f00dc1f585b104b51dfe5ee83b713a10916187806109a2327412247798b0615f413885a88eeb13dc741476b9bfe0b12375c2cf05a209cc375450f84e607ba050c3a30142143a371c2950dc51da62198d768ecf085c6a9447d94d2293423e8a3e8eaf07e4629461984ee060c0af8619063604dc590474f8aaa154c534473d91ce28cc1a28a6e8c33101c204815f02c602fc1898a6b0eae1cf402c85e71a6618643a782c70f5e29e23b1c4c91d191d5e0af803d0076060c13b84071a42139409b831b0bce233a39ecde319890e9627c83c90dc21cf40d2824b07491cee01e89c48e73175c7304737858a0dba39ac01f01d51cce00f80230e920d6a398c0db12f51cb60618c228e57088c6ee80171cb51ca614a8aa512e51c9e6b381cd0a3104fe05f813e8e3f0b141b94545887610e4654450b8b06095420087a283f707e40fd417382e62ba428585590a9a2b9a285cae915e2142c57485448463008c115823104e22f2a38cc01f03a11c566b385168e1f20ac15c470d8a2e173415c470b8a020dac29a4709804a035c43f4707852a37f2074c02101d1043602e83ff1bad040e26a8abe820304045f5810316ad0406086810116711c062ec8ac28ddb0dfc1c88b868d83130c2c583a311ba1bd2322c03b0dd9188e05d8cb88c43043c360461188562f42307c587130912a60da8e7a883f03546d74409830613921f6c2230b050f261d88582874b346c03f80af083e08b2088c883099e132c551410b804a324c4b8410590762a4c55140fd87ba0f8c0578d1a813b17c42eb840880c703f408281110215001e1f6809d079212a409586230c42191430783a5000e018a2a0c4a90c2105ce52781730a82299237fc5a10b5210042c146f78756353a377c3d900e51bb60d185668dd706bc0f446e997ca0c92355c3eb06f21aaa370c4f90a311b7e1fd86d88dbb14ac29985d08db714a45f146d981761072369c2070a711b360d882328123024403e841c8ca702cc49645678d3a009224cc4070b4d123e0d1820503d1122e058804a86c70d8c329856680cf019c0b1437f86fe2e041c28c7a86ff0de41bf8b9087d317bc1f44107820e122c24784988d9703ac67b463588ce11842e841ed8c6a07b2360c6c116aa040c5f446c182221f3231ac5a3042516fe2988dd487d317c42f98a10833b0f1c1f44035833a00d20fdc1fb04022d622adc30302fe0bf2255c94b11f206dc4f34491884a35bc255444589c61b6404a413d818a04f2188c5f314150bce1c78c7e84871cbc1ae415b88563a0a0a7c0e71bc100463eb8ad30fda00443ef855f0f01004600886d3029e034456987ed010e02143c285650a9a1c3c3ec85a71589053e3f6805904ba39ac24886e880232b4c3698df5029e056c2f880110fda174c2af85470ab61b04121876104ba1ba42ee830b0d6a19a4222877e84871fb42af85470d9606d40ad85f10022174c18382170d5e1a94320868f0c6a090c13c85ad0ae216fc6f882f30622049c24f86f28d972f1c3bf46c189821dd22adc7ed0abe1c5a222c4f70de6144c3ba8341084a034c222414f8da6156c36580110d9a1774569878102b616543b983a30e2e1fb40a785f1094e174c36086db0d4a196c3798e110ef11b363c2855b8d961654569815b00221fb42af86cd0e76156c2ee86f68ab701642ad8e6b09211b6e5ea86f28da71fb436687850ac2151c3838d710efd1b363f685650a9a157c3878d710fb11b2e00886c781ca1b6a361c1cb178d056e36c815a8d831b0418686c68d831bbc187871489df1324463449185b21d5a0adc6c30fd9033620784ee80231fb402b805909221b043eb8ad3002203346f987310e761ce470285610a8e056c38087370dde13dc5cd8bd9042e1c52361c7bb0abe1dda066c0110922033412e87631c0a1b6a066c0110fae2b4c3608491010e021402b80590e621ca439c80cf1c0a1f0406686ef0d962e6c2b685a71741004636180110fda09743b5855f0ec1004600886c38d821ba2008c49100220bb43eb8ad30a161fb436a86dd0ac2362402b805902b61bac37f8bab0d9900463eb86c100221fa439d40118d861b0424887ed0022015c00e80190036157c54b872b01ce1bca361c0cb05da17c43eb8ad30fda174c00c8145098a0c2409380e901d61b546fa85950ab6158435a86251a02) (q (ReplayFast.packedGroup 6 0x50451384150a8a103c58c849d0c6a226c4e18d0505ba22e2367c31105b20c4c4e14545802610e42a283570dc1187e00981370c3e35ca0a0c3b10792050425c423f946a08fc52a45278026231c29380248d9317441bbc01306ed17f600985fc8cef1ea433b46c7974e058a362c5f1194919fe1a7844c8c9f004c4a9464983c619fa20dc41b15922fba03dc3230235004e00987ea80770c8c0904039839a1ee2009c07b00261c4c01d8039041e072c324855f0aa61dea324c7830ab2072c3e8407b80f6207418f8d9a8bc3073412b408d86360c9203dc0130e061c4a009c7c900261e1c046807b007610743f284110bc20c7c16587590c9207dc15f864e8c9300ec5f882c118951786324803b0072311c0fb8b7080270b9c00985e108aa1e9424e803b007208040fc8b688bc31b9c009803b0072178424e879b05ba0484367874b03fa07dc6cd831d1891178616e875d05c600ec383873e80271c1400986d70d8e0b8c4cb86c90d89004e2f0801305ba039467b874a8bc3126c2f08d188e0b1b9c22a801305ba039467b85650e85139e07384e71ac11b3e01c803b16d22cdc36781f305862dcc3a5831d1b351b2601d837f13c91b1e16e875905ce1b22324c03b007207f4324468d832a1a32355c0e708a10eee25383ba88a7039c22945e181ca1782346c0e10235197e0e5820a8c9f00ec01c8b6105862cb2324c1f316cd18be0cb88068c3f173c463854184520c0a294c863061a23aa005ccef0576150436385c90b9a0a6c29486b7001600ec29d81728a5314a42aec55d0aa618362af8a568abb2bcc2ac8a668a5333bc2e789710fd214a40298af50baa245c5348555151e0d142058947111e17cc13d448f8aba1b1c677829b091e039415d80251536075a2aec0e505761fa42abc1cd02e912b62e685c90b9e14ec2568e028a83039467784e78b9e113a194c57d0b0609c45f6426f84de116a029ccef0b9e03942288cf101ca0aec02981cd0fd20ca450c88a90aba2822194ccf101ca33dc02987e90652229416e89a6865333c407282bb19ee014c3f481cd065215644d4432985ba1564453405381ca139c6788cf70ee233bc14d848f0652014c01287650e821db46c482dd0e09014e072834119de0a6c2e78cf112e20cbc1a98a0d0a5224145018a19081621d42e9827b0be2014c507432999e20ca467885590aa6281a294c0e51289139e678877119de0a6c24787c9142e139c500802506a6156450a44e799e21f24072877111f1123e14c8cee88d70d5464f437d861a11aa1a5c0c10c5d0cae2d585b118cd0ca650f855514110bce16c89be840b29445768e4b15fd0676490899282eb05d434688af14a61594468417582ea29946e288de82eb372c4578557116d019601c81a3040a012c3eb804d00f201fc040848f00ca14ac0ba832d053e1ffc1b741758bca01e401c8175052a0b143fe409786fa0bca032c205009600e40d18209016a0ca403c87d700fe123c294832b052a1ffc2f288dd009a139c03e8cff0ba23254649834b0a3a025c3538cf7022e1f4c65f854107be067428986a1046a01946e58af30e7a14d663d838318ed019629a8c89190231f42d880648a6b29a452187df0d1a2b520cec19d17f111ae30f80d308d50cae01c81a3040a1f5c025807900fe123c1948529041202d40e981750a6a073c2f2848b0d4e0c94163825306560f846a5453586a6271a1e5cc81070632221a5c039034608143eb804b00f211cc026807f091e1794194852909160d2c0ba890f03a60f2c34e88e687970a7c61f8a288697179403c8039052a1832194c1a3040a1f5c025807f091e013403c80390a6900b61e5802d06f20ca43558649069518362e887ff192628a22a0c05d0ba20cec3e943c780b2326446e813e833b317c62e8c6518c2318c61083c70a810196355864f0ca2183432f8065033a2f02487c5e708da2e8c2e787fe91f3324c22847ff8ffe2602473c7d302390b3e2f28295059d23762e888c7887610e4012417583a613dc4fe416782d2059c0ba8c168a6b17940d18cd90a6a074c28087fc914713e40dd877888931124661488387da10046af487f8be6288243ecc91041520ee11182528fd3071c15d46038c0621f42658a7e85ef05fc17b813c8fbf135451f47d98a0a141c3da441b8586106a337c66f198112262468489121d1f5e025807f03cd1f4e01c8dc88b5b322c2d68c628f9f023c03e828a8f9b174415b80c30acd1ea622a883f149611fc4184677907e210451e8495156914de2e485cd0a6d19d668d83e08ce310041dd40ef804203ba337c9f9174506ee2cf8d4e813306ec012404181320102301c4c909a2221a2f0c7a90f9d15be64881ef04ea0222235cdf905610ff6234846b066a0ff466a445b8b92173c366435f9c92265201ec5cd0b92173c0d88e19173e14da005c49b0b9a002c2e48373035a27d2005c49b1992277c2e6857d0f9a126c1b780870806024c4ef84730bc2174c22d86030bb6002c2b78a4c80171f3424d803d06de021c2f086030bb611cc22d85d30806024c4ef828d06be002c3e6849b0bc2157c5714603947e157c55f445b95763324656835f15be109c2ed84d508b619c43428a630ab21d8c5778ce1151917865818ae5007a3324656836f010e100c56084270126277c239835f097e13542f0867708b619c4342860319c2) (ReplayFast.packedGroup 6 0x17342e586ea81732bdc2c6893a8147028c52d88b50a9e2962051c5650abe153446a40298aba00440848bb9005230fc0a3402981de157427b81090a26344c05c849d02fa01340148e45065a2f840318832805303bc24e8a290aba04240be804d09ee344c44c8bb90172179415e8011004a0a7c38980c10eba031c26e8063033a12c46188c11172e322401480a305c618120bec0ef093a157427b85150a2617940be8351065a078c34080651b7905f6077849d0aba13dc084851517721794008817c81df157427b8011118a04242ae84f70a262ee400880ef11520d443fe40ef8212157427b85151772179400880ef0eca0dac0bec025053e2412077c55d09ee042428a85e50022104c03281e50a26344c5dc8919115e009411e85cf053a0b1c196870b1b16101c69d8dd301de046c0be819900a103be24f80ee8213042414a837f0aba13dc2f280111a8207143ae88110c921a742248cf686ff157408484f700221a146a04109839e341c51c855d09ee1794008864902121c4c322837e8c9315741edc4f70a25073e5e3855c828f13dc41540b98aba073c65884f70a262ee432485e50022105420e83db06aa0d4405c829f004a1d7465b8941094a041c3aa871301821cdc063881d02ba1f1c0a38ca70fdd25062f280c10235073e0e7855c8c930fdc1fd8cd8839f13dc2f28011082a144c5e38351039e0fc40608cf6839f10545e384f70a260f540e789410c9224d66dc89ce91f323e4496cc3f0022144c2e585c50e9524865e18c31029230e2487cddb101e15fa18cc3190595241616880650182047a481c07104a524066a08cf701be0fc247cc0110e0a1452463c5cd118d239e065873891cb0d546d38bd091bb0fc427d868491a3004426bc51b06a2135a463c1090a29184624d86108cdf13ec33741e389ee179400881e30bca0d5c24e832d0d02019465f811e918b30fc2158712915f13dc2f28011123218d4322868083c730fc4fa81e3105522a61ab8d8504b7129422b825b0e15229e18680d30f2d22960d88250833b06745ef489b885611c2098c433026121d60d98580833b12c4172819c844b01f41124863885a1742415c3a50e25207666187c70961206e27281810975205e327816284b714c412d48138e6a1d92122c5990489201e06f80248fff179414a8c9a8ffb0a7c3aa47eb90e213444d7472f99f20a5c15a81bd1a7a1cb43f587310e5e13fc06f80d70fb11fae3968e828fcb10d439847d9852e0ad466d8cf90faf02fc07547d1881e09ea24bc9b71366125c679881a8f9b01b40af47c9935e13244db4311862226c23c3c2d912dd167e2ce859f01290c4e3c3831312a91dee16c877a8f6b038c4a247b185120a0404a400b81ca002c24747a98f520b7c16e87fa8f53206c173889e85b70b6c4e0428588561cc213ec27d050a02523d2c12f050d1e6e1bb85848d8f1b1c0b04787860a0c2c48144ed89aa13b23c1c3a70db11dfe5a383588ef72594264895c82f705fc0bd47718e6a0ae21a5c30d061e2392009c01306951db600988f88ecb004c48743c780260f1a3aec01311b91d6600988c68eab004c3ff448f8026123a3a5c01319f91d2600987cc8133004c04c474380261ed21cac01307291d06009877e8e2b004c38a470f80261c3a393c0130e4d1c260098708821b004c086473380261cca396c0130e591cfe009897a8e63004c4c3472f80261cc2209c01308251ca600987288c6f004c31b45678026159a085c01302151c4e00989c88e0b004c6b34445802611120eec01303b91c0e0098960850f004c14346e78026205a371c0130ff91b5e0098ad68193004c06446cf80261ec235cc01312f108f6009823c8d6f004c4cf468580261b8a33ec0131025194600989008c3f004c415429f80260a7a30ac0130d6d17de00989348a8b004c54444d780261d22130c01304c112f60098dbe8967004c30a447d80261ae222ec01319890fc60098ca8879f004c655409580260252012c01300490e960098c9286270c1c18288e486230b644af417784463a1c1f6414180260c442f88a430bde298c0a08177087e1e3418983a5077212cc54443a5802610b427c83a517522e746bc84bb0452089c22e8407027600942d4852d06a60cfa1d2c013026e23141dc8a88862717c452185ef14c605043c683111cc6149c151822905f908be3a78a6682ef004c0a085ef14c617c4521878d062210fc27c81770762160c17c8229074a0d444638025027636020bbc5ef14c610fc27c8a4d0282299c5138415081e2c4c0bb85f114860c444228b19093a11942198b0f0ba20b0414e89c282ef050420a8a4d14ce289c2078b13087e2c6c0bb8a4d144e103c2f78a6309f217c45218311108a2c6424e872f08aa2c6c27c85f1173a2c5c25e82fb07e218d426b8b150cfa194411742f99b761d520a0c0130bde298c2f88a430f1a0c44534814108e62934422847d092e365441980e50fb225bc7448968828305044b786cf14d105065348a67062217cc0a082f9146e0c4c0298a6c85f3060c2698311052e29342f78a630be2290c2fb85b9079e1d3c3428a570fba13e451383b116220f2420382f90ca9050600983110bde298c2f88a430f1a050451b8d631cc60ee421f8ca919a110fe533874f14ad0506188878d0be2290c2f78a630c3e0a5c5268a6914ce10fc3a78a5709f2))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe21987408143162c0504171817a0bba003c171000d1226244893e8d3b16643d146938daa1c9a342ca7b0e05124e35b834a89132434244849312451a06252846c8c8b072c0788d8888b734f422d464380d6373a312c33f0b8e14ea22dc28308b5180e2f185cd0c06187a22dc1c704a238646ad81c70416345c024864300fe116a281c5030ac1180e1b5853e8ba7097439745ad8b9e25c430f456593a6131c4f3454d900e185415d4529852e34da24bc61f092d10c62e78431085e17f2277c28304250cae19585ac89cf34f400a44cd893211c224fc195023505460e28150892f1b8c00f85fc849b09346d9403d838e0a0c69e8d5b007a0942247c61f0bf909060e08240825b02f4096448d8272123425c85cf0471123609c84ba83db07b410842f785ee05fc6d482b6889329044844441869606f41204413830611c21bec5cf08d90d2e30f82b4858f060c23442418c3e193c15b41cf856a0adc38c80ea82a30a643b840b983220482029c05302a205cc01c80530172073c0a88173014609040a38412848302e41898053058e0df42a3849f0172014c0a8834b144602e40a8805302e6028c0e58d0502121734120844109990d2e0b9834b0145104e16f846a86fb02e40298151082605ca05cc05302e6054401c80530abe15340a88173014602e401489f3028e0b7c42840b98abe153402980a302e6054405c8109155102e62af854d00a624ec445815102e6028c05c834b150e134418781cb091a0d0c1be434b83960d2c4684413805226ec16e8ced11610d2e14d8d0485e704cc36b832102b905f61aa817c858f21dc2a3887a839f00a40e7415180a605441634241945e151c519415182a20b640148053039f26ec2a389be82a3014c16380530a9a157c01482d913e5014e0e7815100a6344c21f41cf80a605440e78d7105e622620f1c09303cd073e029843e82a3073c0298029087e078c02981cf087e06240a8877b02a2073c0298029087e06243e44151839e014c014843f03c605420f2c0e71536139c227843107e10546029878702a2073c0298029087e062418989bf135e25240a085d311e20c2c35a86870cba26f400a89b7092e269c27787dd042e22040c384d3024a37b40af89b500be0e8c3af415180a6073c014843f02a2078e084848f0f5105460298787039e014c014843f03120c4c0a085d3137a23c44df88710fd626bc18786b50c4a19744db8061061e0504207875f04f60e841d18341136a364421684bb019604940a8418989ee320a029c55f0aca00a432280531ae2344c340414783962272029c645039e13dc641855f0ba6079400a805307260e64249893115b629fc0f1888680a7079400a82ed0c8a073c27b8c830abe15942e9834b00a604242248413028e22f4449852910ba0624120434b8abe00a449741e583ca157c32281cf0aca00a41a5810911420b7c0a34109802204246c48d0509030d4c14c8806869707942af802906960b6440a434b929e0b9441141e58abe0d2c32281cf09ee320c2e981e5072612041cc8493156624c453f8cf304f6221a0f2c645039e0794188880883cb19140e784f71906157c01487b50696246c2e981e50c06191c35786830c821a4c34289e88d270b644d1468593ee23fc4a78873139626ac3b38763024a049c2698ded13c519162af8559005227bc0e7864500160d7a2f6cd0f17922df41c78b848abb157416c82df0fed170630f8561900e0ada2aec89705ca1fe209ec42b096a12ec43184db02790c460e5848e83c717bc13d41cf8aba073c6b88d131132078c179c02905e6158416c889e83c700a42b2855f05b222820e7c311039e078c5198561115a1b0c2ae4311839e078c014831083c715740e785650abe230436181cf0abe00a44ea82d912f9073e2e081e30aba17b42b081cf039622e22f6c0290b8226fc0f1855d039e072c16e88b4899b13341878e3b06f917060f1855d0aca157c0e781cb11c11636693831a8a532174187889286fb334415d88e7069717cc2f78a1a83c717b40f143138626297c2c689128627161c2c9891083c7078c1be8313002a0d2a1bec1e30052157c0f2852911d60c1c00a895683c7078c4b7802912d1078e2af81e30052073c2ae84f706fa38e44d182e505b227dc47f8823032a170426389e88b8316345fb89e30e72032c3e0815d13560494380437d8abe078c0da855d09ee00a471c89a306fa0b642e089f711fe21cc2c684cf114d0d2e1a58861061621a2294c30b1279079629481e5061e21aa1bec2d906fa21ca340c8a105b22262324c07f03be1a4a322c2df1095181600884ad0b6b0dac30f41e9834607a22a7c3530ca1127e2a68547122511ae416882e853f030407540b9853e02e2224c5ef0282159446c44139492159446442c7858e151c4b34109839604220f2c2a9061614a20bec46b0a360374496402983ca157c2a38a5d005215742f281e10d0213dc0be8c1318b1079620981e50aba34fc01484f902fa17940f08681065a3162209c1e5005215742f281e1158a1a042028d9f05950dfe609819c858f266c2a6896a853f161c2c9893883c717bc580417d8aba00a40be81e303cb2bec2a68a6683c7151c2af8a5c82fb13dc0f08457123205f20cec1bf004905f60088e850049051e2da87fa805300a405141098022145c38680ef89f613f440340c78b8a) (ReplayFast.packedGroup 6 0x2e245c180bd0292001a096c383168a2cd45c9812d171908061c5839d177a30cc69a8c2682df08040fc82be81771bfc2bf4089863e0424400404f81761274013827108f205d401c81c509f202dc17580379a7e13e45ce8089199236742c6824308020ec41ea829b09be2f8415b8321017e05bc027878718e631946408037191102de05b8d0284e31274013811f01ae05d401c81c51a7e16345ce8d7904e208aa133c7f30fe2154c3fa40bb804e12743e384790c4205d401c81c509f234fc05d832505ee33945ce808919923674121840107920f5420482ce8177009c69f834109f211e46e98267173a0a2c664824301760f245f08613028220bc40287ef1052209c2c9830f05250f1e1ba846f0dfe1414667439197c210fa1bac57f0b0201741bb43138bda10fa175c08f04550ba663d839d17010b3e2588be112421fba161c9df0a5a0b1215fcb6307062d9a0fec5211715010602082c31b8630320d0c1a116d1074666585d10e9613ec0e841f78f021dcc3b087170de61b443bb41a1989e0e44629404183ee0684174863f0c1201045d98391176d042608481f303ee2dca084cb6903fa312201dc03b05860afc5ff403b97e63132013c0270f720b3a013c027007611dc24e81090f2e0824025805300fe020405a8aff0b4e0caa089c113016500ee01d802708ee0bac66882bb0426032c1418053111a2ae45568a1d15d6108a175c027007604260e582048077009c01d8053021107ee0a883248077009c01d82eb1a820ad466885cd053203440fd820506131cec28b42eb893a009c175811f0566035c16781c5007a0c4c5f083090e3e1d1c289431391660b764de82dd14c10c2627b8be10e6e14cc2968513065a333c4c542eb804e0bac0298aff0eca2982175ccf701ae032c0138295093a11dc01d85e505d6071427b803d10221cdc21083c717c2336c43c8a3106260c2450242eb852a01c635082d08077127401382eb040a0ad42e485cf007601c2175c027039a0812167c027040907ee25681eb03f6014c46d42bd91ea0d6a013c053004d09de1ab8415046f0cb45f0418799ee1f5c735408f80fe023a0a8c6ad0122343420e408f811e066a087c3510f6500f620a8ddf0e5d009e01382bb01e2009c3dc8027056a0a6415d8d41021e3344089808d009637bc371811714520544106832504e63864287831b007a09dc0488d1d065608dc4a141518502081c0b981118a6e34241b485a6821f009c6a0843f05760ad414c87c70322066408a81750426083c6f782810c161b8c0f783690fba380a013c0270942061c01c81cb02a22bac026879f0f961884087806301d60084088421794b62992088c479094217bc66b873302220dbc1008be116de245410b8a08830f009c0c3804d009218c41048065038e1f6403f807d064a0c6c3d18172830f009c0c384a10c42018c075802106b612843e08a68830f1d9c418402791ee07140e58a29093a009c245804b0412019403c8081016a0c943718d9f065629dc5328ae111be2a3c2058756804f127451488f7038a1d040e5803901f617bc1548121030e066468d8323022207fc1678dc703d2203c15e809305d6166c71a83750c7e2f145cc8be10c12009a088c11111be230c42f88b7112a232c2eb830f1c5d0b3e27b849d145200e467183211aaa144c16781e704ea079c06880930dc638d4196832b17c229923efc281040602541b485390fbb1b7c5f045018a0214e4719833e8f930fdc36c47c199ae1ccc3e047c7893a04823e0c36f06f51d9e3b388548f470a5473c47979a82178666882bb19a602ce025808d80fe01f4059808c80e3334415c85e104a201c403f86cc8e6f0b1466787368ef708043bd458d8b1a08f23bdc1f90ef5163619781c506b509de13b858c8f0f290c3ef8a4c8adb2dbc5cc856d171d1dee5ae8b648137026c58f4771889612561a787268907120c24a847b1081120e423848315691db620a8ddf091f10c4226844f069e037c247410382062b8a281c5cd0a02140a365ccf70d96179406047678aaa21323b2c5630ec7152446b475f842e1b9a3aec40b151d040e0818ace8d5b024c35645a583061024049831a899f14ac168426b84d61692211c4230613133c2f983090f2d11de23b8a3b146211d452344778eba389c23b8ab08ebb2a54550400b801620223a0caeb05722a2a084ca6115fe08142b181090c8a236a084c5630212236a399ccd71c691c8e0e6870f81e20aea359c59506aa2a6c410876d153e346c04080af07863382349c42d077a0cbc25d45bd9b461bf43f188cd034a016c197823d0dae1eac72342b98daa073415c80d70d260d441a542b9839a0ae42de85cd0d6516f60e686d50e1d097e0e6825e8853126c6a3400f8852003a12fc2b50b9a0a6c14c851906a20092007cd230e4616f412f800e8e5f29dc1f884d68e4f187c15b43bd885a0ef46f645ad8b5a0ada389c35113e11c264e6814f06a6124a120c241069505460a8829719f21f5c7474703987635fc35cc0dd0e0906ae68581ab1aa9075e67380e703ad176e6b881c90bb519be36a86b88bb7094412b8c91121503be6bf859501de30ea2b5c4f70cdd0c462ed856a8037006c39941e5829e0792005c311001509be17a826e8e0310bc4b846e78bde3592285c50b0afd1ade38481d28ad3129c2b440a797ce1b9a01bc0a7006d)) (q (ReplayFast.packedGroup 6 0x3574102823d06520aec22582b5053208ac0fa82268223009c08882050aae07dc12c8174840b00dc69f8174822300dc013811102ea2b4c1a989008223009c01b8d3f040a1a843d18110840b0a5467b8037004e002c0e0811109fe1bc4130882a83f30ecc04a41ab8f5222dc3d481ab106107de12e80d083571ea416d408980a6085a01bc027006e0ad414c82bb0112350466880d10b8206ac225832d09020d3c0f9c1f9087d06ae01b82b50b9e07cc01340cf8bd21efa01bc03702a206ac0138037011204443a38543038a23941a984150b822f84067825d03ed04462a181c5040a214c0884205818e144a088c5c10083097437240378112009c00581ab005a00dc0de80530eda010408887e11bde17041968be114d1044601380890356002c01680370eda01043f08def08621132020c1bd03960a04101822d0f4637bc21885c1022201041028501199205042b6843f072e0ba201bc027035602241378175038a0d4c1aa80370b82021c067825d06de2f840fb402d805a19da137c3db02e9099e2268595074909660e283530b8109162898174848701e4042828a8113009c005845b011208ae01c854283f310545f04089804e02240fc42278b9e35042268ceb0e7612b20fcc2b5053217242e78cd1001634b40fc825104de1b340fec08f064907e615a829900ae17046a0800b08b609fc692811083eb0d3c17885c083e706ac22641bb869e0bc44034037882a37a449a80368357009c0d0c00b094502260e680270016116c0ba4041865a0e4201bc34f05e2380c2b0402d907e120a013c027006e01040168d41056a334415d8def0b9e17242e682990fa602240d08329065e1b840b941a1808200dc01682bb056a173401385c9053e045c6a08cd119a602346f782990fa60684664832f075e0ed41dc86e1083210fc0d58325081228a40bf41ab840e34220d0c089005a0ad42e680270b9233442e78328811300dc01682bb00820ad42e680270b920a7c08b8d4119a2334c0468def05321f4c14d85cf050629146c38325145237646fd8d81057202240bc85a5087e0f74196817e8337303463f85550abe116455b402d808200dc013820900ca072c0e3802d009218c403f807d064a066c664817309fe1b2c3ce8d0906360e0415b87d70605066e01b81cb02e601040168049006e0824318822508f2128419280b500fa01fc01381c7039606f427f86cb1a9e160c18d8db519f212e407581f5087e05fe1e5804f820601162aa855f15e900b60208037038e347c0de81cb00ca08240f88027093a28a4016817f082a0d74022805d1992125c19383b90f0e13746328c8918fa315464085b10a460fac39e8362808b05cc02287a31bde013c24b417f808a02241f0817980ba0ebc24b402d839600b40b94089883a021c1fd8bcb092d00b61048a29093a011407d81c7037a072c032851d09fe1e8c6f78497011210541ae804f19921e741dc859f09ba0e340bf83cb02061554016404f89fe18941b4804f071a0e52027c67d009d022627f83af179606ec2c1859f04560c5c1c64041811201043874151839605ca020c037039605cc044870f011200dc0138645037a071c0a88041087d054627f835b065e160c01081bb045603ac67c404182a200dc0e3808908f21284322802709fe01041bd8cc901fa08442998179053e018a0bcc37b0a620ba4195883482a300dc0e3808908f2128401384ff0d9619140208733082a0c94310815104ce33e414f80eb0b8e008405f835b1b0203f41eb84dd03f10106044870f006e072c0b98089006e080c03781bd03960a041418289004e07cc18e847909420aa40cd81ab19ae05e45d7843f17c20dbc010832d01d60684031804083e700dc013808905020a0c14481cb087e06ac2508621040613fc23c806f037a072c1548be1199207cc1ae81a100820a5c0a0857c83f312c4490404185d229d4020838f172107ce27f81cb1a9e160c1ef852d0a52374a0d5c0910dbe18dc6a7411f83fa2d8c28f8b6a811300dc08f8213006e047c6a08def056a187c14c829b0b9a33440138283050229d40d58199041e07bc21f849d01120dec66485310b0906ae370823d1739066611e8582823f00dc013811f042206ac3e38def0332064424b802103e607b4648827506e907ce2cf81df1a9e0ed404a41ab83961f840b9411f806e072c101849d0f8e064418e811f056606ac6f78497087e0a243ef817283d333242c141ab83960b340b9418788320fec31b80870f35052620c84170aea0fec29c41139baa1612044c4150dbe2f2a027cce50b0500de01b804d006e009c0278065009601e405a8225093a28a40ba8d3f038a1b8c010832d0a4e022445c878703f23152044c3cb0206158c2af88e2809f350415d8cd1022500b60278089029200b412c818706f230a40ed8c06830f30940ed8c028293318c6068c2d04b2076a044c08903e600b65dd8c5d005a317a044c1f318c5013e6288c4f06f2314a01bc037004e35740ba4037809e022401b8cf901d602fc1908bae806f0224027829704ba009c0cc819119f2035c08a8377145205d40e281cd1a7e1d2405b858d006e35e411380950b3a07a474f85e881131f1c02784790942061c0d58cf901d6188405f8089175d05061618dd4825b050442d88ad112222ac2eb8244800f05bc100812d16a22cc458e8b851686) (q (ReplayFast.packedGroup 6 0xacc2408714823f00e412182b5187a0fc2027c18711ea0dc2003c04f000e047c0918d8902e5048e20a821303960d740f6821104e60c9421f8cbb029d047e0038def009e1054013811f056e36241ae843f0c3e0dac2f6411f9bde009c10982b3039606f4396873101ae023e252810701e5001e00382bb011e371c0ff8149022b028c091408f800e0adc302802680c7009c252810708da03cc1b5872303ee0092003c175007207dc027808f03d6093c6e381ff02ea00e403a82b301ae03ec20a80270e0a001c45c817f00c6045431a83250d5a0bdc10086bb023e076a003c04f011e07ac12782b301ae371c0ff81750e0a009c1e7803900ea105445c817f0c6a09842c682ed0ba207fc07d8415004e05fc08a8465064a0c5c25a813f000e028c2a488de84c305d420a85ed1a7e014c45b424f8f7205d20f5c415094a35d439a814f03d607fc0a4408f809e1054013808f01ae093c159826100b601e412e890301a109862f1873f0e62031c1e781a30a7610fc230817e849f334415a829904c21b8c02d8057049e0342130c2b504de009a09eccbb08d9023e01385e3009e129408380f309ee0a7a027c415004e002c1308263057633e46c481bd087e023c02781fc811f335c3568324809f0aec6f782b70c3e0dac14d81bd0fd233e40278ca103be1c2c2f6823d1a75013e15b829b0b9a172467c842b0016180c60c823d027a013c1928329011e169a027c04f0c3d098e13082630566084a131c0df1bde002c01382b5050a06f40fe426184c2096615d8557056e0a6c15d81f704b20adc013842b095a1cec228426184c20a5c138826301a109c613082b30532172406f8027100e09bc138832d0e2a05d2138c0df085611b422587150a8509be1b584ac84c30ad42ab826084c7016c03c890284c30ad406f802703ee0a1412cc543187e0fc211bc4a5102508b665d84688457178c39f853e842f08dc1ad41a1834207a6252814e83cb158c2a88af8834310ac355419b889635d20c3c09301020a2a0bfcbe113b6053e058839f07260e645bf4149916e22c42a388b482471d8c46f411389fe031a088c1c509ee031a079c41506ba0442063ca990fca009205ac4ff02b5018e031840b082222f2031c8c9081a22ea027c5c90c060dac590889a804f018c05a804f004e031c0b1811d1a2d031e0ca8630816b013c01380e101b6334c0268caf1a2e012403f807d05120c940af80890396040c013804f009201e4220802300fe01f404481c71b6a072c112802d00c60c6c21f813709ce05fc1bb81e881133504668831a809f013c031c1a10939013e01380c70112013c1a882f10925013e05a804f00c502d606380270112033c1ad832f065a0cc405a802d087e03cc5f0404f818e009c04480cf016a00b41ad832f065a0cc43108153097610fc26e804f194d03ce0488d31194e12d425840cf829e039c24a4089818e009c05a80cf03ca337c49481130a22072c1ab8d85003a09dc079872901121884235408986420b2c487808881e7009c06380cf03ca044c05a847904ee072c3d480f28227031c01380cf03ca02d423c8d411aba09dc02980f3882a03ca067c35d19d61af407383a5089d031e06781130cd6144c27b80c68227033c0138453016a11e43db81f70926044c0108a77039600f405887a901e703cc41841138a2e1c3427e84fb0c9d03ce51e89c1006e03ca067c02708a6033c5148111816210fa067c02708a628a406789e1087d040e3ff8172819f105466483f707c601a420e40b581c2048a058c2e9071e0e5c5c8403794ca28942078a4a804f009c00580370092013403c84310946113c06f80b100460a642fe40b1804e002c01b8049009a0a2405880790862128c22780df091e11340408325081200b405a85c10f2a0cb41a98d63087e0f2c081819b081a10445414037822200dc01381f5019e044c3888d41056a334415d8d5d042637bc14c873b0c3e10fc53a844b05020a241a7814917c1044e0678111004e072c0de81131bde33ac0dd8cf68227044401380cf037a0504089821103ea00dc00584310b8214140c381fd0c92081414b86db1a9d08166e88582830f14140108cf7052a09842b382c9064a335c3bc414180ba0cbc2e0411382220a241408203037a072c0678027022637bc2e08021065a0d3c0a08187052e17a42b341878222009c01b81131bde06f42e085051ba6160a0a4c417030d05066848149056e112c1c8411382220a0410181bd006e081401340cf822207d401b80271a7e033c6a082b50426083c6f785cf053210fc14082890b8207bc0898cc9076a0ebc20c85ec819f044401b8027001606f4067814103fa085c02e8431164507f610881ed0a1e07f210bc211042e007402b8079010e0dcc1f18419044f17b43c6421799ee037c21885c106ee0cfc2df857c828304440678211037a00dc69f81f5004e002c3f086491bde10c42e0811319920ebc20a8312822713fc19f86dd0a6616fc14b8bed0b09033e01b80cf004e04440de805d0b820ed469f8cc9075e0a2420c8312819f04441408203037a07d401b8027040a37bc21885c10a0a0cfc0a08113019e29d20a0c505067e353c2c18141052e29d2102ccf70f46037c74f8dd3078d07d60e384ee83b72e545a28b3516ce098c0ed41139992044a088c02702220ad414c85cd0b92173c6688711006e) (ReplayFast.packedGroup 6 0x9c07389cd19ce075c0a080cf0e7602ac44d818102862eb41088039131205ca01ccca1040a09d42c2401983ee00e40318007004e00646d5806b057a03ac0d081aa80d7001c15b80db004e11043f28172803300e40fb80630566001c013849f0031018e003802701ce27344ba81d7056e033c1ac832f05020a2414d824d0d9e1b1a01cc007056a009c0fb8ce7113a00662e485cf087e041c25286810f921cec058400b875e2e72003c00b1a8200640e681c1000e35ac01385e7052a33dc01c82f10e5a1bac14a88e90bce1adc08f823680831bc408940398016350400c8d6b0382001c01385e7052a33dc2158751037633a428186ea8033009c0058d4100321e2c00c800b004e179c14a8d41000e19ac0de80391a6e010467485e71a6e1d545ed80fc8083009c2f382950cd634dc67b80fd05e236940bc823680730064005866b1a8206f4013829519ee001c3a880df00722f6c284834f01f900e617883768033002c14a8d41000e009c00c82f10221006614a8d410ffe1a8473c400b8032002c00382f1007236940278041056e173439d82450fd203f2027cda507ee32cc3a94041808236941ee832d0d460dc40e680810ce901066d282f1004e0ad414c873b01e21b8c1b3875307b900e600382f10032009c1b58727004e006401c8041009e0acc0888174809f009c1b5834a8083084c15981bd018e14ac10840398032002c00387c900d600e415d82b700de0a6c39d83df066a0fc421f814f00f6129201cc007001600643e4806b00723694020804f00de018c1ef406b80ae017412e80d107be1b543514063865a1a8c1b881cd030d013e6d28027056a0a6439d80f10dc60d9c36c83dc8083369414082831d2a01040e586a307be02442ba40398032002c00380270bc60db41b586d9009e0d2c03782b30072073469b83e480730acc037836d0db2178c01c8719039e0af439f873107be18d42198c37016e0482027c019004e178c00586c3087e013c15a8d37037a02e40a7404f804e16d400c403985660f3c0e885d101ae12942b54019801600e40278019000e018c15b4019801600e400c804f00d6371c00381230e5e073406b84a503562f8439980eb0c4203ba091c04f02e903ae0c386d880d7002c01c804f000e0ad4031c29b0e5e05d2027c00b007200640a88041809e084a01cc01d00f2021c12e80d10daa10741ad83128033009c2f1800b003200e403182b7008206a410c4063895a006601385e30016001c36185d3087e00640e381bd00820adc2e785cd0536187c34082311a12380c0ef8063126a05e410240638bda16340cc8db90ce901062f182b30e5a1cc406b868080331b0c01385d30bc60aec15a85cf0b9a0a6c14c813d0d02125c23887af196e0064140828314ea0c4c701819909310066105832503be03aa005c007004e006402082f100c63694005806b056e1cec60c406b804e018c6d280df0e5e01ac1b887a71a9202040e0867480d70d3c47a836707ba0f8c035841c80170bc4005802719a20ad439d861f06ce0f7439986d903f5018e1b585030c3e056a020c019000e009c215800b1bde123c3b88467183a037c02080630e960acc162406380160ad414c804f03f901061b580628033001c00c80410b5a0064003804101be1cbc00c817481df07fc4004039895a0ad200cc0070016009c6f7848f0ee2307406f80190072072c0de861503fa0a041448313012232e431b889b0b8a2b3201ccdef091e1dc4013842b00160ad407785cd0532187c21f833f03fa1e0c2f640198016001c6f7848f0ee2307406f802708561b0c2e9873100c6140c21f82b3067e0ebc1d3845b003200e436c85ec8073077c2f180390e6607ea01cc039113603ae0c1831a8073056419240198bc637bc215820b04560a042664007804e001c6a0803900321e2c0138415000e350467b803901d60a542f382c5023e1c1c06b81a30dba0094230817f0f19047e14a84cf053d03ae14a85e7058a10ac06f8ccb0f4e1b7473c4019852a009c2f382c519ee35040de87ff0f4e27e400c80df086e02e473a4039800e047c01c8d410f16009a01cc027000e179c14a8cf71a821054474803900161c1c06b8d4b0346089c012403981d60a5420a87510a0600e43c6411f800e19ac08140eb81d6006411b40b9894a18d419c86e2809f0a0404740398bda066c5f040078072001c140804f02a2023e15a820f053207ba027c0391bde1054013804f06d6018c04781cb037a0d7421f86e303d1023e6f7834a80c7140c0ad829b05321532027c039082a013c361835d0625013e01c8def000e009c281815b0536013c59281dc809f00e46f780270a06056c2f1837d082a0aec225853d062500e6003803900c602e415d8cf9056e1b942e6829b023e1cec2898cf90dca0adc15d8027011e013c30f836702360644143411f9ba606d413482790a8607340c385130b1a2e74135811f025a1dec16e40b9800e018c01c8415004e093c1598123027e035c05c8243009e1c1431a817f103d02e601381c10f4e00741628367050e119c05c413f81d6023c3918021030e0dc2091c269103e047e20a816f0229018e01c8007004e178c08f82b70b9e0a6c14c807b00c5047e003802702ea13dc08f82b3038a073412180c6823f05d401c8027056a14f413783568073096400380df02ea00e41218705023e)))) (q (q (ReplayFast.packedGroup 6 0x130c0504205929206dc4784201838600920fec34f067e0dac4ce41fb8cfa0bfa0fcc2830bb502862798587192e028433c865b0b5622fa083cb9d020e37420fbc5d9061a1a920fac64717ee1a6c1cc85b283d70c2c2ec85ff0c7a0ac414682fd064a085435f41e9873a0e0c5ba41e587f616a2014c0110051078653b841f03b9044e269811283bf24a40eb41dd977200920ccc96d0331076e2ec89a483af13f40e1851883a3179c15041c1842a183a06bc1c901ae35c458281c114d1073e2f884ec839b2bcc3068af4835301b471640f38b362bac5658ac7125603cc509419991c606a44d240298052066453441cb960626840e38afc837b06f44cc4199805206620e3c4f50dcd071613283f283332c142b1802911c606640e284f7158a078442b8405038e0c643d841c783c213dc2f282a110ae0dfc46941c5805207062a48afc833306640148af4837b213c1728af48377109c36241ab924a034c43241a985c221620d1c2650f41023e047841481d303a4380408d811a2aba088c427022106860d088ed060e25620d0c30b060a241a0ccc02911e60662035c41506ba1274035419b99921bb41f1419980522c120c9ca9106922aba035c06b145231ec01bc03715c21d74532419195ca132454841878d16264a0bfc8e105c6268a0bdc21f153905e635183dc82ef092c1f1416f80da2b746d741638b3e1bda0acc3af0049054602c80271b25053e09980d502b905261d583fb07b903f607e883a828f173453e85070a0a1b5a0a1c8030cf904fe09f86d682831564117413f84521a1209ec2231ab2220c6db867c826304c4186830b10cd04c6437830f11dd04b6003896e824738742ae82e71c3d00e600e8038823f0d541334119839a19ba026c50500990456217867e8227164431341118be23512087c0070d6104261e28568820f024c45141038472139207ec22302ee0c043e284010f4903ce27a875e80ff045c03f40f18f1e0a0c2ed81950dd233d2077c251063e1a12075c651004a112c17940e1868214f206fc5190d72221201ec1311a5200f41778287043a094206dc2230a15035e6ae805281a3088428540cf87422e7205bc0b713ad02ee2e5857c816f02dc4ee40b99b1e1aca05bc47513d5028e051891f0b22250a059ce130b12388a058c4870e7101ae035823e8157175435440a38b32164c54740978be22b42048cda509c215f200cc0191286163c49b404f8a0e013a047ce5907c5013e1bb804f00b60dd2046c4c715c902266368c71070a2dea027c5a106ee15dc042804e80ff315c08c816280f721244218a2c80df0e1c04b853480d701ac0378aa680e337ec43e406f86860d1c542406b868a0d1c5384037991a00da033cc6f16f20e14635406583260cfa027c50506ea333c2d4404d875e160a025c3f5096d00f61db8bac804304bc0104039826207e436740278646057a010c317175d00662c9859715e1001e00380270032350414a85e700ca0b4200cc0070072006402686a7032a03840b14019800e009c6f78441004222740a38065003100866f784410042001c0138d170c62012403f807d05120c94044831b02be071c00a85d3026e019c1bb80ba8073001c0138039007a0134027848b0096071403c808d0dc60a5c01087e500c7207c05181e50229013e2f08006807b001c0138def1a0a072c6c483cf0b92173414c87d3007a045c184846c807b0a7c1a98518807300e40ba8007004e37bc0e38d5b050634f43f485c90b9a0a6466987d3064a08345e98257148a1ab428786431a2e12f41b58117058d00e60ba8007007201940fb8027007a0adc00c861e807b009c01e85e302e500f6003803903ee009c0de872d056600f408b86e3058a11b201ec0070072009c1048cd3064a012403f807d0636174c0b94039800e334415d8cd3016607dc15a80070576187c14c85c90b9e334c668802700720834192850f04e60c6c1b58412807307dc15a80070c3e009c329801988ae05ca003c0191a82009c2f380070ede33fc14a8039039a34dc0278079010e10740d0803c809f006414a8027000e350401c81cd048223a40b94039800e006467b80db004e350401c801111b900f63c487850aa61df201cc019052a009c2f38d4100e2040c00cc007004e006401c8709039a1edc36a83cf113a0ad41a5832d0b921a0201cc01903ea05d200cc01903ee001c24980210e1200e467d82971a0a00f201cc1f7000e006424980210046009c1e787090072063c0ca84a504b60c8c01e81cb1a0a3624105810f0b921bec1be81530ade100c72f8654807b12940d5803d0e5e05fa01cc1f7000e00642498021004e0f3c01c832503f6013c0b1817b02ba0c6c535807f0e2601ca027c0230e12038408384a504b6188428781090cbe200201cc1f7000e00642498021004e0f3c397803901c2227412681628073008401e80070e12009c252825b02fe06ac14081cb011d006600c81f7000e00e46d582b701ce013c252806302a61212031c027000e0adc06d82b51b560c9418a862100c61cc42d181ed01dd018e21a847d02e9013e0038039056e039c6d58019004e129421f804f03f638d469583f70459013e10b814e8073001c34682990b92173c0fb8007004e00e408384a50d0210fc079873b03420fdc027841d1c6a0dac057881680730a6414b829b0b9a172400c81f7000e) (q (ReplayFast.packedGroup 6 0xb640038818811b001c046403595a600d202bc05702a1026e268809a812f130c04b40a58982350a04fc59d0ded026e2cc83d2812f162c45f404f89fe013a046c17f11bd02262ec830b0b261ad201ac03501b501fe27980aa80f713ec28c4077800e0662037c251043e0092033cbe504a5015601f805385ae0b7c00389a480a300a40fc404b8b3e0b4a023c02902820f4201fc007005200fc7278950807f00fc01482e513fd00fe0148824807706d4070403589f20fb40e18ddd07720092018c21b062a0c02017c81b09b900ae25383c2801b00a4003808d030e0b640064019821a12cc466400d93b2131c4f640038056000c0368119177229dc00680190e0634b436b832102dd00ae02e8079010e006a00cca7703ba00646d780bf0f99006600c83230df9006600681a9008e063c0cb8a7703ba2ee408c8003048e0064049826d03fe006c1e18759026a012c0e8812311c5006e20e88cc80332ec419086d6800701b427c8ad304be320c006800316be0c8c0cb818f0dfa087404a83ab0e3607946bc400395a613e40368a77190600345af8323032e063c37e800302c601444c5400d832a0782004c215019e12ba001c6f10b3d00060ca812d0c4600042ee8003001200341c5838316a50036619839d16a100260ca812d0c4600042ee8003186a003414182090da60022006c2810512188c0068283080e256c24c8d3b0de2111400d84dd0bc600644678003800600d200cc283001a04b44ad8195051200ec20382811a76111400d86230302009c03983dd0682057406586950932063400084d3000e080c1038ca11aba048423980190282157c1af4019945600640828097005600c427586830cc6111c4bf802f124900c64c88933005f0aac0f5402b8c021ce4551401b907a1234650819e80030a040068001040e000c2ee801b080e256c46787b10bc6171c41e84dc803704b4311800100060824141802f00de006c62b8ad918020d7200dc02f000204b431180030da600ac00d85dd041205cc28a84d7026a15ac26e402f8506000400186d30bba0824004c07f00120a04141800d025a000c369802b000e188c00d807f026a04cc13c83dd10ea0d041f484dd19e628ac0298aeb020a166c58281a101e615240fa8aaa8037177410481950036045c0ae401b832a047403780d501c6006c6678333001214541ae402b851206542ee820905061ec40c0802702ba01cc06a800989ae05ca001c20905020a24311800d050600fa000c31f025a188c07d814503e200ac1f38407001200c404f802f02d6062c303862d0c520004001861700ee099407a839d181d00be00480310056101c2018195025a188c00680fb028a022401780670236038c24e845500f605a45fe838517f500be1cd838918d10026015840708060f9c0ca8281025a188c006828301f6051408d81210066038c24e845500122e545c68b7701fe0154132815701361e82004c033014a00bc0b48d110c5a18a430b80f701f2002403b80bd0582022205ec26503d100be5998b3b165a01540d1402b832a0a04144812d0c46003407d8145050607c40c68445010605940c08035024200cc24e8455005600bc03d80ff014a344431480bd1666071459640bd8c5a185c07c80bd05822cfa07fcb77166a2d140b8812916da0bb40d9407b83e2181c04f8003031618b4314861701fe0e745fe81c5181500be044802f0c0e027c001818b0c5a01ec30b838501ea302203dcc0f017a30ba017cb95167600bc5a4402b832a0a04144844502420634096849d08be119422a8623001a0a0c0c0802700e60f740ae80d5010600d40b280fb028a07c44ad8d271a76147439f832903620bb436b832706a2043c015807b07162cd40948b44805704ac303839d0056310a095cb4302522cc203dc3eb1a2234541b2403f88060654222818d01060604013815d00e6035426b81788077117402b8618806b00340ca82830512100c3d881810242009c6668d4c801b065402e83ff0f62003401f81210302009c6d0828305121bbc01a8dcd0bd900d602e83ff0f62060414181950512009c377815d01aa05b421f400d832a01741ff87b10302060c0ae80d50196009c6d0828305121bbc0398007031a28ac0b283a101f605140f88029001a04ac10481170a3600ec03d8c6f18a630346168035188901ee406807b09121c940db841a80770834102803b00f612240db8724840b12ac1078411040a26e2107c9fb028227ba106c41b101a31040eac38f025904ae0ca805d07fe1ec40908283028a0e840b28183030206340038a2b0512009c03986ef1b42057406580d500520034107812b02db1c14289412b800e07544c7849c801b0f1407d8007164a081c26b812108e600345ad8b2b167a2d2c017c0bd1a210036269800d16ee2cd45848b7f058214344a689ef095623ec2b282ab0b261a62006c4d3001a34445a68b4f16522c1c160850d129a27bc2558565055616bc300400d8c5a192c30b802f167e2c9c5a080f5001a3702017c62b0c3a18b432584d3017a2cbc017838f1b821434006820c817b18ac30e862d0c2e02f40b6812b08aa084e25384dc841b0d34248812a835706ac47640f1832e0252038cd710f1e38b414181c901e201c2096c029025a25a4534420b830612f2005c4f90446002c2fb813c81b713e400b82230dc2036c1e487ac8143) (ReplayFast.packedGroup 6 0x13cc055874f01e5062e3a7816c82df05bc647818a842f109c0b2420f84f605e2096c12b089d0236024812d011908360b184d502c9082625f84c3030d028621280a0825b15440964207872604b2102c47b0259080e243812c83fb129c21e41f9894e138a0fbc4a7077d07d625383c083e712dc3dd41f189721eea0f7c4bb0f7507b61d487ba83d70ec43dd41e9876e1eea09cc1390f7507961dc87ba83c30eb43dd41dd89b21eea0edc4db0f7504ee09d87ba826f04dc3dd41d388721eea0e8c43b0f75073e21987ba808f1bc4023406584e6019201acad30069012e378804a80cf0d4c03341cb885e07f20e2c4bf039d03f653d80fc827b29f409e400b95a6002a0e0c411025906f60968555190607320abc54f08990116096817d008901462ec8051161502c63708341016204b207dc16309960552070c291051e055a02ac05502fd02660a4812d068a1b043dd842d026e0382037c09904fa01ba053c0fb014d02de07d80b681c703ec071405181f6014206ac0fb01a9036e07d80da835703ec0d541b381f62bf20d8c0fb03b506be07d81ca832703ec0c9419181f60642035c0fb00d500de07d8036814703ec05141ad81f621fa0d4c0fb122d069e07d859a834703ec3ea41a181f626820cfc0fb0475066e07d8632816703ec059419981f61e620cbc0fb0df1063607d87e6831703ec55e418781f62a020c1c0fb1111060607d897e82ff03ec471417b81f624920bcc0fb126505c607d872082df03ec570416d81f62c120b5c0fb152105a607d8a2082cb03ec560416381f62b920adc0fb13fd056607d8aae82af03ec4d6415581f6223a0a9c0fb124d054607d8a8a829303ec581414381f6251a01dc5d90d3e199431c8739007638da073c0fb15ea039c39c414186ce0e9c566407b86a201ea09ac7ab0f7504ae21687ba82471da43dd40fb805203ea090cd910f7504761a780ea823712d43dd41199bda1eea087c06d0f7603dc09b80310c5e1f3404a832107520be203bc3a500ed029e47b85ef001a000c4478b050b0e35ec4d281f70d22038c053410b86f604b2082c19b07ee15ca07dc007025a157c49740f7831e16da07ac40d025903ce0a085ea81cf0d1c09640e39ae21e3c0e08afc808f011c27f888281c31a4c4ce40dd8546150201ac00b006903460698660819f0d0c09640bd819e303a05ac01d007d029e02a88e28123020c04384e480ef114454d80ea80e30d4c03d4067885e2f5a004c4c50c8219cc09380091aa501960f78c91035a379202ac00700a9015e3e7838c80ab00a402a82d505c627fa02ac1f10bbd014e19a833d0a7d00fe01f80bd10b101464bb886d00c223b2027c3ab029215f201ac0350e5501262a4812c808f088c0a1403d81e60f7200ec05301f600fa00dc05b00ba0214043814a8027006c009816100da33cc014801d000e33cc01cc04700aa216200ec07100ed004e024802900720074073842b089a014406e804f0216178c02b8b47002600f2024c05119e6006c21580490072113406e804f012211b42e48065087e2f8403b8105082a03dc37e4065805200e400e842b089a0144085854f0386357202bc0290856178c05a80d1054d01462158039089a33cc00d804900a204541a9832d03e50146215801b01ba00a401c801d021600942268057031e1f34028405780360374014801d0216009402b83bd0eb601b414380fe80af10ac06e8029007200740858025089a019465a83fd00ad0196215801b01ba00a401c801d02160094317844d198e32e402bc8cd00a32ee435e401d885600e422680dd003618bc053801d0a8a03e418b883714f90076215844d19e6012400e8353065a11b42e481fb08d20fe41c8403980ae112c06e801b00a200e43e6880b00cd014602783ed0446220c02e8143060100e602b80dd0036014401c87ed01f100e602b844b003610ac06e803900ca23e40b94065803a178c39f836b00c900e63178031007101460738cf30282014202bc44b003618bc033841500ae33cc215804901ce0374014810b01c617342e28705087e17b43b580f50e960382071c0290216112c28980e3087d042e30d86e481c7112c00d862f00ce1054679842b0092039c06e80290bda119c3b580250e9606bc070ce5500ed015e00d862f089633cc02480e701ba00a4027805700ce1054289843f01c2042c2f6846708c61dac3a680e30049042e014842b0bc6056c15381a71149019e036808f0fc5012666980490152057a00dc01b02a6055c6798029020a019c192401b8856114400d8333065a0d4c3808007089e00a40b98cf31d26226c0c0815b0efe04dc6908e02803710ac2288cf30052006c07083590216072403b410b84ae09440aa86e881c333cc082401b9b5e0c8c6d7842b089e32f403680e100b203fc0128135018a001c6d1800300da03fc0e986fd032e03dc1198e470126006a07bc029043a02d40f640e180b204cc070806d1b5e042c19180fe81c3038400b810e81c304cc02c842b01ee0094100821f01c20c7c128410f885603da068cccb0a0e0342082c28300ed03fe697825681c7141c11080e281f300942fb8db081ef0d6422840f5858a06bc36e850881e701740ac40e38afe19c42c140e182f6005206dc0b31516000c57540d586222b0205fc427017d033e5f88525180902fe23f866c80a3066402881bc817b))) (q (ReplayFast.packedGroup 6 0x58a031c5930285010e27c81d703860884021405d86a205dc03d4017802e07bc0e8802480b303ec35a86870196016407d86b50cba032c095812d08a211cc1a080370e3a0f340a683a10306044c08d4059881e03340e2805c806b13e401a805907d9016e66483dd020a1052009c01302a900b6668898300b600a41118251050600b202dc05b1305017e0b2815900a636b202dc5d90026055418680fb00b6062c5e381cc80bb04ac714405b82da05242c381b3000a152c10a891d02fd01660f285f680430004010816c80af176434f8639056206d40584021805203ec02c80190bb20aa409881430b261a7c31c805702b60a3c15881b5036e07345e3802080b3015c00c814302c617bc0a485b90bea17c4154813101f600c40ac8155108a070422184f10cce134c32d812302d6033c04d4057803200c4154805381e60562027c28f02b5012e0a4819b00fd00c6018804783160732021c25507b2160a020c30d02a900f60db8142806300c424d80b48063360c05a803101b210a41a9803d0022080201ec031085203942158cf30c2203641a9803d118e1dd4031403d837e07240ce823d199e01d40b8805900f22b4c0cc8197031a10640f7814900c203d41d18bbe8063007401f849b0ad61452011c1a7035d007e00f82a319ba06942ad8042800b06cc0028148802b083c0c3400180020052002c1a7038d0006000817d002600e2000c023039a165c0188019061600f40028001041a049404e8159008a05b201cc01d007100f6014815b003200c400982d700d600e63da803e8063001c01c8cf3002900b610d815a804f08144b14015802a0002011c013028500560998125003200340098015000a17c40168219028605b40ac80890616109433d809d095e08341d083770b0608a417d80c7004301240d94019800e260a002c137004500067358013002a03740168001010200143a2809f0042009c05a814f01920ddc00c8140804f004c00a809f005a17a40298377004a1b24198804e8043027c009802d0b9a17dc027801986a205ca002c195016900067358013002a009c06e8023005a051400c815f02ba032c00083a11b42008403e8069015a02a40fc820901460eec19a832f021611cc01882ff060615e4002820d0922040401f87b519f628ac0cf817b03020c2c362400585da115402081b300ca007401b80bd0252059c5a28c1f000a306a018c013005a0054013801902be00046d080210152008c03483bb065e0cd4085847300fa07e41d0815d01962fd41068491020200fc3da815880430374377807303f60a9401e4001802600b400a8027003205740af8023006207e403e8021062e08e40398147027e0a943bc81cb01da015c00083248063004c00a8027005a00640ae815f01ba008c01880af015a02a4023804b074a1cb406181fd06620cdc24e810a8097004c00a802702960bd4016804b00a7053c05a404b8d920ddc3bc857d0a5e07fc108817e808f004c0168015004e00640af8031015a0c92018c013005a00540138019012a19f40c2402d80360052011c02300ba01e40418085010e1114073402380260054013802303d2039c0f784070175009e1b083030602173432640238026005400b80dd0032057c0ae86d70bee0094181813503a2053c105822503de00fc054857b018211943104019831e03c200bc1d303ca07ba009c013004e00640088017006218bc011802d025601aa016c0310c5e07bc0f9810d07fe057c33e82490601008e0e7802303e5004e013801902d604240b6819102c6005c0e685d50be200b40a484f3074639ac0ad800713060a3c023801302b2064c212808b012e19643448665055e20e2023c20d02ca0354088402d804e016c11180470601009e02d812f004e088c401804a804f04dc092801902d605b40b18017039a0524013801300a5009e0b581590326028200cc1630022017c0b6810f0032049401380131bce07040b2802d12c5009e0538148803301b400387cd02c200c43178027032a0c8400c85bd01fe0bfc04782a5023a03b202fc22300da1bf418f80fc80b7005c0b940538132059200bc017026e07c4018862f0046024402983ff03de074c0e880f880a707c409b80310c5e008c048809503f619f407b85cf0b9a0a941518301049607bc11e85188047076c0ee8444802f000c01b8003002e052406d80230426004c00b800309a605240b58159019e02946ab80968047005c0a4800300be004c03b802900b635c420a8037041a05ac1d18c8503ee07d403880930046079c0294071880207da02dc05f0366016c3c7808c80b706cc02d808d03920a0c038407780be172453e85c700262ee40ab80770896267202fc003002e017c2e28513006e10540a4834119be24a407585e3034e168411e8c8701b70e8c0b5405f8006077c001805f0366036c14e8d851021036e001805f036635c400b80db006e10546b8814902d605641d180cf18f2037c0f181f681b7352c4ed84ac80bf023400b851d034e052427a80030412036c3c78e2d042a017c01b85710d2e05ac32e87bc821303d40b640eb82d60e8c04b86570ce605bc0b1815907de059206fc3a3021231e40fb840100a501c6128821f01be01c407541f1826e039c09a81f300ba0cec07c40e7826e07c201dc03b01cd086e16a817e8433050c2c9816c81e7260c06981548157) (q (ReplayFast.packedGroup 5 0x363406c84a2803705242ec8003039a02cc279869f03b21b1200cc00305e217dc018802b020600b408c8139027601bc1008174802313fc111813d009a17da005c007130600040208011000a002427f83ed0742000c00080071306176407d803102da00740b28019000a004400d816d006a002a00ec59102d500460038005130600a40a4819b02a20044009c007000a004c4c140118bb2000407d86af0ce6000c018816502c605b40b5804f0022083437a4011800203ec2ec85ff0c7a000c02c801c800b000407d8007000600c409880110b8e00840518023005e05240cd86b50cba05940b1816d02d6050c0aa869d00c20e841d181ef00b20494002402f804200dc01180210002011c03a841502d605b469f834102c600960a1815500c22c343e84015802a060a011c0070361008600180110b8a06f40b64011808e002402a800309ee00840df8c3f00220e942fb85d080432f1c0044019841a06ea009c30d00250036018812b03d600bc0f587c2801306cc024816c800b0c3c5e64003803200140b48003061a004c0044003801a03ec2ec8003004617fc31e8029009e002400682a900a6007615881b5005900260118009001a03ec2ec82a9000604c40bc80211b2e0072011c009028605642dd85b90bf2003407d82a902c6014c01681b5056218ec33482030885002601281b5036e07340048d5d0335002600681550012003407d816d011219a40ac80d31b5a058a004c2350012008a012c159001a0554011823500420c2c00680fb0bb205b4069802501121e443348639005238dc158828f016d00962dd82b10c7619a40128162804705a4002c163001a03ec2ec8003060a17cc2ff863d05220bb4154802302b2014c0a182b1036a06dc0e6805703422f1c0024025801a0aa402f402380aa011c2f985d9001a03ec001830502da1a9434882910552038c0a4815901e6015a00ec00d055205ec0d58dad02a50036006801782da015406b800a801b015400b800d02b1005e032816c801b058c02385d9001a00041548449002e008c27b8003003a00fc0d686b50d0e19a410184e909a600ec0658bc70b8606fc0148513068236643ed813502ca067415388fc8047000c011401782da058c0e08159001a176400182a9000211240d680470d6a1a1c334820309d2134c6ae8d3f1d0a041c1a0823d1b3204d2005c74f039900260108164800705b4422859102d6018c2c781cd0b0e052427c81a30086000c0f58d790b06005c02e802503a2031408d85d1080e00bc2f187788007163c0e685870292018c005816902b2163c0e685870292018c0d1825f1306000c2fd842502aa002406840658382) (ReplayFast.packedGroup 4 0x300620594000800300620014106802902c605b40ad84bf0382009c05f8125024e00fc4c68154800300040b44005800206b40148009000e000c00b8449001603ec006800502920ab44c180e1001e0d041aa80ab0399003e07d8003000a0ab40d685d90bfe18f409080cb056206d43c9803d0399003600580fb0002001c00b8449000606b401480090146105401b807500a217fc0b5816d0c7a260c070800d0682048402384a90a79003601280148017005c001803902da01140014005813e0032000c0290012001c0018031000203ec002898300160bc40088013001e006401687c3036a089465c8ce107ba07340598341009500660cd81490006176400080fb0062035400c8793039a02cc279804f042e328a00cc003006208340cd800101f606d400f8019039a02cc02582070352075434c401980060bc401883550172047c02d84a300ce1d0a007c00300120004002800b05e20044009819b000e260c11a80fb05da00c41d08cc900320c9c217811501d21c040f08117041a00cc0c481490bb20734059801b0d5e1b140dc868f001d00661d0800300120004002800b05e20044009819b0292001c4c180fb006200640f6820d003a1e4c0e68e1b042a03ba00ec003000203ec01881b5003e333c1d2801b17a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21324 : (runProg 6 (evenMask 217) (s21324,get4 s21324 0) p21324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h66 h75 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s21324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4767 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z5525 u100 100) u112 112),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u71 Z2019 71),(R Z7262 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3321⟩,⟨⟨(R u71 Z322 71),(R Z5014 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1213 96),(R (R Z5736 u112 112) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2250,Z7827,Z2250,Z2250⟩,Z3758⟩,⟨⟨(R u28 Z552 28),(R (R Z5221 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5870 u63 63) u120 120) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2547 121),Z4128⟩,⟨⟨(R u71 Z746 71),(R (R Z5381 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z6859,Z1823,Z1823⟩,(R (R Z2769 u118 118) u125 125),(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R (R (R Z5586 u63 63) u124 124) u127 127),Z1056,Z1056⟩,⟨Z2083,Z7349,Z2083,Z2083⟩,Z3446⟩,⟨⟨(R u7 Z340 7),(R Z5099 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5770 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2292 u100 100) u124 124),Z3835⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R Z5267 u63 63) u127 127),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z6731 u75 75),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u52 Z2620 52),(R Z4248 u124 124)⟩,⟨⟨(R u1 Z823 1),(R (R Z5415 u120 120) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,(R (R Z2872 u120 120) u127 127),Z4568⟩⟩,⟨⟨⟨Z162,(R Z4874 u124 124),Z162,Z162⟩,⟨Z1088,(R (R Z5685 u100 100) u124 124),Z1088,Z1088⟩,⟨Z2157,Z7542,Z2157,Z2157⟩,Z3589⟩,⟨⟨(R u65 Z421 65),(R Z5154 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1347 28),(R (R (R Z5816 u63 63) u124 124) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u62 Z2354 62),Z3980⟩,⟨⟨Z649,(R (R Z5309 u63 63) u127 127),Z649,Z649⟩,⟨Z1712,Z6771,Z1712,Z1712⟩,(R u52 Z2667 52),Z4314⟩,⟨⟨Z895,(R (R Z5452 u100 100) u124 124),Z895,Z895⟩,⟨Z1922,Z7024,Z1922,Z1922⟩,(R u57 Z2947 57),(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z4925 u100 100),Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R Z5703 u100 100) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,Z7719,Z2217,Z2217⟩,Z3707⟩,⟨⟨Z478,(R (R (R Z5191 u63 63) u120 120) u127 127),Z478,Z478⟩,⟨(R u28 Z1408 28),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R (R Z2450 u112 112) u127 127),(R Z4040 u120 120)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5354 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1787,Z6809,Z1787,Z1787⟩,(R u52 Z2684 52),(R Z4376 u100 100)⟩,⟨⟨Z952,(R Z5481 u112 112),Z952,Z952⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7173 u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3034 57),(R Z4716 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4783 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1008,(R (R Z5530 u100 100) u124 124),Z1008,Z1008⟩,⟨Z2030,(R Z7277 u75 75),Z2030,Z2030⟩,Z3355⟩,⟨⟨(R u71 Z327 71),(R (R Z5040 u112 112) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1225 96),(R Z5747 u120 120),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2254,Z7843,Z2254,Z2254⟩,Z3763⟩,⟨⟨(R u28 Z560 28),(R (R Z5234 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1510 62),Z6011,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2556,Z4148⟩,⟨⟨Z771,(R (R Z5389 u63 63) u127 127),Z771,Z771⟩,⟨Z1827,Z6866,Z1827,Z1827⟩,(R u62 Z2777 62),(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4840 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R Z5663 u100 100),Z1067,Z1067⟩,⟨(R u57 Z2102 57),Z7379,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3469⟩,⟨⟨(R u71 Z361 71),(R Z5113 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5780 u120 120),Z1288,Z1288⟩,Z2310,Z3861⟩,⟨⟨Z620,(R (R Z5284 u63 63) u127 127),Z620,Z620⟩,⟨(R u1 Z1663 1),(R Z6749 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2652,Z4260⟩,⟨⟨(R u65 Z847 65),Z5425,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z6928,Z1899,Z1899⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R (R Z4888 u63 63) u112 112) u127 127),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1105,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1105,Z1105⟩,⟨Z2171,Z7584,Z2171,Z2171⟩,Z3632⟩,⟨⟨(R Z436 u75 75),(R (R Z5175 u112 112) u120 120),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1385,(R (R Z5831 u63 63) u127 127),Z1385,Z1385⟩,(R u62 Z2362 62),Z3990⟩,⟨⟨Z654,(R Z5315 u100 100),Z654,Z654⟩,⟨Z1729,Z6778,Z1729,Z1729⟩,(R u52 Z2672 52),Z4332⟩,⟨⟨Z903,Z5460,Z903,Z903⟩,⟨Z1928,(R Z7041 u75 75),Z1928,Z1928⟩,(R u121 Z2957 121),(R (R (R Z4670 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨Z288,(R Z4940 u100 100),Z288,Z288⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5707 u63 63) u100 100) u124 124) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u75 75),Z7777,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3713⟩,⟨⟨(R Z487 u66 66),Z5204,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5855 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,(R Z2475 u64 64),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5359 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1803,Z6814,Z1803,Z1803⟩,Z2719,Z4408⟩,⟨⟨Z966,(R (R Z5491 u112 112) u120 120),Z966,Z966⟩,⟨(R u7 Z1981 7),(R Z7198 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3069 u124 124) u127 127),(R (R (R Z4728 u63 63) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4792 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5562,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2047,(R Z7287 u75 75),Z2047,Z2047⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R Z5061 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2258,Z3801⟩,⟨⟨(R u28 Z566 28),(R Z5254 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1553,Z6245,Z1553,Z1553⟩,Z2596,(R Z4184 u124 124)⟩,⟨⟨(R u96 Z790 96),(R (R Z5401 u112 112) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1831,Z6874,Z1831,Z1831⟩,(R u62 Z2786 62),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4847 u100 100) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,(R Z5668 u100 100),Z1074,Z1074⟩,⟨(R u121 Z2119 121),Z7392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3505⟩,⟨⟨(R u71 Z365 71),(R Z5133 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1313,(R Z5798 u112 112),Z1313,Z1313⟩,Z2334,Z3874⟩,⟨⟨Z629,(R (R Z5295 u112 112) u120 120),Z629,Z629⟩,⟨(R u65 Z1694 65),(R Z6757 u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2658,Z4284⟩,⟨⟨(R u65 Z854 65),(R Z5444 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z6955,Z1905,Z1905⟩,(R u52 Z2897 52),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4895 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5694 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7614,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3645⟩,⟨⟨Z456,(R Z5180 u120 120),Z456,Z456⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R (R Z5837 u63 63) u124 124) u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,(R u62 Z2368 62),(R Z4004 u100 100)⟩,⟨⟨Z677,(R Z5325 u124 124),Z677,Z677⟩,⟨Z1744,Z6786,Z1744,Z1744⟩,(R u52 Z2676 52),(R Z4344 u112 112)⟩,⟨⟨(R Z913 u66 66),(R Z5466 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1949,Z7064,Z1949,Z1949⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4954 u100 100),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u71 Z1171 71),(R Z5715 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2241 u75 75),Z7790,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3719⟩,⟨⟨(R Z492 u66 66),(R Z5210 u100 100),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1469,(R (R Z5860 u120 120) u124 124),Z1469,Z1469⟩,Z2507,Z4064⟩,⟨⟨(R u7 Z720 7),Z5365,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1814 u100 100),Z6834,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2740,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z970,(R (R Z5498 u63 63) u127 127),Z970,Z970⟩,⟨(R u7 Z1992 7),(R Z7222 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4798 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5575 u124 124),Z1044,Z1044⟩,⟨(R (R Z2079 u100 100) u120 120),Z7316,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3427⟩,⟨⟨(R u7 Z335 7),(R Z5076 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R (R Z5760 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2262,Z3823⟩,⟨⟨Z590,(R Z5261 u112 112),Z590,Z590⟩,⟨(R u96 Z1585 96),Z6675,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2611 u118 118) u122 122),(R Z4228 u112 112)⟩,⟨⟨(R u96 Z801 96),(R (R Z5407 u63 63) u127 127),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u52 Z1835 52),Z6880,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u62 Z2792 62),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4865 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R Z5673 u100 100) u112 112),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z7483,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3566⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5137 u63 63) u100 100) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5812 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2345 u110 110) u125 125),Z3878⟩,⟨⟨Z641,Z5303,Z641,Z641⟩,⟨(R u65 Z1701 65),(R Z6761 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2662 u116 116),Z4300⟩,⟨⟨Z884,(R Z5448 u100 100),Z884,Z884⟩,⟨Z1914,Z6978,Z1914,Z1914⟩,(R u57 Z2943 57),Z4636⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4903 u63 63) u124 124) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5699 u100 100) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z7639,Z2207,Z2207⟩,Z3674⟩,⟨⟨Z470,(R Z5187 u120 120),Z470,Z470⟩,⟨(R u28 Z1398 28),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2438,Z4020⟩,⟨⟨Z689,(R Z5338 u124 124),Z689,Z689⟩,⟨(R (R Z1761 u66 66) u100 100),Z6793,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,(R u52 Z2680 52),(R Z4362 u124 124)⟩,⟨⟨Z938,(R (R Z5472 u63 63) u127 127),Z938,Z938⟩,⟨Z1957,Z7078,Z1957,Z1957⟩,(R u62 (R u57 Z2972 57) 62),(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4998 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5730 u124 124),Z1182,Z1182⟩,⟨Z2245,Z7803,Z2245,Z2245⟩,Z3738⟩,⟨⟨Z518,(R Z5215 u112 112),Z518,Z518⟩,⟨Z1487,(R (R Z5866 u120 120) u124 124),Z1487,Z1487⟩,(R u121 Z2538 121),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5372 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,Z6852,Z1819,Z1819⟩,Z2761,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u52 (R u28 Z979 28) 52),(R (R Z5505 u63 63) u127 127),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u71 Z2012 71),(R Z7244 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 Z3183 62),Z4753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R Z5526 u100 100),Z997,Z997⟩,⟨(R u71 Z2021 71),(R Z7268 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨(R u71 Z324 71),(R Z5019 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1219 96),(R (R (R Z5737 u63 63) u112 112) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2251,Z7833,Z2251,Z2251⟩,Z3759⟩,⟨⟨(R u28 Z554 28),(R Z5223 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5871 u63 63) u124 124) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2548 121),Z4132⟩,⟨⟨(R u71 Z751 71),(R Z5383 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1824 52),Z6863,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4502 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4810 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,(R (R Z5660 u100 100) u120 120),Z1058,Z1058⟩,⟨(R u57 Z2086 57),Z7367,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3449⟩,⟨⟨(R u7 Z341 7),(R (R Z5101 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z5772 u112 112) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3837⟩,⟨⟨(R Z598 u92 92),(R Z5270 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6733,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,(R u52 Z2623 52),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z6905 u75 75),Z1879,Z1879⟩,(R (R Z2873 u120 120) u127 127),Z4576⟩⟩,⟨⟨⟨Z163,(R (R Z4875 u63 63) u127 127),Z163,Z163⟩,⟨Z1098,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1098,Z1098⟩,⟨Z2159,Z7547,Z2159,Z2159⟩,Z3596⟩,⟨⟨(R u65 Z422 65),(R Z5155 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1349 28),(R (R Z5821 u112 112) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u62 Z2356 62),Z3984⟩,⟨⟨Z651,(R (R Z5310 u120 120) u124 124),Z651,Z651⟩,⟨Z1723,Z6772,Z1723,Z1723⟩,(R u52 Z2668 52),(R Z4322 u100 100)⟩,⟨⟨Z897,(R (R (R Z5453 u63 63) u100 100) u127 127),Z897,Z897⟩,⟨Z1923,Z7031,Z1923,Z1923⟩,(R u57 Z2948 57),(R Z4652 u112 112)⟩⟩,⟨⟨⟨Z269,(R Z4934 u120 120),Z269,Z269⟩,⟨(R u7 Z1148 7),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,Z7723,Z2220,Z2220⟩,Z3708⟩,⟨⟨Z479,(R (R (R Z5192 u63 63) u124 124) u127 127),Z479,Z479⟩,⟨(R u28 Z1409 28),(R (R (R (R Z5851 u63 63) u112 112) u120 120) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R (R Z2451 u112 112) u127 127),(R Z4042 u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5355 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1788,Z6811,Z1788,Z1788⟩,(R u52 Z2685 52),Z4392⟩,⟨⟨Z958,(R Z5485 u120 120),Z958,Z958⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7179 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3058 121),(R (R Z4720 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1017 u92 92),(R (R (R Z5531 u63 63) u100 100) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2041,(R Z7278 u75 75),Z2041,Z2041⟩,Z3357⟩,⟨⟨(R u71 Z328 71),(R Z5048 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1231 u120 120),(R Z5748 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2255,Z7845,Z2255,Z2255⟩,Z3778⟩,⟨⟨(R u28 Z562 28),(R Z5247 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1518 62),Z6081,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2560,Z4168⟩,⟨⟨(R Z779 u32 32),(R Z5394 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u52 Z1828 52),Z6868,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 Z2780 62),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4842 u100 100) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R (R Z5665 u100 100) u112 112),Z1070,Z1070⟩,⟨(R u121 Z2112 121),Z7380,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3470⟩,⟨⟨(R u71 Z362 71),(R Z5127 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1299 28),(R Z5781 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2316,Z3866⟩,⟨⟨Z621,(R Z5290 u124 124),Z621,Z621⟩,⟨(R u1 Z1672 1),(R Z6750 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2655,(R Z4268 u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5428 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,Z6934,Z1900,Z1900⟩,(R u52 Z2884 52),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4891 u120 120),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1108,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1108,Z1108⟩,⟨Z2177,Z7600,Z2177,Z2177⟩,Z3635⟩,⟨⟨Z440,(R (R Z5176 u112 112) u124 124),Z440,Z440⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5833 u124 124),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R u62 Z2364 62),Z3992⟩,⟨⟨Z657,(R Z5320 u112 112),Z657,Z657⟩,⟨Z1735,Z6779,Z1735,Z1735⟩,(R u52 Z2673 52),Z4334⟩,⟨⟨Z905,(R Z5461 u120 120),Z905,Z905⟩,⟨Z1937,(R Z7049 u75 75),Z1937,Z1937⟩,(R u121 Z2961 121),(R (R (R Z4672 u63 63) u112 112) u127 127)⟩⟩,⟨⟨⟨Z289,(R Z4949 u120 120),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5709,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2238 u75 75),Z7778,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3715⟩,⟨⟨(R Z488 u66 66),(R Z5205 u120 120),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5857 u120 120),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,(R Z2477 u64 64),Z4052⟩,⟨⟨(R u7 Z713 7),(R (R Z5360 u100 100) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z6817,Z1805,Z1805⟩,Z2731,(R Z4412 u120 120)⟩,⟨⟨Z967,(R (R Z5492 u112 112) u124 124),Z967,Z967⟩,⟨(R u7 Z1984 7),(R Z7199 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u52 (R u28 Z3080 28) 52),(R (R (R Z4730 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5564 u124 124),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2053,Z7295,Z2053,Z2053⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R Z5070 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5754 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2259,Z3803⟩,⟨⟨Z583,(R (R Z5255 u100 100) u120 120),Z583,Z583⟩,⟨(R u96 Z1580 96),Z6583,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨Z795,(R (R (R Z5402 u63 63) u112 112) u127 127),Z795,Z795⟩,⟨(R u52 Z1832 52),Z6875,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u62 Z2787 62),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4848 u63 63) u100 100) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,(R (R Z5669 u100 100) u120 120),Z1075,Z1075⟩,⟨(R u121 Z2121 121),Z7469,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3521⟩,⟨⟨(R u71 Z366 71),(R Z5134 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R (R Z5799 u112 112) u120 120),Z1322,Z1322⟩,Z2336,Z3875⟩,⟨⟨Z631,(R (R Z5296 u112 112) u124 124),Z631,Z631⟩,⟨(R u65 Z1695 65),(R Z6758 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2659,(R Z4288 u112 112)⟩,⟨⟨(R u65 Z856 65),(R Z5445 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z6974,Z1908,Z1908⟩,(R Z2902 u64 64),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4900 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5695 u100 100) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7623,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3649⟩,⟨⟨Z459,(R Z5181 u124 124),Z459,Z459⟩,⟨(R (R Z1392 u75 75) u92 92),(R (R Z5841 u112 112) u124 124),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2401,Z4008⟩,⟨⟨Z679,(R (R Z5326 u63 63) u127 127),Z679,Z679⟩,⟨Z1746,Z6788,Z1746,Z1746⟩,(R u52 Z2677 52),Z4348⟩,⟨⟨(R Z914 u66 66),Z5467,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1950,Z7067,Z1950,Z1950⟩,(R u62 (R u57 Z2966 57) 62),(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4963 u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u71 Z1172 71),Z5717,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z7791,Z2242,Z2242⟩,Z3733⟩,⟨⟨Z503,Z5211,Z503,Z503⟩,⟨Z1472,(R (R (R Z5861 u63 63) u120 120) u127 127),Z1472,Z1472⟩,(R u57 Z2512 57),(R Z4076 u100 100)⟩,⟨⟨(R u7 Z722 7),Z5369,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1815 u100 100),Z6835,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2741,(R Z4472 u100 100)⟩,⟨⟨(R u28 Z975 28),(R Z5500 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1993 7),(R Z7223 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4748 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4801 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R Z5581 u120 120),Z1051,Z1051⟩,⟨(R (R Z2080 u112 112) u120 120),Z7327,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3428⟩,⟨⟨(R u7 Z336 7),(R Z5085 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R Z5761 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2272,Z3827⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5264,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R Z1605 u127 127),Z6679,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4232⟩,⟨⟨(R Z806 u112 112),(R Z5409 u120 120),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1836,Z6889,Z1836,Z1836⟩,Z2826,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4866 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1081,(R Z5676 u100 100),Z1081,Z1081⟩,⟨(R u121 Z2128 121),Z7492,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3569⟩,⟨⟨(R u71 Z370 71),(R Z5141 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5813 u63 63) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2346 u110 110) u125 125),Z3879⟩,⟨⟨Z644,(R Z5304 u120 120),Z644,Z644⟩,⟨(R u65 Z1703 65),(R Z6763 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2663 u116 116),(R Z4304 u120 120)⟩,⟨⟨Z891,(R Z5449 u100 100),Z891,Z891⟩,⟨Z1919,Z6988,Z1919,Z1919⟩,(R u57 Z2944 57),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4909 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5700 u100 100) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,Z7686,Z2210,Z2210⟩,Z3675⟩,⟨⟨Z472,(R Z5188 u124 124),Z472,Z472⟩,⟨(R u28 Z1402 28),(R (R Z5847 u112 112) u120 120),(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2440,Z4028⟩,⟨⟨(R Z699 u94 94),(R (R Z5339 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6801,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u52 Z2681 52),(R Z4364 u124 124)⟩,⟨⟨Z942,(R Z5474 u112 112),Z942,Z942⟩,⟨Z1963,Z7081,Z1963,Z1963⟩,(R u57 Z3021 57),(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4999 u100 100) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u32 32),(R (R Z5731 u63 63) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2247,Z7808,Z2247,Z2247⟩,Z3739⟩,⟨⟨Z546,Z5216,Z546,Z546⟩,⟨Z1490,(R (R (R Z5867 u63 63) u120 120) u127 127),Z1490,Z1490⟩,(R u121 Z2541 121),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),(R Z5375 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,Z6855,Z1820,Z1820⟩,Z2764,(R Z4490 u100 100)⟩,⟨⟨(R u52 (R u28 Z985 28) 52),(R (R Z5506 u120 120) u124 124),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u71 Z2013 71),(R Z7258 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 Z3191 62),(R Z4756 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4772 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R Z5528 u100 100),Z999,Z999⟩,⟨(R u71 Z2022 71),(R Z7273 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨(R u71 Z325 71),(R Z5029 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1220,(R Z5741 u124 124),Z1220,Z1220⟩,⟨Z2252,Z7834,Z2252,Z2252⟩,Z3760⟩,⟨⟨(R u28 Z556 28),Z5229,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1507 62),(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u121 Z2550 121),Z4134⟩,⟨⟨(R Z754 u75 75),(R Z5387 u120 120),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1825,Z6864,Z1825,Z1825⟩,(R Z2771 u125 125),(R (R Z4504 u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4812 u63 63) u127 127),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1060,(R (R Z5661 u100 100) u124 124),Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z7373,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3456⟩,⟨⟨(R u7 Z343 7),(R Z5103 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5773 u63 63) u112 112) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3840⟩,⟨⟨Z599,(R Z5275 u124 124),Z599,Z599⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6744,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2632,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5417 u63 63) u124 124) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6920,Z1893,Z1893⟩,(R Z2874 u120 120),(R Z4582 u124 124)⟩⟩,⟨⟨⟨Z184,(R (R Z4882 u63 63) u127 127),Z184,Z184⟩,⟨Z1102,(R (R Z5687 u100 100) u112 112),Z1102,Z1102⟩,⟨Z2161,Z7557,Z2161,Z2161⟩,Z3613⟩,⟨⟨(R u65 Z430 65),(R (R Z5156 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R (R Z5822 u63 63) u112 112) u127 127),Z1358,Z1358⟩,(R u62 Z2358 62),Z3986⟩,⟨⟨Z652,(R (R (R Z5311 u63 63) u120 120) u127 127),Z652,Z652⟩,⟨Z1724,Z6774,Z1724,Z1724⟩,(R u52 Z2669 52),(R Z4324 u100 100)⟩,⟨⟨Z899,Z5454,Z899,Z899⟩,⟨Z1924,Z7033,Z1924,Z1924⟩,(R u121 Z2955 121),(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨Z270,(R Z4935 u124 124),Z270,Z270⟩,⟨(R u7 Z1149 7),(R (R (R Z5705 u100 100) u120 120) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2221,Z7727,Z2221,Z2221⟩,Z3710⟩,⟨⟨Z482,(R Z5196 u100 100),Z482,Z482⟩,⟨(R u28 Z1410 28),(R (R (R (R Z5852 u63 63) u112 112) u124 124) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2452 u112 112) u127 127),(R Z4044 u124 124)⟩,⟨⟨Z705,(R (R Z5356 u100 100) u112 112),Z705,Z705⟩,⟨Z1791,Z6812,Z1791,Z1791⟩,(R u52 Z2686 52),Z4398⟩,⟨⟨Z961,(R (R Z5487 u63 63) u127 127),Z961,Z961⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7185 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z3059 121),(R (R Z4722 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4787 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5536,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2042,(R Z7283 u75 75),Z2042,Z2042⟩,Z3373⟩,⟨⟨(R u71 Z329 71),(R Z5052 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R (R Z5749 u63 63) u127 127),Z1235,Z1235⟩,Z2256,Z3782⟩,⟨⟨(R u28 Z563 28),(R Z5248 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1519 62),Z6083,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u52 Z2576 52),Z4176⟩,⟨⟨Z785,(R (R Z5396 u63 63) u127 127),Z785,Z785⟩,⟨Z1829,Z6869,Z1829,Z1829⟩,(R u62 Z2781 62),(R (R (R Z4512 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4844 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R Z5666 u100 100),Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z7388,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471⟩,⟨⟨(R u71 Z363 71),(R Z5128 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1300 28),(R Z5784 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2318,Z3868⟩,⟨⟨Z625,(R (R Z5291 u63 63) u127 127),Z625,Z625⟩,⟨(R u65 Z1689 65),(R Z6755 u75 75),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,Z4272⟩,⟨⟨(R u65 Z851 65),(R Z5429 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z6940,Z1902,Z1902⟩,(R u52 Z2885 52),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4892 u124 124),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1114,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z1114,Z1114⟩,⟨(R (R Z2183 u110 110) u122 122),Z7601,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3642⟩,⟨⟨Z452,(R (R (R Z5177 u63 63) u112 112) u127 127),Z452,Z452⟩,⟨(R Z1389 u92 92),(R (R Z5834 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u62 Z2365 62),Z3996⟩,⟨⟨Z663,Z5321,Z663,Z663⟩,⟨Z1738,Z6784,Z1738,Z1738⟩,(R u52 Z2674 52),Z4336⟩,⟨⟨Z908,(R (R Z5463 u63 63) u127 127),Z908,Z908⟩,⟨Z1945,Z7056,Z1945,Z1945⟩,(R u121 Z2962 121),Z4676⟩⟩,⟨⟨⟨Z293,(R Z4950 u124 124),Z293,Z293⟩,⟨(R u71 Z1167 71),(R Z5710 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2239 u75 75),Z7781,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3716⟩,⟨⟨(R Z490 u66 66),(R Z5206 u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1447,(R Z5858 u124 124),Z1447,Z1447⟩,(R Z2478 u64 64),Z4056⟩,⟨⟨(R u7 Z716 7),(R (R Z5361 u100 100) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1808,Z6824,Z1808,Z1808⟩,Z2735,(R Z4414 u124 124)⟩,⟨⟨Z968,(R (R (R Z5493 u63 63) u112 112) u127 127),Z968,Z968⟩,⟨(R u7 Z1986 7),(R Z7202 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u52 (R u28 Z3091 28) 52),(R (R (R Z4732 u63 63) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4796 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5566 u112 112),Z1023,Z1023⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7303,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3422⟩,⟨⟨(R u71 Z333 71),(R Z5071 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),Z5757,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2260,Z3806⟩,⟨⟨Z585,(R (R Z5256 u100 100) u124 124),Z585,Z585⟩,⟨(R u96 Z1581 96),Z6635,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z4192⟩,⟨⟨(R u96 Z796 96),(R Z5405 u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1833,Z6877,Z1833,Z1833⟩,(R u62 Z2789 62),Z4540⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4856 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R (R Z5670 u100 100) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z7470,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3531⟩,⟨⟨(R u71 Z367 71),(R (R Z5135 u100 100) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5800 u112 112) u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2342 u110 110) u125 125),Z3876⟩,⟨⟨Z632,(R (R (R Z5297 u63 63) u112 112) u127 127),Z632,Z632⟩,⟨(R u65 Z1698 65),(R Z6759 u75 75),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2660 u116 116),Z4292⟩,⟨⟨Z864,(R Z5446 u100 100),Z864,Z864⟩,⟨Z1909,Z6976,Z1909,Z1909⟩,(R u57 Z2935 57),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4901 u120 120) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5696 u100 100) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2189,Z7627,Z2189,Z2189⟩,Z3670⟩,⟨⟨Z467,(R Z5184 u120 120),Z467,Z467⟩,⟨(R u28 Z1396 28),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2402,Z4012⟩,⟨⟨Z680,(R Z5328 u100 100),Z680,Z680⟩,⟨Z1755,Z6789,Z1755,Z1755⟩,(R u52 Z2678 52),Z4356⟩,⟨⟨(R Z915 u66 66),(R Z5470 u120 120),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1951,Z7070,Z1951,Z1951⟩,(R u62 (R u57 Z2970 57) 62),(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4973,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u71 Z1174 71),(R (R Z5724 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2243,Z7798,Z2243,Z2243⟩,Z3735⟩,⟨⟨Z514,Z5212,Z514,Z514⟩,⟨Z1484,(R (R (R Z5862 u63 63) u124 124) u127 127),Z1484,Z1484⟩,(R u57 Z2518 57),Z4084⟩,⟨⟨(R u7 Z723 7),(R Z5370 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1816 u100 100),Z6849,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2744,(R Z4476 u100 100)⟩,⟨⟨Z976,(R (R Z5502 u63 63) u127 127),Z976,Z976⟩,⟨(R u71 Z2007 71),(R Z7233 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z3181 62),(R Z4749 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4803,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R Z5582 u124 124),Z1053,Z1053⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7339,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3443⟩,⟨⟨(R u7 Z338 7),(R (R Z5087 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z5766 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3830⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R Z5265 u120 120),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u96 Z1640 96),Z6724,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2613,Z4240⟩,⟨⟨(R u1 Z814 1),(R Z5412 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),Z6895,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2863,Z4560⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4867 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R Z5678 u100 100) u124 124),Z1082,Z1082⟩,⟨Z2131,Z7508,Z2131,Z2131⟩,Z3570⟩,⟨⟨(R u1 Z398 1),(R Z5145 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5814 u120 120) u124 124),Z1341,Z1341⟩,(R Z2347 u125 125),Z3881⟩,⟨⟨Z646,(R Z5307 u120 120),Z646,Z646⟩,⟨(R u65 Z1704 65),Z6765,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2664 u116 116),(R Z4308 u124 124)⟩,⟨⟨Z892,(R Z5450 u100 100),Z892,Z892⟩,⟨Z1920,Z7017,Z1920,Z1920⟩,(R u57 Z2945 57),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4918 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z7708,Z2212,Z2212⟩,Z3677⟩,⟨⟨Z473,(R (R Z5189 u63 63) u127 127),Z473,Z473⟩,⟨(R u28 Z1403 28),(R (R Z5848 u112 112) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R Z2448 u112 112) u127 127),Z4032⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5352 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6806,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,(R u52 Z2682 52),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z947,(R Z5479 u124 124),Z947,Z947⟩,⟨(R (R Z1971 u110 110) u118 118),Z7158,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u57 Z3022 57),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5009 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1209,(R Z5734 u112 112),Z1209,Z1209⟩,⟨Z2248,Z7812,Z2248,Z2248⟩,Z3753⟩,⟨⟨(R u28 Z549 28),Z5218,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5868 u63 63) u124 124) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2542 121),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z5379 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u52 Z1821 52),Z6856,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R Z2766 u118 118) u125 125),(R Z4492 u100 100)⟩,⟨⟨(R u28 Z987 28),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2016 71),(R Z7260 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3192 62),(R Z4765 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4774,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1002,(R (R Z5529 u100 100) u120 120),Z1002,Z1002⟩,⟨(R u71 Z2023 71),(R Z7274 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353⟩,⟨⟨(R u71 Z326 71),(R (R Z5039 u112 112) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1222 96),(R Z5744 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2253,Z7836,Z2253,Z2253⟩,Z3762⟩,⟨⟨(R u28 Z558 28),(R Z5233 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1509 62),Z5971,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 Z2551 121),(R Z4144 u100 100)⟩,⟨⟨Z758,(R Z5388 u124 124),Z758,Z758⟩,⟨(R u52 Z1826 52),Z6865,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u62 Z2774 62),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4839 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1064,Z1064⟩,⟨(R u57 Z2095 57),Z7378,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3458⟩,⟨⟨(R u7 Z344 7),Z5109,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1282,(R Z5777 u124 124),Z1282,Z1282⟩,Z2295,Z3854⟩,⟨⟨Z609,(R Z5283 u124 124),Z609,Z609⟩,⟨Z1659,(R Z6748 u75 75),Z1659,Z1659⟩,Z2651,Z4256⟩,⟨⟨(R u65 Z845 65),(R Z5419 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,Z6927,Z1898,Z1898⟩,(R (R Z2875 u120 120) u127 127),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4887 u112 112) u124 124),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1103,(R (R Z5689 u100 100) u112 112),Z1103,Z1103⟩,⟨Z2162,Z7583,Z2162,Z2162⟩,Z3620⟩,⟨⟨(R u65 Z431 65),(R (R Z5171 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5830 u124 124),Z1378,Z1378⟩,(R u62 Z2360 62),Z3988⟩,⟨⟨Z653,(R (R (R Z5312 u63 63) u124 124) u127 127),Z653,Z653⟩,⟨Z1726,Z6776,Z1726,Z1726⟩,(R u52 Z2671 52),Z4330⟩,⟨⟨Z901,(R Z5457 u112 112),Z901,Z901⟩,⟨Z1925,(R Z7038 u75 75),Z1925,Z1925⟩,(R u121 Z2956 121),(R (R Z4668 u112 112) u124 124)⟩⟩,⟨⟨⟨Z287,(R (R Z4936 u63 63) u127 127),Z287,Z287⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2223,Z7729,Z2223,Z2223⟩,Z3712⟩,⟨⟨Z485,Z5197,Z485,Z485⟩,⟨(R u28 Z1414 28),(R Z5854 u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2453 u127 127),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z5358 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1802,Z6813,Z1802,Z1802⟩,(R u52 Z2689 52),Z4400⟩,⟨⟨Z964,(R Z5488 u112 112),Z964,Z964⟩,⟨Z1977,(R Z7190 u75 75),Z1977,Z1977⟩,(R u121 Z3060 121),(R (R Z4724 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4790,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5560,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2044,(R Z7286 u75 75),Z2044,Z2044⟩,Z3376⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5056 u63 63) u124 124) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),(R (R Z5750 u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2257,Z3799⟩,⟨⟨(R u28 Z565 28),(R (R Z5251 u100 100) u112 112),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1520 62),(R Z6215 u75 75),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2585,(R Z4180 u120 120)⟩,⟨⟨(R u96 Z787 96),(R (R Z5400 u112 112) u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u52 Z1830 52),Z6870,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u62 Z2783 62),Z4524⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4846 u100 100) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1073,(R Z5667 u100 100),Z1073,Z1073⟩,⟨(R u121 Z2117 121),Z7391,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3503⟩,⟨⟨(R u71 Z364 71),(R Z5132 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1305,(R (R (R Z5788 u63 63) u124 124) u127 127),Z1305,Z1305⟩,Z2320,Z3873⟩,⟨⟨Z628,(R Z5294 u112 112),Z628,Z628⟩,⟨(R u65 Z1692 65),(R Z6756 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2657,Z4276⟩,⟨⟨(R u65 Z853 65),(R Z5443 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z6942,Z1903,Z1903⟩,(R u52 Z2890 52),(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4893 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5693 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7608,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3644⟩,⟨⟨Z453,Z5178,Z453,Z453⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5836 u63 63) u120 120) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R u62 Z2367 62),(R Z4002 u100 100)⟩,⟨⟨Z675,(R Z5324 u120 120),Z675,Z675⟩,⟨Z1743,Z6785,Z1743,Z1743⟩,(R u52 Z2675 52),Z4340⟩,⟨⟨(R Z911 u66 66),Z5465,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1948,Z7062,Z1948,Z1948⟩,(R u121 Z2963 121),Z4680⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4951 u63 63) u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u71 Z1169 71),(R Z5714 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2240 u75 75),Z7787,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3718⟩,⟨⟨(R Z491 u66 66),(R (R Z5207 u63 63) u127 127),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1461,(R (R Z5859 u63 63) u127 127),Z1461,Z1461⟩,(R Z2480 u64 64),Z4060⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1813 u100 100),Z6825,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2738,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z969,(R Z5496 u120 120),Z969,Z969⟩,⟨(R u7 Z1990 7),(R Z7206 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4797 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R (R Z5570 u112 112) u124 124),Z1032,Z1032⟩,⟨(R (R Z2078 u100 100) u112 112),Z7304,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3425⟩,⟨⟨Z334,Z5073,Z334,Z334⟩,⟨(R u121 Z1268 121),(R Z5759 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2261,Z3808⟩,⟨⟨Z587,(R (R (R Z5257 u63 63) u100 100) u127 127),Z587,Z587⟩,⟨(R u96 Z1582 96),Z6655,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R Z2610 u116 116) u122 122),(R Z4208 u100 100)⟩,⟨⟨(R u96 Z798 96),(R Z5406 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u52 Z1834 52),Z6878,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 Z2790 62),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4858 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z7479,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3550⟩,⟨⟨(R u71 Z368 71),(R (R Z5136 u100 100) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5805 u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2344 u110 110) u125 125),Z3877⟩,⟨⟨Z635,(R Z5301 u124 124),Z635,Z635⟩,⟨(R u65 Z1700 65),(R Z6760 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2661 u116 116),Z4296⟩,⟨⟨Z882,(R (R Z5447 u100 100) u112 112),Z882,Z882⟩,⟨Z1911,Z6977,Z1911,Z1911⟩,(R u57 Z2936 57),Z4628⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4902 u63 63) u120 120) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5697 u63 63) u100 100) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2198,Z7638,Z2198,Z2198⟩,Z3671⟩,⟨⟨Z469,(R Z5185 u124 124),Z469,Z469⟩,⟨(R u28 Z1397 28),(R (R Z5845 u112 112) u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R Z2427 u63 63),Z4014⟩,⟨⟨Z683,(R Z5337 u120 120),Z683,Z683⟩,⟨(R (R Z1760 u66 66) u100 100),Z6790,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,(R u52 Z2679 52),(R Z4360 u120 120)⟩,⟨⟨(R Z916 u66 66),(R Z5471 u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1954,Z7076,Z1954,Z1954⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4997 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5725 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,Z7799,Z2244,Z2244⟩,Z3737⟩,⟨⟨Z515,Z5214,Z515,Z515⟩,⟨Z1485,(R Z5863 u120 120),Z1485,Z1485⟩,(R u121 Z2535 121),(R Z4112 u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z5371 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1817,Z6851,Z1817,Z1817⟩,Z2758,(R Z4484 u100 100)⟩,⟨⟨(R u28 Z978 28),(R Z5503 u120 120),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2010 71),(R Z7234 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z3182 62),Z4752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z5584 u120 120) u124 124),Z1054,Z1054⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7348,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3445⟩,⟨⟨(R u7 Z339 7),(R Z5090 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5768 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2291 u112 112) u124 124),Z3833⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z5266 u124 124),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6726,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u52 Z2619 52),(R Z4244 u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z5414 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1838 52),Z6897,(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z2864,(R Z4562 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4869 u112 112),Z141,Z141⟩,⟨Z1087,(R (R (R Z5679 u63 63) u100 100) u127 127),Z1087,Z1087⟩,⟨Z2136,Z7518,Z2136,Z2136⟩,Z3585⟩,⟨⟨(R u65 Z418 65),(R (R Z5147 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),(R (R (R Z5815 u63 63) u120 120) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u62 Z2351 62),Z3976⟩,⟨⟨Z647,(R Z5308 u124 124),Z647,Z647⟩,⟨Z1706,Z6770,Z1706,Z1706⟩,Z2665,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z894,(R (R Z5451 u100 100) u120 120),Z894,Z894⟩,⟨Z1921,Z7022,Z1921,Z1921⟩,(R u57 Z2946 57),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4919 u124 124),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5702 u100 100) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2216,Z7714,Z2216,Z2216⟩,Z3691⟩,⟨⟨Z476,(R (R Z5190 u120 120) u124 124),Z476,Z476⟩,⟨(R u28 Z1404 28),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2449 u112 112),Z4036⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5353 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1765,Z6807,Z1765,Z1765⟩,(R u52 Z2683 52),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z950,(R (R Z5480 u63 63) u127 127),Z950,Z950⟩,⟨(R Z1973 u118 118),Z7167,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3033 57),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5013,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1210 96),(R (R Z5735 u112 112) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2249,Z7823,Z2249,Z2249⟩,Z3756⟩,⟨⟨Z551,(R Z5219 u120 120),Z551,Z551⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5869 u120 120) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2544 121),Z4124⟩,⟨⟨(R u71 Z745 71),(R Z5380 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6858,Z1822,Z1822⟩,(R (R Z2767 u118 118) u125 125),(R Z4496 u100 100)⟩,⟨⟨(R u52 (R u28 Z988 28) 52),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u71 Z2018 71),(R Z7261 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 Z3194 62) u64 64),(R Z4766 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21324 ok21324)
