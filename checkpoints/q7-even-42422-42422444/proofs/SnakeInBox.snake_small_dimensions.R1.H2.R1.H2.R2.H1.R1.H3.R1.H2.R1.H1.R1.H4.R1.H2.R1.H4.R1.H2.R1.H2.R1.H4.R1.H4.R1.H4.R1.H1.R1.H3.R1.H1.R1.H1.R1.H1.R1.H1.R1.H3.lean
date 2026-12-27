import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30480 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 972885278631592004) (lf 90117)) (node (lf 12013854883) (lf 9372026939125384740892) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 1117010363385823296) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630361895557480490) (lf 1130511270421233712) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 109960827576454) (lf 1026937269984591883) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707709976289488486540) (lf 125358687682646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174915729) (lf 1053958868151566420) (lf 16174915729) (lf 16174915729)) (node (lf 1859763) (lf 7231844327605877866504) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1144016568389681176) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 1026919677798383668) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 1130504670667014152) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260681) (lf 7969669061156398088212) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 8633850931400998748188) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251527134608588390430) (lf 1144014369366736950) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612375) (lf 1130494776270176282) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178821) (lf 7231979448788838760480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 524299) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 119858847760436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1080989262411497536) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 1130514569895690302) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 128649974775819) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 131956697071716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 9372062999808240975958) (lf 14295916739) (lf 14295916739)) (node (lf 8121032793) (lf 855758702970912776) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136348821) (lf 1117002666804314136) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136309) (lf 963869282746941492) (lf 66524279136309) (lf 66524279136309)) (node (lf 136903762026697) (lf 1130491476795719692) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227927) (lf 8191093040436098662420) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 837755296893321244) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 900822186498523194) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 1103483074513403936) (lf 15772459235) (lf 15772459235)) (node (lf 3457357) (lf 882795691616272420) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 98965375418420) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (node (lf 182524098150412) (lf 954873078608461896) (lf 182524098150412) (lf 182524098150412)) (node (lf 140203907735787) (lf 1130522267282505802) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187979) (lf 1035913683047514136) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 8633913990591875072044) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 1144039658134208608) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 7010429357724455305228) (lf 1941725) (lf 1941725))) (node (node (lf 963870385950048390) (lf 1117010363385823256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814629418) (lf 7896044233139708969014) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 121510733439179) (lf 1103512759985618956) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195173) (lf 6789140491931134230550) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 900805693824106524) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 9371999934020294885434) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099004218327990436) (lf 1103500666968145956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490139) (lf 828753597881057318) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 119856096297024) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 125357748158536) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 9372062992111659581512) (lf 6375989323) (lf 6375989323)) (node (lf 7584161841) (lf 5534689829625983565832) (lf 7584161841) (lf 7584161841))) (node (node (lf 1187981) (lf 16107044888) (lf 1187981) (lf 1187981)) (node (lf 101716973625493) (lf 8634031084182186917932) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 9372063010803357253738) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040481) (lf 7231844329804901122060) (lf 1040481) (lf 1040481))) (node (node (lf 48929945329673) (lf 98966515908636) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107381) (lf 1116992771199598646) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1103503964429336596) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 720660607472500762) (lf 3473717) (lf 3473717))) (node (node (lf 87045020344130017658339344) (lf 9150548916650155622428) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167502018) (lf 1117004865827602496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 137999850209318) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359083) (lf 7969876246530466807864) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 1071978764487688286) (lf 155659)) (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1053962166686400576) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 1130525564072607792) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 352267) (lf 1035945568885194763) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (node (lf 1080977173958426768) (lf 8634103163766457532500) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2007269) (lf 6493992579054663139336) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 117653516058648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1116991671687970868) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 137997836664840) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 693635711173345300) (lf 3195149) (lf 3195149))) (node (node (lf 981886983818403978) (lf 8043591149838238384156) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 139650796044470) (lf 9371999931821271629878) (lf 139650796044470) (lf 139650796044470)) (node (lf 139652943790294) (lf 1130507970409906202) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211591) (lf 8191237162221244547104) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 1138784) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 136351522422836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 1080990361923141696) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855504637150434525356) (lf 1130534361105285182) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552966797) (lf 139647037456480) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879678096) (lf 139653412798566) (lf 11879678096) (lf 11879678096)) (node (lf 14430134419) (lf 1117012562409160794) (lf 14430134419) (lf 14430134419)) (node (lf 16712106168) (lf 882780300735184904) (lf 16712106168) (lf 16712106168))) (node (node (lf 954862087519248530) (lf 1117004865827602456) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953542169) (lf 9371927873127721943092) (lf 35737953542169) (lf 35737953542169)) (node (lf 136354006221000) (lf 1130496974353940492) (lf 136354006221000) (lf 136354006221000)) (node (lf 3522841) (lf 8191183112428646236180) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 8633913981795782049820) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 963872581281824826) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130525562998865952) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 8191264186018032074788) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 100064618348598) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 14362001472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 9150548940839411433544) (lf 13758980237) (lf 13758980237)) (node (lf 140203907735759) (lf 134704670769240) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695879) (lf 12080021528) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 963864884029161516) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1080992560946430048) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 7969660049559096819724) (lf 2089087) (lf 2089087))) (node (node (lf 31337759301653) (lf 1144034160575987736) (lf 31337759301653) (lf 31337759301653)) (node (lf 105016045559979) (lf 8486340043499488362550) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 1130491477332590612) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7453250300183650320406) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 918820092333621276) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 981894675969933376) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 1130496976098770982) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342687) (lf 855775195645329446) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 126450682822667) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 13690994764) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1026932871938179148) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990128) (lf 6789068426640514777096) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879587985) (lf 1116987273641295896) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1144008871808598060) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118761685926038) (lf 1103463281693196296) (lf 118761685926038) (lf 118761685926038)) (node (lf 991297) (lf 738667311682322444) (lf 991297) (lf 991297))) (node (node (lf 48932092846089) (lf 109961632350236) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058205) (lf 918834385984782390) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701915) (lf 1130493676490096662) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 6789149501329412243482) (lf 3359035) (lf 3359035))) (node (node (lf 10805805200) (lf 1026906483659112476) (lf 10805805200) (lf 10805805200)) (node (lf 8412670172895966150788) (lf 116554675683392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 1103483075184492586) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539307) (lf 7969903268128231079992) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 6442647559) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 125355869110316) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270277) (lf 125351037239360) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234301610) (lf 1103486374658949176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1400971) (lf 1035947770391609434) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 128649974513688) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530086) (lf 918833286473154612) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526963769417) (lf 134699302060040) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 6789122476433113088020) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 6863008536317934354460) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356228145) (lf 963872580610555962) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332690018337) (lf 1130525562596212762) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342663) (lf 909815092638990368) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 837764092583575559) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 12214599734) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 1117021358502264896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574823) (lf 134703328591940) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046286980976582794) (lf 10469212184) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 139654620758136) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9371981937213971415130) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 5534689831825006821388) (lf 2056411) (lf 2056411))) (node (node (lf 47832447000599) (lf 116554675683352) (lf 47832447000599) (lf 47832447000599)) (node (lf 136901614297269) (lf 1116991671688233012) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033349713947) (lf 1103486371706159116) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 6272613643467817746454) (lf 3375389) (lf 3375389))) (node (node (lf 121506572181645) (lf 981870486714056732) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 9371927876426256826426) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1130494776941264932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359063) (lf 7231916401692590342182) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 102261024309259) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 15435874368) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15906480325) (lf 9150566955237920948296) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452495) (lf 134706147213416) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 13690830872) (lf 2214731789) (lf 2214731789)) (node (lf 1387139475112869908) (lf 1053936877918748716) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9003002018649834291348) (lf 1144046255204073568) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438225983) (lf 5903633720499123699724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233367) (lf 131948912312344) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276715) (lf 954863182198341686) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029609626) (lf 1103478675661520916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195179) (lf 8781442895090918227990) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 8043735265026314502172) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 1117002666804314176) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 1130507971215212582) (lf 131407143526567) (lf 131407143526567)) (node (lf 3514795) (lf 792726999885283370) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 139651667968076) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1144026463994642508) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 6493929528659879837704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 98962489376792) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930775) (lf 837768491032854580) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 1103469878763061256) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7010555458514021908492) (lf 3187075) (lf 3187075))) (node (node (lf 50031738724379) (lf 10469769244) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8634031089679745056822) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 1103483073842315286) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522875) (lf 765699902281170976) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 1144000075715575836) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1080980466318344256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 138000118366250) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3309935) (lf 8781623057767711047736) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 12214255627) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 139649520484396) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746287240) (lf 136347495694400) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906726093) (lf 134702523285560) (lf 15906726093) (lf 15906726093))) (node (node (lf 42333143932933) (lf 1144034161448697946) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449600047) (lf 16107044960) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 1117010363385905238) (lf 6107586627) (lf 6107586627)) (node (lf 7986798679) (lf 792708308187611144) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 954873077803057176) (lf 117108525670547) (lf 117108525670547)) (node (lf 855784546461073558) (lf 954862083492184116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103971162662587912732344344) (lf 1130484879725854732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 720657311219318804) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 819740900531290140) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362592289) (lf 1035930175722225722) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 1130494776672829472) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 765702103586127908) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 837768490630152203) (lf 872488965) (lf 872488965)) (node (lf 126456052375686) (lf 12483035194) (lf 126456052375686) (lf 126456052375686)) (node (lf 42336231399437) (lf 1144050653250650176) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 138003608223814) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 954848888546885656) (lf 385055) (lf 385055)) (node (lf 12282405043) (lf 7896026213243641315372) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 9372063002007264231514) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056381) (lf 6124985642184786214924) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279781031942) (lf 117654187327512) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 9150639001836842729524) (lf 16644513974) (lf 16644513974)) (node (lf 1558295504352788506) (lf 1103503963892465676) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178785) (lf 720658408449245206) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939724) (lf 1053928081825726492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530505183301) (lf 1144016568389992506) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 1130507971080994852) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 828753595599355942) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 112159246352448) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 17046683712) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 1144024264971386952) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983758) (lf 5903588682303826657288) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3288604689) (lf 786456) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 7822338316140471222316) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511576254) (lf 6051225687487578062860) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 18143619751945) (lf 1144040757645852696) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029082) (lf 1026920777310011446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 1130507970007253012) (lf 14832853197) (lf 14832853197)) (node (lf 3260721) (lf 6051252716781923729434) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777241) (lf 8634031075386093895708) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377247941) (lf 112156629106752) (lf 125908377247941) (lf 125908377247941)) (node (lf 15973802150) (lf 1130514568285077542) (lf 15973802150) (lf 15973802150)) (node (lf 3506533) (lf 7969822198936891752496) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79174032212100) (lf 1035937874518523976) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460010125) (lf 126458065109076) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174932173) (lf 963886874932985940) (lf 16174932173) (lf 16174932173)) (node (lf 2056419) (lf 5903651732698609958920) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 100059853537304) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161703) (lf 954862082686713908) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 1130496974085505032) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 5682272796012252938260) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 774704902110019612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 9371927874227233570870) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 1130525562327777302) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277119) (lf 8191147090228696973344) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 8634112140179386712092) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 117654187327552) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 138000118644778) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 1071961172301365310) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 118754235842630) (lf 155653)) (node (lf 15235080355) (lf 9372062967922403770396) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1144031961552699456) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900137643) (lf 138000521019440) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 109960827576452) (lf 1053958868151468043) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 128657222615126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174882961) (lf 1080980466318442580) (lf 16174882961) (lf 16174882961)) (node (lf 1728691) (lf 720650711867850760) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 109955995140120) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 1035926877187342388) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 1130507969201946632) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 675621314945531924) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 9371720694350722990108) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 9150611981338590085174) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612367) (lf 1130496975293464602) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195205) (lf 855771894828744736) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 1138752) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 12080382004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99739700883462732043010058) (lf 1117018059967332416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 1130525565012131902) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 136348502524000) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491191824) (lf 136354743648356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 1026940568519573594) (lf 14295916691) (lf 14295916691)) (node (lf 8120901689) (lf 8781505937789120135176) (lf 8120901689) (lf 8120901689))) (node (node (lf 117110136283269) (lf 1144024264971190296) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 8634040095779488186420) (lf 35737953558553) (lf 35737953558553)) (node (lf 1117012018962530504) (lf 1103472078054785036) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277079) (lf 6789149498030877360148) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 7527109337371195686940) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 9371846811632964010042) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1130507970812559392) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 7453367401470543560740) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483134469) (lf 1026919677798285323) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 13422362688) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980293) (lf 9150539933640156676168) (lf 13758980293) (lf 13758980293)) (node (lf 132507192090831) (lf 1130525565817438282) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187975) (lf 1116978477548142616) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 9371783753541599313964) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 1053968763756265568) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941693) (lf 7231790286609372577804) (lf 1941693) (lf 1941693))) (node (node (lf 117659959222406) (lf 1144031961552699416) (lf 117659959222406) (lf 117659959222406)) (node (lf 1414164371814629402) (lf 8043618185729653817398) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 121510733373595) (lf 1130534357749841932) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 6789149499130388987926) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 8633977032190565351452) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115941660810297348) (lf 9372026955618059157562) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 134701181108260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162463) (lf 8781478932684030279718) (lf 3162463) (lf 3162463)))) (node (node (node (lf 319495) (lf 6442975239) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 126457259802696) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8634031101774372962380) (lf 7449731147) (lf 7449731147)) (node (lf 16175194349) (lf 5682263782215928414216) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715081) (lf 16643981336) (lf 10805715081) (lf 10805715081)) (node (lf 103915996881045) (lf 9150539918246993887276) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 9372063014101892137072) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040449) (lf 720652910891106316) (lf 1040449) (lf 1040449))) (node (node (lf 48932092846101) (lf 100066027552796) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685107373) (lf 1144014369366474806) (lf 12685107373) (lf 12685107373)) (node (lf 995415378645057692) (lf 1103512760522489876) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3506485) (lf 7453205266386399789082) (lf 3506485) (lf 3506485))) (node (node (lf 87046200935750735069642768) (lf 9371909845535072895004) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7822338331541218279556) (lf 1144026463994478656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 1103512761730449446) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 972878680487936056) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286731) (lf 9060483083) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 1080983764853276736) (lf 57729259970569) (lf 57729259970569)) (node (lf 129207851638955) (lf 134701986414640) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 614411) (lf 119855827910746) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (node (lf 131955221430416) (lf 9372062998708729348180) (lf 131955221430416) (lf 131955221430416)) (node (lf 2007253) (lf 7231862342004387381256) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 119852807749656) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1144013269854847028) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 1130514566271811592) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 6051252713483388846100) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 810733701276532764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17047216314) (lf 900822184887844922) (lf 17047216314) (lf 17047216314)) (node (lf 139652943790286) (lf 1130511268944838682) (lf 139652943790286) (lf 139652943790286)) (node (lf 3227975) (lf 882793494874718240) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 16107044875) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 102266795671606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314784459) (lf 1117019159478976576) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 134703328313412) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 139647305891936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16107577516) (lf 136355146301546) (lf 16107577516) (lf 16107577516)) (node (lf 14698569923) (lf 1144034160576036954) (lf 14698569923) (lf 14698569923)) (node (lf 136905573990584) (lf 972852292208869384) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954862087049461892) (lf 1144026463994478616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023605) (lf 1026919677798645812) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354006204616) (lf 1103478675124649996) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 7231979442191768993812) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 9371783744745506291740) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 9371909862027747311674) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 134700912672800) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 6789167522324991524902) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 954865381221548043) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 14630469696) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849541) (lf 9371909869724328706120) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773485287) (lf 134705073422430) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 113259362467974) (lf 12214255640) (lf 113259362467974) (lf 113259362467974)) (node (lf 6863008549520194945170) (lf 981879282807078956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834406084) (lf 1117021358502264928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735135) (lf 8191020978444014092300) (lf 8523735135) (lf 8523735135))) (node (node (lf 48929945346069) (lf 125351037239320) (lf 48929945346069) (lf 48929945346069)) (node (lf 105016045559963) (lf 8633913996089433210934) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 792716002487304214) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 8633995046589074866204) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 109957605818432) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 999890383050162214) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1368199) (lf 128651921014848) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 125358016593996) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695947) (lf 1053954470105055308) (lf 1695947) (lf 1695947)) (node (lf 811091) (lf 7969660047360073564168) (lf 811091) (lf 811091))) (node (node (lf 1319057) (lf 819754091852234776) (lf 1319057) (lf 1319057)) (node (lf 9002857885867424645268) (lf 9371999926323713490988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122060287959190) (lf 1130484879457419272) (lf 122060287959190) (lf 122060287959190)) (node (lf 925793) (lf 6789149493632830849036) (lf 925793) (lf 925793))) (node (node (lf 84628054252200188107210772) (lf 112160655638556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 8412634131997808754742) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 1130494776001740822) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 8191183115727181119514) (lf 3391803) (lf 3391803))) (node (node (lf 1319068) (lf 1035913683048071196) (lf 1319068) (lf 1319068)) (node (lf 8412670172896167501956) (lf 1026937269984591936) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 1130504672948715562) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244399) (lf 909828286778523704) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548899) (lf 810733698323546123) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 126455380754476) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 126450683084864) (lf 13490495625) (lf 13490495625)) (node (lf 9224435015574619766954) (lf 1103489673193881656) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1663115) (lf 1053962166686400519) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 15301640288) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 9371927891819419615318) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 6789194527430081380360) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 131948912050200) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552530070) (lf 8633995059783214399540) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332287234073) (lf 137997836943368) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 7231844334202947633172) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 819740898383806492) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356228129) (lf 981886979388473402) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510338081) (lf 137999044902938) (lf 6510338081) (lf 6510338081)) (node (lf 3490121) (lf 6789149506826970382372) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597603) (lf 837764098019508268) (lf 1597603) (lf 1597603)) (node (lf 100066766635142) (lf 136351656640566) (lf 100066766635142) (lf 100066766635142)) (node (lf 8634058123378647646346) (lf 1144042956669141056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324327) (lf 1130534361507938372) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 774704900767711256) (lf 385041) (lf 385041)) (node (lf 3691421747) (lf 810742495222071340) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 8855491117547673960538) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 84022336846697872777953286) (lf 1117009263874179096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416630964) (lf 1144013269855109172) (lf 12416630964) (lf 12416630964)) (node (lf 1558297154224275530) (lf 1130507969470382092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 6493974572352735019030) (lf 3440925) (lf 3440925))) (node (node (lf 6936696433977169445004) (lf 85768349941788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1017928978064244931) (lf 1053944574500405306) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603338648727339076) (lf 1130496975964553252) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424599) (lf 792724798580326438) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 1053944574500093963) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 15704342592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758931085) (lf 9371927884122838220872) (lf 13758931085) (lf 13758931085)) (node (lf 1080995317913796814) (lf 138004682096744) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473613) (lf 14227767320) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 1116987273641459756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 1144050653250650208) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 6051207673089068548108) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 31337759301641) (lf 136347495694360) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911276699) (lf 963870381587300406) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1130500273425743892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309867) (lf 7969822184643240591382) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 954848889352650780) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 1144024264971190336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15973802210) (lf 1130511269750145062) (lf 15973802210) (lf 15973802210)) (node (lf 3375461) (lf 7453340383171314171946) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959424) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 117661971955796) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 9371972922318135263308) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 6789077433839769534472) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1116991671687872536) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 837768493180338228) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 1130491476527284232) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 792710507210866700) (lf 3195139) (lf 3195139))) (node (node (lf 50031738740763) (lf 125354795368476) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 9150539923744552026166) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418639) (lf 1130507970141470742) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162431) (lf 8191120068630932701216) (lf 3162431) (lf 3162431))) (node (node (lf 2885984291) (lf 8634103132980131954716) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 1117009263874179136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044872) (lf 1130514568553513002) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3342703) (lf 882809985267433534) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 100067638165556) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 139646433230912) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1103512762938409016) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 125351037239307) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 16643981408) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1144031961552781398) (lf 6107586579) (lf 6107586579)) (node (lf 7986798647) (lf 7969822176946659196936) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 963880277192015896) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 9150539922645040398388) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 1130485979237498892) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195157) (lf 6272631656766815633428) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635340) (lf 8633895967397272535068) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35737953509409) (lf 1053944574500143162) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181475939) (lf 1130496975696117792) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 792723701350400036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 98965106720820) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 125356808634426) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182524098199620) (lf 918844281589432392) (lf 182524098199620) (lf 182524098199620)) (node (lf 110621361578709332299202606) (lf 16442523718) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647199) (lf 963856087935844376) (lf 647199) (lf 647199)) (node (lf 12550840499) (lf 8412535047308448284716) (lf 12550840499) (lf 12550840499)) (node (lf 1531270608053633044) (lf 1035953265466703968) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 6272559594774731063308) (lf 2007277) (lf 2007277))) (node (node (lf 118209782145171) (lf 1026938369496236056) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644513972) (lf 9371999930721760002100) (lf 16644513972) (lf 16644513972)) (node (lf 122610379350227) (lf 1130525561656688652) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244321) (lf 720658410730946582) (lf 3244321) (lf 3244321))) (node (node (lf 8117414155484147122316) (lf 1116978477548437532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 9371972912422530613306) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 1103489671851704356) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 7453313359374526644262) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 116557292929088) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 112163608428616) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9150639012831959007304) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 15301640216) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 918828888426643500) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 8855491124144743727206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1148555359906676926) (lf 7231817308207136849932) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 31338296188949) (lf 1117021358502264856) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150619963546) (lf 1035927976698970166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 137998641971220) (lf 14832853149) (lf 14832853149)) (node (lf 3309873) (lf 6125039693076896153626) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777233) (lf 9150539909450900865052) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 1026932871938015296) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857387704486) (lf 1130522264866586662) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539301) (lf 7453340390867895566392) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900799099506311300) (lf 112159246516300) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 136353669906516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174932169) (lf 9150548947436481200212) (lf 16174932169) (lf 16174932169)) (node (lf 2056403) (lf 6493974564656153624584) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1116992771199516696) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 963869282075672628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1103478674856214536) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 5903633724897170210836) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 7527046286976412385308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1026920777310273590) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424395685918) (lf 1130534358420930582) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309887) (lf 7453313356075991760928) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 9371981903129110954012) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 1026938369496236096) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 1130534359763107882) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506547) (lf 1071961172301643838) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 122052770775110) (lf 286725)) (node (lf 12013887651) (lf 102266124582956) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 119853210615872) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962059) (lf 1130514568956166192) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 106507) (lf 981902375839809622) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 136353804124246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131955221430472) (lf 1117009263874277460) (lf 131955221430472) (lf 131955221430472)) (node (lf 1126034062429536434) (lf 720650714149552136) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12013756563) (lf 112155286831128) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 1053941275965259828) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1103489669972656136) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 6051225691885624573972) (lf 3326217) (lf 3326217))) (node (node (lf 837755303000948874) (lf 810733699129049116) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 140200551866551) (lf 9371972910223507357750) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699579599) (lf 1130500273828397082) (lf 140202699579599) (lf 140202699579599)) (node (lf 3342661) (lf 855771897110446112) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335431) (lf 1106016) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 125356405981236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1144039658134208576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 134702925938750) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 136347495694347) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333678096) (lf 131956831289446) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698602707) (lf 1053962166686449754) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 882780298453483528) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810733704834072708) (lf 963882476215304216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023607) (lf 9371909858729212428340) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311374647496) (lf 1130493675819008012) (lf 119311374647496) (lf 119311374647496)) (node (lf 3293463) (lf 6494019607249497178132) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 8043618171436002656284) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 8043735281518988918842) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 1103489671583268896) (lf 15369789603) (lf 15369789603)) (node (lf 3539277) (lf 882795693897973796) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630618117) (lf 1053941275965161483) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 13690830912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738507) (lf 8043744296414825070664) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735783) (lf 138002266128458) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695889) (lf 1144000075715018776) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 918828887084367916) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 1117019159478976608) (lf 121510599237829) (lf 121510599237829)) (node (lf 1810621) (lf 666609715362562060) (lf 1810621) (lf 1810621))) (node (node (lf 18143619768341) (lf 119853210615832) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814563866) (lf 837769592691966006) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066955) (lf 1130485979774369812) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 8191102048734865047574) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 9150485866255372320796) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 918844280247222336) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099008066820014244) (lf 1103512761596231716) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277151) (lf 855775193363628070) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 125353386082368) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 136352864600136) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 963882476886474828) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 5903624711100845686792) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 954857684640038936) (lf 11879456905) (lf 11879456905)) (node (lf 9002857885867424759972) (lf 1053936877919010860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060287959250) (lf 1103458883646619656) (lf 122060287959250) (lf 122060287959250)) (node (lf 991345) (lf 8191075021639542636556) (lf 991345) (lf 991345))) (node (node (lf 31338296188937) (lf 102265050841116) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685107357) (lf 9371846809433940754486) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 720660609754202138) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 9150566931048665137180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 963886874261880896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 1130534359494672422) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457387) (lf 999900278654812216) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548875) (lf 139647037456395) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 119858310889516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 1117012562409111616) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234498250) (lf 138000521297968) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1155211) (lf 119856096346202) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (node (lf 131955221397648) (lf 981902372954128470) (lf 131955221397648) (lf 131955221397648)) (node (lf 2007221) (lf 6494001586253917896712) (lf 2007221) (lf 2007221))) (node (node (lf 29139004497941) (lf 6442975256) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 900818887963639860) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 1103500665089097736) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 6272613642368306118676) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 9150395794262824747036) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17047216310) (lf 918836583665762362) (lf 17047216310) (lf 17047216310)) (node (lf 139652943757518) (lf 137999044624410) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260743) (lf 999887084515278880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 16644137080) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 12214337590) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 1144040757645852736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 1103500669115629636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7526974222789667537028) (lf 1144040758250029158) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131953275011216) (lf 139653681234026) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569875) (lf 8634112174264247173210) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 74773770584072) (lf 2089211) (lf 2089211))) (node (node (lf 7822230220957683957892) (lf 963886874261880856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119897) (lf 1053941275965521972) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 855765300040679444) (lf 3244315) (lf 3244315))) (node (node (lf 88521223348365) (lf 918820090991345692) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 8486484160886587736122) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 1130534359092019232) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490133) (lf 7453250308979743342630) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 981886982408585274) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 786496) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 981894676372734024) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 138003608305758) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187857) (lf 524312) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 94564442964012) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1144042956669141088) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735103) (lf 666609717644263436) (lf 8523735103) (lf 8523735103))) (node (node (lf 18143619768329) (lf 126450683084824) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399648939) (lf 900819985864589366) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 1130494775867523092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326247) (lf 7453277321781414592534) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 9150503880653881835548) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 1026930672914726976) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 1103483074916057126) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 999890383721447462) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 131950455947328) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 126457528238156) (lf 103915460059301) (lf 103915460059301)) (node (lf 1827023) (lf 1080976068271931468) (lf 1827023) (lf 1827023)) (node (lf 811059) (lf 666607518621007880) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 98960341893144) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 9372062976718496792620) (lf 1499191) (lf 1499191)) (node (lf 122060220809366) (lf 1130485978969063432) (lf 122060220809366) (lf 122060220809366)) (node (lf 925761) (lf 765688909446594572) (lf 925761) (lf 925761))) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 851282596235411612) (lf 9371864823832450269238) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 52232909938767) (lf 1130496975025029142) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440955) (lf 6789149504627947126816) (lf 3440955) (lf 3440955))) (node (node (lf 1319056) (lf 1053928081825988636) (lf 1319056) (lf 1319056)) (node (lf 56630687899719) (lf 1035944469373550656) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 1130507971483648042) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260783) (lf 8191327247407931654200) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967187484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 128654404042796) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502109321) (lf 128649974775872) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177963) (lf 134702523007032) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 1053962168901124186) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 15435874400) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1026938369496318038) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 7231916385199915925512) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 136347495432216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 828762948696850582) (lf 9371864822732938641460) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769369) (lf 1130534357481406472) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 720657308937617428) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 7527091322972686172188) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 102261024358458) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 1130534358689366042) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162443) (lf 7231889378995314442276) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 94567060471852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 12482773050) (lf 126455045701766) (lf 126455045701766)) (node (lf 8634058124478159274122) (lf 1117024657037197376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 138002265882694) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647185) (lf 85766202163224) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 810742497369554988) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 9371999951612480929882) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056429) (lf 5903624713299868942348) (lf 2056429) (lf 2056429))) (node (node (lf 84023517438318590189256710) (lf 1144030862041055256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136351858475188) (lf 8634103146174271488052) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224275482) (lf 137998105100300) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3490077) (lf 6789122477532624715798) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 1026906483658850332) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1080966172667281466) (lf 1613893) (lf 1613893)) (node (lf 1603338648727339044) (lf 1130500274499485732) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490135) (lf 7010591501604692099110) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 1144016568994218042) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578930204810) (lf 16107044928) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14832738445) (lf 1080973869248675912) (lf 14832738445) (lf 14832738445)) (node (lf 1144046262788374734) (lf 5460866824533992112136) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2214731785) (lf 14362001432) (lf 2214731785) (lf 2214731785)) (node (lf 1387139475112755220) (lf 1144008871808335916) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204511707358) (lf 6272568601973985820684) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 48929945346057) (lf 139646433230872) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 981884780365217846) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1103483073708097556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 8191183113528157863958) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749213) (lf 8412670146501176623132) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853765) (lf 963882476215304256) (lf 117111478853765) (lf 117111478853765)) (node (lf 130857387704486) (lf 134701315047462) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424613) (lf 7231952435987167510576) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205143286557491204) (lf 139647037456448) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 14227865684) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9371999943915899535436) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1144013269854748696) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 900818886352961588) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882133) (lf 1103472077786349576) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 7969822179145682452492) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 126454307012636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 963870382258569270) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418591) (lf 137998776188950) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211583) (lf 7231916398394055458848) (lf 3211583) (lf 3211583))) (node (node (lf 2886000675) (lf 8855464061865049227292) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1144030862041055296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196226605860028488) (lf 1130525563669954602) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3482023) (lf 882809987549134910) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 12483387450) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 12080119860) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50032947060803) (lf 1035953265466703936) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177957) (lf 1130511271360757822) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 126450683084811) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 17046683744) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 9371999949413457674326) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 7231979435594699227144) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 981894675969933336) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 9371900851529957670964) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043093) (lf 1130488178260787212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 6493992585651732906004) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 9150404801462079504412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362477601) (lf 1080966172667019322) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 1103478676466827296) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 828752496087728164) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483101701) (lf 98960341893131) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (node (lf 182524098199564) (lf 9150503904843137646664) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361574202983892762670) (lf 134706147213382) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647215) (lf 85768349646872) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 837764092986343468) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 1053967664244621408) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007261) (lf 6493920523659648335884) (lf 2007261) (lf 2007261))) (node (node (lf 100065692762246) (lf 1035945568885194776) (lf 100065692762246) (lf 100065692762246)) (node (lf 1531963) (lf 9372062981116543303732) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 134699570495500) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277089) (lf 6272631657866327261206) (lf 3277089) (lf 3277089))) (node (node (lf 8117414157133615890572) (lf 1144000075715313692) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 55531042086981) (lf 8634112156672061128762) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 134701180829732) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440987) (lf 7969822193439333613606) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 117656804573248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 116561655005256) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9371999941716876279880) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 6272523563778688778248) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 15435874328) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 9371999958209550696550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040505) (lf 693631313126834188) (lf 1040505) (lf 1040505))) (node (node (lf 48930482233365) (lf 1144042956669141016) (lf 48930482233365) (lf 48930482233365)) (node (lf 9224218816401005428890) (lf 1053942375476887606) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 1130514567077117972) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 6493974574551758274586) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 9371900838335818137628) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1053954470104891456) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 1130525563401519142) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309929) (lf 7969849224932702535736) (lf 3309929) (lf 3309929)))) (node (node (node (lf 900799099506311300) (lf 116557293027412) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 119861129461846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174915785) (lf 1026937269984690260) (lf 16174915785) (lf 16174915785)) (node (lf 2056371) (lf 6789122469836043321352) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 1144014369366392856) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 981883680853590068) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348761) (lf 1130500272620437512) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211529) (lf 6493929535256949604372) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 7822194192156302082076) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608856891422) (lf 1053942375477149750) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 105785658223678075989245982) (lf 1130491477735243802) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 7969822190140798730272) (lf 3350935) (lf 3350935))) (node (node (lf 15235063971) (lf 9150638988642703196188) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 1053959967663112256) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098538) (lf 1103483075587145776) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539315) (lf 972885277557702724) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 1071978764487606342) (lf 548869)) (node (lf 15235113123) (lf 11543248940) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 1026940568519524416) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411962027) (lf 1130522265537675312) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 221195) (lf 117657073090646) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 14630518874) (lf 3288719403) (lf 3288719403)) (node (lf 113263389507728) (lf 1144030862041153620) (lf 113263389507728) (lf 113263389507728)) (node (lf 2040053) (lf 6272631650169745866760) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 116553870213144) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1080962874132135988) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1130511267736879112) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 7231817312605183361044) (lf 3178765) (lf 3178765))) (node (node (lf 981870491076804746) (lf 7822230220953321111580) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12819316918) (lf 9371981917422762115126) (lf 12819316918) (lf 12819316918)) (node (lf 122610177982670) (lf 1103483074110750746) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162439) (lf 882793492593016864) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 786443) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049348) (lf 131953475846196) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 120410416455883) (lf 1053968763756265536) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 138001460822078) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 136348770959456) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 136354877866086) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 1080983764853325914) (lf 14430134467) (lf 14430134467)) (node (lf 16712106200) (lf 7969876220142187741192) (lf 16712106200) (lf 16712106200))) (node (node (lf 954848892909928580) (lf 112156629106712) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136281) (lf 981883681256456244) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006221012) (lf 1130494775330652172) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326231) (lf 7969822183543728963604) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186389) (lf 837755299040804892) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 954865382027067450) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1130514567882424352) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 90166933372964) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 1116991672695062580) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 14227767360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480331) (lf 963880277863219272) (lf 15906480331) (lf 15906480331)) (node (lf 132507192058063) (lf 1130534361910591562) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695883) (lf 11543085080) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 954857684640202796) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 1144040757645852768) (lf 121510599237781) (lf 121510599237781)) (node (lf 1126034063100707004) (lf 7453151215494289850380) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 13745439023113) (lf 1117012562409111576) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414162721943142426) (lf 8412553067204515938358) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 1130488178797658132) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 6494019608349008805910) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 9371846795140289593372) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 963880277192015936) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 8191210143922015158310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 125353654517824) (lf 1122439) (lf 1122439)) (node (lf 103915728511147) (lf 116561923440716) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731143) (lf 9371927886321861476428) (lf 7449731143) (lf 7449731143)) (node (lf 16175194289) (lf 6493920521460625080328) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187977) (lf 94564442800152) (lf 1187977) (lf 1187977)) (node (lf 9002857885867424759956) (lf 1116987273641721900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878962176150) (lf 1130480481410842632) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 991329) (lf 720652913172807692) (lf 991329) (lf 991329))) (node (node (lf 48930482233353) (lf 10469507100) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058221) (lf 7822338321638029361206) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034775) (lf 1130488178931875862) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408183) (lf 6789140494130157486106) (lf 3408183) (lf 3408183))) (node (node (lf 10805805200) (lf 9371927859933582409756) (lf 10805805200) (lf 10805805200)) (node (lf 8412670170696942895236) (lf 981901273039798336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 1130500274902138922) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506539) (lf 1071957873766481976) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286739) (lf 1105944) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 11543511084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532535098123534404) (lf 1144034160575987776) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9224444023324234498218) (lf 1130534360165761072) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1269899) (lf 1035947770123173978) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (node (lf 131955087179920) (lf 8634058128869695373398) (lf 131955087179920) (lf 131955087179920)) (node (lf 8121147479) (lf 6789149491433807593480) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 125351036977176) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 8633977045384704884788) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 1130525561388253192) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 139650796044470) (lf 954865381221597242) (lf 139650796044470) (lf 139650796044470)) (node (lf 1144036915530088654) (lf 1130514567479771162) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293511) (lf 87967910117408) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 17046790270) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 117659958689846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 1080992560946430016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574827) (lf 1130525565414785092) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7527046280383705464964) (lf 1144040757645852683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16107577488) (lf 136355548954736) (lf 16107577488) (lf 16107577488)) (node (lf 8043744303020015894674) (lf 8855473103149164445786) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056427) (lf 972852293282758664) (lf 2056427) (lf 2056427))) (node (node (lf 954862087519248516) (lf 981901273039798296) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524816023577) (lf 1080962874132398132) (lf 66524816023577) (lf 66524816023577)) (node (lf 52232909840411) (lf 1103483073171226636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 972858889278636052) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 954848888547180572) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 8634058113476532584506) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1103473179177041956) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 6789194543922755797030) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 981886982677020730) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 15301640256) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832738501) (lf 8486484168583169130568) (lf 14832738501) (lf 14832738501)) (node (lf 140203773485263) (lf 1130534363252768862) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 13422362648) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869924) (lf 1026915279751872556) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9003002017000365523092) (lf 1117024657037197408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523604031) (lf 8781316788803793485836) (lf 8523604031) (lf 8523604031))) (node (node (lf 31338296188951) (lf 128649974775832) (lf 31338296188951) (lf 31338296188951)) (node (lf 103916399648923) (lf 918834384642506806) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675162) (lf 1130496974890811412) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162411) (lf 792716004769005590) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 9371864809538799108124) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 1080973869248479296) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 1130504672680280102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 8781650069469870669862) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9739988966106397196292) (lf 131950724382784) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 136353133035596) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 1117004865827766348) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 5903633718300100444168) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 981883680853491736) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 819754092523339828) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1130488177992351752) (lf 1777753) (lf 1777753)) (node (lf 794689) (lf 6789194529629104635916) (lf 794689) (lf 794689))) (node (node (lf 50029725442067) (lf 119857237147676) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 954863183003811894) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1130500273559961622) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 747685506053357600) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 1116978477548699676) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1053958868151468096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 1130511270018580522) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 972878681561825336) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 1053928081825431563) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 136350985551916) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270217) (lf 131948912312384) (lf 14564270217) (lf 14564270217)) (node (lf 15906726117) (lf 1103500668310323256) (lf 15906726117) (lf 15906726117))) (node (node (lf 42333143965709) (lf 1144034161180262490) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468967) (lf 15704342624) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 1053959967663194198) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 792708305905909768) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516339626131) (lf 139646432968728) (lf 99516339626131) (lf 99516339626131)) (node (lf 855785096552431766) (lf 8043735278220454035508) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426767385) (lf 1103463281961631756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 8191075026037589147668) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 7822239228152575868956) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 1026922976333267002) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1103472079396962336) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 765702101304426532) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 94567328907308) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 119859250413626) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1144046255204073536) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567834670) (lf 134704670638150) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 253963) (lf 918820090991050776) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 8633886968994110799916) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 9372026973210245202010) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413))) (node (node (lf 84023517546408279848181766) (lf 981902372551442456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136351858475188) (lf 8634112153373526245428) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558297154224209946) (lf 1130514566540247052) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522845) (lf 7231844335302459260950) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939732) (lf 1035913683047809052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 1116994970223116346) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 1103483074781839396) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 7231952430489609371686) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 1144016569262653498) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 16643981376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906480269) (lf 1117002666804510792) (lf 15906480269) (lf 15906480269)) (node (lf 1144046262788341966) (lf 5682227753418909384712) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3288473609) (lf 14630469656) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740197) (lf 900814489917128748) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 9371999957110039068772) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204511707326) (lf 6493929530858903093260) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 48932092846103) (lf 1144039658134208536) (lf 48932092846103) (lf 48932092846103)) (node (lf 9224227824150620029098) (lf 100062001102902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 1103486372243030036) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 8191210135125922136086) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 8486457122796149047324) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907571875973) (lf 981896874993221696) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503999142) (lf 137999849930790) (lf 15503999142) (lf 15503999142)) (node (lf 3457381) (lf 7453313364872084783152) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205143287027277830) (lf 139646432968715) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577765) (lf 125358553464916) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214409) (lf 9372062994310682837068) (lf 13893214409) (lf 13893214409)) (node (lf 2007219) (lf 675614717875765256) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 837769590141796376) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 918833285130879028) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 1130494775062216712) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 8191183108030599725068) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 128653330300956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 9371909859828724056118) (lf 69823350956063) (lf 69823350956063)) (node (lf 105784551419033653416149022) (lf 1130514567211335702) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 792721500045443104) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 9371972895929856196636) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 981902372551442496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 134701583761450) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 104460584534078) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597573) (lf 1105984) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 117659824472116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979623499) (lf 1053967664244621376) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177933) (lf 138001460543550) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 128651921014880) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 126459138850916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 9372026971011221946454) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 855758700689211400) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 109957605818392) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 8043744285419708792884) (lf 31339772813337) (lf 31339772813337)) (node (lf 136903762043081) (lf 1103469879031496716) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211543) (lf 7010501419716539875348) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 9371765730346996776988) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 1144016568389730362) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1130500274231050272) (lf 15504023779) (lf 15504023779)) (node (lf 3440973) (lf 7453313358275015016484) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 98965106982964) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 136351925076026) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 7896161336625625464904) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192090855) (lf 138004682096710) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 8043618180232095678508) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237843) (lf 1117018059967332448) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007229) (lf 6789068428839538032652) (lf 2007229) (lf 2007229))) (node (node (lf 117657878806662) (lf 1053959967663112216) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638576050203) (lf 7379535399074901999670) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 137998105378828) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178789) (lf 6493992586751244533782) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 8043681221830785957916) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 9371981919621785370682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260004) (lf 1130514568150859812) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473755) (lf 8191183122324250886182) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 119855827861568) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 13422559304) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 9372026963314640552008) (lf 5302214727) (lf 5302214727)) (node (lf 7584210993) (lf 6493884492663606050824) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456909) (lf 15704342552) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 954857685445673004) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 9372026979807314968678) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040497) (lf 6051252709085342334988) (lf 1040497) (lf 1040497))) (node (node (lf 31337759285257) (lf 94568469331996) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 1080963973643763766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 1103500665894404116) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 7231844337501482516506) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 963856088607408156) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 1080976068271767616) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 134701315325990) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342697) (lf 8191210153817619808312) (lf 3342697) (lf 3342697)))) (node (node (node (lf 109960357789828) (lf 116557561462868) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707655931444491223180) (lf 14362083414) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758963857) (lf 1035944469373648980) (lf 13758963857) (lf 13758963857)) (node (lf 1859795) (lf 7010483398720960593928) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 102258876825624) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 98962489475124) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1103483072902791176) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 6789077440436839301140) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 774704904257503260) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608856825886) (lf 1116992771199860790) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245099727) (lf 1130493676758532122) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 8191183119025716002848) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 9371999917527620468764) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1080981565829988416) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 1130507971886301232) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3252619) (lf 107759119417412) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p30480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c48c5c6ff0e15462607a8132a30f0cfc1225185892e159c29a50f581120912323c64721e9460e84980f9037945ce32385d295d72bac3718ad096771ae435a86af0d6609641414807a2e62cea3b5c8070ed5460602f80d50382078409990ff0e7545fe033804b21291c363a987c70e1945f606f8275055145ee07481eca2f3006c0249177837a062a8bac6670ca945ce3708b2c8f77201c3dd51718d5e1ab48b6d16d155945be38b80be9ae736248568d72a2db1b8454b5029856a0b421a1c2b506852e2635786b3171245b48144b898d5a1abc5c4837106f230ca5c4c6ad0d5e2e241b98b5ca2db0dd45a5516b856a0b3a8b4c08f0d5e1acc12a51678dd233828b2c08f0d621acc07c81a50315429606e90a48e371c6c40286fca2c7360c2fc8d8ea2b701348ad5025a04a33ba8b0c6b10d5a408a8afc46f0195457623a858aa247036c8914d4981f2424a6a3cd491a8e34640c88d1c9a8f065c0c98d469a9335246be81951a41456e033915981ce01e285ac0692169455e170821ca27f0ad489f4db3817e434c3a8474f90061d3a692cdb31a4a34a2871c1f521c545560fa85cf045d454e03190af045a173c6f851518ffe1d1a8a7cd6d1a9e33e48a6c1470265452e06b80d319cd36ce131825f1b65452639d86ff8ffe1bfa89ac0632269451e2fc8dd8a28b05340f0514380c202fc87d8138a2831ac435684d309b2163c6ee513f859e1aac1a1476990121da289ec0eb03d944ee35886af012610c42248d3499b7172466d513981b2035c679513798621b746194d2584ba349289ac03b00dd44ce6ec85cf1c6944c64028708a15342a4150512f9b02173c6c646cb8d9632d2896c8050ea143e687c8746a257018c88a51298c5e32c2893c1bf032602fc04f91258e1e200c3835123811a012405551218d661abc3568bbf0c5e2ef2878c6b90d6e012402581baa17711ac85d46f788c6119c71a46f18e861d2c37886f70df61e3c87846f58dea447e38980bea23b02fc38787130de21bd437d878b21e343c4039511b8ffe1e2a88cc74b0f8e1e3a88bc1ef04b144560fa822aa177023435886af2175444e1d384d907ed4446849910f805e0962886c1a31b3d42b604790aca2171c8409950c181c64302884c06101ae054c05f870f0e261bc437a86fb0e42441e0378003026544160258078a207024c880c46b019543de87b80bea1ff1ffc39050fd8d5e1ab461b8c2f0c6630a287dc72121f31ffc38950f78e2a412c09950f58cf2174a3adc6f70eb543ce0e381cb1af143c600383f0a1df19e42e98234a1db021c0448d82a14b02340d690a4a1d7200c38e50e9809201ac03c50a780de02fc85386faa1cf01ac18182328e5f1fbc39750e58d661abc0ff8258a1c70a2403186b30d5a02fc38986f507121d1c1768228a18b43143a150e1838e04ca0d1c1a3219d437e4018742a1bb201439550db850a435e04890d6a1b30a1486bc1f904b11e1e4018786a1ab1cac869c8050e214346238858aa19f1acc3588189811e0622866c0db00f1432e39187ef0e914326099806f218f1c74862c8030df5430e402871aa183013403c50bf8d661abc85ec09104a942ee2248430a087024c82150b98dee1d2a85bc04900f142d6182813ca1671d2c05f86f70e2d42b635986b12159089e35886ad0b15087e10f801d044d105620a807ea163023c85650af83ea08a2856c0ff031942ae14f90a9817e1d54853c8030e1d429602880aaa147119471f50a18d661ab41c7509f80d607dc119407f80ce01fa84ec4c90255426e03581f70469426600f80330439425e0279020a12b038c03c50938d661ac4848c08f0319423e35986ad07151b5e32286d6a1031a2c1e7855d09951aae840876884071a2c28e86aa840308041018684a11b1a1c29086a6a11705c40cc50898d1a422226dc69907da136a844c2b905cd421e8228034a10b014c11050838d0e127428e812109994206404875ca0ff125425b507d8ab21b1a17dc13105f51fe63fc8670a0f71ccc3d4c8010f5141e635686d68d531a1c35450778f4e1ee640487b8a0eb03a415450738d0e1a9a37cc4db083e1ecc29986f90f7941c633887bd10021fe2837c4db0f4e1ec640487b0a0db1acc1ac835b058e094a835d0670d0941a6399875f90021d7a833c02f006216b2832c20704a5123e34e84fd02621372242c485018a123a831c4f320c3124c25a505f803600c41f1505d83f607e43b9505b8ee6416604881f904a5415e0fc826d04a1415603380e500f1414e092802f04454146150874310061d521aec6b306c60d723b9c6b306b90a8e14582a306fe1d544018772a09f03140f4504d8f1a412e3f78722a0930d8415d82e4a08f031c0648034a08b07ec0fe8684a08711c421a504185c2049281fc06701d640f620b807aa07711d4065503988da161a81bc0e303d140d6071903380ce01e2818c52d0d5a408c81247c390061f0a817c0f7024d40b656a8363173d40ae34386aaa0531ab435786b31781409e03380e500f94096685852f1a1d407e04983a9203d408e236858aa043019c073841300f5407e221846b0859407610d82150069406e313867b0cea40662b0836b0d8d405e2b086c6a02b107c29c5013820e061a808c67f0466175a807c4a1094600d2806c2b706e20d0211dc1ff0475402e2b384970a65103e27c83ed081d) (ReplayFast.packedGroup 6 0x1b445df8bc10c5a2f0c419c46b1065113622680cf23e511366f281f505221abc35880932146017c05f870f0e22200c40286fb0ea2091438b8e0f1c66097c1d48d43089a10ca38bc6af0d62024c23580ed240e10d237ac6ad0d661c5c37a919724251bd637a86470d621abc04986b323a938a68478e288deb1c5c323881d2146072c043805f1bf637246f6829710aa1bd43a382970d5a1acc1c782ed22a538ce02f8e3f1c6600fc1ff80728e2f191c049881d2146072c043805f0d621abc42a871700d6465c6f891af017e407c2358def219210d242ac0930d5e1acc06680cf236e096401291008e2f20741b791c90d5e1ac432380932146072c043805f0d6602fc38788030e0e1c5c42a91d584b200cc722c46b0869215e01c80a090ab1b4440e90a3010e072c1b791c900be02fc38788030e0e1abc35886470cf2176c04986ad0d6637c46e485cf177e05c48db846b0072478c04f47178126021c35886af0d6637ec12a825904b600cc0fc84331b8e10dc224803d0142350a323c81d0a5e391c9108647240a37cc35686b3067e1b4442b8855019603b49084647903a14bc72392211be60a4c85181cb010e017c0628717017e035c702908f1c420cfc36882af1c6a1ab435986471c8a17245df4717903a14bc9108df30d5a1acc8ea87170f8e1fc438a87ef0ef2031472382932146072c19f86d106fe4894702839523e1489671a80c51c8e0abc32d863b0b923912911ce470cf21ab43599222a44320742978e472146072c043922101ae033c702919f1a6d488e2ed9133177d488602f86af0d66024487282591bb207bc14b920da26642ca8f8c1ed1b4d207640e9127812611cc35886af086a009c35690f3a41a195240ec46f23e2390c89380870d5a1abc35986550cce38248ff8e4d1bea488487981bf00d236a4075881d0195488614386ad0d5e19642e38e39243f035c22f91d0a42b1d5490a521da11e388a90dc0d7019e34b290cc05f0f161d1c1f883ff222a374a90bc0d708ca17348e85215872e0a928f8c52f0d5a1abc35991f108de19548ea88338d621abc4195213871637b28f8c52f224e1ac435686af08de195432c86670b8e47fc8f8881b1067024c21a80272419206e23786af0d5a195433391ff0d664844419881b019520ce70286b90d6a1acc41951f18396021c6f891b723e237e423280cf051647428ffc6af0d66024412c802523fd20ce0468d370502097c41952119c0a37cc35c86b50d6603ac0708da7241f34dc1408abd84be2af2906c6b10d5e024c9018430a3ff1ae435a86af0d66024412a8259019607e48ff520b87de4806269813ea24f449c35686b324020e2c71152018d5e1acc19f92011bea4826012802104b1449e23786b10d5a1abc32a9127012610c421a8481240f009c0655127a24e14bc902c6ad0d6647561c58e20a24f14bc35886af0d660cfc89380250042009c064825923a9480635c86ad0d6a1abc359833f1bea024412a825903f211bc90052038902032a893c52f067e449c6f891fd1c69480632a80cb0cce47fe0708284a3fb1acc04886af04b200cc35884730869449e19f852f224e03ac23791fb1be6024c065512788ca14bc043805f0d621ab4357846f23f637cc6cd91b7012610c406a8039086e449c14591f10ca947ee23786790d5a1abc04890e516f147e635686af0caa199c70151f79c9e13646bd4c938cf613b435886ad1bda35b46fa8dfb09b21b4464951f5a17634ea8f9d0bb1a8547367118d330a5e47328dbcdf51a5214bc8db51f18cce379a365c6cb1c4147ae6bd91eb1c5147be368857923db1bbc60751eb81ea0cfc0bd47198e3202fa8e9c33f0d5a1abc35991d2a3d346bc6f682931c51479e2648524a3cb132429551e3886e10c28f0c1470269477e02f814d026947768b891631b29476e69b8d430a5e47662fc8424a3af1ac435686d10a5e279a8d7c291235d432638987ff0f160e7c019805f07fe43241f851d5886a37ca8e9c5f90d9a2f028e8c405223b017c88e510b8ffe442a8c0c14d23011bde37b8e3f08be391a8e7c70f017d473685d8e20957b0e5419f8abca39746d41458deca393472414b82991ba147266f282951c51471e35886ad1bda37cc368852f196147160438dd31a4e00fc0c9809ea16742cc11546cb8bf21b2a8d5d1ab017d470e35786ad0cb219e42eb51c18bf237b2515c37314552d0e35886ad0d662d0c1b88375176146fe35886ad0d662d5460783791725410602b9040a37b017c01e806ea3771bfc3ab51b9829a0354144874aa32737ec8c98dc6a36f42ec6f951b585220a1c6ff51b38dde078a8b2c0390076349c8b28d4ca363017c01f840b00e146be14c8dfaa35b0e5415250c98b8e08d23a5c05f220e1f1c3a58229001e0014864510780be1c0c3929106a14711a485150f9a1f208b25bcc5d70cb12d0e35886ad0d662de41b98b42a3571c548d4c7ef0ef1469e6ff82f71add469687f872c97132e245cd50d3802a02fc86986f28ea71c5c12287c70ea5464e0fc9192a34701a4270813ea34307e414047918efa1e428cfc08d0d5e1acc1348254a24b449405f519d83f208728cdc711017d435619f80bf21aa05d28cccde7067e37fa8cbc09121c946561e3901ca3271abc359809104ca095a8a4d14903c1439e0fb90e6a32303dc8c7c0690279463602f80cf013a)) (q (ReplayFast.packedGroup 6 0x48ae043805f017e1c4c3ff874702de42ac11482ed168544a68948caca44b19e42ed86b10d5a37fc6e58e0f1c12480636885cf196132de043805f112a46d405f87130ffe1e2c38888050e5608f40b786b10d664664426817b01de004407a83ef240235ba659ce0909b235ba657c6b10d5a1abc65b8cb30c6632ba520cdff244e383a44aca41112938e66d88e389483117438b91750ded225644a908f112f45848e048958d5a1acc1c58a41112e465c035829b02de48b48fc8895245648c491248959c5203b438b8895019548c635886b32461489635886ad1bf637b436880ed244948b62368df123de387c71c92278d621ab4359833f0da22ec28f7c46f1c7d29068478897232e05bc043805f23de45d48f480bf0e2220143cb922d244e021c02f8897232e47bc8ba91e9017e01ac0b786b10d662904918c33f109e48be07680caa3df225c8cb808700be47bc23791e9017e48bc2368e22a45f1c44402879708de225c8cb846d0de947be44b919702de021c02f846f23d202fc38888050f2e47bc916cded1c521c5c8ec8e20a3df021c02f80bf02de1ac435686b32432290638a87ef0f8a05bc35886ad23de290244ac8951c4148ae1138e38a453162c71152278e2220143cb8897232e1ac4356858b0deb05bc0438e4f1bea1bd472191d9874e4762902d1611be947060e481cb1c45225e35686b30716225a87cd0f9017d445e14790ae912f05bc44b80ed222e11748e05117912e03b40b791171c4611b48e05117912e03b40b781cb222e47068ba88911c3d225635886af0122470444a48919c52374435886790b9e176c4478891019545d635686af22e9445e44b8dd1010e017c235846f1c42387c8e48e29074e173c05f87130ffe1e2c1f884051c4d225e0b786b10d5a225c22e858b08ba445c8518e4f08ce484288bc45d2385225e8b0816f0d621ab488b91c3240a37746f286d101da225c912c899019548160e4808700be445c8e191c9240a02fa910cdf5243b03b490951d78326475a902c16f0d6219e435686af0d66176c908921d0b9e223c6568bad19620cfc368862f1bea4814657511788de47248f9816f0d6219e435685db222e37746f28d998da2366465851178392021c02f80bf0e261ffc3a380c702de1ac435686af0d6648842e78bad19620cfc1bc86d11bea445c11752218392021c02f80bf243b05bc35886ad0d66393c5209219867e1b3c5d85215900a1e5a909c091019510c60498430a4231ac433c86ad0d5e1acc71c8e3f0bb61b446588bb1196a225c316833f196e48146f8520780be02fc38788030df601cc00290b2a40b1abc359809104aa47d615380caa3e705bc35886ad1c7238fc8f8c6d11521349e6e4919f1a4d478e6f291d58b9a394a8e6cd33233e37b28e2c0c503d946de05f90fb0269464e05f870f0e26200c3ff86fb0f1601c400383eea2031ac435790e5812610d284ec06b0195376e6fd919f1a85374e1ca8b9a9b631ac4356845d0b1511360e4808708991cfe35886ad21a108360488711100a1bcc38788030e7e1bec043805f0d5e1acc12a825904b6007401781ef03f236c401e8015041a01cc07982cd08060ffc6a68ddb213a374a864c3a700be02fc38987ff0f161ac435690c8a1c7017c2e790b2a193173c1fb84d308da163a0b7d16102dd38be269914294831c4c3ff87471bf602448728de506de472402f86af0d66464c0f882590452009401782ed05ee04f46bd485585ee1d2a40ec77923f637c23bcc45f23f637ca32fc28b052a372a226c0f505ee450a0b7c81d089a05bc32f921d0deb1de404381c90de91de606791f48deb393c14986af0d6238e4233809300be02fc38788030e0e1c5c70490bb08d620cc69d465f903a1134727816f1c72119c04980871bea43946ee82970b9e1bd48478e230392197a37ac85502dd197e32f911d1c71197e3588e3907fe407c717416f903a113472786790d5e1acc721816f01ae033c7048d3b211e388c8cf8df50bf20cfc71c85d31c9a17245de46479bba393c33c86af0d6638e42ed841d8b9e2ef20b7c44d1c86487440e844d1c9e05bc8cb91d31be905be40e844d1c9e118c04381c900be0a6405f8711100a1d446ee816f1bea17e419f81f5049105be226881d1c9e118c04381c900be0a6405f816f1c12197c14c80bf0e1e200c90a416f81221c4440286f30e1e200c383844d010e017c35786b3233e095412c8d3b04b607bc01c8857013a10740b78014889b207432386f5089a1de487186f5103a191c22687791c520a4c04990a30396021c02f86b10d5e02fc38788030e0e43248478dff236e4732419c25f22011de60e58087067e1de406791f30da21ab43598a408ef30a44035823d0d5e1ac404990a300be1ae435686b50d6602fc38a87ef0ef21c5c8e286d106fe42ec80f846b10660a0421880cb17862b0c23f829d1c022e8c1ff8e02a38b428c148805f017e1c3c40187071c1e024c35886af23e646de12f846b2203478c42b4de1818a0aba6ccc5c91bc111362268d9921c7033c84791cc9b331bd440e844d1c520a4c35786b10c8e024c85181cb010e017c05f870f0e26200c3ff87072192438c85d901f08d610c421a8437004e0e7c065921901d6173c8e28d98a1c7387c6eb90e31c05432638b8646889b207435786470cf2176c37a81cb010e1ab4359833f089a) (ReplayFast.packedGroup 6 0x17e46d381a31a6d2ebe33c85db1bea2ec45d74d3588ba031c00791710d5e1acc6ca8d811b1e458c045919f04b234740f780cf21c5349e119871305da442a317c45d22e2017c3178089017e1c4c3ff8721196e17e46ec8d771926357265bc05f1af635946498de48c5f1174063805f00da18bc6e48d6d01160bdc05f90fb229d32c60078d8c995f07346bd8d77195b17e46b64c9385ee4532627cdad0346350a5d8cdfb0b9e37225d7c6ad1bf637246b686d105ee2e1a520c4d923c1225e14a8dc8912b17346c9488f811e433c0c6802301f2032c06f80e903791cfe3c386fa8d9711bc8ba420d801e1ac435786b31b1237b4047820c8c5f003c35886af0d66363c6f9820da21e06320b7c1cd03a235e48568d90801f423c317816f001e033c10686b10d5a1abc39f91611a6638a471190bb0d9521366e88e290d6219e435785db1c3e173c656473f8d661ac40b7873f0c5f05bc00780d7041a1ac4356862f22c237fc70791f11c1118be0b7800f019e083435886ad1bb645848e6862f232e47c46fa462f801e033c6939161041a376c0b7862f242220ce35886790d5a173c2ed888f19621b44910462f82de083435886790d5a176c8f985cf196218bc36884051c9918be35886ad0d5e32b46588c4f0c5e11ec657420d88de45d400780d70d661ac40b7820d0e7e37fa40dd0dd0f11003e847800e8c630e545c9400f801e18c470f473f867e28da318c631067e1acc0b786b1146d003e39f8631001e117435886ad08ca48a4007846508be22540b7833f1b6208f435c86b10d6a1acc72190bb050234ec3bcc25f157d1cfe44a8e03001e225422f84651c0a1cfc7044631801e18c4851872b08ce38e2395c6b10d5a1bd68118e4e8c63003c44a82271be211943bc873f1be9089e22e91fe841b47fc6f3400fa11e290444a816f010e017c44b820d232e472c05f8711100a1cac3a8863110361bd470f922d2396225c04386b10d5e1acc19f8baf109e05ec0bc800f01e6063c122825b04be097489d82270bf238d237ac81b0c62225c043805f148222541069197239602fc38888050f2e1c3c401870702de1ac435786f51c5247647108093217611ac4198d328deb206c3188897010e017c5208895041a465c8e580bf0e261ffc3c58711100a1e5c3a8872b02de1ac435686af0d660cfc5d78bb1109e05ec0bc8011001e03cc0c7824504b6097c12e884d044e489c31986f507ee134c2c742279aca350c6e38057044d213635986b102de0cfc42786ad1762021c062846d08d61bd48ed86d10156359402b8dc6903718c444b808700be290444a820d232e472c05f870f10061d540b78dfb109a206c6f8484d9bda472c35886ad0d5e37ac1c88c09181e18bc152481b903608348cb8ded0c62225c5208895239605bc4268b43237d21368cb80870d621ab41768307192635b42c780f51c5d206e10691971bda18c46fd8897010e017c5208895239602fc38a87ef0f8a1c4440287970e1e200c3aa816f08da1bd436885790dde1bac1524631912e021c02f8a41112a08348cb91cb017e1c4440287510e561ab43578631103611bc32c85c71c3e4744713481b80d605bc04386b10d5a1abc359833f109e05ec007824504be11bc89386590196206c2e380e11a7e487c69a4631a32e1ab4357846f0cb2171c6f891d11bf1083644b8a41010e017c70691c9017e1c3c3888713100620143ff87550e561d443a3820d196e387c0b7823d245a472444b80870d621abc359833f175e05ec007824504be44ec31891471bc918c644b808702de0cfc0bd80ef0d661ac442686ad1762017c857911505da18c409e91ea996f083470f820d1bae083444b808700be38348e480bf0e1e200c3aa8a4102de1ac43568d99196e38fc54886318d621abc35986330c622ebc1b982a49b3308346f84cb7812202fc38788030eaa1abc35990f921660bb40f78b4304ae096c14f420d912e021c02f8e0d239202fc38987ff0e8e1c4440287510e561c3c40186fb1482083465b833f1ba238a42e79114996f19e42ed816f010e1ac435686af0d662ebc5d8884f02f605e45d6800f01e6063c31982451aca38cc12d825f00b2350c113c0e10155083670686790bb6472444b8a4102de021c02f86b10d5a1abc359820d1ba237b471480910b9e32b48598cb103de18bc12b825b215108360b78e0d0cf2176c44b808700be472405f86b10d5a32dc6f28dc9041a089c6cc8ddc841b11ac10683a71bb132de0b78e0d0cf2176c44b808700be472405f87130ffe1d1c38788030eaa290435786b3196e454c0488e530cb642a4152825b1686095c17681ef0451394e33c85db02de1ac435686af1ca6173c8948cae9ca7021c52082271c9e485c72951538d621ab43598dfb22a6173c5d68379196132de70686790bb6225c043805f239202fc38888050f2e290435786b3018e11b4235919904b232dc12a51999bf61bd42e791c69c1b11bc8e14cb783de096c9154a41a11e225470188951bfe0724043805f196e383c14c80bf0e2220143cb816f0d621ab470691971bce290481186f49c1b45849124cb7912a37fc0e4846f2332465c8fc8de7196e10147065199912a37fc0e4808700be197c05f8711100a1cac70188951bfe07240b7808723f6379c8cc8cb702f605e420183ff01de03cc0c78e071c02354c02c84c9024d))) (q (q (ReplayFast.packedGroup 6 0x163c6f884d3074e2ec41fb462f9bf637246f68df50a5e20cc6f844359bf619e46f8846d176237d42ed91c68107013c041420d841a0a441478dd0841b225c6f6401588ea470a007d08f001e1ac435786b3002a3624047818d00621c5c00780151ae6362435886b3011e063407c8d59028e03bc011802f041a10d4356808b0c5e37448cb888f0dea1bcc0e790231c451bce02f86f3017d1bd622f8e1e8de7017c693462f801e00546b9862f039e4584711462f841a00546ff800f1ae6362435886b3011e063407c8d59028e10d489a86fb10061c743878289011603bc02f86ad017e04d422e846109a6163c7114015841a003c35886ad002a18bc0359197111e1bcc37a90d102dd1bd635786b10126003c35987230dea3632391c6af0d62024c35987230dea003c02f86b10d5a36146b390ed1b2a035c23380bf0e261ffc3c5846b22020e7c1d48d8b07fe0fbc26984d90b1e3642391c00f00be42b46c290ed1b2a035c23380bf0e261ffc3c5846b220200c41cf83a91b160ffc90546f380d61ab4357847321e518be00a800f0c5e05bc23886f28c5f083432f86b1002a024c00786b30c5e380c6c68dd701ae42b40c680f91a8918be10680150d5e1ac404986b30c5e1bd60c680311c8918be32f862f001e017c6ca8d851b0244bc23380d708d644041d48d8b07fe481c378800b045518be007805f08e647f488080310752424c6c58d851b1a36046c1803f07fe035c03986fb10061d0c44a9114802b45c468e862f232e34fc8568caf002a38d468e862f232e34fc35886b3011e063407c820d086a42b48d7801500be1ab40458723017e118423186f48e4745c48cb88890e4617e46f847238e1e200c37d805f1aca00ec457462f802a32c4856862f039a35d2317c20d1a3a00548e48cb10d621acc047818d01f210d48568d791a3a47241068015196242b433e83190c5e1c8c23084630e551c8e8b4808b0d621acc047818d01f203bc21a90ad00be02fc387871310061ffc37d8721196e1c8c45691651ad63534457c14700dd22b6045805f017e1c4c3ff87470e1e200c3aa870704b645c415090ab0c5a2d0c859822d083e00140f882f7014235a41378d1a8e47017c6b78d531926372a317c6b10d66023c0c680f901de42b44578722802b34741069171002a465c69f90ad086a32bc35891af0d5a408c31746f7872a0782317cd3f0d621acc047818d01f203bc85686f722e2017c317808b017e1c4c3ff8721111222b42fc91f723c23592456c05f1a9e29046fa4889995a35ea317c05f1be635dc6ae8e430112051c26c91b6802b003c00a816f08da1bca00ac20d1a3a472462786b10d66023c0c680f901de00bc85684350d5a18bc2c58d1d23920834627808f215a10d435886b3031a00bc07780f90c5e1bdc02f8889017e1c4c3ff87211a6a347410691c9189e42b444486b10d66023c0c680ef0cfa0c6421a86f7002a22b48b4825b175d222633d84ed0cf2176c0458e471aee390c89984d911112ebe33c85db00be350c85590a90b9e44841b890f8915b38148d38d6f1966022c8a14015989e023c85684350d621acc0c6802f01de03e431786f700be00545d788ad011207d4906462f8d5e1acc12c862e989f19e42ed86f7001e1ac43568d951b1e360462785cf0116003c6c280d70d5a43246c886d1155128165038a0506e6286268ec46f1a3a32c404790cf0d621acc0c6802301f2364a6a2cd751a8a356a6c9c0cb0d721adc6c94d1d88de1ae435b86b10d66347404790cf031a008c07c80cb1b2703ac07081bc9af337646bb8d5d1a8b0bdc0a3874a8de7003c35886ad0b1605ba21ac0d501ae443490d4015874e117c045865f0d621acc047818d01f203bc856805f017e1c3c3888713100620143ff86fb0de61c843a38435002a34d66b58d4d2282478200ac6b10d66023c0c680f901de42b402f81f5002a00ec6a282f7215d10d635886b3011e063407c90ad1a9e35b421a8dc89a3b11bc106800f0d621ab43578d851b1e0a2c04586590b8e364c90f8c4fa04605ba447d1b52396379a21ac1472269083600791710d621abc35986cb086a3624714808f031a00c410685f90e2f3914710420d841a10d63658d35086a465c4478716886b10d469a888f19611c8e02f8d7b1bf637940e682f7196e1c8c3f78749215d22be35886b3011e063407c80ef215a45c402f808b08c617e46e48d4f1ada051c17b81330e461fbc38a80bf01aa033c6cd81a31a5122b6007816f0d621acc047818d01f203bc856805f1bf6393c65b808921461c8c3f78715189e02fa21acd350d621ab42c586cb0cf2176c8e48d35001e017c35886ad0d5e05bc4568093086a00c41cf83a92126362c6ca8d91225e0ffc23386d107e222bc3c587ff0e2602fc06790bb1a3922b63658d35111e22b26a1c6b10d66023c0c680ef215a003c0b78d7b23ee379417b9143189f03540678c4e915b19e42ed800f0d5a36546c08d911a7e03b436885cf012222b4065488f8d721adc35886b3111d34fe00791dc9a6b34d406486cb232e1c5c35886b3018e063401790ee8e2f003c8b88d950e2e458a69ac00f08da031c8b886b10d5e1acc69a91ef1b1a063401782591be217e438b8e349a6b1c5c007816f0d96472406391710d6219f435786b31a6a42b40c68319005e03bc07c82590c5e03540678baf189e) (ReplayFast.packedGroup 6 0x3640328778844f465c00786b10d5a1abc3598cf919fa33cc3188245067e089c1ca847517362e4c32a8d09083e2e34689847d08a62e2c1fe8d06841b1b2c106801500d619e42e9823500561c8a106c015232e43b4035800f0d621abc8e0820d1a0638846f68da31c460394230852f0d9638a48f485f91126387c8ec8797100a1c4405f80d1216e34ca106c20d1c861b2c72386d1002a465c6f98da7001e342c35c86b70d5a1ad432f87171a6e06e41418dbf032609844c1420d802a1b2c32380e500d619e42e9820d0469197e07290e883cb36cc124407ba16e0a0a00ac65f00f600546c48d85001e33bc35c86ad0d6a1acc39581e51afe360c13e825d1409197e03d8d8100c6363c04580151b12197c6c291710d5e1acc6be81c3072a03643a191dd1b2a024423180bf0e1e200c3aa90ab235a096c316825703de42ca3a1cd891b021d0c22f8d8c8e87022c418865b0e8520c606c81c300c61de605f870f10061d548d647438d5a1abc1cec46f0ca901ee00a86b10d5a01ec710839d2046388c297800f1a061cac0f28dff1b721ae435886b51bda09f412e8a0c873b01ec00a8e211b461d0c7148dff0cf21ad433485d51c4e19741ce90fc8e8737448b087428ea3019c026807c8e87368c0df80871c4611848fd8dff01b2018c14480bf0e261ffc3a38ded1c4e44542e68e1e83cb038c03380910d5e1acc39581e500f119ee06e81ec84ab038c0f641e5803a012459d825680f744f400a807b0cbe1ac435682551bb238146d38063072a03643a1800f1a16019c6d38e470392021c35c86b70d621ab435990a30da202fc6078b9f0e1e05c440189bd0e7243c40dc81e501b6164481e8e4084ab005433d875122c2005403d82551066003c35886ad1a2a33cc8128d0f072a1d4e3688c0e8ea3225c12ac0910d721ad435786b321b2095233dd161111115c637089bc844f003c35786b31a2a33e467985f9067e374a03dc6b50d720054357807b01221acc12a825903f20a1411380dd004a457a113c01500f61ad435c86af01221acc12a825903f20a14012801d04b6089c32f81c9010e15c4866800f19ee33cc89c8063072a42aa2b8c00f19fa036c8af42458d721ad4140800f19f2225467e407b802a197c0e48087001e01ec6858dd91be6018c0fa833f0cf621346f98e050d721ac435686b50d660a0469b825f01a62afc1228ac30ea2201438880bf0ae21d0e8118e428cf737cc19f8e050d621ab46d3839522ba1ac43598b930d5a2e7c7218569172918be6f98e050d721ad4359920e80f7005435886ad115a408c457807b0cf6213435886ad2046003c3178d0e8cf70cfc00a865f0392021c35c86b10d6a1abc35982810cf61d0c12f80d3157e20c4560852f0842377405f81f50ea519ee00786b10d6640943bc8ce680f70cfc07586b10d5a408c00786b90d6a1acc33d8cfd1c12019c297884f0e5609f46da8abf04c234b402480af214a01ec810903f2102354c7008e0709662e92457c00f19f203ac0f490f1206922b623786b10d5a162c4444897801e20cc67e4895801e1acc6798abd19cd224638a80be9113005431888330d721adc35a86b3050206e4444833f112222542978da9157a34ea44ac6b10d662e4c55f839504be3482448c6b10d66367c6968e09032614bc4d248898d62379c6948d9b1bea064c1ca852f136118c600786b10d6633e467e8cf3204a0cfc318484d809240d2419c04900ce43323a1c6b90d6a0a0435886b31a5a34ec2978abf1a4a1cae02690348e2f013482a4647801e1ae435b8d15204a343c679922719f2467c0dc91d719cd0056323800f1a06005404886b30d5e1c5c12c46478d660054357809104b20094323872381da1c7623680ca8c8f1b2c35980150d5e024412c86470e2f039420e46478cf2176c00786b10d5a33dc68a8d09204a4804687441d804a083600e807882df449405040158cf21abc359820d002a47740e48e211ba237b471485f90bb6387c42685cf02e62ef200ac41d1b1200540b7441d802a4702106c6470d96477400786790d5e1acc2ed820d1a0638846e88e1f1c52019c07285cf0bf21c74426420d8d9619e42ed864723ba19f410683190d660cfc20e8dd91aee391c89982f71691107632386cb23ba19f4106831908391b364c883751341107619f86cd0cf2176c35786b3083a37942fc8b88883b1abc35982f71aea35ec444841c8d9b19e42ed86af0d662d2c5a485f91bca475471f46478d9619f410683191bda37246b682f71bf619e43568df10bb62ec43668b86841b083436591dd0e4619e42ed871701ca01a435786b30c8e38846e88e1f1c5222442e785f90e3b2ef40b889f921e201e2323c6b10d5a0cfc3238e4724461b442c58e428c8f1ac4356858b067e1ab435786b30e3a17e45e086d10c8d1c7633c85db1c7e393c297871c8e471b2c106846d0e4638847218e47067e1b4491147238e46388c727833f0bf2191a391c6790bb614bc916871d109a17e4714471d8d621acc19f922723c62eb238bc00f0cf21abc3598cf71a06342c68a833f0bf2176c20e8d088c5f14bc00786b10d5a1acc90c8d02841b08340078cf900d210d684a90f1206d08366f986cb1bf6118c6e48063001e33e40728d8300d208348768d9b086a18bc05f80d1216e34a2317cdfb08c6372403186b10d5a1c4c3ff878b0c5e)) (q (ReplayFast.packedGroup 6 0x222614492168de30194378420d80c6083242bc089230d202604591d8889b0a54226480580ca4552401c46122252006042918c8ffb015c82947f98382477a3fbc1c123711fd60428856801f003c81247f380ae455a039c05f00e501be02f806e80eb017c03a407180be01c203bc05f00ed05d604381748453018c11440a1810a0282123c089048d05de043817682f7021c0bd43f380ca0fca1f8c06507e10276042809c87df01941f743f780ca0fda1fac06507e905e60438178845f018c117422b80c608aa116c063045904e60308138826b018409a413780c204da099c0610265108e0458422813f021404f424981120922212c08b08491a9e34386a68fe301a488247d590021fe23d9c8010f651f4640087d48f2b200c8e7477f90061e523b8c77f0ee11d963bf87648e6f1dfc39b47298efe1ca23e0c7d10f811ed63e887b48f5b1f443d647a38fa21e8a3c9c7d10f251cd63e887348fcb1fd43f247a18fea1e823ebc7f50fad1fbe40487f68fc320243f0477d8efa1fca3efc77d0fbd1f263be87c88f0b1df43c247c78f8e1fc23eec7c70fb91f163f787c48e7b1fbc39e4783900a1e0a3a0c8050e8119c63fe86708ff71fec33847f78fee19c2388c0d500be1c42427c33f03920a441bd484d80c6445a418c0f500c2438240ec55f21051b5e35686d68fff0244832479b8122415a216c093085902be04680ae8b7f1a242df42e98d1a0ba2119c06b046510be049842e8867024c219460f8d5e183a11bc06b046d08d60358234847301ac11c425981220962128c09104a1094e048825284af024412b46db8d5a1b6a1acc6b306b11b5635686d48db31ab436c44cd8d1613322a7c6b10a9d184e35786128aa31ac42a845538d62154a2a6c6b10a99050e03481428103019c04040ad811a02b2055c08d015502c604680b0828301a40a0413f80d204fa2dec6890b79171634485c48b831a242e045c38d12170a268c68b09a1132e34584ca899f1a2c26746118d5e1842306c6af0c1901f6033807c85cf1a3417342eb8d1a0baa172c68d05c90d7e359835e86b71acc1ad43578d660d5a3cbc08f2025061e0478186830b023c0c2418b811e062a2aac6b10aa91e2e20d80be8ef71a348244779809a409a11dc06b04751dde0078d0e8ea7003c6854747801e34223a1c00f1a0d1c860078d008e2b003c6814713801e344a0dac1ad03691c468a4806e8e1f186436347098c461b1a0dac0dd03d106ce0da86c503651a9e28f86a68deb0a2c06c8395053d1b2e0e4806305ee46222b6c56f0ada46ac1c146478b16163425285528c63441c21ac7c70ef5089e179874a841b0a540e4833f215e0e0c3a387ff0eed068e0e6874a831b1df43cd40bfa11e005203dc023005e08ca03cc08501a6098c021809c802b01e400a808f001e1ac4359807b031a008c00d90951a16340c04590cf0342063c0d190ad001e1ac43568cfd19da452c6738ceb051601840e68041041a027438488050e2202fc23090231a1d0836007825b04be45a467c407b802a003c21a8015001e089c03c807b232e223c00a820d215a003c67e913919da33cc0e683951a9233ac0788145001e42b4676806101161ac435690cf031e078439d873d0ffe1fbc3908715026a02fc269845d08c2163c687407b802a003c03d8435841a340a113c20d1a1501ee00a90ad0cfa0c6403c807b041b352411380670d721adc866820c80f742b40078cf719fa33b467982f7072a28b203cc015011e1ac4359818d005e01e435786b304b101e600a807b0d621acc047818d0036008c8b880e900f2003c6858cf90bf21b2c68a42278096023c35c86b70d621acc8bc420d837a433a03dc01500f60394033808f0d721adc35886b300f242dc00d804b22ed01ee8b8808f001e1abc3598d0b0d9634542fc911119f1005600a807b041a089c0078cef00d610d2113cd891afa36141ca800f19de456c6c291971b061ae435a8d7f04fa0974503420d80f600548cb86cb23b901ee1138015041a01ec6ff800f1a06038c8cb8ded1c4201ac35c86b70d6a1cac03c8db904fa012c02490f1009e09746ac8d330c62387203dc00f1a06038c8cb806b0d721ad403d4227841a00540358435044d04f603583070279089e113833f0d621acc51b800f2061089e113801500d6465c106800f19f2038c6f98de70d721adc35a872b00f209f4025804921e2013c6a78d291a4a37bc318c45b032a10e44bd4227841a00548cb806b0d721ad407486cb0c62191c03dc22700f641d2323c00f1a16474c68a4631841a03a400a919700d6003c67c90b7002a0834007919719f2089c07486b90d6a0a0c154462f80660fa2113c06b2181083600a919721da08341138e211bda18bc71485f91c5237fc33c86b50d5e19a471385d31c3e197466d462f9bfe368c06c81bf001e340c8cb888f0d5a1abc37a8e1f00ca0e9c05f87130ffe1e2c23786590b8e389c1f883fd212e3872122ccab0dc63012113c20d002a465c00782271a16369c31780490e1d089e00a820d044e0914323833f0c621c3e03591588cbf07dc1104647a32e37ec8cb8de71b360e5490286b10d5a14bc3a94245802a083411381c9232e223c876806b0d5a1abc23786550cb6091419f91590c631adc35886b50d5e1acc025804921e2013c6a3845b134a26a420f89a2848b379c6cd881d1be2) (ReplayFast.packedGroup 6 0x40262e685cf2011448603591198c8a176288bc3610d8d405e1b49016a22b099415451138ab61b1a888c11120521d8c3d68e4ca21f38fc814510d80d601a41c282c10631442e035806905720c5255ec59f0bad209634c8abd09b5207e41286ef103d38ce35f8e3286f7070c1bd510585122252113c153044d1bc6378822aa1fb096412982c121f70d8c1ac50f98ab606f2879c3a107f60fba03ec29704550126024807c882b013c20a50f18b4e174a877c6d30cb143b61d4842ca1d30a34069911ea1c7080411950e186ca405a86cc52f02f5435625390d187621a12097c1a5025d036e2ac84270afd01f606d807ca19b0ca451450c9834e04ba863c685218b11cc30283b1085d43063f285faa1771f943df50b78fc21d72859c13f063142be32286d4a15b127434250ab809601fa852c3bb2147166c2d95095894a13b2849c3b90bda16ca841c6c30d8206e40db8051015d4206215845aa0cb167c2de50578f461f626dfc5bf0b7a016c6df4db58ebe1f446da82d0a0a70afc08d82e8a0a30dac31380a9050141261e383d7006940fe747903d9f6e40de1ff8fb89b7336e43ed5031811a02447efc625042e0a0a3d8c7a70f6213727e3c10f1c993d5e1b790789157147c81542f39fbe3d5c1798fc6913322ac446856b113122ae2b3856f11551dae30a876aa04f1fec812c7ad0969408e3d687faa04318743634e299c521d8a809c7d70ec13f4e15982d09f5b3c2c0c98eb68b6b166c2da4f49871e005277cc59b047e17f2778c41f0a65394e28e90729c73024c04785571c71393e77c8eb103263bea17dc69d05f5393624984f7096d391e0148019024d391611f841f1fa63d2417b8fac9c8712542848111096e39061688e3f8eca1eba690c08d005200640478d21036538e624f85529c6b00e40374e339aca0a0a3b7c7e50edd35ce22f8d729c5f024c0478cf9894a16042aa476b8126024467c47678ed61d9a714c7ad096d389e049808f094a154a711c03900e2462c3fa4e2183fe08d2533c055015d297653b8a6707722972102c205040e1a1270fc685040e1dca70ecdc706d602b2707c5cf07e9383604584610f2938261aa81849c0f0994702c1f904a1338e67186df0dc630d2671cce30dda30e2701c4a51b3138062cd85b69bff016c6584dfba426032c04787729bf31ea43f14d4d9a9a0fba6facec902aa3ac2211c52f084537ce02b812a9be3071c07a81749697011c5a54115881212cc08a80708e3703c407a8eb2822b1c6c08a4def88ae02bc310848a9bdb01848db4deb80b600d26f3c1f304c243d26f2c0a70501377614381f304ba091a6edc4670b920fc26ecc355070d289e1aa8250944b289c51485e91449375e2cc85b49ba7124c27884b69ba312942a7412f81f20612094c12f003604a26e5c49f0995372630a86c687d7169410985be87c30f8400f83ea9b8f03840574dbf87520f8a6dcc765059d36d633685b29b670aec3b94db1893e133a6d6c21705d136a633f85bf0b7a016c1d583e29b4f12742664da387b2170a355c6ab20511db63d4876c9b3f16843064d9b8ab636660c0854e9b2b169401a4d93823e133a6c8c5a50b4600d26c7c49f0a9936361b186c6913b0484174486990d222726c5c11303391cc63b487309b1309343074d858b4216fa6c1c7a10f7d21a63778868868f0ad41a34d81811602246bfc59b0c0114e624a85389afb018c3c7911b2172447c005822a9af7006c10e4d798ab2154a6bbc05501590e0e19f83829aeb44c43c44d73874e10146b7c3f11adb1cfc0394d6b851a0a647784d6981d61c726b3c06109b2200c826813886f70a2c1ca837a9acb1a3434482229abb00fc06b840b00e5356e2d3860c9ab30a2c1ca916f086a0dea6a9c0d3087201140b74d4f807e0ffc1f88d4d8e7e01c26a4c66708de194a6a3c0ff231d15fe2bf84a50a99351607f81849a87189c22d4d3f8a8e1e5a32bc0c50cae169c32a4d3b843e0da410f8221057a0b9a656c617195934de0c28189020e153269ac417010134ce333848c9a5b16b43424d298abe1b1a693c08905224352365c36905c907960448291067e0792114c2f70d96432c1144b8997120d02692c9a907c53486095855f037134763de85329a37192436a4d1583e246f486282289a270ae417241e183260782687c02f0249342e0388d09a316027a683c6190c25193e32786d49a071b4c2c64d018b4216f267ec61519f319043084cef87160e341b28cee99ef01a40654cf3867e07240ba4cef85821dca676c36b0c420a0a675c3a107dd190e32180ca99cf134c09f4cdb8c3e1b1a65bc0f7028132ce034915e996326a41f34caf86161a12656c5a10c25324e15a8340989f0bb41c34bc1a36607820d7c1af0d8d2ef607081b108aa02b25d8c03307c92ebe8228220975b1a1c3634ba58512172c32e9051045517c611587450e9a1e0c3c887df07860fcc27a85f0971b136409c4b898ee219c25a5c4b302292d0e82e821c96771b4c2c74ac38aba1b1a560d045044909fe3f7875c84f709fc361827a957f1b4c1c64abd8f6a1fea418d0eb1061290619e8386946f038422980ae940b186c14049a9875a0eac34249a580de431c41849a3809640ca4c8c0eb090d22be0a68830915b44641f84897831e07aa379c06b0de505be042816e912b018c859489380c643e2447c08b243d)))) (q (q (q (ReplayFast.packedGroup 6 0x1bb43718bc3193e336415a85d50b36337c30086991ac51a565d486df173a2ffc61082b50d2a166c3ea87e30c012ea6612902d1806166c15a86010baa1f8c61686990fa92e865d086ed0dde35025d0cba10dc21b7c60b4ba1986e1bac60d4b798d62156451284270d8e099c5bc86689713300c3708bf8965f07e42e149a799e22ccc3718afe9343382c597841b0ab237442a78491134e08f436c86d506de18ac2ff87e30fd21ea43b88c931712268437686ef17691db65ce8bcf19261db483149a7847a1b6436a836f0c5617fc3f187e90f521dc46498b8913421bbc4d38113096e11f42798ba093432e544d081131ba52e265c886ef17512cbe2138e0b17122c1e58386ed0dde2cba583caff0dd62c1a57dcb210dde2bea5c4c259004a1204909426d82de382c2ac854f1ba245b4596867f0cea12442ac86b1047a1b1c36c86d504da0dbc5c48b9b97361bbc3768cc8973730543758c2e971319142df8b9b0dde325c5d98cc3171232f25cdcb9b17fa307c6138b89856a1a642cc8b88965b2c143778b2c9c1715646d5c54f0cea1ac46c64da5863a3f4a6cec3211fa535ae10c85c29ac71f543f14d61990a1ba45f44d5798ae1ba45e54d518dd230526a0ccd10dc6305a69ec111022622f269cc1d9121d232e190832d119534c67ff84bc9a571bbc3738bf29a231b745f9416f82de270a678c6ef0dc22c2a671c20504b128960ff825893eb1b9c67149c384b200bc0c2496d8a0a141c2788c4892d31414278891a8bdf13ec496447f804a032a0b7c4490ab2109c21486b1047a024c20d843704b60d8c0c1835504961b1c34386890db2207c0658035019a00dc07680eb0886039c23f8481050a1954104805702de289468885ef12d2028438586ff1386065c4b649c39b4a36746ae8cf092d334c46728d391a8234ac6b581d100be27d22f7c113138617bc2cd86010fc61f442db83bb12d134466b08d5719d2358c6a881d100be0a644fac4690cba42a20b7cdab1c4a392c69e8e0b1a2239440e2828b00be11a40b745ef8d121a1c2f789f493871a2434389f3138617b44fe48a991521b7445151d98d121b1a8ebc4b7063619bc16851598dba2c2a3a9c7530d8d349e0e48d2683cb07240f2515381b24562719c6bb1c6545060718080a1d302148744d67839e359a1c1c291070508a614a8228a1b31a048eb4eaf80864502206ceaf081943360e590d8a15b0cbc86650818ab24202818c68b215937be0708dee9c1f119c70748578522215a404c45f1011201614988049007019440148018072200270ec55723bd380e02091529b3f038470e4d858ab6380a5dec61d1b091fd606787f491430aec8ec489b8c2e367a440c3672061212e0288bbc8fff181c3ff476f910622043b7884a90a3226c42888a10edf47bc3b78d80a3c747ac8f1520788d610c2902c431085e127c900c3a9099d3666218842f00660ebc6cc8256a3ff173c37851fb8b26078a8fcc46b085d47de36186c123e706048f8c54f0d061dca8f7c08701120d1a8f5c0c523d3094c019842ea3c702bc8f0c01d04a5477e0c091b2a3bb0b0418851db8a36132a8ecc36106ad464e017801b044535368c98001001a35328ebc35906be0d8c3ff51d58f2a00341f751d38b42185c2df48558382053442a51d181ae1bc28e7c2bb06c20d628e6c3a107e502c607080b0a397097437a4d6f88e6182432946f19ade1bc28e4c4750da6162a8e3c4a50b0213928e1c5811ba1470602b812ca37f0ef47004e6182c639828dcc59f0ba517be53085ef1545296e1de83bb14b546de20b8048a36b07e411051b3893e153a8d7c5ab006946b60ff8252a35711c42a4858aa34f03fc85a51a592be25cc1058960a33f467c5f484f51831467e27884fb17e546660fb82369e0346940bd4e6b9cd6054c780519789ee13f42818c8480fb173c03e5159832e45628c6c68b23171a1c29551898aba133a8c3c67509d945e624a84b4a2ef113c363510583e244128bac52d0b0d45c62a481868f370d243cd5169843a170a8b2c2ed1bb1458e3418318a2c3110c243515d839e136409a515984c602728aac27322a9455e898809ca2ab005c01282dd0439454e0cb80d1013d453e21c809ea29b16f48a5c67f099d452603585d6a28f0bdc3fb514184c6028289dc61d20c9403611f900ca25701a4801c67f09d940061b281869fff1ebc3b282d49ffb035c14487951bda1bec001806e9d4b10042038ea4881b40047fe840d1ffd400620490029d5f0ffc202840320013ab60fa88949d570a3c8954ea984e61fca753cead07f63aa23c5cea71d551d4e0648067004e44043c587529d4f3a9c1fe8eaea007102c80151398dd2228a89ac59f0b7d405e346901690ab0a5442a4edd9dba3d840ca8ee29dbb065c0c88edca2670d941c5512f834e0492731c6e70dde21c272bce571cca39540c98e629caf395c72c81951cf1395e0cb81911cad44a630f8615085d12e634e84930f6212e26b7c013000a35ba412c59d1049449e30e85bca21700fc03883c18782432e3c186fca01335d404f50078c4a1b1a802c11109793f3e198910a9a9f0e846a74fcd84fe0b3a6ebcdb91bad3cd60a78e609df70514739422f845e05940a681591dfd08be1178f1102a63bea117c14702be3cd209cc22f219604e27e5d0051f9a3f2c2e48fcea00b402480285cb200d) (ReplayFast.packedGroup 6 0x3c841a586cf1e3d36d650c841b134e36046d5c09b0ede2e3a6c0cbe30dde31c250cc26d14321b845074d518f4210ea3d2c6ef15d11246089843f0f3e1e943d487370976362c248816d0a9d330637386e90dba35445f1809b19821dbe10583bd0edd354636e86e915a9333e8fc854b8066007c2a546338b3a18cc2fd49c381da0aa2398c73123c2478c4e14c738cea1b1a634c9ff0dc227b261bc9cf0dc227225d4c9f70dc227a25cec98f0dc2262a56ecc6b0dc231d2501cadd0dc22da45018ada95bb2b745b68a0384160acc16949f598d21b8463949c386ca06044d0c12b0375220e136846b23d11cc601782528a970ec41d4916884db0d8c359809304da1cc42a58bad0a860d6c3b982c1071a346c217802723ea032c07082808a97333c41d854b0836482437290231106210e42188a58dce1ba44d94883a15e21744388a5690ef404c169487182261bbc6628b7f0b3a0c744298fd290bb044c37386e916ae304c6ce859d10a71d843f288518bf618ac36a480d901a1ba45d44845908a0b4a424c27d0502211e0298814908b19bc25d481581c202b2405c7ad09791dbe8df9057087d1cc613683630ede333c3988b788f472c6c3738b188edf092c136854b06c6202c398876f22da08f420d89a7171e35fc3f387a3102a21144f886e31365211620d823d171e35fc3f187a90ebe044c83986a909de475a41ec2c1186d205637786e117c60ef421d480b90762054136824b1016152c20d823d2412408c37288451086044c52b86ef198a2dfc2ce82b3063a20f430048458dce1ba460989b316ae16740898d9d216e180240ac23d04da152c20d9209215e1b9440a883ba0c61b9c6a84815a046205440b883b0226210e4f786ef137520ee41d8c1916fe32fc159831d1afe20f685b82d090771bbc6118d7f077a1f9c41cc7a30875205e5f086ef18dd205637486e7204630444d98b5718262f646bf83bd02260c842ef8db50fc5204e5f086e318ed203650186e113dd1dbe405876f04ca16fc1d891f89017202c01891f89017167c2df85bd04320ea4823842e8ee312b40c1854e8edf19a423586588e631acc34386d9175a1b541a88541218d1b961c286d88a97156c0c08daa84db0d8c2ac816f23e6066e0b7826d1bf20d8c0498479033509b61b186b30ab22eb4904816f0ab2363434483630cee0d5c8f8854b02da1acc5d6842701260e140cd80691cc609b427680950dca44e44328871102a21ac424885b10ba166c6c582b30d22124c39a87fa8dcb20ec3748846868b303c8058c0284db005c01282230505066e8fa8de5019505be5ce826d02de1b9466c416f83362e840b783450dcb066c5ce855902de382c6c683550d0e1b6437289f50dba22920cdc80b19b205bc4058731047a066c3b788510dde1b8443b476f82de202c1a2c23d0e62066c3b78b9d138626820cdc087010a204c42188391b021fa439b877103360d141cc883c90172e74213816f0126382c1aa84810db2032c40686e110151cc60438085108a205c44188531b161cc48f74d8d8d663632906c6ad0d09179e2f38a9ea40307740eb894aa3bf11ac8725167812600d409292009a7334e44da50d5803e0ea46884d938aba0f6c6c94d11899e03e4092416f82de2e72664c6c70d0e48225cecb9d1991334652f86ef1485322e64586e31a21322e5fa86e91915333e6958d60973b43545ce8ba08dbf1b9436f86dd199d1b964fa8cd10dca334a5cecb9d186b30d437686e90dde333a61acc350dce1b9460b4c35986a1bac60c50d5a1aa477a89bd1370dc6459a8efd1df24134824905c6e70dd21b7460d5209a4121b8c3778cd2a41330e43708c18a3bf0d8c3598445175945662779072a1b7044c6434c93981a30ac60c8c0116c2125464950d586c637e468d86d906a241de2408dfaa0c730c43778cca967b2cf43749158967b2cf43718b08a047408c37386e915fd408e59886ef1611406e00f812a9fff007c1114df9804e37e2725c67f0ba538962b0836b0d6647626fcc0c921c91b6e1c286da999311ac6644dd18f5a1f626a0c473199133c68728cdf87620ea42de4cd984b2081c0fc85be9993096401990e4998719fc2724c9f87a2419264bc0ff030d324e80582b30b3a41c2643d00b20ee374a640cdf9096d31fe28f84e498bf03b41574c378d0e1acc34248c58226044446249698a1225a2614c3af00621a1c35984ed21aa0b048c74b9d8d0e1b5423990e5075e0ec45ce4bc3806a0b245dac4a90d092ece24a853920ee12d25d4c6dd13792e9e254813b09d922d6089811111692e76359868506a21b623e5c5950f721f2a0b7c16f04db02a4136836b21b6109c136920924392e3e5c786e30dde33025c7cc250dc230422ffcb9f0dc22e52136c5590302406c2a7416f82de09b4705841b0bfe2de65bc86e30dde321a5bccbe90dc22fd22ffc23d0db21b541b7862b0d2a17fc3b648258dde31fa2ffc5ff0fd21dc46498ba70dde2e3a3b6caf90dde2c6234acc810dde2fba136c16f1c1628942ac854f0cfe19d42488dd1084e1ac411e841b04da26844d38b790caa1a5412c81f90b860ed41e885db04b61b1c5d486e30dbe2f3c5ce8bff0eda30a427982b50d9e20925d4cba9176a1bb45e98c2d176640b25dacbc318be337c5d9c2b520c6167434c90229753300c3768c9e8d2b08f412d86c70d2a)) (q (ReplayFast.packedGroup 6 0x3f32438c19b1075204e40990a290a70eec8528813a04a1f622a5c61d0a95066e409861d092204b468d819b0a95204e24886e5215e04b4359841b13ea187c0b788530d0e346c4d086d521ca18ac1d783b10d0a0ac4614881310e2166c2fd87e30ebe22cc4bd876f059d25ee1058a0691671bbc45991a512f522ce0898da5146121c643888a58dde293a438cb7b1976328c64a869d0b3a12544594813a15e106c4098afb15fe2c045818aef15fa124c805859b0d3641c2429c12d09221b944298d1b21ca00c41d7884490bb32fc3778c2290a7408c096849113ea1b948578df9083611ac36a862b13f2275c2cd85fb0fce1f0442e885313c227bc80589e490a7044c438885312fa30aa42ec85d1149275e4ea89d719aa1a6c5c149f98c3e0d944d0867720ed05be30f812d1bf2024c0b78d1b23e927d6248812d13e7346c21849d98dd213d45fc49d793aa32fc3778c9293ab1b9c3748c10887b1e843f291bf087a10fa248c12d0922187c90349cba3da32aa2a0c5a5165d124690486870a8212442b889a18d6643824cdcc610dc2315a47ac05b07cd066e2188e25033505be0cd816f20a115068b688f5025a15042a5c54b23bd150624888f52416269c222854091eb063c096819b240d201e08788f48923481c096c12d0d761b0430f88070921265e3748ac717d62fb45a8820b0bbe0acc1908dd6892312445bc4987821a24c24c1c6c123ee36644c0c4730da91246248812d0d821aec30f8806908b463c27648078d661b6468d86d5085e43141d7854f06a61a123d2c23d1afd1246096861f0c42106c4c087a518d2187c3608807108a260c2488adc9307187466b86e1197921163108aea8f4b04b4310861f1302269c3d28983130e082c1de91bf0fb21f6c3d68765108a23143708d3c932b390425e4987825a18745c74983825a260c37086e30c3e2f624c1c61f1b01202e40587d88f4b04b43d286e10dc6188456647a5825a188456a86210f492606360873123ed04b60968427012612044bfc81f019525f615981130b3a1a6c2fd87e30ebe1f546ce84931801214e5b08b5b16a6167424984f510a525ee4bc89989167358c2fd4853990217ea409c6ef14450c9e19388ec8fd317142df83dd1b291e7e80982d48ee30d942ac8771084e060434b854f0cfe1a0c82d85c307ba094c052802524251e76340905a8edb4824394c52520e515c6394857113651ca637188128d9f2dfc4598ae6814b02944d04541971e044c3678541041648243b687610fae38041dd87290dc211f45e5476d8ede0b52394cc1b0ec21d8c3eb87ad1c02374c1dd8b890d4e2f4a2a0c6b3067a15045d6902d0dc22b32367c6e30dde2a720b5c7af0e5205aa21ec2611afd09b60eb88f0825b09b420d812d215e1b943cf8ccf0d9e10f44be89d913ae265c4d789d5130e082c2ce8852887b09b40968ccf0d9e1b9420d876d0f3a2b846318b7119122fbc105809b12f210f43b0479d948e1b9420d879d0fd21bbc56f820b013610f43b08b6f12f30acc18e82ce887b1e8421e48b385660c7410582ce8fd3166c56c897f16cd1e763778c7c8edb09b4667876d0d9f09b4096879f0dca42bc3ce87e90d9e272c4c089f9133627cc4dc83bd04161664159831d1b7216da367c79f08361b3c4da8979135a166c4fa46cf88361b943cf86cf0dde26542cd897b1306044445989f5841646fc50187d2932b1e7c4f4497b8b3625ec4ca897f8416214e159831d10a60b3a367c6e9136a25e44d686cf13251fa63cf89850dde262a3cfc55b0d2e346c6cc479d825a42bc136841b0f3a1fa43cf8bdd15a2307c61383bd0416026c2cc843f20ae16da3cfc41b0dca044c3778cbd18d60ef4572809b087e1e7c5be875f1b4912461de809b09211fa6136812d0f3a044c372841b12fe1fa44c189f5077a35443b087ab097a12ec277866f0926471c169820b159127d62cd8b4f158a0acc10586d505a618ac860876093071b9420d8983077a35443b087ab097a12ec277866f0926471c16882d3063a082c55c49838dde166c359841b15b6082c40b868708d610bc36a83af076218ac34285fb05621f8c3af82d28fd3106c136812d0dca1e744bf90af13ea30742ce86d50c5617ec3f187e90ebe1cdc4c149f58dde2a4a441c7e51105260e089898313ea026c0cf8a1918462d643b78fd2943307746d28b7a93eb2aec6d28ace93072dac6d28bda92ff42bc42e479da15e106c3ce8b13156e2cd459b83bd0136166421f879f0fa21ea42d985df0bc22ce458790730d4e13bc8308b228f3b106c4bf859b13060ef44fa809b087e1e74501c7e110a127d655986ef1569260e57b86ef162125fe58086ef1655220e31585fa9073415c851476f86361aa2096cb7911061a5c0968c6904da333c13688830d2e04b45ce841b0ede30dc5d4820b077a46fc41c87d890271bbc4f8476f93061b844bf46cf84160acc1908db9237d1a5e2ad836523e504b6096916c8a870ebc868412d84da333c096454195da1b84573412d934e044c441826d0836330450c8db50dc204b436285410a861dcc15882c10d2e026c3b78a928d2f1b8463789f516d2280c2cd820b0d2e1d843ae87ef0fae124c7008c65077631fc61d412d84da269c6da8a1908363304089818f1b561b8c5ed820b0ee209b4359881308d62eb42178033003e0ebc09682250a9e) (ReplayFast.packedGroup 6 0x36561f1901d0b8136362538d8c9143094c1c688a09b1b1a243598b6b0d09361608e821b05d136063448ae50c3a06a46d482e90d0a168c80e4d7f885e007c6b1c12b01b935463de87a922f1324e0c0855b06ca324a688c0dd00aa06ea66ac567091d333e20f90150a6e19ac3514aed83020d94168855b16222f941608aed107933065f287e720b6007401983e30b8132f682485bc99772fbc2de4ca38b3e0b041b286a90bae46b4181835690a31acc1b28ae50ac22c444288ca308f61962651c6a9058218746d48729107a1ffc1ab91c9060a13b264fc38d06b12ea600e802f175132561eb85c099271a0c576c4ad0fce00745d44ac786ca2ce40c08be516221a24359868515da0b24824867b1be617023cec36505820e1441287310dca41e456387ff09c64832193c79d064e16fa644c29d149931fe0fb85d690a318744e1866885a30b444288c348c8f0d9435981b921060234062906d19de478c3234ad9871a41b2439c4a515d921462ad83650d662bea3d0c471085d1a5e0c0855b0d2e1542168c2d120451a8e2b2885085a30b44190c9d70dce1ba460242d1959e0c84168920918c22a6c3778b1106ca34ac61a88171076398c5b08873092a152c20f82b302da40543df87a10d460ed421d46a38c3a44ec63f869b1855152e30e8c290f3a0b1c164904885a30b4435186a10dce482441d8c61159e1ba461a8bd90a96107c19a8fea85a3482441d8c61159e322424a86e90dce0d9461a8b5715b22f6430e82b30d22107c63f83b505a131861b2868918c1322637486e716222fa263fc79d0b7a05b42cb90712029318e2cf85c09687187489a44b58c3a1712190d023159e322419086e713ae1b9c5888b4317ce125437786e71556107c25a8bd096871b9c40b432199122b3c6318b11064231bc62b8ca919960edc5a18be722f12d0e637841f18fd0c9e02d8b4286431ba460286e917b22d5c1598321064e1ba441d841f05a210fe1db8bca85a30d948bc8bb30f561ebc0b687a10eca2f9421f82d1059e0254085820903761b042df4c89962234ac5888d609903125420f8505096b0edc25a8c7f88761e843d54c7d892a14d206ec1b7037603740574c6b892a4052634c01d00660f8a631c3650d124824630c8250e6230d461dc38505821acc37290790c921ffc2c384e30d0930de5e483b717ad30a65f2905b0b7d309e344859f0d09308e63883b718b12fbe2d285a3166d2fb62c08d8497cf2f9c5be4a1b8a0e0c9e285850f123d0c9650d8325064d2f9e284850d18ad2dae0be8181011e16942d1904716d62cda5f2c6810b4a1f9a5d4c12b16d12e76654849519092e0e25d8c8486570cac4664b7d92a62484282893291d72c9447588ed064a23ca5bdc32b15352dd6238858c96e30304063848c96df2b64589496d811e00845b34841805e12bc57644ff96560d5a27ac4f512da246c499919718f513d627f84f5108113fe63c8c8509fe310227ac4f50a16311a594c08f00561f9a0d1cf531f7a3a6c7ec8f271fba0a5417b814701ae068a592c8cb063b0c7452b484198ae13cc64c4317827e0c5a41fc841107e2cda4c0c47113012c7e58f8b290ace2c9258fc56b0ad22c7a5b5c58b2255032606180c909152da61b2867a96cf0d641ad809116552d46047809106b5246e28a84fb0a22246a59cc0c103da348259bc365165600d459ac17d0fcd2cbe1b28abb02fa2cba281cb350a06145c6234b35923e13fc49c4b2f86ca04fc4124b2d818a161a595c2c7059200d249fc08f011a06ea47dc1ed03710c76195831d065223ea492c93f083e249233dc1b70cf606ea591d1df08b52c4e5bf831d18312c4635983650abe2bec61a8acf211a1212587c33320551a3e347869116e90ece1d98034904b0b041c2882506312c0e2c3847520f11b6e35982c10db60e141ab87ff0d092bee344902095df0ea42174aed8d121acc16385a50d092bae2b58bf695cb18745d64ae1898241ca56ec16d20291e762de879d0b892b6e24e851d09952b66190832b16ad2b463118c9e959f1a2431189a09593411410e4ac785820d941ab8359235a05f48594abb85820e141ac4771847a1cc6160838506ad1a5e2ad86970e62188c3b84ab98f7a1ecc24749f9893a27e255bc7b30f792ad63108d8c956711ac50cccdf085d04b60968a19240e37e4345861f0aba268423590e5006600c400f83af22cd2866096849f0aae153c70e90d523f204b470e849f0aae153c21380930886344400b92028c671b8c3198c129407082c50749f98a3a1392367c6cf183127d652b86ef153527ce65486e11971275e65486ef1819265e018801f024925f62b78569193120968d683568fcf094c3b947c185822d8a34ac20b14190b4e3af87d105a61a542db47a38dde27ba3cfc79f1c011a561da810b099d150666986331989066e2ab849f00b605be02b84ce825b066c34a816f033604b42a090af16f1150623590e5083615043158c290f4620945f647a38b3a17ec3f387c114ea1bbc5f3900b17c9150636a8b7889231504129416f833604b43d1897d13ae2fcc248819b0dca42bc09689f302de265a4ebc19b0dd21bbc642497d8336322a438c2c106bd1e8e0cd87a28923152c0b789f28337066c248812d083621c43438d1b21ca10c4614861f13422cb44be8c1518122ff486d89b892fb1bbc54b48b38566))) (q (q (ReplayFast.packedGroup 6 0x1bac37786b306ca15845678a5496230cc458849f395b227ca455c41f115515de44887c50aed2ba65ba8d1c84ff32ac13f8ae8966b0d940178b3484ff166c5c08c9b04fe2cca4bccbe917f22ecc27b890c84ff082c15984970d3a09fc4bc4be5896230145ec908d05a12f3658186d8978b1a74159827e976730143d28bd896d3157c0908b6897531a1c1b2850b05762fc256cc3650d0e12940c08ac705822fb42ad8e2715b12dd6159869d0fa91f662af849d0a3a133408c918f09d11e4e3c987d896d741c48054b638ac22b3a5a7c3310d512c4609082e6921324243d2434585760d945f18c031866245c56d841f092e159c090834505ce1ef419887b3091e2d8a56dcbe3181e30cc48b8bf50a121e923cfc51d15b6369c1da810b0f3d16de1da85b6961f15a42b5893695d715a45754acf8c3e2eb2562c59b0bf927ce5628683093e27ca563c6b31c3e1f9a562c55b0302366c5ba855293e7156c0c0836520b627cc3bd8331193d10a62148b2a9573141428489029487158421383650d662ca43f38773003a009401782050196127c05244278b06109c2a849f386ca2ea43f34983892e159c8c288fb956e1372455c539115342ec2fd44af806612ba450c4bb1ba2428a44fc2b3063e390a445cbdb179a320460f487d978a24145628b4f0a0a0eec409c111063e204a43dcbeb180e155c090818116d10b462cd82bb06ca291c2af812105d22da4104816d05a21f4c2db83b914851e9620f83bd22f22ecc3d5816d0fca1e943b944d18abe048426882e910a3016c4d483e4864f0d940c0855b19260c9c6cd85530fce160c164842f203619ea409c20b1a611b7e19988aa8a97125c2a54697983e2ff41de8d512309142e35987e70ee600bc285464786ca0aec59481810ab61f9c3b9801d004a21cc47d4633969e2f542a5c56715724612285c033095e0812168c7b90fc2333a0d4c3bd102503261b286b316222b3c34b80c903520b4489b82bb0c8e2ca46c2863302da05f436f88a90a962144645887b0dba31bc2858c5690f731c42858c5890a332ac36e89f28c6730a461a4327803a00bc6b141a981921a5c5678b1106ca1acc8b68ba116f22b942ad8245092a216c20f81a9064e05b480a87bf0fca18cc8ac8bb28c672e841da8c23227618ca193c85101922e8430e836517ca0c9a428c1a901922b3c5888b6b0e5106a60648ba110a206a45ef485b97b21b8c63848518d660d940648ba115ca156c6518850835322842a540c986ca032416882bb0d6630d457d8c290ab606a4630833905cd216640b862d8dd22f62064c69701922c445f486ed19062b3c344879d10fa36045ef40c990b203243168697159e2c441b282bb1652361442d8d81185221ec445889f02da2fba42dc2bb1736216c5878ac7076e107c8398cc109de05b45d940c98d121e7435480c90665254648686ed12a12106028812a81932c4431686a7108241cc34b8acf06ca0aec5948d850fce05b40648d8110f6222c5f7889e81930d9415d87e702da361459484ef0d2e2b3c5cd885b161e107c4c18bb30d820ed40648cba961f31b43768bd8930712545cd836505761f9c0b68d8509de2b3c63587bd0f5212dc0858dc7227a06f242dcc050dda329a420c033108118b6344879d162206042ad91c30c5a216c4c14ac797961bb462a49838a4a2c3a42dc62d0ab6207c5888c93158d18b656786b30d120d942ad86c713061e7434b8afb173606048e191cf02861b4c8dc862d0f631bb454c46979622216c5bc87b1159e216c34b82d10dde1b844d3916d13962f8c20f8c8117a61a9c5c48c870222245a5f8c79d17bf0ccc3544bcf920a2d3c1598e4295eb2d5457e890b186e0acc088899490eb16f402d821c90d72bd46408af690bf1a64249902690b71ec416888598d521a243ce83328f632c4442c8b7910b21ec437786e1159e45b45d089cb10ea2f8c640854b17a5216637786eb0dce2b3c588885917e62fc442d8d8090b321643d886ef0dce2b3c731883b186a275c40b8c810a962f4242cc36516222b3c15d87b1182605b46c28b290dde1bac344879d179e3604435885f17de21625e7cc2f17be244c6058b5f190231ac24a8bcf0f7a1a9c3d98cd517fd304e37786eb0fce30a40198c35185e2f7c6058bf1190221043538bce8f630d9415d8d850dde1bac5678b110d121acc0c0855b0c8e30a406e86c71576470c085898316be2fc45ff89130aca1a740988e4d09e2124c3d8492d925a30fc27e891890e7371c6b481b889e713cc62384f7123d18b61558c17159a2d5c4868bf918263224098862d1ea1191e1b282bb03021dcc3f3855b0d121acc36388fb0c8e07b44398aed818a163247dc55b0aa2478c8f588fa8d2f0d940c0855b16221a5c5768c9f0d060b242a984711afd242628484f11211260e2ad818113061542621c513188536061b282bb185205f459486b30a9636025f7c41f0c3a41cc2778bb3076a16f440f8bee985318746144d9d8c56159436a4d99894e40726c6c1030281152e1b282bb165236145f7861d0a96449c6c685be886311c42184d8d82fa46522a0c4a70d09142e20f83b718d62ecc3df850b09ea1f946c685409b2b430c3c44d8d8b3e1a248a48685094e3652279c4f30a1a24e25b5c365057636145888cc102fa2ca45b58d8d1b2a22860128fcf114124b627c85131259) (ReplayFast.packedGroup 6 0x2c22338c18106ca1a2c24f8ac68c531a8c29b46018abe0d944128b2f093a369c27086da814b080c0529208887b0ef440591be814b029406489d5014a0324101885c814b10f428586330a1618a4300843d014a2fb41018365107630d437490230b36301410584950c8e0b0441287310dca2cd44868c3b09c204442878dc11be6357a323cb5716de1a4445946338dd22b32314c601087a02945f6850b05761a341018365107630d4374859b09a2301442c8bb3092a0ef435088a10b66042c3e982e90f722b7482d46018a16080c6b0443d814a2fb42858203190a32a45ce843d0406332c2cd88a706ca180459890790db218ac2b2906d02da14d43de87bf0ebe1f9436787710bf9180634691cf02da30d483c84d10c5622ac42c443d8a16080c665859b190a02945f68b9d15ce229c451838516fe10f4598820b0d9e0acc3b0875d0fde1f5c34d91bf186a3314637861f09ed10f628582031996166c64280a517da32a457383650d1a30d42688859083e0ef4300816d0a721ef43df87d10879180615d8b9d19961dcc82d823d05d2180408587e30f522e0a285c6e704061bbc52b44f78c8a42bc391866888ff1dfc38344298dde2b4a052c2030852029441d8c351ac2408c2cd847f16de13dc374868f159a2fe45ab820b092622ca27bcc9909260c7223fc36515760604213431d96fe2f1436740a58852080c23f883b186a1b9c37790230b363004569919f0926082c052842716c20acc34e86710eca0c7416740a589260d940c080a515762f845b083bd05661a74813447f840634aa213c3850dca41e43248586814b134433b81810ab6109c1b28b29166a1f9c00e80a508fd10a610183650d1a0aec214850b107630d426888591ac218a43748ca919321e9427b89528c5330545fc919f1765142e21482bb0d1a080c1b28c351a561b9c37784d1181a30046188be1233e1e92268c61f134110a615d83650406060482d8abb06721dea1a2ce3f09750c7e34e82b30ff50b46249859b204d09fe20f8632840703241018a930d0e03241018b8f0f3a0d9435986eb0dde30845b1827f15b21f64168427f8192080c3438b8f0f3a1bbc5ac827f16020acc35983650dd630845b18bdb183e2fec18f8c07083e18cc2cb859d183a0c9e32285d2863f1bbc10180c9171e1bac610831f0d660d945b1855f10ce21940c0849f1c3a154c2c1842f003e21ca18fc0c90dde080c13f8b010d0e2e3c3ce8b5917d60c9c603889f121d09fe35983650406032437586ef18422d8c13f8ad9103a0b463538c0711162faa13fc20301921bbc4878687171e1e745ac8bfb09fa1a74098827f09622da443d816d130509fe06482030d0e2e3c3ce86ef16b2243c5fd81310d3a13f41b282bb0d661bac6108b6317d6124c3238c070a16159c0b6869684070324168831f068a09fc56c84d122da09144d386a7140610a42af82028853216c5d0916d16f20f8424a83bd083e38043e987b90a66159409683bd083e087c7d1427f868a0c7c168868701920d94359827f0abe1b1c31484d113e645b442d82450b12269c20f812d043e10a426ec6e3153910a65fc8c1b12f615bc7d4427f868a0c7c168836509a227cc8b68b7910b6091424a841f04fe0b04214427f8b36269c122827f0dc62fe45ab856f15d109fe13f8c1a89a30d143438bf0868b0d1440e8ad9063e0b441b28a9705761a9c54388d914d229d452f850d0f490d161688a97068a1b8c1688a9d06ca0aec26e831f01921acc3438b69030205b4168908d09a213bc46c879f0dbe29fa3cfc36505762c4451846df8d3a166c0988a87092e1a5c5348565202a107c36a88830f7d13761688a9706ca0b4415d831f09ba29d48ac8a870f4a29a234bc8fb0a69137618f8646868b0aec18f82d106ca30545ec834515b220746028be9085345643d2434585a2243418f8bd9182a0aec1b28bf9068a2da4588816d03022d5c602869d0262125c80a8be50f7a306c3d9856f22b213721a2c2d1063e305415d83650c8e25e218fc31f0d660d942b08acf05a21ec218fca4d05a31a1c06483650d661b84377831f0abe1b1c214862905a227cc6078be322da2b5420f83451616082c34b820384060c6c3cf46978dc21bbc56a8b0b0416303c5c485890ace04b410f8fa8868b303c40e83448877360c21d46338d3a125c5b542d18d0e1e745ef86ef14a61bbc214831f211a2da40c08a4b09620b445224429863e157c37786eb0d0e0d943598acf174221b45cd886f0f3a166c5af86331ca62c1c5ff82b30d3a10a46058567092e1fec3da848f122510a62af8181093e290c2a98d93085118ce5b4881d122605b40c08bff0a96302a18fc633064e304c5f786ef0dc20d9418f8c0f1616245c56d889f0f810c7e319832718261bbc343879d063e2d744888b05113e302218fc6870f3a18cc1938c1317de1bbc34b86df15720c7c435887d1902240c44f8b4c863f2d544858afd063e2bd234bcc1317de0c9c31986870f3a1a5c1b28bcd0dde1aa418d881312120d4c5d44813979e2bda34bc6ef17ae2d545fb8acb12162bf41de84f1102518ce1938c1317de1bbc370868701920d9415d8adb0f3a18cc52986ef0d4e2ae452587a5148918ce343850b02da18cc5ee8bfd181213c434b4633a2b2292c24a87a50c662412193cbef13e62fd41934c138dde291a5fac64717df)) (q (ReplayFast.packedGroup 6 0x3bf25aecf791eee13647994b558b42183a5a0c55723652cfe8148e3f1ba52cde8348198966b0d941ac4b318c1210ba597cab501490bc61e9912685df0bc41778f44965312942c084ec964b051c0a28e849137190444d4b138d161a1426182e89623186c6c44b0f87a64192020c04122a50e0e0e48382914305144504429815210a2112c55b04492c361b48d8496171ab457d4b098c123502583c6231b452c160698eae96031864840417f8ab605fa1f5c62507d52bde2ab8dca95eb03dc09f4ae980c243da56ec1c31ab12b6e2e788ad00f922860e088a095b3016482f812695af075c25b4ad58c3a13da569c11320512b361b386c6959701641f14ac781d6457a55cd08b20d240a252fc649019512de24a810f096e41ec8454a4382be3c9c74d81471ea528de046809308b528ae04780930aa51e2e206878a93e704ec27449d782760c524c1c7d71769106e047808d0182106a4b6c365011e0244677896c92fb168c1e685bc8aff156c2bf489f913e17124bcc0c10f6925a60ac81451ce1250e86e86fc91ef0dcc47b457f8afe032a3d4c3df0f5124b624f84a32121246e1b5861d0ac2476243dc05902551e964be87a5195116de01a817d16cd142e12c8282865716dc43d832b0a15246637088d890cb086c432490386d206f40dc81171205244e1178e7d1df639a2484c3cd0942133a481c08f0069240604780910ee5228e04988a2863b11b42c642a981820aa20bfc17f06390d0629584e4847f08fc1a048fb809e01fa475c7ef0f6920d62d085bf115620d2465c61d0b7d21d634081fb10e9057e735815f029239d2459c02f1af522ae02d85bc914f460c0dc48a3875200d2450c0f10269227e1f185a30b7d091e2fc82469117440400a4883875e10b243ec13f062921ce34488730d122ed46cc486586d2219243dc32b143921de27784eb09e921ce15c8684884f156c213486f9fba3fb43688ff0884f12b40bf842710db1e842a944278ab6109c2a7842f02fe411a435c6e114bd219680e882510c9219e3eb868490cb045c173485b86e62cfa3e0c7c1145628b2281c91b0a05216618a884582061a1241fc5bf0d02168c2d282e9106f045c01a48358b42184c8ce85be904b0af415f80348f530da41e687a88faf0b0c3eb481380aa28da405c3010d091fee26f86848fdf031432c47d9894a109a3ebc2c500691f4623684868f830dd41bc8a348f7f1efc48c851518811efe2878507123d1ed6243846f0cd11ec60318ffc8f5304843b847a58ad632423cfcbe716fa310c642479d82fe154a3b8d05305d20af401a4337866e288a3afc12105d51cb620890728d9f1a0c188469786e60dd45a0469186e22402347cb0f128a15bc49c467192d224b2323c9490ace250a319c56b0ad229f2314c0651a99180602c83e302560ae44d445b794ae42b4471450ba15a2322223c0fb01fa1a12218c2c5062110a62b08d42884f156c2a6441b83da06ca196cb63175a156c216432b865a0caa1d2c32911b10cde5bd8a4c83cb07d40f2432587da3f9218ec4ad0a9d0b4e19d8316858f1a44465832484ff111c36342258302154a101c59b0bf50326062858e814b0294064850b0406275465f416f83f24212052c203107609fc2db82c9058e0ac434180a50abe05bc11284ef099a132c085811f076a0b4c20d8835106e239c01a8517078a2b5a169c0a50b6e1a0c2af822509de133408f84cb02de09fc15d82c711e220fc28b83c516190896101920902de1ba43008225014a166c13f85b705820aec164867705621a0c1018b6f186a2b3460284d1041621641678427083e1d841d287d7066e424c7f4851b1aad08960b780a504fe16dc1608bed0d1e1804169863282df080c904827f040610a465485b705762cc4573820b014a157c16082c9058e19dc34180c916261b3c61a831d0ec213443eb8c6f074a0cdc700841f1f3e0ed40b782248853080c13f85b705762cc457382c116fe02945f68c990d3a0b4a13fc27f040620ea20dc20b10ee38021d2c431108909fe37380a504fe16dc160867705621a0c1018601164a10a42af82cf0ec21f5c70083b50996146c3778c3517a213441dc881684ff02942cd85b7058219dc15882030c021bbc61a8c0115a62d84268869d102e0b4c13f89d685a716dc341855f0562166c10582d30fc60b0415d82c9058e080c064833d0302154c20d81410bf62c942af859b031e0b3c3b0875d0fae1fbc2da8e01074a0ed426784cb023e14a419b822507f23d9c7a08df10e5a446c6ed8f9c8c0316dc15d86968b6f080c41d80a50ce21804285855f0d16080c1b2859b0ebe1ba49048c35159a3014268820b10b2107c213849d0c522b1c5b785b6884f1ba4602842717f2125c323475f8b36029433886010a16157c345820306ca2b9c1058ca9241230d42688c6f083e0c7424e8629158e2c4c2dbc16d0b6d0c76654859b1932109c24b831c8dbf1a1436dc5a9235d1a8e0c083588c03180428586a18dd229321e4c3c9099d1806285820316621804904469b80b60f94336c033044118061018365014a0484173868b0c020ce2314d10d0d6640c424e855f0d160d945948731104a180436d820709c2047c26589a9166d16de2db87bd0fc618a22dbc7d10ebe0b54167810b0cda16dc2674427a412109c61a4429841610a234bc20320451a4659288eb215a) (q (ReplayFast.packedGroup 6 0xef4536422991ee199c34486730d1a08a42e98453046a328c6e28dbd1b5e0a5c60e44538d121a2c00e862e86271a2435f868d054e18848fa921304d302344818282845323dc310825b086e11f422988f504ca348c01c87f50e161bfc03941ad8d0e1a3419d868d0d0e0cac6aa88f90036008c01482a723ea08a406a80cf1b4234bc23c81ad015908a6011802923ea11746aa80f71ae203e46c381c7010e23e43468689232636dc077802f0d7a19dc35f868b054e07b46d0814d045204a40dc826906ba37a467783870c920bb470d829315d108a66b88677062638441198dcd03e208a26aac8f90d1a1a1c195833b1a0a1a248c98db71aaa368e70b8d9b8d1a1a1c195833b11ee38646cd8159227a36826cdc68911b6233c2d884111c2535560b18d058d0e1a3419d832b1aa923e600d82a711f133fe67f85cb0b9a38f267fcde30b92375247cd033131d23de47b88f91c6238ac20084051c5a27ac68248f98d0e1a3484b833b19fd23d634486bf0d160a0c47c88f499ff1a1c346832b1c2a38642028cfe91ef1a1c346833b11ee102c343868d0656386247bc8f7131f1a1c346833b065633fa163c6870d1a0cd41638e1891f300cc00f8e3291ef0fe41538080802300441f742ef86360bbc17948c591ee23e2403c8c5100e263a43ac875043d364e07084550fa125ee6c9897a968b0dcc1ba8b449b3332045d54d939b26077c0ec89669b2729340eb8970975713743778b778dc229624bdc8d9119a07744584913820a061226ec4dd1499216e1ba885a845f2eac5bb83711805056e50e897b149d0526117891302b639940a48e6e90d721ac5e986ef18b1020e072808299031dac49fc81f1901226609083690abe24fa442c89911093626311855d07b228da676c08d012233b2481c0190056088a010ce39004202340168029003200ac093812b0ab6240a6c2c6530da922a620f88a90a65360e130825f1e39360631390189aff1a042e945f5807217d460b87df0e0935ee6b586d89aef3eb478241959dbe3d640ca8f0a9053208c37788289ad7031c71c851d0b0d358e252858c9a9b206c0468019012200ac13d8d4d0445358616089009abf19643344d2186d634826acc091011e0b041ae4bff9dba2ffa6a6c08d012218946a64d0b9a16356472d825d1cbd356612f82611d11355e2cf85d7213e44d26a8c6211a9b0d8c1404d419d6e16c47614d358122023c1c288709a63031c2c64d2b89920f9a68ec091011e0d8c1ad481b8122023c1b08db29007200c40d90cc9a17397474382631d21335625285548fd3188c3f44ccf8c4616f25bac62117591f8e24b841f16ea1f8c2fd4b078aba0f648a58b0684970d8c667824b09fd333e01a818316cd332e2d08031049a0b245888cad06ba11cc0c1842c998b02440498cac998318941ef8d6a81bf0a0c06f80ac997f16941098b069977160436a4cab84d2448a651c05b0445280e2a48586921b280c54942558f0e1eda0b1c90d02c205740b186870d1a0cec6d0825519fd2436486868711c5324e23e83e6921b243434586e712612436283890c992325444a64c8b8e7e2dba644c6fb00dd321e39f8074990b03842298d768b0b161468d49db93b604444c64c838dde3312347ca2b0b0d191e347864712a9320630a8641143131be30e8a19986a19a24c0c981143131b6051828498d71a2c1b58d28875f0ebc2a290e498c318ac7ab495198c225425d8c01d17613186193890d12a50c9e19386730cfe191436b86ad0d5231562ec830321c5310e0198232921b1ba44864c3f8c4a16fa4c1c9830069175632585d4987712944414bef97de46f261bc68b0d62155c3634c358e461b52619c6c10d8a0a02135c26b055530c602c84ca985f4184249906e985b125c7784c298c46171207ec0f901fa153a610c55f099d307e24e91da973302445634b5b985a2e641bc8b5a983b119c8ff43c1807e0e8c21c83c1182f033c03945b3877216ca607cc0f032a06447704c0f9db6065c7af4bff97fe3b12606cf0703263c4a5ffcf1503263c225fecec31d723b1423381f107420fec56d45e38bc62a8c55785dd154d17a65518a290416285a2f1c5e91542178c54f45e98bbe17a45524bfb809a2b223fec2e10ff90806100823497f300e404e40f581ea04d25fbc44702492fd60a68f0297e308141284befa3760a7a5f5c5cd0de12fa61d3845f07e12f9e01c807097cb11ac5774b5f80362f920adc15b17cd25a65af89691ccd2f9e0e9822f1e6a244a5f2c03107c9053e0a2814f1d7d27ae0738d34936f18942de48c193d623040ef89b6937f271c4e08569137d2f860ff823297bb03fc09f4bdb809604aa5ebcd7d07e22f3e0068bc5802622525aac61716a92ece234863c975310ac6bc4b9d846208725cdc36105d12b9e08784bc95c716a42eb4adf8cfe153c2a983b10f41239e358855b1759239656f88e70a0e2392474cae315ce14244744adf8a2a143c56f45738ae622425c6c4a909d12e262c087d8970701a45b380ff00692dfe14491d0961306940c34267a3fa18245bf8b0904ce19d435e854e84cf199430484731612096485e803304ce41f42174b7fa39e04b24a1c03b01e6064406a8177128601c25bec46521e52dee07380670e392dbe22f83a707dd2dae20484391a152da607f9170822b00ec08a4b61839e2e325afc159029a) (ReplayFast.packedGroup 6 0x14bc26c8d670c6a323a003c46f000d038e16280ff061e1f7a003c39b017a02cc018801b004600a40178d191a2e032c38882591d760a1c1488ebd1d822d6c0748e551d6a08d42e385d1041e3b347628eb721ce427c75f82ed10ce0c3c0718165020e3ac400389a51d651c460148023073600c400d802f1a32345c5958711046a21c62e886848e2300c4014802300362cac19e839b01de00bc08184ad020e12a475890e51d663b1c38885c71d8a1f7c4018b3b1d951f7e87d91ad06bd1c4611b8659070a43f4438439b80460a3c75c4381884a0e9c762428f852e3b3c23787de83e307c41478eb886fb181c34242af83a2263c1828ec082a31b2475a81c105da03340608ebd029a0abc75f83031d8205441c042af829a0704176839b220e10d41be82af0266412c380807717763b32157c14d038203bc001871b16ae1c42072c06701ca20a41578a5f071933be06a816700e1091e14982469947039c0404c258b9a3b1260ec4651d89305e06c80d717df3ad401b8e548c5f0a343174be589ae3b125dfc4671d892eee2028ec495b71724762472b801a3aec1fb85c71c411a9672a8ec1072a0a2c06a909f1d6e00f45f7825b04ba3aec0ff823b04a63b142e386091ae63b1a318cbe101123aea1c0c0d5072a18c41c0462f8cba0a922f8c2ed046513ae143841d81da3af2200c82902a23b040f88ebb017a02cc076909d08de11ac7628ecf1d8e17241d3804f1caa2f84071c30f06063ac475f815315b5013e0ff8be101c6013a0a8c28b053205420f8c2870526054675e8ecf01da11bc84e404f81ca08d48198eb1009e3b0c2e380371d6a3b3417689eb1d92101c0a88ec509ae18bc82691cc81c7425c01b8eb501da3b3418783071d823afc1c9841d046a41540268d4118c6293a01bcec5006e3b34414806713d63b2484b80e30e5640d46a0801d003604f475884d7046a318c6b484eb1501038e76689eb1d923afc3529097006e1cac6a09035003a40ac5518c63046900de75c917b1d7a3b1476689eb1d92425c76183a10802173414480e320661cac01b8eb71a8207c42f84139867e05ea005c009001604e25d2c1c103861d06758830f1d81083e10780e71ca9083e0f982091d8a3b342e380cd018a00f420280731ae61bec37e8ec70e9e03b43a08ebd04ba377410785f71a820ea4221842e908b04044224b97829a463c7584b95850e097452090f4970f10147664b859d923afc81581690d4a238a5bdc5f704b12d6e03380e501950df636482ed067a0e14760839306f92d6619e8b57831e06125a4c1c305161e5256dc40507e21cfe39f80768fd70224148911e8fbf0a241478ebd243a3aea3cdc46f1a051df64d48dea8eaf01ac68c8d17237a01bc75b803703ee00fc01a89a91d851d4675f83071d611d362708bdc8dbb173476646399d763adc75e827b04ba28421fac46507ea3b2a2bac33d071d0ebe126812d06ef11c41d742a181123ab214dc0ff1c1108b6073822d07f21d42116c22d01b21cac75a422d9d9a197414b84670b9e1b743f586390bee18ec3ab80e700ce0a6c5eb82a506ee3b0411682a11d962b6c23683a7242615d476346dd8b9e119c88d915107e2004c03e45759d7a3aec14785751caa035c60e83ff1d8618de2218be48aeb11ac049806701ce032a1fac45f1d8e024c5bd422d8512172c11685f7054208ac3a687910cba11a43be863b0aea0fd476242a18cba0a240f7801303ea3aec129825b05421d5c88d8ddb1d8908b632e85cb051218dc36486dd045a0bb41c646dd8e9a1f7c36e85f28efb19742e582890f360224043800b1d763acc5d2822b06aa096c3a690bd0efa17dc31c479b8512018c44a916f220a42a40f781f50f8e3adc12d8ebb0c721e6c51382510bee0d443f34b4797c23aea53cc78f0e06376c003807294db050c2708ec908023b3232bc4671d9e40ec36990c50902195a4c7c98f143744f475a498f837e351c7594935a2f63ad248bc5cf0742119c1fb46ab8d560d0a3dfc36b014606f23cfc0cb0a2f11b468d45118f3e1efc50d85170a2224c2481c9530dde245242ec9d510b923f65ad8bbf06e22e1a47ccb85184a0dc45dd48f791ee2d641bc8b9691ef0dd41b98b4691eb2d6c1ba837316911a464628691122d231646288fc91d32d5c1bc8b9491cb03548a248ad915a098412e8ed6915b3b4c12f8f3e900b239447447f5900e24d2339c14d026d06b61d08dda802f06b44f58016835b06b400b868b0d1a2f6c343868d06760cac68281631c2d18be0e084d7026d005e00b898e84531a34343833a802f1a1c346833b0452005c0d6868b0d1a114c4208d0502c6368a229c6870d1a0caa114c8f7002e00f4343868b0d1a096c229833b065608a40678c170dfa44c404e818f025234146cd81611c2d114e47b86870d161a34153825b06760cac1148801031e114c0948d0488a734bc400818f032e07a46d0431380b60fa2163c0cf1c45005e89e801684531a1c346833b065634ba012c6870d1a0cec1958db6802f005c06a80cf1b2e45f468f40178cce19cc2e988f70cce005c035909b1b8637141898dbd0b92298a00bc22911ee199c2298265058e0c4c01280171ac90b1e3178e31058e39446ef8df71c760bb41d08467100a173c456462f99fe298a189c47b0625114e344868b1b8637146d78dbb0b962a7c5318a7908fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11940658ecf1d961b4c064414f9d7e018c75881c7010e001c0778ae92212053c5f7418d82da018c011802901da457c0c641db8b8e3b140318eb101de008c014802f019a032c236846b04663b2c76382ed1acd067e0cf8ecc82eb018c7588087038e03bc00380612336437456e8175112e3ad20e5c0631d62021c0e380ef000e01848cd90dd19e60cfc0c78add03d63ad20cfc16d1d8a018c7588023005206341c8819f08ba032c07581f101da039c75a86fb1d7a395487588af029a0bb4352419f80c605b40c683911d62071c0438ec500c2001c077802300521e5444886fb2096038c5b08ecb08ea07c4065418d9afe174c33f810882ef2afc7604173829a3ad2071c02f0be101ee60b85cf220a08b475b40639d8a063476381731d9e00a40118177019603340718ec100f63ae403180ff1d66021c081800701de00c42e7846701d63ad40df889122de072c4498d7d112a1cbc3e38ecb0ba20bb400985f707ee18f42b786c90aea05ea0c6c1731d9e00a401181770196033403d8eb900c603fc7598087000e03bc0178463031a1b2476285cf01d63ad40df889122de072c150872f0f8e3b2c75d90cd04d618f20c6cec502e63b3c03d8eb90b9e067a0b9c029004605dc06580cd01c63b0403d8eb900c603fc7598087020604040038d191a2e063415285f707263b1c17a83af0d0a181c1c68ebb05da07d4426874522a244b490a911f049205cc0ed42f59a2e34640808103054a0e4c763818d0b8e067c76242a5831a00a40118177019600c432c86550b8e3b140cf8ec7090210ba0cfc029004605dc06580cd01c63b0403d8eb901fe3acc00380ef08be067c76581cb037e07960758eb48397021c4498bd705da29b20cfc063010e072c449889105da1cbc1c7833d21990636014802302ee032c06680e31d8201ec75c806301fe3acc04381030202001c0778031005e346468b86d30d0a3b2c0e5819f1d8e1184297889122de1c6439790b9031a433419e81db04b23aec627884c83b717dc1c0419f8c0a17420bbc19f02ee3aec22e80c500f63ae407f8eb3000e00a4659846d1d8a3b3c76585cf03960a820cfc07b01fe040c1c8846d08d61554759846b1d8e11b4765852f1d9e176475c8ec50b9e2a2a0bbc0ff1d6605dc0e5819e82ef11ac07f8eb3010e001c22e807b1d72018c448872f01de00bc763817704b20cf4866819e82ef3b1c22e8087000e018c38c818d0bee05dc297819f88da3b2a0bbc45d070104e622e80ef005e11d42398ec51d963b1c29790cd074e0e6a071c07b1d72018c07f8eb3010e040400380ef005e0dbc0e4817707220a9439780e308ba11d423987191d8a3b2c763818d0a5e43341d3833f03b61092071c2a50e5e05dc1c880ff1d660dbc03d8eb9020604040178d191a2e038c2e38ec506fa072400380ef006207d419f82a11d5605ec22f87450a5a3b1c89690e50bee0922071c0290046032c152872f02ee0e4407f8eb303920dbc03d8eb9020604040778031005e0ebc2fc819f1d8e15e407190431d7614b409c419f82ee0e4407f8eb3000e072403d8eb900c6040408180290046032c1d782a523521cbc1b780ef005e346468b81e501c6196475d86c9067e349c1c1868502f60dfc17c82f50b2e14c43ea87330732067a0f2c0631a32345c2fb86850c0e07922fcc177072203fc759807b1d7200c408081030052008c06583af054a1cbc1b780ef005e346468b8ecb0bf23b1c866833f06fb3aec1be80e28bf33acc2bc85d1a1ca10bc2ac854e8af3018c2fb860903cb079475d43af9a32345c76283af08be3b1a1d7c3af0902431a152c101020605dc07f8eb30392021c003807b1d72018c1c888910052008c22e80cb183a3b2c3ac874906de00bc68c8d1701d61c8c75a8ebd072a0a9432d8ec508be3b1c1d785c71d563aec30480e2875f194c1c9c6050d090e460118029019a457a0bbc0ff1d6607241b7807b1d72040400380ef004600a40178ecf07220334065846d08d63b147658ec70b9e1b4429781770fda1e645d9880903b717dc0718eba82ef11b4765846b1d8e14bc05a872f0f8a05dc2bc818f03b6413c75a43919d9e03fc75981c900f63ae40318087000e2efc88f911b0722134c76289171c1e3b0c1fc88fb170e39521c8cbbf1d8a050c03d8eb90b9e03fc7598087000e0724176889281c7096487d825280f703fc7598087020604040038d191a2e01ec176830f060e1a147608ebf03923b14032834910e2169c76780e3144a119c75d833f075e45bc21a884f07220e4c49a8ebc875f289475d802300520334065846b1d8e17e451e439b884a09ae19e8b7a800f00bc1cd8007046507c607580e71d6a39540a6840500ed001e1358ecf1d8a001c1cd80ef0052346468b82ed058a0ebc2e385d10c9619344388bb5020612b4758858f1d96359c763860903e23aea1d7c39b069300bc11a426b800e0e6c017862b05260a3475d8ebd069208d46ad861504d50d2600382931d76182c315839b005e174c11a4007873600bc0038232841f433476340079d8a00c4014802300360e6c0038ecf05263aec5128b2b05323b041aa830f021212b41a4828d1d7a46b413282e9041e3b1c87283af1bc1083e01880290046006c1cd80071d9e0a4c75d8a2516560a647608355061e042425484ad1d620e141768eb301de083c2c48eca841f) (ReplayFast.packedGroup 6 0x11ac23d8ec7055a096c12341d185ae1a120b2c1650309072e003813e833f013403f418d838a3ad20bdc1cf03a21d020bbc0ed2139059619e837a827b05340b28750826f05dc27780071d7a05ec75f8137027a37d209bc007026e04f475841378df61d3c0c68ec121363adc381875b21d607340cf82ed17ca04da0cfc23b1d7603ac8e58eb4831b426c75b8303046e08ec0f78b951d7505ee277831b170905de0a8909b1d6d054601e814f819a01ca074c5a10b85038e09f918f09be202a064ce55017b035450d407b9052008a031c4051bb501860e28e0c804703b48af400b9d6a39540a680b5017602f4011806b00163ae475e866700c23b0455f82ed0e950186762845f1d8e02d405e80bb00d63ae41138ebf0186117468b82f71a2a3adc156915504ee1d4c222848a804720a43918022801701ac75c8ec50fee451c22f82ed1d823b1c36991ab071e1c6c759833d0015008e75a8e551d7a117406580231d720184760807b02a20bb475a83951caa02ec22e8d191a2e16342c5806309a614b4252871b1d6619cc38f872521ba10d43ad817b109e0cf475d8bf104b61bd203dce55029a1a9476640619d6a39540118eb90da60184031d1ab1d8e117c762406188ba1b4c2c684d3029a02d4003871b1d66002c19e87f9071e412c18487010ead008e3fb914705da05da005c6d3017611742c691c909a614b478087f8800f346468b80311d8a01ec7598105020e001c22e846708ca117c7678ecb1d8e15241c990e4800f002c765806100c63ac40058ecb004600a400381c11ad23ad2003c0e31d72032417680e91d823b1436e80e31d7201ec75980070542376475d40c99d8a038c0648eb881d33b140318eb101c63ae417b80c981d23b3c06486dd000e038c4498eb881d3038c75c8ec5000e173c4498ec501c63ae42e7862b00163b2c03d8eb30062022404588691d763b1c238854921ca182c2ed40e588e2280a071c00b1d96018403d8eb300c63ac400380ef004600a40178d6908da3ad406581c101ce39540a680e309a6161c2a48ec701161bca071c00b1d9601ec7598ec500c63ac400380ef1bda18a404583ff1d8e3b0c2a4901e80c3008c01480cd0e39002e017800b1d7217c40058eb900c2018c75881cf1d8a136403d8eb3020e041400380ef1a32345c07291430112022c75d8ec706aa2894305868480c33b0476280ef00c63ac40718b610e4e1e4487f800b1d72073c26c8061000e03948a187eb0e55039603d8eb3020e346468b82010b8e0632071c00b01c63ae2005c0631d62002c17b80e91d81002e76280e51d9e173c0318eb1039e136400380ef031a002c8a140e981ca159417686d5071903960a78ebd00c63ac40e78ec509b201ec759800701de0e44064914301ca0bb417b8eb51d8203a41c3817d03cd032603d8eb3006200bc044808b1d76032476340e5829e3af41c880631d62073c76284d9000e03bc6f69143029a0bb417b8e5501ca3b020bac60904b101f62e7807c829f305c0318eb1039e3b1426c800702731b7403e40c988e6182412c818321c901f66be8bcf07ed01ee76280631d6201840038087038e053c75c819f1d7a04e460b85c700f63b2c26c84650e321e445e283f680f701f47608029033e008c09c814f1d8a01ec22f8ec70cae175a03dc07b1d9e01f476086d30052067c75e8023182e05d406580631d62071c043816d00c2001c07780310036466c86e81cb05da0e3c19e8b2b02f6042429684a90191072e043814f1d72018c75881c7033e3af460b81390b8e001c449407d833e3af40a78eb900c63ac417b807c833f008c014922f02eb01ec2378ece827301ec767846f1d7a305c0318eb1038e001c043806102ea1c643e4919b225a053c75c813905ee3b04176807b1d9e2afc765819f1d760e340a78eb903ea3b140318eb109b2071c00380310d9215f4296852f1d8e43942fb8a410491067e76280631d6201ec7678ebd02720bb40a78eb905ee3b0455f8ecb09b200a401180cb182e071c003808700c205d438c87c9233643740778031033e1b242be852d0a5e3b1c30490e4833f1fbc1c78609067a083a0bac0631d62053c75c813905ee3b04176807b1d9e3b142328abf1d9504e675e814f1d723b140318eb1004600a409c845d07ea032c0758e550fee3ad209ccebd00fa3b0460b807b1d9e018c75881c7010e3b1400380ef2286134c26c879b1d9501f660b807b1d9e053c75c80631d62071c0438ec500c2001c017807d233611340e5817521ba485426984d91d760cf4765813904b217dc3048ec7074e45d4212407d80c63ac4011802908ba032c07380eb1caa451c75a407b9d8a053c75c85cf00c63ac407780230052067c03d80cd031a032c17b846d08d63b047658ec71482200a03dcec508ce053c75c85cf00c63ac40e3808700c2001c8b7871921721e440ed81f11d7a01ec03e8e55002600141fb8131214d07c60318eb1029e3ae40ed82f71d823b1423381c7000e021c030916f0f8e067c2e7838d0d9218ec32d8c5e83b73b1423380631d62071c0038087029e3ae42e78892833f3b14233814f1d72173c0318eb1038e021c00382ed1126063676280631d6203bc0118029019a032c236846b1d96359c763414f869205b47628063004600a4017819f03b6063475e823305da0b141818109095a12a40a7845d08ce)) (q (ReplayFast.packedGroup 6 0x17845504153805e006c11041518aba2b3a0a5c615177a016c680413d8c8241e209cc6af1b9104de2e085c50d021b0c174413387b64622065c59f192903262df86c31a25030e1b38dac817b40041ab40bb817627440868b168177043c0888988816f465c05b850f0a2a31e2001c0031de63ba412e8eec816f465c64c91970a1231ea055c0ab12a624cc2788940801b290c00680b71dfe058473940b782aa052c73440ab8156276449840ab8a0e17ba03ec689200d01ee3108627091101ae20f843b1859013e035804e80ef044c88784bc80e71ac42ac80698d1a2b32033c3691139018e30d824d0c2500de2158d06804f0384055401386ca1acc3458d28801b057c0ab81691cc1002e07c8b08800f2314348837506f223fa001c0031fa209847cd400384c6097c7cc400180060bb40058eb90002009c2758b468007002c75c800d1d6200dc72a80031d6a05340008027019a001c0338ebd050e0a2c75d8ec11d8a3b340ff840500ee004c37d88311d65004e1aa8e09144e42442ad87be8017000401380c3051d001687c909080030004762800d1d62009c01b846708ca03ac767800b1d9500060028eb900c6003475880371caa00040a98ebf0606439c1c3833300130aec5cd400180f60002001c0eb004d000603180051d7200040068eb1004e033401b8e5500be429c001803d15d23adc176909e800300347588027019a00dc72a8089010e02dc00080091d763acc03783550df643ac6278132800b00347588027006e39540098063001a3ac4013806900e6001203dc027001a3ac4039c1c103c900160338ebd001a3ac401380cd006e395402f8795223e429c3d886fb22a2001403b822b07da3b12034c00d1d62009c06680371caa022404380b71d763acc8b2874a80cf03b40134063804e033401b8e5500be00347588ec1039a01cc88f90ff0f2a1ce40338eb905ee018a033c069006e3954033803d213e3ada033c069001a3ac476081cd006e395402f8027019a01cc00390a701d6019a039c069001a3ac476080731d720bdc40c40738c6201a67608027083a01a40438eb300120bb40068eb1039a009c01b8e55000e03ac75a814d072a04cc8c08725031e10d40b2406985da003475881cd004e033401b8e5500be1e5488f873921fe018e0068eb1039a009c06680371caa017c00380eb01da3ad475e88af072a2b747598b5911c9013e0fb877c802705340f2400d804e03b47628ebd00c63ae414481cb09a6013c37d878721be003436e822b00260fca006c04f0df63af40318eb90512072c26980371caa100c76486dd09c20034765404f806e395475e80631d72072c2698027019a030c06080071a32345c0348ecb09c61384764840302a201cc03b8eb7007e013c822877d1d8501a6144802708ca01a40e281e480d3009c066813880c7009c06680c1006e3954003918f061a018c37d8757027a0792031cec5006e395475e8007231e0c3c760828b0396134c01380cd00be1e1c766840500c604dc76491a31d9611940bd91d480c7001c8c783070396134c01b8e550b8e00345c291a31d9500362328787004e033401b8e5500be0fdc00680eb031a1e52013c0271d89013e01b8e55000e05a48c783011d7d009e003804f0176009a027c0371caa013c60b80631d720a2436e81731d99009e0138ce7004e01a403d845f22063b1a03dc04f00c63ae41448c170271009e02780631d720a2401b8e55182e3ac401385c700f63b3c766817308ca3b2c89e800a80f7009c2e3804f00c63ae47588289182e119c03e881f0542136475d8ecb08da484a013ceb1009e018c75c8289006e395460b805f004e3b3c2e7846700fa21a444a88930f2a00140988c88804f3ac402780631d720a2401b8e55182e3b3423785cd080a21a45bf888f11123b1c765800b004e3aec75590df0df601dc6ae8df51d8610448b04027973235bc304802710f211f43d0406380d6440c7638ec500d6018c765846d1052032a031c0371caa2e1c0358ecd074e013c60b80371caa20a4065846f1d9e172432e828d14f2018c447875b0fba1e4403d862f0be61c1475f832f00ed013e75e804f1d9901ee15781cf1d61019e5cb8eb4809f20a402780671d7201ac76285c900463b3a033cc25009f019c0348eb1006e3954027880e80cf01ec03385d9105200dc72a909d08ba3b14235846d08023b1c76580c9213e3adc05e81da819300dc72a808b080a05ec05e911c80cf20a40648eb902ee426c75b80671d8a076e01b8e55007a35cc2358ec6819301ec76780371caa0a5c0648ec508ce05ce20286f080cf00dc064404fa2f605ca01bc0e7006e3b3c414806722bd00de7668adb212e27ac7648037009e2ff475b404f9d8a119c76690971d860ff41d083f10f1e42e465180371d72039c033822d1d7a013c7558eba809f484c132847b055900de027886919463b142338ecd212e3b0c1fe83a107e21e440738065105200dc75a8e211d760a4c11c8ba50e32305c75e909d213611ec11a81db07d60ab2027c62b1052019c00385d9009e01340fb80350b52174a027c62b0bb2328c76284671d9a425c76183fd07420fc488d80e700ca00dc75a806718c6076c0278be124263af423d8c170cba20ac5d2828d223d076e76690971a823adc6518ec508ce3b0c1fe83a107e21e2489680e710523aec31c81f3213a) (ReplayFast.packedGroup 6 0x15a42b38c4a89771a2c56144b7825a113221fca0f0dce285a1d2cd8300010e6626b8fb8800b00140d9406f807603540ac806e86930ffc1a4408981120a1c88f437389a6140c62b84fd12410d26675803f190d0d0e312857d07d6412219bc503128231242898c9884db17842cc85b280ef0dac2ee84b706921e8c2ee8077069212dc136836706c60dcc5db8337068604344a94343995205c4814875d0ec61da439a83430732422a1b9c6ef096d0d2625b86ef00ee0dac1b184b704da096c5438e5314720d244e98d3d117a0ca4287850d0d4e27021a4c1710692261c4988329087d0d260b884d3092a044c1d2834915a607543ae87630f721da439a87ad0a7214d42758d8b0976118421c804506e615ec3e18706896f12dc5264509a0e613bc28a86a8896f12dc03b8a4a896f12dc2ee8a56896f12dc7298a46896f09b41b58363096e259c089907f0f4e1ebc3dc8737146a05c4845859318f912de27790730a12177448a426d86d60d9c25b853115fe09b44c545318bda07640ef8984896f175403b836706d60d8c8398e5309de14c43778af3131612dc5934531930a14c457845ed8dde23b225bcb19096e23c22f5c6ef1899179e3778a868bcb1bbc4b345dd8dce1a822edc85b174517561b390228ba3321418645c1811a09ea2bec57d0b7916de40387f513ba043458e4595827604221a4c17115a641a41a4457d9b2208642e2457987d632f22bac6cd014f029c4de83791325156e0678e34817702ec497811311dd14c657e88ed096e2be228ac31b0a1f443c83f443fa052075c59b43bb8776276c087810d16350eee49988c3022623ca03bc36306d6143c03b9208876f042436d437381a20282053c37306e2267a03bc36b06c6143c1b1836706d6029c7298b79134e15c428a81130d4e01dc354831b20521d8c3d683b722b20dd21dbc86b076e0eec3708be280ef1a9c37186ef184601dc194895480ef456403b43bb887e2f62053c36b06ce0d8c36186a71ca61aa4839831b09de029c5bc89a710d60eec2b880770a2b17fc37186ef17710eee1da83bb20ca2e3a053c6a720e6029c36280db094a28ac361881f174247d46af42719e322c9479d40a78a3a036c25286c514560dac1b186bf0d721b0c5d4842b1226061440f8685003616846588b0104e2029c30886430919143e25286c50b02470c6a284ec8a0f16040f74291852a0a447d544f791ee23e2279c641197513ae1b9834289b719dc33e868319c512f60c28552891f125c37c406b8ace01aa1c9c7a519710a5e14b839282ab17940aa41738abe05ca135c1bf04d5103e017840e865f03b419740738c4e01ca0b7c26f02dd0f262ae83c88913169c2ea4463819e2f9a22ec4d516f90fd601683f4889b155c6c74441882e42aa21dc6171a0110d682f8600884f0da441f442386ca16da20ec2c510b10cb6894832c881f006c21344018d72229a1fbd12109ed0fd600c896c87e717b42f343f1988a314c2b58c4c838f015c84340f5838e03d21edc25f17f10f0e2a49042835b0ff40d643b38f26103a1d7c55b165d0c8e3108c6a85f70c8c1b882fa87270e4c052439b8b02470c36c91a721290e4e31389a0872308d484d85a50b7d0e3e2c18d1a87030dac5ba42fb856e0bea1bfc49d09c90df61ec913a86f71ac424f819b175d0dd608984bc8693044c0cc432f88de34ca187c311231d040608082ca861b0a1413d836304b10c261e89126860f19c42798c411262140463c43018aba132a17cc0591a55091e12388ad1da90bd645991c0855f0164264905f02550a967b68f43029a3a3a150c2b910e50a5e30c89a0851f047c26483b283031b4c1478297071606048e44297a26606e2147c55b239109ae0ac894284bb13840a14111821a04444d74255932e16b4833801d024903a62d080370c4603a4580805304de009a124c6510da9089e1e88c2883eb07d41138a6a848f02544568f3d04c63d1a116c01d005e049a115c02f006631a43f483e6844f29740fa83b714c1083e02c8cb083ff0b846f941f784c6097c7ca41f594b629720f8c4650b2213541f782550a3107be1c386d883cf0dc41bc8bd280eb16c403a90cb07850796235842c822b03cc08a41db88c2108a0e8c1b900a206da0ddc05700a606ea0e5c3b90bc220e4220418d86ce085c3b8417b9dce10e47c5417781f2061a056c051015905ce9058ab102e6147464d86ef180505ce9058173098e15742ab84ef09a616240bb8c6718ee31c424b8567125607640bd8b6d091e1ecc3e7859482f731c449581d90d8a073458a810d03d63c5a0bbc17724121484435417782ee05cc2ab84ef02f606340e589ca839f413c4c841cd866242220e5c1cb0ace2a720e5c497185a1ef43dd87b30f9a136c66381d90b29063627784d31292191c4ac8497185a2adc26d417b89a605dc0b984c50aae1b040bd90651292191c4ab83b900d505ee2778a9d03b22a4420f85670f96402a0bbd20b02e613142ae85570d8213bc6668c75196a3384290851d18ba25742c48c9d03b2159c24b85950f9e1ecc26d8cdd20ca335c0f583b91f1105ce4ff880d0aba273c2ab89e7083e27c426284ef0a4214744e389e3092e159c805806b0dd61ef41dc8a010f6627dc89d84db13f505a634681d10d51059634b8b5282bf1e94669415782ae17742f28a6082af298c2f58a9e82ab))) (q (q (ReplayFast.packedGroup 6 0x2c8c029857d197e009a426c49f0fde0ea42a9484599222552283cbed0a0d18161b58604907f2c1c1ec8cbf043215f2141c091011a0a0a134c621012209a241cc6250d12444a41bc6b1222520d6676865318da25fa418c3d90c5d1fbe24f886d16811d7e08e875e8c0b15843f7411d8c0a22641e6811c9057410c0964111916a0444483411f823e0464386475f8ebe0484302805b1a75176e35685da904b002426d82e8903f1ab40344427910218942df8681161a109a406c6ad06450636440862512fa0fac2e283df03191fb640692011a7230422ffc0cf103d0dce1b985fe87b7033c1ed416180560582338c4c30ce11a9635287e191321fb2175c89905d518e644c8638881f00c420744018d6e1002261c5a30fc112861a884da879312841e4428f89860a3a383c05f214d01d63598706807b00f403a481f808a2daa1bdc40517d508ae345837a82c30074115411582c2045240cc0d91691203e85f8bf08dbb2d445c146178c2e20d2196d1010659092e68e824a89ff2d4427f411d8dba0472406c9b5117e077c4f446a591321a92405cff71d420ffc7fa411b8d060b6408d43e9935201641f4475f86d21d7a15ec797193d046e1e482bd023604cc36645f18d821ad434284470be11fb6090863b1842086c3f6448f8ace123a404c3d309690a8e1ca82a28c631acc3184807914a2a4a401c12d0aa11fe641487188cef23d447e45f98cee17e22efc5df12750f568019126878b18dc20c42eb82420da430282e707aa0f14366411d86d21b2c175811d0d99186e30d82e88e570af439547f798fe17aa3fac11313291fbe58592088fdb085432646398abe04844848639099a128c32746278c4e12ea3f4c59f0fa502f61c280bc8f931a242dc87c88fc30f2c66747dd92ce28d40b88a4a8faf00d438685408fab12a44f947a3879a1e8a3e9c3d9199d1f3e255854c8af318942bc47a38b3e0f7c3d1418d823606322e8c3eb0b8a474c2e847cd9052197438685bc8f9723040eb81dd12991f2626086848f431e8409647c7905217142df87c587be1c323dec8290f791f0e34488290e1a1c6c89347bf833e23ec2e247bd806a1c341e591268543193c2d182a08f77120423c897e8f67419c22347b1902606f23d7c4ab0aa91ea63778a5087e700cc00f822084ab09545fb437387e60dcc1f98a608f4f1f646a28cd48d2b1a5451047a38d161934388447b88f6120c4bf479f8002360c78647998d8619a23c9c07705051e3e5ee91ce8237048c08d425784fa095c140477d986213323bac6c10cd1066e24f819a8237046c01a477197ba0c6236fc2310bad066e34586b103362b0220ec41d10f9129e25386de892b03e40934345892a0d14814456f87e215a42b78c468bb7187c80b41e78bb62d342ed81e71715176e2ed837110b62d9212bc0530445081610282568eb3080418c4757992e0c623a9c1ef070e2c0a3a8d073215e35ac1fb474b870e04f2318c3230d16157c31847498aae01a23a2c5810db118c61b286308e831f4c3f08ac48e730b5c38d4737a40a12f2399cb5f0e351a8e1b282c1070a1a8c5e6472b845a0ba2392c18702ee054c004457d903e15f2287c81f0a1d12b640f84ac8957207c2554723903e28621dbc81f076d02de40f80b6838f207c0e34343903e0d0a2bcc81f0af10a3e40f828e831b207c0c6422b903e08aa36dc81f0db51b7e40f86de8e3b207c881471b903e1df2011c81f00451c6640f879e8497207c1254711903e219a386c81f1b211c1e40f8bc28df3207c56a46f5903e31ba27fc81f09fd1bce40f8ac68de3207c52f4423903e108a2bfc81f0afd109e40f84268dd3207c45146dd903e2192150c81f05411b3640f88248d4b207c3d446a1903e1f5a348c81f165519ce40f8b668ce3207c3f4465d903e412232bc81f2425195640f8dfa8ca7207c8fa4651903e1c8a327c81f203900d640f80348c9b207c80745eb903e4042299c305028512be2f58bc888e3435c14043738bbe298a1a6c34d17a21b9c5e5434d8dde1ba462b4337903e30d2101c41f077a125483984ef22f21eac3d387e50f72080c6ce8532849f00bc25740e9910611c432740378d12207c30b824f198a168419b803701d1093e1b29112806f00dc1ee824f069a12b219bc5590e1d07ce1b983368087010c13081f3013a1c3442b461b903e047441b4611903e186c298824d00461842325c845027d190e1d083be8c7b187c25d463b8242019c3418c208c7304840338683099918c609c80a48c5f155c6d846298c4a31aa309c1b71b3e06ca303c36b04f91816090836918421a0c17346019cde0ffc79c40698c4201a22ffca651546178455345f98d0219f434190e30bad17ce31183d90aba45322f8c10701b906564868a22832335dc0ca819703223b6227ecb1f09fa2c9a2f7c68b09ea39222f6c1b3014a42422a2c3e707c6188c89a44718a8a11c444145d59efe3bdc0c98f6a8b6707046a945998d52149a2c9c36306ad05ee0bd8f908afb403c26740b78a82260a055c0b701550e0e25981f0839307241c1833f0eea43740bc44ad8d621a14255c4ad095600d21dbc67f076d0a765578a17053a295a2bdd1570f1115d60318473162114e61f68bfe8a6b1324094453186c6093450240bd817a0d7a28ac4731661143e048903a814f15d405389aa89fb2ccc2b78b2089d7) (ReplayFast.packedGroup 6 0x33440ab88fb0726055443648d582361212436c1eb02861ff613887ca87270ce41f3907282af152c1c9852482ab05540ab8aa48727026c46a87fd05ba18bc5d08485072621b246ac8d50c5e00243a98ba091ab32dc85581eb19a222c64bd85cb0f96219648986ef026328c40988a7e8c9f47144c8464d8a4a152a2f9c0a70c01152e839833881370ce404d90728a73233c46a88dd0a7222c204dc09b0a960b8461484b50909152e04d88d9028604dc16b8137042e085410d8525023a17cc317864f0c9a009c084816d0f9607ac4bd889510ca1bbc5168a4b0a962922432c86512e1244e51681311491026e8f388d90286149408e818d07b2321404d48d9a156067c47d8136813707ac4bd87cb112a026c434c5e512e1026e43286ef148a026c5034865941e026c53447cb919a1ce637788d885cf25dc4b2896f12be25ac7228962845b1a3439c41f383e614a40f58f7d10ca0b9c434822d0f9521b681c886d08de1b52442c2c520d51dde1ec8c288b1f3ee42328fbe801f031c35686b10b1e024c0478777001e2212487c90f0dde252a486ca4f11b625cc51d8ad7151114165e88bf3183230ac6008505187116561e9811f0b7902de3508035016e433c2ca49098bba057a47fc3eb006a086433845c38c4a169410985c291fb19fc660864c9153159c4544595858a165247cd13b16862af402d8b9c8f8b1a843e444fd8f8a047a0bfc56502fe13f247bc5bd0b7e016c05b48f594c221644b943cb87960f7435048f3863a15323b7c76f1139234e3b7832a91931bbc50e48c78dde294a194c8d914460ca452643a58dde0652000c001074a098c792473791a20ef446945c18b82231a349c4df195d143616289d6883b192c833813e8793265c1e443b98cfe1a0c20e43b38a1a4012136c3b9076609b22b5c053004d1416282869307da15ac61746198aae127c1c787368b83082c464459589521652215c38523b90d9604885c0844b18642b086af06ca31cc11241b78ac206dc49691888493160c124422588560892478c0331ffd21366a3918f05922cd22e7cff70b9e3f223f7c31d089915063438540851f155c3f7411982320a3a392c6250ba117be3928188806f1abc01b45758d0e17ba05dc18f017500f6205803c885b018c2ba842c8f9f023c04985508ee31ac471c849f0e211b9e1b287308c5b1ba43e7450f965a143a1acc2c10ee20d62311c6e70c5918362ab8183109903a634280e90c19047e33f811f184110c624e89f3079b0f7c1e68622862f10c418b483986d620e2477c3d318c523b6237865891d319045aa48e58c4a0a120b2c16503ce0fb433b48c58d8a0a12461c3050029037e12c80de91831d5c87d461b86d21a042d185a50c35037684880dc916b16144bf437386e6000c457ca0f0dde281a456c47d0ac5223e0cf88728d9f1b3c44783188f331b0c32283f705521e62453c5590e8122963468bae906b20a423d47e1965a161c06387188e2f20cc38b82808e831ab466d47098ab21c2231cc7410b6916ce15d83610e4a1dca168cfd91fc63df47f08fe91f7a3bd47a9828900ca117c2d941bba08a34b206ec1bb01b90ade15b83bd05a102be0578a670c711a9631088348c73014c31d411d8d4a047431c87e105ae1f22418c6ad19c5063610b818c89e31bbc54c43b78d020eda0d4c49309e206a22bec8310af9228e0768486913b17744fa469da1223442168c69d05a11b6e36d8b1291331294906422d87da24820bbc22d02ed097612e81ee912f303c6068000912b000472c81471da1224e5ff84051cad22466418c2a8363207c31081b10509223e25484e3216a1b62444c9691e1e39ec0a38f3291072c8c028802690f30e9478d4873881a3342438c02d192628da436c5871b0921ae1c39078872718641c9419983ae0662434c1df03ae27ba117c22f168a23a231fc63f21e11e963d2886503be27ba433c5e104e105de0bb87e690cb24543d289ba90b7351c64f4357871a0d5a1f3c4c907cd213e902844c9017091c0a38d0a8fef3cac74e81591f011c3e38788c284e309c43fb8e6c8d2f3a847c281591e59180640586011d3a10147f9460188160ff474f43e789d60f9a2e5c6011e6d172681580aa86f33fec7fc84051d450dc62e585c91f8908be5dc8c1b06e22e020b2c22f02ca0de434b8b9081bf037c13e42f78a9e0bdc2aa47a583b2075c60c470f92a6077448a44bb8d5e1c3a1c9c6af0975057e3d2815f0726159c6504743833e42ac174464f8c9e25f436089088ad324744918569123d109e10b84268e271d0c1fe87128187030c10b8681187d1e2e2648ad88a27213c555427184e205645fa440d8f161034752851290b32ffc72b83ff181e000442c81931e0d129e5da84a70069216678983ff1e29072e04d81ca88a3114480b48578abe15841f047f7964a39da281c61d0b4a170a0f9c1f30a0613e23c7c78f0b9617347f3478f9f7217247e1466d8a661e3a1f3c05907cd09867c98eeb04c23eaa17bc44523f10bce7d883ff1f650bbe17782f31eaa0bdc7df456f8cda0f9a275c031003e049a1f8c56f07e213ac62c4513881a3a9a280c67f0fed13e6280851309f22502280c9530a023262427ca6f083e2a3a173c941193207644f042e585ca0b9c02b902e862b08d418a48398d6220e2311c70d0d4240c22becb071b120f642ae86231212)) (q (ReplayFast.packedGroup 6 0xe404280eb1eda03340608dcd1b9e43a48cd87950dfe44c43aa870700de0a9424680d91e46137c09d8f930992411438d82db10f512367b68e8f054a05648c88f228853186c46541dd9262077445c440189561e7401a4225844a02920f9c1f308010c1e42d84ec83e707cc054877700ee149483985dd077507ce05487770252189489a840100ee149418390731e5e0cac19d85dd03e510063128c2907a21a248bb43118d420c421e8c6790c4a16f422180be81531a2405483d1080236021e8c56106d61a2425d8429238a0f443448d81098644021e8c0eb07a110a62b0836b0c4a18145ba88e7211e130c00a91c521c90f4621483d109191506307842e822726740898b728a73253c377891088ff03448fd41db874610e40ed847f013d142e236897e8a0319fc340810889e3132443d44e38c42181a24bc49711510006405800110f1134600e8d0e897f04a443785b71e4d11ce29482f10a4d079e00f86b30d5a01fc0f38f49003e00c401986e90e261d1a0f3c01f00fe1ab435990a103ce1c52232c02d0bf2129a1f3c6890fad0f76354889c876f2f1c3778c4686b30d8c1f5823506b10e9634486b30f460b0469243978b3e130c3f48ccf07ba175c5ce8544857b0e940ad42ab8432084c01a42898d021d620fdc36d10ea0d7a080c1fb020109fe703866884ef18746cc8ab2845f05243e5422ba24e168c2d091f884230194045845f223d036606c826300f2075c14f4205837a06e407c8bda83cb06540ef815a839b073410286c90b8e21141b3879903c9081644e9073039a0d9c3cc89eb039a0d9c155889d06d2002483981eb04ba09c40b98888839b17e417441738cc205a654c86ef14a9052e37684f0826f20a4366413380b60154285411d83be065204dc09b012211ea04dc09b1c0a0294640920881370244343811d0c3a381435984d1014a004c2d0843b029636a441e83e321320aec2a0809b0d51047608e821e82430e54057c0af07fa102c741411d823a44540fc82510d0e029426886150f6904768da805706d20734029804d00b6120407680eb20b238140d9861500260d54426813d023a07d439c8889072e1fda08ecb771499046e271904481af014c6cf88471bde20da069c0d30111029e06b828906f50046875878709b21194008915c80cf093c8224027888a09fa003c007004e1acc3568679071200542e985d708e6310c88040278672001c08d802700ce04742cf80a70241019e08d8339004e001c3268067083604cc02d82110442197c0fe85d68267308433f80a680cf17e4033413184ee0aaa013c339000e009c16e80a70cfe167c2d4864d0262016c1f28627114904c608d8339000e009c053867f0c9a133c360918902621d44242413182360ce4003854b004e029c33f864d099e18bc2d381730b1207ac0cf8cd1028625ec48c85cb04e204c4057863307fa3e32053c50102d1009e2a5811b000e1a3432689eb004e04dc55e84c121c5009e32683390a96046c00385f9004e1304174836700121a3434285a7040a07ac05382ab0266050c4bd822b115e3214405879e845725440f2c6eb11c104ce2d386c503ca0d9c242813316e2050c2f783b6814f0ba4361868d0d0a16ac2d38cd10ea208cc05385d883cb18dc479418b845e1f040b2c6ef14b1029e174836700121a3410281eb065e32144bd81611a8e22bc1c48d0b0006101444980a71f0505863e588af10ca091a013c2e906ce1b140f580090c5e133c66884a3031617ac00e802710b21d4c1c485f282ab243453b4123912609c2090c137157a0584119411b90520b7c17082d9000e152c292905302461b6a06eca47149e29145298203149502be7c384051d01001e003867d0d721d0c35986ad07121c540b28746800f20a419c809b02aa02bc16e82e1000e2d8c32683230abe1a6c0a9862f0c620372003c0af05c20b5c16e833902aa026c34680070cda152c32681510242046c4288c8119a204840f58151033e1a3442382970daa198c36384bf02d2419c0c3853910b209c41c988f482431d24115411b82a2046c3468c9f057a061c2f7904502d200c42d681e50c21046e0b78356800f02bc17082d705ba055404d83390d1a046c003805b135232c40a883e4800f067c29281510c5e07ac0038cd0823702bc16b82dd0672055404d868d023637fc0a88b5f17621c6a08dc88f015f0ce40aa809b0d1a193408d836916c618ec09083230abe414c09c8bb100121a74057838f13221ec2057c55f02420da41f381bd015e0154576862c87cf47142c6884e8237328c3268cd102aa026c2a583e70012150c2628c85098201a42cd811b0886120438c81430fde15bc2f781088adf00240f581850add166e6428b5f028206142cd8c810c320a5c0f7459b83d615be29c81eb04e2224c2b8454387ce00240f5864d19a2026c31780072312128c0a088b089ef199c19b4007852e050c0f783890c02001c33b886709ed0f9e2a581eb19a2026c65b83e7116110362a191f8872717844ba4297965a1f420dbc5250819055e2cd885e82ab026c19c8155036e0a5c02d82110ade08840fe815720e5084616b868d04223604399429782aa026c0db833906d20a5c174907311aa149214bc68d05b2048410741b782aa0da43468393033e0b84668840d0a4a121414b913d036d0e4e31d864c82af13040b441558136) (ReplayFast.packedGroup 6 0x1fc2005c00b00da074c0b38fbd00de163c7dc80431f7e07140ac8f23054a03dc06a805f1b9a373c246813f09a6137c3fd80391dd60234028870d010a021c2788fb7207e00fc6b68cea810f02347dc8dcd1b9e1b2c822816f175e09d438d8fab1f5e3edc81f8087011102160ac8f2303a601b415281671f7a01bc021800b091a00e4775805101ee04fc06981268073373c6e680f7027e1fec26f8f691f7e035401c81930142025404280d31c8d02567b486cb10520252050c03901ee01042788fb703b61c747dd40959b9a373c82281c70e360ec47db81db1f75021604a84df1f7e03dc6e68085014202e4069812705ca015c03b880f04c2257a069c9f9113902e606981290a3627e42ee89c4814303dc036842b0142034c094851b137d028626f8dcd1b9e1dec1b0904505ca1c6c28d903f137d02162a78b410d8a0b94094400b80da074c0b38fbd00de163c0218fbf038a056479182a501ee035402f8041011e2f7418784d300163bac04280a1031e076464b8e090a5a3eac2bb829319663f0a005c08f034a002c4bf80db015902865ee84df09a6351c7dc80f700da00e404e8fbb014213c40698fb716de10e480440a189a6023c7dc8dcd1b9e0284822805705421c6c5d78fb7207e096c2bd8cea81431b2c3bd8184813b010438e404380da074c0b38fbd00de056479182a501ee01040508eeb01720bb418582c105860ae42788fb701a63ee42c780431ed242c46a28bdd0e3a1f62021c0391f7e071406a819303b6010c7dd4087a23633aa021c09302da3ed401c8fbf00be010c04e8fab0522021a04ec08504a205d412d8fc3013a0a6489240d381ee13c481e40b980da074c24640439ed23ed47df80b91f6e0164264812b05b60aec3668f93073e0ea402183ef1f763eac3c4852f09b648542fb842481733da47da8039010a3efc02f804103b633ac7dd8789223644c43f5911f013a3eac145829904b63ebc7e182670559028603681d302ce3ef40378fbf038a056479180d500be0282043c33f010e15b419f808702f20724397857281430144046868100de0a9407b8dcd1b9e1234325830b05820b0c15c831109a63ed4097812502560e7c7dc858f1ed2132408c8087207e0fbc88d87eb223e3eac14c81751f8501be7b681d51d1d010607080e71dd63a3c037855b01ce010403cce8f1f7210147e040418dfa44c437d874f00823f0c0738e8f01c23bac01c80eb1eda03b47d780cd1b9a373c03c80b9038a070c0df81c11f7e3ed47b48f430302351414d80ff16d20cf47d580a11f76379c21c8f9301b23eda03cc07900823f0c07380e11dd603ac7b680ed1f5e033406980e50dfa44c437f8e8f00be10641e2901f0c123eac04483db0b1e064c2a48f6881cb01bc46740d39f763ee403c8fbd0df61e1c0208fc301ce3a3c02f80e11dd602140758f6d01da3ebc22f8b6f1032134c26a8fb50f363efa03cc0cd01c23bac0758f6d00823f0c03780d301ca01e479140e58e021cf40cb8bc081a707140e181c11f7e3ed47a184e10f3501e67dc87010e7a1bec875806f00823f0c0738e8f00be03ac7b680e11dd603b47d780cd00f2117c2c78fbb01a6134c2708f4301ea04d47b480ef235645c4369818f0dee3ed2069c79b01ca3ed47b4839503c101e637d87870dfe021440c80d31f6a3eac03c84d30f363efc0088af51e8501e61f78ceb16de0e7c7db8fbb08861452037c0e71d1e017c0708eeb007202140758f6d01da3ebc0608dcd1b9e059c1528159091a3ef47918af501ee134c2708fb90b1e3efc0e2806f029e1bec37f87871032034c67583ef1f6a3eac7db839f0d26081c02c803480df039c74780eb1eda059c7de82a502b23c8c07b848d1b9a373c1fc903f00b2132421a812708a221ea020c0e71d1e0384775803901d63db4066806f00823ef408a8fbf207e01e403881d5854a0564270854280f33ee423381151f7e03b47d7828d01ce3a3c02f80e11dd602140758f6d019a1bec03c8795037e3da208ac06f1f6e03b47d780e71d1e017c0708eeb01d63db423481c521d21bfc6ae8fc0808301bc7db80ed1f5e0a340738e8f00be03847758039010a03ac7b680cd081233bc37d80411f7e11a40e287948083033407680e701c23bac0758f6d00de3edc7478039081233bc02086fd2262059c7d780791ed2064c2ff83db013a04547dd8fab04b63c8c82c80570c16180c2de91b480f31bf489886fb00de3edc0768faf051a039c747805f01c23bac01c808501d63db4066807910321e547da81c11e8603fc05084391f7615245b490b1031e0f6c08dc3551f550286050809f04be063c7048faa80f3119c7dc40418e061d6c37e91310dfe3ebc1468e8f00be3e4c0208b0500f2098c7918439031e064c14f8fbb1ed2075407c90e922e211a47df406f81da3ebc14680e71d1e017c0708eeb007202140758f6d019a37346e78fb908ce01bc7de840319de1bec37e870310321e54898875b1f6a07140df81c11f7e3da47a180d91f2601e413181d5053d036607f80c1231e2f74185811b0e3501be7dc846701da3ebc14680e71d1e017c0708eeb007202140758f6d019a036425d90e90dfe1c1c03782a50a872bd479144bb81d63db40e281bf03823efc7b4874d1e8503660758f6d01b207140e08fbf09c23d0a06ccfb908ce03b47d7828d01ce3a3c02f80e11dd6)))) (q (q (q (ReplayFast.packedGroup 6 0xec0088e8f1f72008e04a84d50085004605980271e4600e47db8047013a3eec04a8461001600fc1fc80710df63ee46a780111e8601047e08faf1052008c3c7403f80723edc81b8cd0807702cc0138f2300723edc023809d1f76002c01d8e8f1f7240fc025403b813a3eec01c8fb7074602540138f23001600ec1fc84171f720e0c7de403b808a3d0c04a8565013a009c791803f01de03cc7b4803b216235143ec813e807f01147a180411f5e00fc7d58293065e3f0a01fc0451e8601047d780391f6e025404e8fbb004e3c8c005832f1f863ee402f803f1f7a46dc77584391f82380c6ba81ac80bf009c791818f032e32ac775404180820a1c1468fab1f8602446594045813a3eec01c8fb7004e3c8c04a88a100be3a3c0228eeb0092009c79180f1013a3eec230800b07f2021c7dc405fa0961c040598039010a3eda01cc039212e01e201dc08f008225fc2378fc305320a4c08d8fb4807302b405a8f69011e00e404e8fbb012a11840e280271e46002c020805f0076035403886fb0e021e1c3bf80610e7a078c4bf846f1f863ee41d38b6f17d2159c31a8424816b025404e8fbb004e3c8c297826b007102b60138f23031e065c6428eea812b02547df409f81a2035477580491d1d0256020808988da20a44bf4087a2ba1364393879119d5020622e8fb88097322c03840458382009c791819700160104450871f21fe44c439d8e03086e10e47db84130fa211fc7df403f88ba36545a5403d880e3f0201cd0971d1d009e00580411b9a373c04083f9010e3edc01f803d031e00e421b84491dd601140258e8f08821fc47de8fb91e86135c044809f0e1643fc07a8f69034e009a044c08100160fe401e818f007210dc01f84491dd6021c7db804500963a3c7dc84411f7a01043f88f4309ae02d406890f31eda1e340d0904b0111012e23180cf1a1100e67e0803f08d60104245804b1dd600f40c780871f6e02041fc800b1f720e8401c8fbd08823a3c23188010df6096c3c38ddb1f86199c7d7826304be3e4c04d8faa8073021c040803f08d60104277841920561fc401c8c3b09d100e601c80aa809700f401f846b012900f601f8041007a1124056403d808200f4775804b0102002c0438fb7007e00e405c847d04561cdc46d40b981f23da404083f90016118c37e9131019e021c7db8045007e11ac020848b086e027c0c981e91ed9012e775803f08d6021c7db808107f200e4005804b00ae470417180b90b5e034c163825b07e646d41108fab03fa097c7d780d708d611f489486670a81035e23580411b9a373c013848a81a70ef46098a7481733f041fc80cf1f6e11ac02080b9086e122c32d822b13aa17d205cc3f90016442c1d08fb880973f041fc8eeb001601047c985b1009610dc163865704c1012e24585dd0cb617d201fc0871f6e02041fc803900823eec02580f70fe23a3c7e0803f024e014402b80d31dd500fe0438fb70082012c3f88e8f007e3eec04083f90016063c05c8eeb08c6033c21c8d088173012c05c8fbd01ee468c7df8fbb0016212c0d28f690aa214bc46b40b98082012c3f8808709de1064040409580a237bc4258dcd1b9e06ba025cfbb010e3edc04083f91f8202547de80b900a2012c02b8eeb1d1e034e7c985b1078102560438fb7001611047478fb908be0d2401c8094817302e426984ef0072172205ccf431f76021c7db808107f2002c7dc8b6f0f121e34898904b01ea3da405c818f034206947b68eeb008a03448a740b9801602041fc8fb916de1e3482580f51ed200e424a408781020fe4005841108263ef47478fb901723d0c26b809d1f76021c5b78eeb0f1a321482581a5011102e64148041017211ac67b40b99f7602042098e8f008200e40f68f6d01aa10447de83f90b923ee4747800b09a61cfc5b7409589a61662040c6a90101021600591b11f81020604080390a5502067de80392056144201ec9a31d1d00e60058041007202147db809d007a121424387d108de3efc2268081088240fc04a86d507e102562c2856881033efc7dc8fbd07f613541bf83b6807b021404e8fbb012a00f457b8fbd1f6e00e40058081205602e40698eeb0872249c27d892881a7002c01c809d1f76021401e8af7012a020405c8fbd1b9a373c42584cb077236341cc8f428173249449b409587f23edc1d184b109a6307c4258eeb008a10e41df87810f0e2dbc7dc40819f7a0254815800b00823f0421d8c810912122c040846d1f7e028626a8fb8807b02147db809d1f760e8c01c84b10016110428d85211d1e3f0401e8f930142034c21d80b881a73eec0058dcd0bba24a44ad8439083e3bac4a3844d0b06035a05ccfc1190212242f140a18fde025600585890c8e3efa042c4c90bba002c81588e280df177444840399f7201bc7de84b1001600e47b680951f6e0c0457b83fb074212740f880851f7e11dc2c3409580de3ef41e790971d1e100c668408981ea3da2043cc8b08c501be21b84b1001611042648e8f1f6e00fc0378fb9207e190c3c2870508c606d4775406f9f6e11047478f6d206e01ba042cfb907f60edc26a90391f7d020649e85df128101be06a803f001601c47dc86fd0f06190a005c00b00db3db401cc04103d9002e020800b1d1e00e47a1814513463c8a01cc00b1d1e00e4791815d00873ef420b8041010100e60058e8f0082) (ReplayFast.packedGroup 6 0x26c44e83dd05c2106c07285db0662001c2c2848701c20b744c881bd0d8206cc6a3909f09ee141c16b819f00be02644c080a5070e1f2c444827119a202bc3008395145a294c5228a071496391451a40e587ba0b840a2803c80bf00f42ed83dd05ae227434686ad00bd00f61ee82dd113a1a34356803d01ca113c3a040e58d1a0b5c02fc9a90e5a016c07283e2807b0f7416e868d03d600f442384550e8100f601e808f08f6017a087cbd50dde3192045c08b16ba097c7b88f7309b23cc203dc9ed0dde26e202fc89d07ba0cc46a380071652394c04783dd05ba1a3435687bb030e1e5c2b1801b103e2bec5d7403d807a227440d87bb07ba0b748e782d70662417423d80070d1a1ab464080e50fce1034310806900f6017a01ec89d20e627ac44e83dd066241cc12e82d705c21ab40c9889d033a3204356868d07ba0b5c23e840d066241cc12e83f905c2196c34f817b007a1fb44878895152605e42fa8e56807b22741ee82e1033a0cc4839825d08fa320427786a70f9600f408781a3147226644ef89ed056e27220d1c1a3077a25ec0a3cf371d02051c78941a38dde26b2087c89d07ba0cc408788971c9e0ef448981a18dde29a201ec89d211a304c01e417b99021a9c84682710a72068444b81a302f606941de87ec834b077448341a3920a1bbc49341a1917622fc45e88b9035222da0cec19f032f056466841938c3a085410d85bd0a021f0a0c0c9e902f31bbc4da417585e63a320b7c4c311e100ae0158019043905ae207836c82cf1bbc51c4037806e15741e4857d07b2220a0aed079070e1a1c55a86c10e4504d635385850c821b543298d930a621d2a088c6eb02d102e60b4861d0dc202e409a876f02ba059c377882314b2044452383f7167e28d41c8809482cf0574377876f09a629644668a470d46444451a415d969e232209ac1690172134c09a815d0a49059624990610b3a1eb418f415d8d52104430e83330b8a0b840a2c41b08f504d60b480b912f6179427786a90636304c26986ef119a244c09a40b989a6148405c85210c3a1efc66886a9028a17142de867f0cf216940ac83230fe630820acc1eb029f25ec056c0af0159051637081650dc214840a2861d029e169411a84c50cf22eb42dc85a10d0213241ec84c107be0ed435484d30f7e25f43438981012a20c441486f5006a057418c81590046234446f844d00d6235a0aec53317ba0a3c5e641598d0219e418c8501004634dc19181ab09ee1bbc0008a06829f13041ef86a90a4218743df8cd112fa1a1c465814f0d5a1f2435082fd1af5053e4178aa90d420fb43a38684828b18744be913b0b3e1d441be80cf0c7e0ed41ef8a71155a03cc0358a90826b3f1c087816a825f2b44903409d813a1e82095c5e104d9049e3118816824b03ac3e8411b8b561b7a068cd8901a1046636185f0822b1a0c36740f586d606c2079c68b0ee103c61b586a481df1acc2cf86890c4a0fac0438075094e0b0423240e9903a0c8c003875e81cb0cc4729800681b723ac3ba406180c2474a06cc26511da19a204cc6890d5a168432080e8812f107c0b88ab90d5640a40e187610eba1d8c3f287b90ed21cd480a8537068e06743358499093609041218099012e17ec23490d281af3be4630823e81ab09c4182869681a7130c47f40d18aba20fa067c61d1aad02e63548007066502d67ba81f71dc102ce19d8314815b3e3c7c583ff1d09028630e8594813f148419c82ea813b00dc41540958dca0e141608095063216843a690d8812b20f41c282c10d9e458c08190b281173b9477184d91da1021e45585be810327f44f0898d13ca27343f1899c80f30b0446040658d660192036c0c70cb1018630a827f16a9014602880530011013e4488a8507da299201bc0610c3e1564358806500da089410f88b30d122bec01b847d00f21f3c09684b71006153404082f5069e0d2c252804f212e021c3338bdd22c6022c277907310ed022e29288d320e60cd40d14087810e1ca4169408791a61b64394852309ea0cd425f407980da018435885590c3e0194112821f00f2020402d821d005611e424080870de21bd2043c21f0d12358c358904480f31564358806d00c2187c0328225043e2bec01b909901260f0c1bb821f10ea41640fd8c27004601e2040c56b08b501b6036803700da0204036861f1196171433f86371af10216394833a8103060c047867080f72afc03cc6510cd101b63dd861f0ab201b2039c5c111b501c63d48a9480db006471c887080cb1a3488b40618ab20d8c3588afb00e609a43dd405f99aa158a025c7d307b2362408f403f83720744070803e808f0124102404580b60f942908312808719fc2dc84ce80830bec3b3900c807b21fc23d403b8d4e227201cc38b0631009e03b88e48017002c036402388ea43ba008c35504b1002e04a81c5013a3eec0138f23001600e47db8047002200ec01183f9082e3a3c7dc80d500e21bfc108402380723edc04e8fbb004e3c8c0118eeb0872380c898803d1f71008e01d80391f72008c8db903e804700440138f2300723edc0238095038a02747dd800b013e084488d86ff00e22dbc0118e8e807f115c03d8dc6807b004404e8fbb012a11840e2808b00ca027c8cd403b9f7a00ec3db80271e46025401c8fb70966164400580a1007a146201dc0391f6e02543c380808023)) (q (ReplayFast.packedGroup 6 0xfc1fc83e1194605120a3c4870fa2346a0a2c3f9036d00fe1c2862100121ab42c2807713222dd424388a30ac603841429193007e001209dc9cb026f00245ef4041808204da09ac041026a04de65386ef181504d6257812108f5048e65286ef1811048643086ef1119045e30e8cd880c31904030411184be098c7cb407f951e2a6c2b38a84806304a40f5807f0061043e61e8c5118b6125c62b40f58a7a04b2072cabb0a7e1b9206ec0dd1041037e7ed8f7b072a3f5a06ec6ef104d02f62e68fe2816f01dc31085850ca60a1205ad1a10509027e36080de8137394c44e409987160052045c721216a005203ec2c305820ae403b88b504b20a9c12b403187763c42014c07d0062006c014802f0d1216e405b407d82762e3403e851f113901fe3d2870e80fb00c403e82f90fa901f600d807f09520b143b7868900fa14343908c27040101f609d807d0a6a2e3203ec13b171a0cc48f2405b8b021e9c5944027813e1614045809915de009c2c08b290dca1e9a013c09f007620a4045861d013222d407680e1004e016c2ee80eb01ce1ab433488cb0d020eb43ff809b1ca60f342188a1702761f2c264800080b70024356805b213222cc1e683e2804f1ab43448077004e01f41098c330b7223dc160825881370024356905f159617b42b18afb017a0db204cc58509e643b444d408b90521be404582352136140a045c8290116026416083850dce0d7c3a28756813300ec41488b501ce026404d86d906321384439409b9052027c04588e90d121ab404c840d116a03b437c861d0136037409d80b50cd103768488b890309026e414803b116a03ac07080e70c3a1ab4344809b027642d435491270b8a19fc2d181c7069a06cc0ac409b9052022c47486f9013602d601183d4813720a437a40998d02449a045c8b501c203b437c861d1c4210ec24886ad00ee009c2e1821904b20b041c286e515760f9c18c874d0fa9017e5478a7b147e0d14514405d87ae0f1c35086890b3e046c2534051825220cc8bf820480831bac543403fa32607fa00fc01b003e10bc25e403d83ce222a010c363070a1cc4372850f20f10026010800902210086526814b001300fc01e889d07ba0cc48398099013600243cc86450e5608cc2ec4009913a00241b080210d4e02d402e809900bd008644e907307ba0cc4004836104ba026464090bd05be1b1404d803f03d6010401e800719a20e6c010805f09de27ac3e58155000209c42f08a128043334404c803f1066204c0ac4009913a0f74839809b0132320401f803d0e56008405a808b057600243f38051092902d604c803f08fa02c2045c89d07ba41cc04d80410d1a1ab404582d9041e0372045c89d20e60f74198825d1066026c020803f0d1a1ab404586c708aa20cc072408b913a41cc1ee833104ba026c020803f0c3e0392010c89d07ba0cc4839809b007e02646408041007a1ab40108acf0116001c1cd83e1016a097406e89eb01cb0f840f587cb12f607d40a340dd99a200fc8558158816b0aec0bb800881171ab444e80210d1a1b1c35380f501ca017644e8c81013242f41ee8331028600f40b04021807e00f444e83dd20e6026c395809919020cc412980dd0d4e03d43a98099113a320401f803d07ba41cc04d872b04a6037401082e9113a0f7419886a702860264839803d13d6104402e8137005a13dc3e58001115d0086020889d190202642ac803f04a603741ee83310d4e050c839809b03d613bc01e868d0d5a042c16c802109d60fa42d6868509ee14ec457897b0116000c05a810f150629cc54085b1087903d640d847a81bb0264020803f007a22741ee8331000e037400485b323222ca206ec89d07ba0cc40039073013600fc0f785810ac6027e41487ba81370cc4846851d000d026644e8c81007a0f7419886ad06ce1884034828302ba1924329862106ce0a1413e884b1049010601f803d0c3a01042e8804106ce00f430e82830dea1924329405f855213da020c89d20e600f430e85c5007e20a4208804100121eec3c54041913a0f74198803d0c3a17148398411000e2d0c11c84150f9633445de8637102620a446585a504a600fc0f5825d165206241c387bb0f16048c173403f807a00fc4148428807f017c04c889d07ba0cc4356861520e60104052803e8083027c074403f807a1b041b485db113a0f7419880dd05d2045c02086a70b0a026c4c8803e80830da401e82e90216176c44e907309de185404c83dd066201042b281ee80831f2c4578041149e244c5228a49145a291c1de84b881cb22741ee833101c9037644e83dd066200f416c81cd057e0ac483984ef0c2a1b0404c83690bb619ec04d80dc81cb199443540dd8f9622bc0208a4f14a629145248a51148e0ef40ab40418dde29fc51c8a3100822a5a04dc5072121017e1b4889d11ce320435685db0d1a1b1c2af805e81330da401e86210506026427b80f48133227401e83690c420a0c1ee833100120ba43a584db09ee09f202fc0dd03421bbc44e8a75150e2a4c1018a96807b22741ee83310d5a0b74170803d0bb6106c02f80e5000e067c07485850a0e13dc243899101c206f40d986c11a8e026409a8281042e376466886010f962224138812101b90266072803d0bb622741ee8331000e161424380e11322141c17082dd013602641f98153065a33f42f64099807a) (ReplayFast.packedGroup 6 0x2060c187ae80ff00849044079936e0f1c312808706c61acc3448b510ce60d0c34881070d09013e01086250d02167c027859301b2013c03f86b30d12167c33f8681010208042ee90fb06c624041a1818300f203e407f80211012089c050832b02be0cd459e82ef02263ca2040c681009e167c2d1867f00421acc344808104021774041835917bd01ae377806a81070fac3128083043217141da83df0dde1412041c89106560d8c36e824b0632057c19a8a85064a266a040c5a30b3e01fc340804f06c619fc35983eb0d12080404086dd063217745ef8a9a8103177404090731535020631282190b8a0f7c53a83b50652148c1ac84ef144625c43fa82b3010501fe340804f21f60d8c480802102fa0d0c27e876c80d702e4524404f86c61a044808021009e18c4035801b06861db2035c021009e18c4359891b0b3e0d8c34089010c4a1c340be877301b211ec44f404f825a0084027838d00d603140f68689156a1dbc03f833b12f624247bf407fa0e6020439484c5096a086403f4081a11a22b203fc0c5206641cc3948075898a065a035c3630d0224042cf867f07d6189461b855503062f741a187290165013e2cf802106c61a0432c89010c4a194c334402186c60fac312868904b6008455a85dd009e01d433f85970d02168c2cf8901046e145c04e87230c56037436c865508f6194c3dd86f301c20a1414085b90556376446980df00d620345ef8081066a01fc2ea406b8ac601ac0d980f7026e0cec29482d081bf026c276856301ee06ca06ec36312021a2455a862507d6472423d86530b0e1eec04d8d930ac60a1410c842280eb013c01085dd0c4a0d8c06f83330b0a1aa44698cf100ea03b48e48b5108f6194c3dd812501b903b6414872280eb008419986a90b0a18941f58087136e0d8c35986890db220b438c865300ea26a407083510501037e02787e1009e037c3128087136e1a2455a83630d660fac85786d51a92113c6a6871908f6038414084a10d0a23f469240df8db20d8c5a88b2d0a15013e3448ab501ea03b406f804e81db1a2455a868101da43ec29f86d881db18941b1868112021c8c1c7859f0b4619fc41c80230ca60bdc0c182ab0e49013e01083eb046644644db83b50c4a00841b18c37026e013a018c65b0062288a027c5dd00d6013a06fc74511320d4c67c40dd94ae144c06f406d998a01b2000c80d0001032e406836b0e522ce423d40c98c4a1684665824d195a15e46df40c186e2173a05dcb790043009c01040a186c61acc2b18b74812f00dc04ac5dd00120ccc35489f48107196c51780b9146101ae27790730155013e4488a85146629ec55581651451012e32d80b912e100de0008027113a20d439440318172287a015c6a90061000604d8009006e2024015861d006e202417886810cfe2c3c00080090d5a1a2405081eb1166426c0658bfb067621f42ee8141019100de0008037012e18744be91f90096155c24f8c370aa614a424f855700122bdc3be84cd01ba44ba025c04b0c3a00dc33486450c56000404b85dd1122040c27c8891009e1a64542404b8a2e199c07686d50a1638e42c340438ef2020c2e240018c3a41cc02580430b8a132420d84f720e6012c30e80430b8a132420d88cb0b4a25f401b809713020f7c2af8401076a004c85e908d0f6a038407580e70c2642c43e580011412282c5078a0d00d62852021c55f16161aa484680370d12010c1ef8ae10175010e2af861d0b7a169408f804301823aa43da404ba0e61874356804b175a13142e2908d0339012e839861d0ea20024356868906da012c5708201012a2f7a025c6c50c3a1a242de85c50cfe032c0214037812e187400486ad0c7a012c01b836c82070edc62d859d021d0376306816a8197015c05dc0090d5a2b22027ca8f15562a14537804f091e2a6a04bccc50c821bd202fd05f18d20b2a02ec0dd012d014e55e859f00ba16f405d800900be26dc21d86a9224e177456883f90b5e1dbc118915b21320a74098821d1faa3a4c0298eef07823f5c0978249085d02ee02e80ba8193052448140bb8876167c893839d2371017635483c710520f5c35086890b3e046c2ee805f0ede456c390805d184e16ec3e680bb07a6149a02fc82918c644d435a83c70d12167c06587110d421b0c8e98c3f019223bc35485dd15a2046c32e84ad020e04643f383b50ede0eec02f40bb8206111c0068902816f085c2e2402186c62c2c072802080fb1294613404593961b84122403f80122884354831b0082320409a807d0bc200fc0048695008a1f6c3b2916b016e2e4c05282d51362043448540b7801200fc34a86a9063604d403e85e10082320402287db0eca45ac2d7821f059e0b543378fa707da29f483984ef0082320401f81350012394c09181670176214c05289d080fb2a2c35480410d5a1a1c36b86451c963152022c5b5151900fe09080410f761b240208621026a0fe42d7804507c2051c06080ed01c2051403b80b7050201f486b86a9027600fc09e407d808a1ab43648041026a0fe42d783e1028e188406083f7028a038405b80ed00121a1c29886a90276426c01f807d11e204540dd414581ce05120a5cce3049e0962022c135008216bc1fc86210136203400490391a361b54320848720e603841fc8ca3029623c4022815882970fe41978ca3061a2ec40ac403f87f2))) (q (q (ReplayFast.packedGroup 6 0x16fc0008273136e01dc35c821700262f7c04386890e521a144be87d312f21a82009cae10e51003e39689b6800318942df821717be003c4db90730002104439440018002003c31285bf136e021c1f580290f7a00b2007c0010c4a16fc10b89b70d1225f472987d315c230dc84b8013175a04e483986a90cfa003c867843309920ccc15588c30211004e4db84c520e5000631280010026006a000c62511ce02a4021897d000218a435784330131010e054802d136e1cb4394402d8c4a16fc4db9097042e234c34486a720e636a46df905f0d52366400684ed0116038a00ac625002a29d400d8a39005a16fc4db8209042e0ed451188d322d61d8c83987ad09de41841ba900522f224e445e894500ee239a016c015003618942d08117005a22041b38217085202dc6428fde805b010c354831b20e613bc00a801b1472288c027807706d600b4013404f802a168400680430cf219fc3128afb009e023c59c802b0ac5013e00a801b17be16840069073006a2e9c025c47b0a4900d62d185a107d61894155803502661712021c0150036168408b8679147229d434480a908fa00e4511800d17be1ca469e80770a122e9c384888d01a500e63128367016e01a422c8fde803718943448363156a006c34085a11202002c0048217169e10a406180b700b212541c691ce803718942df89b7042e002c66280c90896018a00ac625031a25f400a86b306c6002c61b81510b4210b200ac62512fa06343448bdf0d5241cc00d859f0c7e44ec55e837d010e03cc26082ff060610cc00a86848037394c53f818d20e61dbc51c8a230c4a012c33c85a10c52003401d80430036042c01c8c15180a2f644d9886300b9006e31285a1031a003401d804317be1aa433c86290d0219fc8468e5307d6006c36c81890a66042402784b504321f0a027c5b90f8d012e0c68071211a18945ef907312fa16fc4db80870fa60abc262804f001a012c0218381086602fa027c6af198a1f12025c18d17be41cc354800d00961ab436c82fd0f91012e021908d03123214025401b83121a042cf823500e2012c1c58319027e006c40a404b83d633441f68bff0ae1010e13b844c807718944be83d11b1205441ec80d118521574069827901fa2c8a01cc4ef005a012c81487630e6a00e40eb8199157205b45a08a868073253c408892700ba2514371844d13022552016ca75092634f47149028804f0b343128a490dde28e444389df127204340eb86e31572326c6468061004e260423d844d0e5100ae17b8cdf0aa90036013831d004e0034015859f22e6162c358807c8057009c005800d07d600ac83986a9046a138401c833280574824013c0191616009c046847b1b25009e312800b022e00641408023854e1fe200cc00b0c4a1b1403b836b022e006461f85c50cfe0c74642827b054e145c347871880331894139866908da00642cf86591052008c3dd82768047189413980190b3e20a423d83eb046a01dc00685b90cfe19a43cd836b04f21b140058d43052e154c6a283190129006635c800d0d121a1403b882908da08641f584ab0b0d003634180190d8a01dc236868f003201dc31286810b7e11b436289b70c6e163484b836b00160fac23d802302020032011c683058a0f2c25e82968033002c00c88290d0226dc011847b004e026c3dd805e8047006441486f90c4a1c8c01183eb0d0208d400584db010e16fc344802b0e2e11ec00686a1062e25f4042400d8d02177419982cb026e240c07d8473001900663128681010e26dc3418019011e00b404980c71a62162c04d8d7900760f8a00cc019063900ae340867d0c95006690486250d02021c4db867d15ca1a9c35483330d420f2c17f8ae301b60a9c3e8400b80160d8c015802100321894077846d0ca6357a015c021063a002a00cc091003200b46b0802a80171acc1f586250d12002c0278d59058223dc2d18043174e0aaa021c3eb06c61a24312804f0582002c3598d5911ee167c11a85970cfe026c0968021007617141da8079054e010c02980550f2602ec11e8cc309da0d0432984ef0d520c1403f8cd10f96020c26e832f0101020e1d9917915ce25842bf8a2081031eac3f286ef14a229645298fcb0da217f203fc03b19a211bc1bc80c100e1014e312800b009e356434483eb05821acc02988f680f318942e2828500aa014e5d3870c809f002c0108363009e30fc33f8681060d013e0058021009e3534077862501b2002c6a680ef043200841b186b30c4a0d5c01582c902de0d0c06d8cc8809f0d8c13283570d0613b41c68d4706b500ae1c684fe8017013c029802b157a013c029802b0c4a008403c85dd00fe02044be8bdf06560cd429184f51122002c05e8fee81030d8c31280870b7e036427f407f80f200841c64079809e26dc0108079075620f490440798582356431280870b7e1acc34482ab00f20d74083871080f3189406c85be80570fac11a83eb046618942df8087136e1acc1f586890ede356416085dd184e1e8c1d2871b020e02a43ef90e70055014e312804f010e26dc2df83630d660fac1e3807900a62d4433984ff06861a440838c271c41014e11a909f21ce014a03cc04f0bae013c4db83c70c4a021c2df802106c601e41fa83430d2205f406c877280f3013c0108079071a013c17883090c4a021c09683eb1ab20d0c04080a100fd) (ReplayFast.packedGroup 6 0x1b4c5a0844d240a43243318014800b0044006849f012a38e449f8029004a155c3b7804700121ab483c872306de1b0c310861d0c3e066c0168027090603ac07080e719a20dcc83986a905fa1f2c009803115be12f40b680050032132405681e503be014c6858a06804f003471c8336801b227400680270cc61b52013d073105216040254025871e25fa006c00d0043000444e400d804a00840088041197601dc2528667001a009c0148848804b004404a8041008e002435690bd004232ec71787450cce1eec23d871901c2087c1b986a900b60bf4018402190521eec23d871901ce33441f081b68033288c51c8195227d005e77181111eed004602386ad0022005c01080371a6a0e14160893f0dca1f7c052804f0a8e0062010c011008e08e200bc0170c4201641b18011008e010439180430cce08ec8cc827c802f00440238517213603c2008c047001220a423d87bb19a2320402e825b0c42008400b805709ee1ed433480cd01d60384073862b1aa200fc11e820900220094037883b10ba178431c40258412334402386ad20e61aa436c802500be00e429f804e804b41cc36c8cd1067a1b2432d802510ae2f34056860109c201840ba8051052a215402a406183860a8a008c0170c421ed4070803f0412354411e8363016a19a431580e701d600240108cd1008e1ab41c2889d1bb241cc35480390022017e03d8181072618e201cccd1031e017c1f088590072410202fc4c7098a216202ec05d10521eec05280b108f6073c02f8061014a21a2030c00120e60024052804700ca003c10f800900c2018c0c8818300ce14745ef8385058242ca033ccd103ea0f840298e8a80c7018c668406580123344356852d043e018402780630321013e0c38797020a013a031c535029d018600482bc80bf0294414847b19a21eec023806f1076025c42e843f1086072c093405d90521eec23d80e70de21f4436a40598ed60024010836304d1015e07a8445240d01567a78f4b1e9a117c1bd405380a610141ff8fa480a73e842058fa680a33a6474a83fd1d2d013e8338012809b28245058a0f142604ac5084049841645ac3b0875d0fca1da415a80d6808f0c9c44e404581c21c62008c26f0446015c008402d894600b2021c3850db21b5c16080090d5a0d8c87d8021002e34fc072802d030d0106320876b0e4500461408011036500fe36088c4801b0034453403d801a052a01dc00d04a900e600687b2806b00340334031801a1032016c00d110900ae006841c805300344184027801a20da012c00d075d006e00680e2803300341004017801a2ad200ac00d0d8d004e0068684801f179c02083210002301c01f8044801b004c34486bf0d761a34006804d043e35940fc8716801b005c0098417001a058c2ee8013001e1a2435f86870d761a346e085e910660a12006c0130d7a1afc345868d00a21aec00786bf002a0a142ee86890d0e1a34006401780321774009800f0d7a1a2435f86870d161aec346819f0092011c14283bb002e003200cd141002500564198013802a004c00c8483011100660128019231a343200cc019231a38da00cc68b19a210148c58e48802b1a1c3458675002a0064668801b09ca13d471b84050ae90096343868b0a21006e8c68019906a004a00bc68b0d1a04a200ac675002e006468684e700290066343868b0a4e461c00bc00f00261a1c34586bb002e343429584830cd220a46594017801e33ec35f86870d161aec346816319d203dc4208df319ca0a1467a826310090056343868b0155004e11484531c32003c0b98dfc801f1dbc62f801720ea1a24346821f0d0e0cec0128da102b60474039400d8bd2352a005c8c7152d001e310836b116a161415380a308e203c2000c0070002270a003d0730002025c30e866908de001c208913b0025001e30e8001000e025c334846f001e003400a801308de110c005401580020e5a006c00111f20032007cbdf000f27ac5a7800f002a006420880070a4a0f64264864f028608ba00cc61d0b8a16f433c8afb05ba1aa200ac61d001e01943348b4f13d6000404b846f0a3e0e2401e8afb06d207ac668818b12f639fc7c284051f05003e30e8669169e000404b800f0a3e14743548d570d6e11bc30e806d0026113c06d905f18d208b48e9400f8002025c30e8669169e033c237800f0822004e21d8658801f2d3c35b89eb0a4a03a403a400d8002025c30e866908de09dc005c6170cb10006007800b08de00042cf85a10032109c3548333001a0dac59c8035174e032c32c400f8002167c2d08019084e0034354833300160dac59c8035174e004c065800f06360fac11a801500363f2c038401b82fe191c3778aeb148e2e7c8888c028033004c000867920e61aa400585a1022e0fac00c847d00720034292833303e62e9c10c87bc8033196c00a80010cf241cc009800f0ac618945d6807700d5004e00085a1031a003401d86790c52394c00586a9063641cc00a865b0025002e00085a10036063400540138172009c018400f800219e431285a10d1220e40078afb0e1230dc00d801307d618942e28133013d004e3128839001e000433c86890e12168461b801b022e212433386a90b3e19fc10b800d00561b546a2838b05120cca007c0010cf21684340867f0d121b1403b836700321534206803b08fa1ca2000c00f0c4a)) (q (ReplayFast.packedGroup 3 0x5c44b8401585da18e47b28f6f041a0352009c00500260d94022827a8027004444e86a920e644f44f5800119020024356809104b2081c00e802f0066134400d897b0f7611ec3fe83e5015e3342006c011113a0014310913d0002320400180090d5a0dac690880d000e138c01a8256800b008c4e14003800a0084333800d1c721eec00180130e89000e0088095001a38e449f86ad008e00b43dd8557093e0e3c0048003064612f400f803b2409000e0088009001a066c71c80250f76127c49f8029008e1ab424180eb01c2039c668804d1a16000c01587cb080a091c0a680168027004400680051c7224fc2ab838f0d5a) (q (ReplayFast.packedGroup 2 0x28d2002c009144628e40248a0e80070044640800300121ab489e80051a422034003803d001900160088095113a1aa483980050c4244f44f586690c56145c0008c810006003c02380090d920624009820911e2464c84d904121ca25ec3e58015002e3d8c7ae8e791eb610840538f60802f003c3ee86ef1472) (ReplayFast.packedGroup 1 0x5d5800102d21bac3768a4c800332040058003113a0004403400380221dbc0018009000a1bbc5038a1d0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30480 : (runProg 6 (evenMask 217) (s30480,get4 s30480 0) p30480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h79 h84 h87 h96 h99 h104 h112 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s30480 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z7813 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5055,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z5623 u96 96),Z1826,Z1826⟩,⟨(R (R Z2744 u54 54) u61 61),Z6504,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4567,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1126,(R (R Z5159 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u104 Z2072 104),(R Z5770 u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2962 121),Z6785,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4825 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R Z5346 u96 96),Z1370,Z1370⟩,⟨Z2251,Z5992,Z2251,Z2251⟩,⟨Z3355,Z7049,Z3355,Z3355⟩⟩,⟨⟨Z635,Z4933,Z635,Z635⟩,⟨Z1578,(R Z5493 u112 112),Z1578,Z1578⟩,⟨Z2439,Z6244,Z2439,Z2439⟩,⟨Z3632,Z7453,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R (R Z5080 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R Z5640 u96 96),Z1885,Z1885⟩,⟨(R u126 Z2813 126),Z6580,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,(R Z4659 u112 112),Z270,Z270⟩,⟨(R Z1205 u20 20),(R (R Z5180 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),Z5816,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3088 64),(R Z6854 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z485,(R Z4847 u76 76),Z485,Z485⟩,⟨Z1398,(R Z5383 u112 112),Z1398,Z1398⟩,⟨Z2282,Z6044,Z2282,Z2282⟩,⟨Z3425,Z7092,Z3425,Z3425⟩⟩,⟨⟨Z679,(R Z4966 u96 96),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5525 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6310,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3675,(R Z7539 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4288 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R (R Z5114 u20 20) u84 84),Z1038,Z1038⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5665 u112 112),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2853,Z6660,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z318 71),(R Z4746 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),Z5231,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,(R Z5842 u112 112),Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z6892,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4874 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5422,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2326,Z6098,Z2326,Z2326⟩,⟨Z3489,Z7205,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z4995 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5583,Z1735,Z1735⟩,⟨(R Z2610 u116 116),Z6386,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3739,(R Z7595 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5132 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5707,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2896 64),Z6731,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4765 u20 20) u76 76) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1328,Z5273,Z1328,Z1328⟩,⟨Z2222,Z5871,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6938,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z561,(R (R Z4905 u20 20) u84 84),Z561,Z561⟩,⟨(R u126 Z1533 126),(R Z5441 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2394 126),Z6158,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,(R Z7300 u99 99),Z3568,Z3568⟩⟩,⟨⟨Z779,Z5027,Z779,Z779⟩,⟨Z1759,(R Z5606 u96 96),Z1759,Z1759⟩,⟨Z2669,(R Z6444 u116 116),Z2669,Z2669⟩,⟨Z3801,Z7744,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7852 u116 116),(R u1 Z12 1)⟩,⟨Z864,(R (R Z5062 u20 20) u84 84),Z864,Z864⟩,⟨Z1833,(R Z5628 u96 96),Z1833,Z1833⟩,⟨Z2761,Z6524,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4603,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2079 104),Z5775,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6795,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,(R (R Z4829 u76 76) u96 96),Z436,Z436⟩,⟨Z1378,(R Z5350 u96 96),Z1378,Z1378⟩,⟨Z2255,(R Z6004 u99 99),Z2255,Z2255⟩,⟨Z3373,(R Z7061 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u79 79),Z4944,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5505,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6260,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3644,Z7465,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4164 u20 20) u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R Z5086 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,(R Z5644 u96 96),Z1902,Z1902⟩,⟨Z2821,Z6600,Z2821,Z2821⟩⟩,⟨⟨Z293,(R Z4670 u112 112),Z293,Z293⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z5186 u20 20) u84 84),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R Z5821 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z6861 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4857 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1406,Z5396,Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u112 112),Z6056,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3439,Z7134,Z3439,Z3439⟩⟩,⟨⟨Z685,Z4975,Z685,Z685⟩,⟨(R u65 Z1692 65),(R Z5552 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6340,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z7554,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4318 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1049,Z1049⟩,⟨(R u104 Z1954 104),Z5678,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2859,(R Z6694 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4752 u20 20) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R Z5238 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,(R Z5847 u112 112),Z2177,Z2177⟩,⟨Z3211,Z6897,Z3211,Z3211⟩⟩,⟨⟨Z549,(R Z4882 u76 76),Z549,Z549⟩,⟨Z1475,Z5426,Z1475,Z1475⟩,⟨Z2336,Z6112,Z2336,Z2336⟩,⟨Z3503,Z7232,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R Z5005 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5590 u96 96),Z1743,Z1743⟩,⟨Z2619,Z6404,Z2619,Z2619⟩,⟨Z3757,(R Z7603 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4451 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R (R Z5141 u20 20) u84 84) u112 112),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5732 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6738,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4782 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1339,(R Z5297 u112 112),Z1339,Z1339⟩,⟨(R (R Z2239 u99 99) u123 123),Z5958,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6957 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z566,(R (R Z4909 u20 20) u84 84),Z566,Z566⟩,⟨(R u126 Z1545 126),(R Z5457 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2404,Z6180,Z2404,Z2404⟩,⟨Z3589,Z7322,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z5036 u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1763,(R (R Z5610 u96 96) u112 112),Z1763,Z1763⟩,⟨Z2677,Z6454,Z2677,Z2677⟩,⟨Z3809,Z7755,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4021 u76 76) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R (R Z5067 u20 20) u84 84),Z895,Z895⟩,⟨(R u104 Z1855 104),(R (R Z5632 u96 96) u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2769,Z6534,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4632,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5171 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5794,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6818,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,(R (R Z4834 u76 76) u96 96),Z456,Z456⟩,⟨(R Z1389 u123 123),(R Z5366 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2259,(R Z6022 u116 116),Z2259,Z2259⟩,⟨Z3384,Z7072,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4952,Z653,Z653⟩,⟨Z1611,(R Z5512 u96 96),Z1611,Z1611⟩,⟨Z2461,Z6284,Z2461,Z2461⟩,⟨Z3651,(R Z7477 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4197,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R (R Z5095 u20 20) u84 84) u112 112),Z958,Z958⟩,⟨Z1921,(R Z5648 u96 96),Z1921,Z1921⟩,⟨Z2830,(R Z6622 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z297,(R (R (R Z4733 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨Z1235,(R (R Z5192 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2136,Z5831,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6884,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z503,(R (R Z4861 u76 76) u112 112),Z503,Z503⟩,⟨Z1424,(R Z5401 u112 112),Z1424,Z1424⟩,⟨Z2313,Z6066,Z2313,Z2313⟩,⟨Z3451,Z7190,Z3451,Z3451⟩⟩,⟨⟨Z696,(R Z4983 u96 96),Z696,Z696⟩,⟨(R u65 Z1704 65),Z5565,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6352,Z2576,Z2576⟩,⟨Z3716,Z7580,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4395 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u87 87),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u104 Z1962 104),Z5685,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2868,(R Z6710 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5243 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2188,(R Z5851 u112 112),Z2188,Z2188⟩,⟨Z3231,Z6902,Z3231,Z3231⟩⟩,⟨⟨Z553,(R (R Z4886 u76 76) u112 112),Z553,Z553⟩,⟨Z1484,(R Z5433 u96 96),Z1484,Z1484⟩,⟨Z2345,Z6126,Z2345,Z2345⟩,⟨Z3519,Z7247,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z5013,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,(R Z5596 u96 96),Z1750,Z1750⟩,⟨Z2652,Z6416,Z2652,Z2652⟩,⟨Z3763,(R Z7641 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R Z4462 u96 96),Z163,Z163⟩,⟨Z1110,(R (R Z5147 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z5737 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6753,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4792 u76 76) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1347,(R Z5327 u96 96),Z1347,Z1347⟩,⟨Z2243,Z5970,Z2243,Z2243⟩,⟨Z3318,Z6983,Z3318,Z3318⟩⟩,⟨⟨Z609,(R (R (R Z4914 u20 20) u84 84) u112 112),Z609,Z609⟩,⟨Z1554,Z5469,Z1554,Z1554⟩,⟨Z2415,Z6194,Z2415,Z2415⟩,⟨Z3596,(R Z7427 u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R Z5041 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5614 u96 96),Z1788,Z1788⟩,⟨(R Z2690 u20 20),(R Z6468 u99 99),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3824,Z7765,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4131 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R Z5072 u20 20) u84 84),Z909,Z909⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z5636 u96 96) u112 112),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u126 Z2806 126),(R Z6562 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z265,Z4648,Z265,Z265⟩,⟨(R u7 Z1149 7),(R (R (R Z5175 u20 20) u84 84) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),(R Z5800 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3032 57),(R Z6837 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4839 u76 76),Z473,Z473⟩,⟨(R Z1393 u123 123),(R Z5375 u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2264,Z6032,Z2264,Z2264⟩,⟨Z3390,(R Z7080 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4959 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),(R Z5516 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2509 57),Z6300,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,(R Z7510 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4259,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5108 u20 20) u84 84) u112 112),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1931,(R Z5652 u96 96),Z1931,Z1931⟩,⟨Z2848,(R Z6644 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R Z4741 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1265 121),Z5213,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2160 u58 58),Z5837,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3199 126),Z6888,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z519,(R (R Z4869 u76 76) u112 112),Z519,Z519⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5413,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6090,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3469,(R Z7195 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z702,(R Z4987 u96 96),Z702,Z702⟩,⟨Z1724,(R Z5571 u112 112),Z1724,Z1724⟩,⟨Z2596,Z6368,Z2596,Z2596⟩,⟨Z3733,(R Z7590 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4426 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u87 87),(R (R (R Z5126 u20 20) u84 84) u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1968,(R Z5692 u112 112),Z1968,Z1968⟩,⟨(R Z2877 u87 87),Z6716,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1317,Z5258,Z1317,Z1317⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,⟨(R (R Z3260 u123 123) u128 128),Z6918,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z557,(R Z4897 u76 76),Z557,Z557⟩,⟨Z1496,(R Z5437 u96 96),Z1496,Z1496⟩,⟨(R u126 Z2382 126),Z6136,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3548,Z7293,Z3548,Z3548⟩⟩,⟨⟨Z771,Z5017,Z771,Z771⟩,⟨Z1755,(R (R Z5601 u96 96) u112 112),Z1755,Z1755⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z6428,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3782,Z7693,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4494,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R (R Z5152 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u104 Z2059 104),(R Z5754 u112 112),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2958 121),Z6764,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4800 u76 76) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1359,(R Z5342 u96 96),Z1359,Z1359⟩,⟨Z2247,Z5984,Z2247,Z2247⟩,⟨Z3333,Z7037,Z3333,Z3333⟩⟩,⟨⟨Z623,(R Z4924 u96 96),Z623,Z623⟩,⟨Z1566,Z5487,Z1566,Z1566⟩,⟨Z2425,Z6224,Z2425,Z2425⟩,⟨Z3610,Z7441,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),Z5047,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R Z5618 u96 96) u112 112),Z1818,Z1818⟩,⟨Z2735,(R Z6488 u116 116),Z2735,Z2735⟩,⟨Z3837,(R Z7781 u99 99),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R (R Z7828 u99 99) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5056,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5624 u96 96),Z1827,Z1827⟩,⟨Z2755,(R Z6508 u99 99),Z2755,Z2755⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4575,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1127,(R (R Z5161 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u104 Z2075 104),(R Z5771 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z2963 121),(R Z6786 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4826 u76 76) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R Z5347 u96 96),Z1372,Z1372⟩,⟨Z2252,Z5996,Z2252,Z2252⟩,⟨Z3357,(R Z7051 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z644,Z4936,Z644,Z644⟩,⟨Z1579,Z5497,Z1579,Z1579⟩,⟨Z2441,Z6248,Z2441,Z2441⟩,⟨Z3633,(R Z7454 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),(R (R (R Z5081 u20 20) u84 84) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1893,(R Z5641 u96 96),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6592,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,(R Z4666 u112 112),Z287,Z287⟩,⟨Z1206,(R (R Z5181 u20 20) u84 84),Z1206,Z1206⟩,⟨(R u121 Z2119 121),(R Z5817 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3090 64),Z6855,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z486,(R Z4848 u76 76),Z486,Z486⟩,⟨Z1400,Z5386,Z1400,Z1400⟩,⟨(R Z2289 u112 112),Z6046,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3427,Z7097,Z3427,Z3427⟩⟩,⟨⟨Z680,Z4968,Z680,Z680⟩,⟨(R u1 Z1666 1),Z5531,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6316,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,Z7540,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4291,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R (R (R Z5115 u20 20) u84 84) u96 96),Z1041,Z1041⟩,⟨(R u104 Z1951 104),Z5670,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2854,Z6664,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z319 71),(R Z4749 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5234,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,(R Z5843 u112 112),Z2166,Z2166⟩,⟨(R u126 Z3208 126),Z6893,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4875 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5423,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2330,Z6100,Z2330,Z2330⟩,⟨Z3498,Z7217,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4998,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1736,Z5585,Z1736,Z1736⟩,⟨Z2611,(R Z6394 u116 116),Z2611,Z2611⟩,⟨Z3750,Z7596,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4441 u96 96) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5133 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u104 Z2907 104),Z6732,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1331,Z5275,Z1331,Z1331⟩,⟨Z2228,Z5872,Z2228,Z2228⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6939 u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z562,(R (R Z4906 u20 20) u84 84),Z562,Z562⟩,⟨(R u126 Z1535 126),(R Z5442 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2396 u112 112),Z6166,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3569,Z7301,Z3569,Z3569⟩⟩,⟨⟨Z780,Z5028,Z780,Z780⟩,⟨Z1760,(R Z5607 u96 96),Z1760,Z1760⟩,⟨Z2671,Z6446,Z2671,Z2671⟩,⟨Z3805,(R Z7750 u99 99),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3947 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,(R (R Z5064 u20 20) u84 84),Z882,Z882⟩,⟨Z1834,(R Z5629 u96 96),Z1834,Z1834⟩,⟨Z2764,(R Z6526 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4622 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u104 Z2080 104) u112 112),Z5788,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6798,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4830 u76 76) u96 96),Z440,Z440⟩,⟨Z1379,(R Z5351 u96 96),Z1379,Z1379⟩,⟨Z2256,Z6008,Z2256,Z2256⟩,⟨Z3375,Z7068,Z3375,Z3375⟩⟩,⟨⟨Z650,(R Z4945 u112 112),Z650,Z650⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5509 u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6264,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3645,(R Z7466 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4179 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z5088 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1905,(R Z5645 u96 96),Z1905,Z1905⟩,⟨Z2825,(R Z6602 u99 99),Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4672 u112 112),Z294,Z294⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5188 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2126 121),(R Z5822 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z6865 u99 99),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4858 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1407,(R Z5397 u112 112),Z1407,Z1407⟩,⟨(R (R Z2294 u76 76) u112 112),Z6058,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3443,Z7137,Z3443,Z3443⟩⟩,⟨⟨Z686,Z4978,Z686,Z686⟩,⟨(R u65 Z1694 65),Z5558,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6342 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,Z7568,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4383,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1054,Z1054⟩,⟨Z1955,Z5679,Z1955,Z1955⟩,⟨Z2862,(R Z6702 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R Z4753 u20 20) u76 76) u84 84),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1282,(R Z5239 u96 96),Z1282,Z1282⟩,⟨Z2183,(R Z5848 u112 112),Z2183,Z2183⟩,⟨(R u64 Z3219 64),Z6898,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z550,(R (R Z4883 u76 76) u112 112),Z550,Z550⟩,⟨Z1476,Z5427,Z1476,Z1476⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨Z3505,(R Z7241 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),Z5008,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5591 u96 96) u112 112),Z1744,Z1744⟩,⟨Z2620,Z6408,Z2620,Z2620⟩,⟨Z3758,(R Z7615 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4454 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R (R Z5142 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5734 u112 112),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2945 57),Z6744,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4784 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1340,Z5309,Z1340,Z1340⟩,⟨(R (R Z2240 u99 99) u123 123),Z5960,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6961,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z569,(R (R Z4910 u20 20) u84 84),Z569,Z569⟩,⟨(R u126 Z1546 126),Z5458,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z6184,Z2407,Z2407⟩,⟨Z3591,Z7359,Z3591,Z3591⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z5037 u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1764,(R Z5611 u96 96),Z1764,Z1764⟩,⟨Z2678,Z6456,Z2678,Z2678⟩,⟨Z3821,(R Z7757 u116 116),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4059,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5068 u20 20) u84 84),Z897,Z897⟩,⟨(R u104 Z1857 104),(R (R Z5633 u96 96) u112 112),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2770,Z6538,Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4633,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5172 u20 20) u84 84) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5795,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z6829,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,(R (R Z4835 u76 76) u96 96),Z459,Z459⟩,⟨(R Z1390 u123 123),Z5369,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2260,(R Z6024 u116 116),Z2260,Z2260⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4953 u96 96),Z654,Z654⟩,⟨Z1612,(R Z5513 u96 96),Z1612,Z1612⟩,⟨(R u64 Z2464 64),(R Z6288 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3658,Z7491,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4200,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5100 u20 20) u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1922,(R Z5649 u96 96),Z1922,Z1922⟩,⟨Z2836,Z6628,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),(R Z4734 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1239 57),(R Z5195 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5832,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z514,(R Z4866 u76 76),Z514,Z514⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5402 u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6068,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,Z7191,Z3454,Z3454⟩⟩,⟨⟨Z699,(R (R Z4984 u96 96) u112 112),Z699,Z699⟩,⟨(R Z1706 u99 99),(R Z5568 u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6356,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3719,(R Z7581 u99 99),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4407,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u87 87),(R (R (R Z5123 u20 20) u84 84) u96 96),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u104 Z1963 104),Z5686,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2874 u87 87),(R Z6712 u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5245 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2189,(R Z5852 u112 112),Z2189,Z2189⟩,⟨Z3257,Z6903,Z3257,Z3257⟩⟩,⟨⟨Z554,(R (R Z4887 u76 76) u112 112),Z554,Z554⟩,⟨Z1485,(R Z5434 u96 96),Z1485,Z1485⟩,⟨Z2346,Z6128,Z2346,Z2346⟩,⟨Z3524,Z7253,Z3524,Z3524⟩⟩,⟨⟨Z758,(R Z5014 u112 112),Z758,Z758⟩,⟨Z1752,(R Z5597 u96 96),Z1752,Z1752⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6420,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3775,Z7654,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4464 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1113,(R (R Z5148 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u71 Z2019 71),Z5742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z6754,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4797 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R Z5333 u112 112),Z1349,Z1349⟩,⟨Z2244,Z5972,Z2244,Z2244⟩,⟨Z3319,(R Z6990 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z615,(R (R Z4915 u20 20) u84 84),Z615,Z615⟩,⟨Z1557,Z5471,Z1557,Z1557⟩,⟨Z2418,Z6200,Z2418,Z2418⟩,⟨Z3606,Z7431,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z817 1),Z5043,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R Z5615 u96 96),Z1789,Z1789⟩,⟨(R Z2691 u20 20),Z6472,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3825,(R Z7769 u99 99),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4134 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,(R (R Z5073 u20 20) u84 84),Z910,Z910⟩,⟨Z1871,(R (R Z5637 u96 96) u112 112),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6566,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z267,(R Z4651 u112 112),Z267,Z267⟩,⟨Z1182,(R (R (R Z5176 u20 20) u84 84) u112 112),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z5801 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3033 57),Z6844,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,(R Z4840 u76 76),Z476,Z476⟩,⟨Z1394,Z5380,Z1394,Z1394⟩,⟨Z2270,Z6036,Z2270,Z2270⟩,⟨Z3413,Z7083,Z3413,Z3413⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4962,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1623,(R Z5517 u96 96),Z1623,Z1623⟩,⟨(R u57 Z2512 57),Z6304,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7520 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4262 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u87 87),(R (R Z5109 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5656 u112 112),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2850,(R (R Z6646 u99 99) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z315 7),(R Z4742 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1268 121),Z5216,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5838 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6889,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z535,(R Z4870 u76 76),Z535,Z535⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5414,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2322,Z6092,Z2322,Z2322⟩,⟨Z3471,(R Z7200 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z703,(R Z4989 u96 96),Z703,Z703⟩,⟨Z1726,Z5576,Z1726,Z1726⟩,⟨Z2605,Z6370,Z2605,Z2605⟩,⟨Z3735,Z7591,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4430 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5127 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1975,Z5703,Z1975,Z1975⟩,⟨Z2878,Z6717,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z5261 u112 112),Z1322,Z1322⟩,⟨Z2210,Z5863,Z2210,Z2210⟩,⟨(R Z3261 u128 128),Z6924,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z558,(R Z4899 u76 76),Z558,Z558⟩,⟨Z1497,(R Z5438 u96 96),Z1497,Z1497⟩,⟨(R u126 Z2384 126),(R Z6144 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3550,Z7294,Z3550,Z3550⟩⟩,⟨⟨Z773,Z5019,Z773,Z773⟩,⟨Z1756,(R Z5602 u96 96),Z1756,Z1756⟩,⟨(R (R Z2665 u99 99) u123 123),Z6436,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3783,Z7735,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4526 u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1123,(R (R Z5155 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u104 Z2062 104),Z5759,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u121 Z2959 121),Z6782,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4811 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R Z5343 u96 96),Z1364,Z1364⟩,⟨Z2248,Z5986,Z2248,Z2248⟩,⟨Z3351,Z7038,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4926,Z625,Z625⟩,⟨Z1574,(R Z5488 u112 112),Z1574,Z1574⟩,⟨Z2426,Z6232,Z2426,Z2426⟩,⟨Z3611,Z7447,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),Z5050,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5619 u96 96),Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z6492,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3840,(R Z7796 u116 116),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R (R Z7830 u99 99) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5059 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R (R Z5625 u96 96) u112 112),Z1828,Z1828⟩,⟨Z2757,Z6512,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4592,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R (R Z5163 u20 20) u84 84),Z1128,Z1128⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5772 u112 112),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6791 u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4827 u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R Z5348 u96 96),Z1373,Z1373⟩,⟨Z2253,Z5998,Z2253,Z2253⟩,⟨Z3359,Z7054,Z3359,Z3359⟩⟩,⟨⟨(R Z646 u79 79),(R Z4939 u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1592,Z5498,Z1592,Z1592⟩,⟨Z2444,Z6252,Z2444,Z2444⟩,⟨Z3641,(R Z7459 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4162 u20 20) u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,(R (R Z5082 u20 20) u84 84),Z915,Z915⟩,⟨Z1897,(R Z5642 u96 96),Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R Z6594 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R Z4667 u112 112),Z288,Z288⟩,⟨(R Z1207 u20 20),(R (R Z5184 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2121 121),(R Z5819 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3091,(R Z6856 u99 99),Z3091,Z3091⟩⟩,⟨⟨(R Z487 u76 76),(R Z4850 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1401,Z5389,Z1401,Z1401⟩,⟨(R (R Z2290 u76 76) u112 112),Z6048,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3428,Z7107,Z3428,Z3428⟩⟩,⟨⟨Z683,Z4971,Z683,Z683⟩,⟨(R u1 Z1668 1),Z5543,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6318,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3679,(R Z7544 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4299,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1044,Z1044⟩,⟨(R u104 Z1952 104),Z5672,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2856,(R Z6668 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z322 71),(R Z4750 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5236 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2173,(R Z5845 u112 112),Z2173,Z2173⟩,⟨(R u126 Z3209 126),(R Z6894 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z547,(R (R Z4876 u76 76) u112 112),Z547,Z547⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5424 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2332,Z6104,Z2332,Z2332⟩,⟨Z3500,Z7224,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z5000,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,(R Z5587 u96 96),Z1740,Z1740⟩,⟨(R Z2612 u116 116),Z6398,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3754,(R Z7598 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z5136 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5718 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,Z6733,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z366 71),(R Z4774 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1336,(R Z5294 u112 112),Z1336,Z1336⟩,⟨(R (R Z2236 u99 99) u123 123),Z5954,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6943,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z563,(R (R Z4907 u20 20) u84 84),Z563,Z563⟩,⟨(R u126 Z1536 126),Z5453,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3570,(R Z7305 u116 116),Z3570,Z3570⟩⟩,⟨⟨Z782,Z5034,Z782,Z782⟩,⟨Z1761,(R Z5608 u96 96),Z1761,Z1761⟩,⟨Z2672,Z6448,Z2672,Z2672⟩,⟨Z3806,(R Z7751 u99 99),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3971,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R (R Z5065 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1838,(R Z5630 u96 96),Z1838,Z1838⟩,⟨Z2766,(R Z6528 u116 116),Z2766,Z2766⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4624 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5168 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5789 u112 112),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6807,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z452,(R (R (R Z4831 u76 76) u96 96) u112 112),Z452,Z452⟩,⟨Z1381,(R Z5356 u112 112),Z1381,Z1381⟩,⟨Z2257,Z6014,Z2257,Z2257⟩,⟨Z3378,Z7070,Z3378,Z3378⟩⟩,⟨⟨(R Z651 u79 79),Z4950,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5510 u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6268 u99 99),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3647,(R Z7471 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4184 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R Z5646 u96 96),Z1919,Z1919⟩,⟨Z2826,Z6614,Z2826,Z2826⟩⟩,⟨⟨Z295,Z4706,Z295,Z295⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5189 u20 20) u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u121 Z2128 121),Z5828,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6867 u99 99) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z491,(R Z4859 u76 76),Z491,Z491⟩,⟨Z1410,(R Z5399 u112 112),Z1410,Z1410⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨Z3445,(R Z7143 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z689,(R Z4980 u96 96),Z689,Z689⟩,⟨(R u65 Z1695 65),Z5561,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6348,Z2556,Z2556⟩,⟨Z3713,Z7572,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4390,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R (R (R (R Z5120 u20 20) u84 84) u96 96) u112 112),Z1058,Z1058⟩,⟨Z1957,(R Z5680 u112 112),Z1957,Z1957⟩,⟨Z2863,(R Z6704 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z334,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),Z334,Z334⟩,⟨Z1288,(R (R Z5240 u96 96) u112 112),Z1288,Z1288⟩,⟨Z2185,(R Z5849 u112 112),Z2185,Z2185⟩,⟨(R u64 Z3220 64),(R Z6899 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z551,(R (R Z4884 u76 76) u112 112),Z551,Z551⟩,⟨Z1478,(R Z5431 u96 96),Z1478,Z1478⟩,⟨Z2342,Z6120,Z2342,Z2342⟩,⟨Z3506,Z7242,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),Z5010,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R Z5592 u96 96),Z1746,Z1746⟩,⟨Z2623,Z6410,Z2623,Z2623⟩,⟨Z3759,(R Z7630 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4458 u96 96),Z141,Z141⟩,⟨Z1107,(R (R Z5143 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5735 u112 112),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2946 57),(R Z6746 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4786 u76 76) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1341,Z5312,Z1341,Z1341⟩,⟨(R (R Z2241 u99 99) u123 123),Z5964,(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6980 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z599,(R (R Z4911 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1547 u96 96),Z5463,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2412,Z6188,Z2412,Z2412⟩,⟨Z3593,Z7413,Z3593,Z3593⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5038 u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1773,(R Z5612 u96 96),Z1773,Z1773⟩,⟨Z2680,Z6460,Z2680,Z2680⟩,⟨Z3822,Z7763,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4070 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R (R Z5069 u20 20) u84 84),Z899,Z899⟩,⟨Z1859,(R (R Z5634 u96 96) u112 112),Z1859,Z1859⟩,⟨(R u126 Z2800 126),(R Z6542 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z247,Z4636,Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5796 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z6831,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z462,(R (R Z4836 u76 76) u96 96),Z462,Z462⟩,⟨(R Z1391 u123 123),Z5372,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2261,Z6028,Z2261,Z2261⟩,⟨Z3386,(R Z7075 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z657,Z4955,Z657,Z657⟩,⟨Z1614,(R (R Z5514 u96 96) u112 112),Z1614,Z1614⟩,⟨(R (R Z2476 u40 40) u46 46),Z6292,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3661,Z7504,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4226 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5102 u20 20) u84 84) u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1923,(R Z5650 u96 96),Z1923,Z1923⟩,⟨Z2838,(R Z6632 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4738 u76 76) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R Z5201 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5834,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),Z6886,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z515,(R Z4867 u76 76),Z515,Z515⟩,⟨(R (R Z1442 u84 84) u96 96),Z5404,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6076 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3456,Z7192,Z3456,Z3456⟩⟩,⟨⟨Z700,(R Z4985 u96 96),Z700,Z700⟩,⟨Z1712,(R Z5569 u112 112),Z1712,Z1712⟩,⟨(R (R Z2582 u54 54) u58 58),Z6360,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3722,Z7588,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u87 87),(R (R (R Z5124 u20 20) u84 84) u96 96),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u104 Z1965 104),(R Z5690 u112 112),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2875 u87 87),Z6713,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5246 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨(R (R Z3258 u123 123) u128 128),Z6905,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z555,(R (R Z4888 u76 76) u112 112),Z555,Z555⟩,⟨Z1487,(R Z5435 u96 96),Z1487,Z1487⟩,⟨Z2347,Z6130,Z2347,Z2347⟩,⟨Z3545,Z7254,Z3545,Z3545⟩⟩,⟨⟨Z761,Z5015,Z761,Z761⟩,⟨Z1753,(R Z5599 u96 96),Z1753,Z1753⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6422 u99 99),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3778,Z7689,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4466 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5749,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4798 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,(R Z5340 u96 96),Z1352,Z1352⟩,⟨Z2245,Z5974,Z2245,Z2245⟩,⟨Z3322,Z6997,Z3322,Z3322⟩⟩,⟨⟨Z620,(R (R Z4916 u20 20) u84 84),Z620,Z620⟩,⟨Z1560,(R Z5474 u112 112),Z1560,Z1560⟩,⟨Z2420,(R Z6208 u99 99),Z2420,Z2420⟩,⟨Z3608,Z7436,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z823 1),Z5044,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,(R Z5616 u96 96),Z1790,Z1790⟩,⟨(R Z2692 u20 20),Z6484,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3830,(R Z7774 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4136 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z911 u84 84),(R (R (R Z5075 u20 20) u84 84) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1876,(R Z5638 u96 96),Z1876,Z1876⟩,⟨(R u126 Z2809 126),Z6572,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,(R Z4655 u112 112),Z268,Z268⟩,⟨Z1197,(R (R (R Z5177 u20 20) u84 84) u112 112),Z1197,Z1197⟩,⟨(R u121 Z2112 121),Z5813,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),Z6848,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z483,(R Z4841 u76 76),Z483,Z483⟩,⟨Z1395,Z5381,Z1395,Z1395⟩,⟨Z2271,Z6040,Z2271,Z2271⟩,⟨Z3422,Z7084,Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4964,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),(R Z5518 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2518 57),Z6306,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,(R Z7524 u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4263 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5111 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5661,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2851,(R Z6650 u99 99),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4744 u76 76) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),(R Z5222 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5839 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6890,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4871 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨Z2323,(R Z6094 u116 116),Z2323,Z2323⟩,⟨Z3472,Z7203,Z3472,Z3472⟩⟩,⟨⟨Z704,(R Z4990 u96 96),Z704,Z704⟩,⟨Z1729,Z5577,Z1729,Z1729⟩,⟨(R Z2607 u116 116),(R Z6374 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3737,Z7593,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,(R Z4434 u96 96),Z87,Z87⟩,⟨Z1077,(R (R Z5128 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1977,Z5704,Z1977,Z1977⟩,⟨Z2885,Z6719,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1325,Z5267,Z1325,Z1325⟩,⟨Z2212,Z5865,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6925 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z559,(R Z4900 u76 76),Z559,Z559⟩,⟨Z1498,(R Z5439 u96 96),Z1498,Z1498⟩,⟨(R u126 Z2391 126),Z6148,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z7296,Z3563,Z3563⟩⟩,⟨⟨Z774,Z5020,Z774,Z774⟩,⟨Z1757,(R Z5604 u96 96),Z1757,Z1757⟩,⟨Z2667,Z6440,Z2667,Z2667⟩,⟨Z3799,Z7737,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4562 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1124,(R (R Z5157 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u104 Z2068 104),(R Z5768 u112 112),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z2960 121),Z6783,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4812 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R Z5344 u96 96),Z1368,Z1368⟩,⟨Z2249,Z5988,Z2249,Z2249⟩,⟨Z3352,Z7042,Z3352,Z3352⟩⟩,⟨⟨Z631,Z4927,Z631,Z631⟩,⟨Z1576,(R Z5490 u112 112),Z1576,Z1576⟩,⟨Z2427,Z6236,Z2427,Z2427⟩,⟨Z3613,Z7449,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z847 65),Z5052,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5621 u96 96),Z1821,Z1821⟩,⟨(R (R Z2741 u54 54) u61 61),Z6494,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3841,(R Z7799 u99 99),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R Z7831 u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z5626 u96 96),Z1832,Z1832⟩,⟨Z2758,Z6520,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4596 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5773 u112 112),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6794,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4828 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5349 u96 96),Z1375,Z1375⟩,⟨Z2254,Z6000,Z2254,Z2254⟩,⟨Z3372,Z7060,Z3372,Z3372⟩⟩,⟨⟨(R Z647 u79 79),Z4942,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5502,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6254,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3642,(R Z7461 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4163 u20 20) u84 84) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u84 84),(R (R Z5085 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1899,(R Z5643 u96 96),Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z6596 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,(R Z4668 u112 112),Z289,Z289⟩,⟨Z1224,(R (R Z5185 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u121 Z2123 121),(R Z5820 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6859,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4852 u76 76) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1404,(R Z5390 u112 112),Z1404,Z1404⟩,⟨(R (R Z2291 u76 76) u112 112),Z6052,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3430,Z7133,Z3430,Z3430⟩⟩,⟨⟨Z684,(R Z4972 u112 112),Z684,Z684⟩,⟨(R u1 Z1672 1),(R Z5544 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6328,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,(R (R Z7550 u99 99) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4306,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1046,Z1046⟩,⟨(R u104 Z1953 104),(R Z5673 u112 112),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2857,Z6672,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5237 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,(R Z5846 u112 112),Z2175,Z2175⟩,⟨(R (R u126 Z3210 126) u128 128),Z6895,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z548,(R Z4881 u76 76),Z548,Z548⟩,⟨(R (R Z1472 u30 30) u61 61),Z5425,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,Z6108,Z2334,Z2334⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z5001,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,(R Z5589 u96 96),Z1741,Z1741⟩,⟨Z2613,Z6400,Z2613,Z2613⟩,⟨Z3756,Z7602,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4448 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1104,(R (R Z5138 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u7 Z1996 7),Z5731,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2914 104),Z6737,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4777 u76 76) u112 112),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1337,(R Z5296 u112 112),Z1337,Z1337⟩,⟨(R Z2238 u123 123),Z5956,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6944 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z564,(R (R (R Z4908 u20 20) u84 84) u96 96),Z564,Z564⟩,⟨(R u126 Z1544 126),Z5454,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2402,Z6172,Z2402,Z2402⟩,⟨Z3574,Z7310,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5035,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1762,(R Z5609 u96 96),Z1762,Z1762⟩,⟨Z2674,Z6452,Z2674,Z2674⟩,⟨Z3808,(R Z7753 u99 99),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u40 40),(R Z5631 u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2767,Z6532,Z2767,Z2767⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4630,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u104 Z2082 104) u112 112),Z5792,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u57 Z3021 57),Z6808,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z453,(R (R Z4832 u76 76) u96 96),Z453,Z453⟩,⟨Z1384,Z5359,Z1384,Z1384⟩,⟨Z2258,Z6020,Z2258,Z2258⟩,⟨Z3382,Z7071,Z3382,Z3382⟩⟩,⟨⟨Z652,Z4951,Z652,Z652⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5511 u96 96),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R Z2453 u79 79),Z6272,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3649,(R (R Z7472 u99 99) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4188 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R (R Z5093 u20 20) u84 84),Z943,Z943⟩,⟨Z1920,(R Z5647 u96 96),Z1920,Z1920⟩,⟨Z2827,Z6620,Z2827,Z2827⟩⟩,⟨⟨Z296,Z4707,Z296,Z296⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z5190 u20 20) u84 84),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2131,Z5829,Z2131,Z2131⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6879 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4860 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1413,(R Z5400 u112 112),Z1413,Z1413⟩,⟨Z2310,Z6062,Z2310,Z2310⟩,⟨Z3446,(R Z7154 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z695,(R Z4981 u96 96),Z695,Z695⟩,⟨(R u65 Z1703 65),Z5562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3715,Z7578,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4392,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1067,Z1067⟩,⟨(R u104 Z1961 104),Z5682,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2865,Z6708,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5241 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2187,(R Z5850 u112 112),Z2187,Z2187⟩,⟨(R u64 Z3221 64),Z6900,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z552,(R (R Z4885 u76 76) u112 112),Z552,Z552⟩,⟨Z1479,(R Z5432 u96 96),Z1479,Z1479⟩,⟨Z2344,Z6124,Z2344,Z2344⟩,⟨Z3517,(R Z7246 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z5011,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R Z5595 u96 96),Z1749,Z1749⟩,⟨Z2632,Z6412,Z2632,Z2632⟩,⟨Z3760,Z7631,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4460 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,(R (R Z5146 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5736 u112 112),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2947 57),Z6749,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4791 u76 76),Z387,Z387⟩,⟨Z1346,(R Z5314 u96 96),Z1346,Z1346⟩,⟨Z2242,Z5968,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6982,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z606,(R (R Z4913 u20 20) u84 84),Z606,Z606⟩,⟨Z1553,(R Z5466 u112 112),Z1553,Z1553⟩,⟨Z2413,Z6192,Z2413,Z2413⟩,⟨Z3594,(R Z7421 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z5040 u112 112),Z811,Z811⟩,⟨Z1787,(R Z5613 u96 96),Z1787,Z1787⟩,⟨Z2683,Z6464,Z2683,Z2683⟩,⟨Z3823,(R Z7764 u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R (R Z5071 u20 20) u84 84),Z908,Z908⟩,⟨(R u104 Z1862 104),(R (R Z5635 u96 96) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u126 Z2803 126),Z6554,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z262,Z4646,Z262,Z262⟩,⟨(R u7 Z1148 7),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z5798 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),(R Z6832 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z472,(R (R Z4837 u76 76) u96 96),Z472,Z472⟩,⟨(R Z1392 u123 123),Z5374,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2262,Z6030,Z2262,Z2262⟩,⟨Z3388,Z7079,Z3388,Z3388⟩⟩,⟨⟨Z663,Z4956,Z663,Z663⟩,⟨(R u64 Z1615 64),(R Z5515 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2507,Z6294,Z2507,Z2507⟩,⟨Z3663,(R Z7505 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4228 u112 112),Z35,Z35⟩,⟨(R Z967 u84 84),(R (R Z5107 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,(R Z5651 u96 96),Z1924,Z1924⟩,⟨Z2847,(R Z6638 u99 99),Z2847,Z2847⟩⟩,⟨⟨(R u7 Z308 7),(R Z4740 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z5204,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5836,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z518,(R Z4868 u76 76),Z518,Z518⟩,⟨(R (R Z1443 u76 76) u96 96),Z5408,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6080,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3458,Z7194,Z3458,Z3458⟩⟩,⟨⟨Z701,(R Z4986 u96 96),Z701,Z701⟩,⟨Z1723,(R Z5570 u112 112),Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),Z6362,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3725,Z7589,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4420,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1074,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1074,Z1074⟩,⟨(R u104 Z1966 104),(R Z5691 u112 112),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2876 u87 87),Z6715,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1316,(R Z5251 u112 112),Z1316,Z1316⟩,⟨Z2198,Z5859,Z2198,Z2198⟩,⟨(R (R Z3259 u123 123) u128 128),Z6906,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z556,(R Z4893 u76 76),Z556,Z556⟩,⟨Z1495,(R (R Z5436 u96 96) u112 112),Z1495,Z1495⟩,⟨(R u126 Z2380 126),Z6134,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z7262,Z3547,Z3547⟩⟩,⟨⟨Z770,Z5016,Z770,Z770⟩,⟨Z1754,(R Z5600 u96 96),Z1754,Z1754⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z6424 u99 99),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3780,Z7691,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4467 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1115,(R (R Z5151 u20 20) u84 84),Z1115,Z1115⟩,⟨(R u104 Z2057 104),Z5752,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2953 121),(R Z6762 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4799 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5341 u96 96),Z1358,Z1358⟩,⟨Z2246,Z5980,Z2246,Z2246⟩,⟨Z3326,Z6998,Z3326,Z3326⟩⟩,⟨⟨Z621,(R (R Z4917 u20 20) u84 84),Z621,Z621⟩,⟨Z1563,Z5480,Z1563,Z1563⟩,⟨Z2423,Z6212,Z2423,Z2423⟩,⟨Z3609,(R Z7437 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),Z5046,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1791,(R Z5617 u96 96),Z1791,Z1791⟩,⟨Z2719,(R Z6486 u116 116),Z2719,Z2719⟩,⟨Z3833,(R (R Z7780 u99 99) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z912 u84 84),(R (R Z5079 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1879,(R Z5639 u96 96),Z1879,Z1879⟩,⟨(R u126 Z2812 126),(R Z6576 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,(R Z4658 u112 112),Z269,Z269⟩,⟨(R Z1203 u20 20),(R (R Z5178 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z5815,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R Z6849 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z484,(R (R Z4842 u76 76) u112 112),Z484,Z484⟩,⟨Z1397,Z5382,Z1397,Z1397⟩,⟨Z2276,Z6042,Z2276,Z2276⟩,⟨Z3424,Z7086,Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4965,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,(R Z5520 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6308,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3674,Z7525,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4286 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5113 u20 20) u84 84),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z5663,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2852,(R Z6652 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z317 7),(R Z4745 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z5227,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2163,(R Z5841 u112 112),Z2163,Z2163⟩,⟨(R u126 Z3206 126),Z6891,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4872 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1461,Z5419,Z1461,Z1461⟩,⟨Z2325,(R Z6096 u116 116),Z2325,Z2325⟩,⟨Z3488,Z7204,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z707 7),Z4994,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5580,Z1734,Z1734⟩,⟨(R Z2608 u116 116),Z6380,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3738,Z7594,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4438 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R (R Z5131 u20 20) u84 84) u112 112),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5706,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2887 64),Z6720,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1326,(R Z5270 u112 112),Z1326,Z1326⟩,⟨Z2219,Z5867,Z2219,Z2219⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6932,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z560,(R (R Z4904 u20 20) u84 84),Z560,Z560⟩,⟨Z1499,(R Z5440 u96 96),Z1499,Z1499⟩,⟨(R u126 Z2393 126),Z6154,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z7299,Z3566,Z3566⟩⟩,⟨⟨Z777,(R Z5022 u112 112),Z777,Z777⟩,⟨Z1758,(R Z5605 u96 96),Z1758,Z1758⟩,⟨Z2668,(R Z6442 u116 116),Z2668,Z2668⟩,⟨Z3800,Z7738,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4564 u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1125,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1125,Z1125⟩,⟨(R u104 Z2069 104),(R Z5769 u112 112),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2961 121),Z6784,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4813 u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R (R Z5345 u96 96) u112 112),Z1369,Z1369⟩,⟨Z2250,Z5990,Z2250,Z2250⟩,⟨Z3353,Z7043,Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4930 u112 112),Z632,Z632⟩,⟨Z1577,(R Z5492 u112 112),Z1577,Z1577⟩,⟨Z2438,Z6240,Z2438,Z2438⟩,⟨Z3620,Z7450,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),Z5053,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5622 u96 96),Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),Z6500,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3854,(R (R Z7801 u99 99) u116 116),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30480 ok30480)
