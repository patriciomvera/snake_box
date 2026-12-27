import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s39047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248936159) (lf 57349) (lf 57349)) (node (lf 53328528744465) (lf 125351036977163) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819292335) (lf 8634040091381441675308) (lf 12819292335) (lf 12819292335)) (node (lf 52232909938767) (lf 1103489672657010736) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 112711552835717) (lf 3326241) (lf 112711552835717) (lf 112711552835717)) (node (lf 8486322024707295297670) (lf 8264916047727113371672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637995717) (lf 8634040096878999814198) (lf 15637995717) (lf 15637995717)) (node (lf 1603336999258325028) (lf 108857557303304) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 29139004465171) (lf 3391835) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 819749693805658140) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 1035953265466703936) (lf 14966989007) (lf 14966989007)) (node (lf 1630363545428901930) (lf 1044916484390453268) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10330573015638421438472) (lf 954846692946640920) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512780695877238806) (lf 1117004865827602460) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 134700240912392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507191877809) (lf 891803991590617126) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1204359) (lf 17249018081) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 1035944471588290644) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 963869282075672628) (lf 15235326147) (lf 15235326147)) (node (lf 14967038159) (lf 1103503967650562116) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187975) (lf 3178801) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 7822257240352062128152) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 7896161328929044070458) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108257235077) (lf 3457381) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124826914795126800) (lf 918833285130780700) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473473078771728) (lf 9150548943038434689100) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177957) (lf 891795195497594902) (lf 16175177957) (lf 16175177957))) (node (node (lf 102815008776339) (lf 116557292929052) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076626847213796245654) (lf 1053962166686400540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1103466580496564236) (lf 135804116066455) (lf 135804116066455)) (node (lf 1666396739890462770) (lf 127555697705048) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 1026943869403299936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758931139) (lf 8265105214304626065460) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490593) (lf 855760899175186440) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 2214731785) (lf 3490115) (lf 2214731785) (lf 2214731785)) (node (lf 1053944579064422562) (lf 7822338305145354944536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 9150666026733141884986) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266394310) (lf 6494001588452941152268) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84023517438318590189256710) (lf 3342703) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 1026920777309929500) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353681) (lf 8855464092651374805076) (lf 132506252353681) (lf 132506252353681)) (node (lf 110620845065368920025317422) (lf 7010510433512864399392) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214830101) (lf 1026915282100977708) (lf 2214830101) (lf 2214830101)) (node (lf 105015911211163) (lf 1117024657037197340) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 1103509462121775126) (lf 66526963769369) (lf 66526963769369)) (lf 2023543))) (node (node (node (lf 1630343) (lf 3227927) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 819738698689249304) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 7896044233139708969014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459491) (lf 882793492458504200) (lf 7181459491) (lf 7181459491))) (node (node (lf 5570207763) (lf 3178833) (lf 5570207763) (lf 5570207763)) (node (lf 1062946280693907620) (lf 9150566928849641881624) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132620) (lf 981902372551442496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145191) (lf 720657310145576980) (lf 16175145191) (lf 16175145191))) (node (node (lf 7896026205551489900678) (lf 3473785) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101716973740181) (lf 112155286831132) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 8855464093750886432854) (lf 14698569923) (lf 14698569923)) (node (lf 8855513644349823500462) (lf 909815091565248544) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14966595743) (lf 1035927978913873974) (lf 14966595743) (lf 14966595743)) (node (lf 368669) (lf 9150422824656682041388) (lf 368669) (lf 368669)) (node (lf 120410684874907) (lf 1103486373048336416) (lf 120410684874907) (lf 120410684874907)) (lf 1693419988264484952)))) (node (node (node (node (lf 548869) (lf 16577847487) (lf 548869) (lf 548869)) (node (lf 87046201075363972919787536) (lf 128651921014848) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362592289) (lf 8855464070661142249516) (lf 4362592289) (lf 4362592289)) (node (lf 12913148743045081579550) (lf 134703329247300) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112161729937549) (lf 3162407) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416589991) (lf 810731500105793560) (lf 12416589991) (lf 12416589991)) (node (lf 13960265924) (lf 9150666024534118629430) (lf 13960265924) (lf 13960265924)) (node (lf 125909316706469) (lf 1044957166320730120) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 46732801155093) (lf 3162463) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 954857684640038940) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1053968763756265536) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 8560009908611962896406) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 828750302635278484) (lf 1026904286984699928) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 105015777091751) (lf 1035944469373550620) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 134701314785288) (lf 52232775720983) (lf 52232775720983)) (node (lf 132506789224625) (lf 1044936280029069354) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 1008923973335646294) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1035926877187342388) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1103496271203270726) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1302663) (lf 3309873) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 8633913979596758794264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 8634031091878768312378) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108608643271) (lf 8559955859918876213260) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 954846693886673028) (lf 3457383) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11879702701) (lf 1008905279020367900) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 8412679184486756958292) (lf 15101206735) (lf 15101206735)) (node (lf 15906676909) (lf 1071939182068957206) (lf 15906676909) (lf 15906676909))) (node (node (lf 102265185853586) (lf 125351036682251) (lf 102265185853586) (lf 102265185853586)) (node (lf 101717107974297) (lf 1053965465221333020) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 1103490769752735756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007219) (lf 999906875724726340) (lf 2007219) (lf 2007219)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 1035953267681312868) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 9150548929844295155764) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005126304) (lf 81369766199304) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5436088337) (lf 3162439) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 8265096191712208519192) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495237412451287052) (lf 1035940071326974016) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9076870068535266164902) (lf 792710506137124876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170899) (lf 1116992771199516700) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 9150621005030519259220) (lf 6107603027) (lf 6107603027)) (node (lf 16175194347) (lf 7674638256163890004000) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214846487) (lf 837768495797583924) (lf 2214846487) (lf 2214846487)) (node (lf 104466155389082) (lf 7896017206044386557996) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 1103478676064174106) (lf 1794139) (lf 1794139)) (lf 7986798647))) (node (node (node (lf 1188963496369373188) (lf 3473689) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 56628540203047) (lf 954846689523630104) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 1008906378532094006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1044923081459761160) (lf 15369789603) (lf 15369789603))) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 8855446045267516456984) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1053959967663112256) (lf 5436465227) (lf 5436465227)) (node (lf 16175145189) (lf 6493992585651732906004) (lf 16175145189) (lf 16175145189))) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319124) (lf 123151745286172) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48933972369429) (lf 8855491115348650704982) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856716849) (lf 765702102512386084) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12819095703) (lf 1008908580172857402) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 981879282807078956) (lf 35738356211759) (lf 35738356211759)) (node (lf 990912328639266970) (lf 1103496268653133856) (lf 990912328639266970) (lf 990912328639266970)) (lf 1153058410315284712)))) (node (node (node (node (lf 286739) (lf 140753999085758) (lf 286739) (lf 286739)) (node (lf 123156108132504) (lf 1026932874287022156) (lf 123156108132504) (lf 123156108132504)) (node (lf 1597507) (lf 7896026217641687826484) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 134705074077790) (lf 15101321431) (lf 15101321431))) (node (node (lf 647185) (lf 3309863) (lf 647185) (lf 647185)) (node (lf 15637815461) (lf 8412526029114077249560) (lf 15637815461) (lf 15637815461)) (node (lf 15570960580) (lf 981886979388473402) (lf 15570960580) (lf 15570960580)) (node (lf 9003056068993060733092) (lf 6051198665889813790732) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040583343) (lf 1026915279751708700) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1117021358502264896) (lf 1712209) (lf 1712209)) (node (lf 1071986469458690218) (lf 7453277321781414592534) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 101165808427158) (lf 1116976279532273688) (lf 101165808427158) (lf 101165808427158)) (node (lf 105015642841255) (lf 1008923970718318620) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 134703328296968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464107209818288) (lf 1044931877553242160) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 1053959967663112203) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 7822338320538517733428) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457315920) (lf 1103503968455868496) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1695903) (lf 3162431) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 963853888912883736) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300482) (lf 8855401027962940342330) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 128108608413863) (lf 828747003226963980) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 954862087250813060) (lf 3391851) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16174686381) (lf 1080962874132037660) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 9150548947436481200212) (lf 16174948557) (lf 16174948557)) (node (lf 62129856929895) (lf 7010510430214329516058) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 981886983952621714) (lf 128649974218763) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 1053967664244621340) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882133) (lf 1103509461450686476) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 1071965570348023878) (lf 1859795) (lf 1859795)))) (node (node (node (lf 882795696851353733) (lf 3260687) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11611185285) (lf 1053968765702455398) (lf 11611185285) (lf 11611185285)) (node (lf 13758931077) (lf 9150593965840568942644) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 101165136265224) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940557) (lf 3293511) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 8855392002071987912728) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 963886874261880896) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 5903633724897170210836) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 118208171548823) (lf 3424627) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 963872580610506780) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 8855419057754612645974) (lf 6107586579) (lf 6107586579)) (node (lf 16175194319) (lf 7231979448788838760480) (lf 16175194319) (lf 16175194319))) (node (node (lf 4228112411) (lf 963869285364187188) (lf 4228112411) (lf 4228112411)) (node (lf 483381) (lf 8855247897879028072492) (lf 483381) (lf 483381)) (node (lf 1558295504352788506) (lf 1103492969715548186) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 16712130743))) (node (node (node (lf 352267) (lf 3244315) (lf 352267) (lf 352267)) (node (lf 10847144912193109417990) (lf 1026904284635299864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14430036163) (lf 1080963973643763766) (lf 14430036163) (lf 14430036163)) (node (lf 15772442819) (lf 855780690384781320) (lf 15772442819) (lf 15772442819))) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 8855464059666025971736) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1053962166686400576) (lf 5302214727) (lf 5302214727)) (node (lf 16712081641) (lf 882806691967041556) (lf 16712081641) (lf 16712081641))) (node (node (lf 48929945346057) (lf 9060220939) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 131948912050204) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 8855464099248444571744) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1657386792661942320) (lf 7231916401692590342182) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18144022470681) (lf 112159246352448) (lf 18144022470681) (lf 18144022470681)) (node (lf 11732417495893935505438) (lf 1053936877918748716) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853197) (lf 1103512761327796256) (lf 14832853197) (lf 14832853197)) (lf 2105589)))) (node (node (node (node (lf 1106053) (lf 2105593) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 963886877550231636) (lf 1335331) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 8486340042399976734772) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245099727) (lf 1103509464806129726) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (node (lf 127555161342116) (lf 819738699360550936) (lf 127555161342116) (lf 127555161342116)) (node (lf 99739700883462732043010058) (lf 1053944574500143162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616135) (lf 828743704692031500) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672337) (lf 1116987273641295900) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 8486457149184428113996) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177963) (lf 1044936278686892054) (lf 16175177963) (lf 16175177963))) (node (node (lf 50031738724379) (lf 98965106622492) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 1080981565829988380) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 134705073340424) (lf 122609976631447) (lf 122609976631447)) (node (lf 974931) (lf 1044943977549987910) (lf 974931) (lf 974931)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 1026940570868416602) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021381) (lf 8412670159695316156468) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401054597152) (lf 1103512766159634536) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1140957193) (lf 3309887) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 1035911484024553496) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173398212802) (lf 8855464078357723643962) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 135805726941383) (lf 828750301761896460) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 30238650343447) (lf 3162479) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 918834384642424860) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8855446078252865290324) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856897071) (lf 738678305724858400) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15944730714125) (lf 810742499986800684) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959775259) (lf 1080990361923141660) (lf 3959775259) (lf 3959775259)) (node (lf 66526426882073) (lf 1103472078725873686) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040053) (lf 1044957166320730200) (lf 2040053) (lf 2040053)))) (node (node (node (lf 319495) (lf 3227925) (lf 319495) (lf 319495)) (node (lf 15369281669) (lf 1117021359509012586) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 8855473082258443518004) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 747685501624123400) (lf 7181492323) (lf 7181492323))) (node (node (lf 936845490254913676) (lf 3244363) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 95119232770189) (lf 8486466127796380549144) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1035944469373550656) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621361843598311524) (lf 828747003763834900) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 118209782210711) (lf 3375481) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187621) (lf 1035930175722176540) (lf 3557187621) (lf 3557187621)) (node (lf 14295916691) (lf 8855446079352376918102) (lf 14295916691) (lf 14295916691)) (node (lf 16040943823) (lf 7674728328156437577760) (lf 16040943823) (lf 16040943823))) (node (node (lf 6375858207) (lf 100064618348598) (lf 6375858207) (lf 6375858207)) (node (lf 532525) (lf 8043600165833586163756) (lf 532525) (lf 532525)) (node (lf 121510733373595) (lf 1103512760925143066) (lf 121510733373595) (lf 121510733373595)) (lf 16577781975))) (node (node (node (lf 81000833945388945089052676) (lf 3178785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282355879) (lf 1116976278524887064) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 8486457137089800208438) (lf 15503909063) (lf 15503909063)) (node (lf 57731139018789) (lf 127555697704968) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161240211) (lf 3227993) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 9150620972045170425880) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1035951066443415616) (lf 7449731143) (lf 7449731143)) (node (lf 1925227) (lf 999900282278887444) (lf 1925227) (lf 1925227))) (node (node (lf 48930482233353) (lf 810731504870522904) (lf 48930482233353) (lf 48930482233353)) (node (lf 65424633159703) (lf 1026932871938015260) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330671253) (lf 9150621013826612281444) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363561) (lf 1044936279760633894) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 35736342732825) (lf 119855827861568) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911309471) (lf 8265096202707324796972) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008927827197329612) (lf 1103489671985922086) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 2007261))))) (node (node (node (node (node (lf 90117) (lf 17248936127) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 126450682822663) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 9150548925446248644652) (lf 12819292319) (lf 12819292319)) (node (lf 12913153249393756520526) (lf 1103490772168654896) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 94567664820356) (lf 3195173) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879637157) (lf 8412490000317058220056) (lf 11879637157) (lf 11879637157)) (node (lf 15638077639) (lf 8855401025763917086774) (lf 15638077639) (lf 15638077639)) (node (lf 1603338648727093284) (lf 122052099637256) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 46731190509587) (lf 3440987) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 837764092583575580) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1053967664244621376) (lf 16040730831) (lf 16040730831)) (node (lf 1630361895557480490) (lf 6493974572352735019030) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 101715094462613) (lf 963853892201398296) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512784544503480342) (lf 963886874261880860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098999269653250196) (lf 134700509380616) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507057856721) (lf 999890383050309670) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1335431) (lf 17248952545) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 1053958868151468043) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 981883680853590068) (lf 13624729795) (lf 13624729795)) (node (lf 14967038111) (lf 1103509465208782916) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302673) (lf 3211569) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 7896044216647034552344) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 8265096210403906191418) (lf 120410282221763) (lf 120410282221763)) (node (lf 108203214782563847118798918) (lf 7674512144379207122956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136316053) (lf 3506533) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191824) (lf 954862082686615580) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027448525) (lf 9150621000632472748108) (lf 14027448525) (lf 14027448525)) (node (lf 16175177933) (lf 909809594007109654) (lf 16175177933) (lf 16175177933))) (node (node (lf 120407194820755) (lf 116553869918219) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651826838) (lf 1117012562409111580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 1103469879031496716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 1044957171689521246) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 1035951068658057312) (lf 11611185315) (lf 11611185315)) (node (lf 14295802051) (lf 8412679166894570913844) (lf 14295802051) (lf 14295802051)) (node (lf 1153045214564942032) (lf 675621309442588680) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288473609) (lf 3178821) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 8633995044390051610648) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 954875276826345536) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 7010510422517748121612) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517546404981246148614) (lf 3375473) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 1035927976698888220) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966672) (lf 9150611997831264501844) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13503521126143398363182) (lf 747685504979615776) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214830093) (lf 1035922481355735084) (lf 2214830093) (lf 2214830093)) (node (lf 102816351084699) (lf 6862999537914772619308) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691792317210438565912) (lf 1103469879971020826) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 8121147495))) (node (node (node (lf 9739988966106397196292) (lf 3277079) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 837753097467166744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 918834384642506806) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 909815090625380360) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812127763) (lf 3244369) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907596) (lf 8412724187497681911832) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1008923970718318656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145191) (lf 8191075026037589147668) (lf 16175145191) (lf 16175145191))) (node (node (lf 7896026205551422750854) (lf 3506553) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 116553870213148) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 8634112172065223917654) (lf 14698569875) (lf 14698569875)) (node (lf 1974385) (lf 8781587015776552484896) (lf 1974385) (lf 1974385))) (node (node (lf 10671579287) (lf 1080963975187660854) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 918828887084367916) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 1103489671583268896) (lf 999920078253867210) (lf 999920078253867210)) (lf 206716307161192)))) (node (node (node (node (lf 155659) (lf 16577716415) (lf 155659) (lf 155659)) (node (lf 123705863954585) (lf 128649974513675) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356162593) (lf 8855473077860397006892) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195735) (lf 134703463465030) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112161729912964) (lf 3211559) (lf 112161729912964) (lf 112161729912964)) (node (lf 15637815463) (lf 7822230218754297856024) (lf 15637815463) (lf 15637815463)) (node (lf 127557309087940) (lf 918836583665762362) (lf 127557309087940) (lf 127557309087940)) (node (lf 130307497435301) (lf 5534689831825006821388) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 29139004465157) (lf 3211615) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452267) (lf 963864884028997660) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 1080990361923141696) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 738672808166719510) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 87971199107220) (lf 1035911486239457304) (lf 87971199107220) (lf 87971199107220)) (node (lf 105015777091735) (lf 1053958868151468060) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 134701985955848) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464107210014928) (lf 1044928579018358826) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1026938371845161046) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1053941275965259828) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 1103509465343000646) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433735) (lf 3391797) (lf 1433735) (lf 1433735)) (node (lf 96218878664867) (lf 9150422813661565763608) (lf 96218878664867) (lf 96218878664867)) (node (lf 129206509461699) (lf 9150539925943575281722) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407277777095) (lf 8781316788803793485836) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 954862087250813074) (lf 3309929) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 132503030849709) (lf 1026919677798285340) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 8486466160781729382484) (lf 16174948559) (lf 16174948559)) (node (lf 15906480301) (lf 8560289131788860375062) (lf 15906480301) (lf 15906480301))) (node (node (lf 119857371898002) (lf 126452897726492) (lf 119857371898002) (lf 119857371898002)) (node (lf 12416639129) (lf 1080987063388209180) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553853078) (lf 1103492968776024076) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 1044942872669519940) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074183301) (lf 3162383) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565667) (lf 1053967666190827620) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 8412724202890844700724) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 1044916484389896200) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5436219409) (lf 3211591) (lf 5436219409) (lf 5436219409)) (node (lf 3020251173) (lf 8412670144302153367576) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 1053954470104891456) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 1044936278015803404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 102258876825628) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 8855491114249139077204) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090799) (lf 891813892027105312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4228128799) (lf 98960341893127) (lf 4228128799) (lf 4228128799)) (node (lf 102816283967642) (lf 8264952087519248678956) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909840411) (lf 134702523695130) (lf 52232909840411) (lf 52232909840411)) (lf 7986667575))) (node (node (node (lf 1188963496839159814) (lf 3490073) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10846928735012479320070) (lf 963853888912588824) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 1026920777310011446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772475619) (lf 792724797103849480) (lf 15772475619) (lf 15772475619))) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 9150593950447406153752) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 1080981565829988416) (lf 5436465223) (lf 5436465223)) (node (lf 16175145189) (lf 6494019607249497178132) (lf 16175145189) (lf 16175145189))) (node (node (lf 48929945346069) (lf 3416479) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002839869819446395028) (lf 125351036977180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 9150666042126304673878) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 792723700276658212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14966579351) (lf 1035930177937129530) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211743) (lf 1008900880973955116) (lf 35738356211743) (lf 35738356211743)) (node (lf 999919527894007962) (lf 134700912541728) (lf 999919527894007962) (lf 999919527894007962)) (lf 9445854497302812360888)))) (node (node (node (node (lf 548883) (lf 140753998954686) (lf 548883) (lf 548883)) (node (lf 123156108132496) (lf 1035940073541779532) (lf 123156108132496) (lf 123156108132496)) (node (lf 4765294659) (lf 8486322028001467220020) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 134705745166440) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 253963) (lf 3326247) (lf 253963) (lf 253963)) (node (lf 15637880997) (lf 8486313005409049673752) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 1008908577555349562) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 6124985642184786214924) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 83418980732527781374738436) (lf 3408225) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 1035922479140667420) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 1117024657037197376) (lf 62128917192783) (lf 62128917192783)) (node (lf 1071986469458493610) (lf 792716003695263766) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101165808427156) (lf 94560953008135) (lf 101165808427156) (lf 101165808427156)) (node (lf 100617327796375) (lf 1026938369496236060) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 134703462531080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464106941382832) (lf 891817192172601406) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 1080981567373705302) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 7896125296833490157620) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315872) (lf 1103509466014089296) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1695919) (lf 3211583) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 981868287690801176) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053955576194228418) (lf 9150593969139103825978) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407143526599) (lf 693631314334793740) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 1116991671687872540) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 8412724220483030745172) (lf 14027432081) (lf 14027432081)) (node (lf 62129856929871) (lf 7010555466210603302938) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143888236565) (lf 131948911755271) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622809) (lf 1080989262411497500) (lf 16711622809) (lf 16711622809)) (node (lf 48934106603545) (lf 1103475377126588436) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859763) (lf 8560289158177139441734) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 15369347237) (lf 1080990363466727526) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 8486529193584326639668) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 82469277843464) (lf 7181475939) (lf 7181475939))) (node (node (lf 11879587985) (lf 3342663) (lf 11879587985) (lf 11879587985)) (node (lf 3020201997) (lf 9150539907251877609496) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 981901273039798336) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642343) (lf 828744804740546580) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118209782161559) (lf 3473779) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824083) (lf 981886979388424220) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 9150566962934502342742) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 7453340377673756033056) (lf 16175194287) (lf 16175194287))) (node (node (lf 6375596059) (lf 1008905281637974068) (lf 6375596059) (lf 6375596059)) (node (lf 483373) (lf 9150395803058917769260) (lf 483373) (lf 483373)) (node (lf 122610379350219) (lf 1103496268250480666) (lf 122610379350219) (lf 122610379350219)) (lf 2023655))) (node (node (node (lf 614411) (lf 3277083) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 1035911484024258584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 1116992771199598646) (lf 15503777987) (lf 15503777987)) (node (lf 15772442787) (lf 882802288551657480) (lf 15772442787) (lf 15772442787))) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 9150611964845915668504) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1080983764853276736) (lf 6375989323) (lf 6375989323)) (node (lf 16712081641) (lf 891813891221798932) (lf 16712081641) (lf 16712081641))) (node (node (lf 18143619751945) (lf 136348502523915) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 136347495432220) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544182333624451366932) (lf 8855473106447699329120) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1657386792259289136) (lf 7453277330577507614758) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 35736342749209) (lf 116557292929088) (lf 35736342749209) (lf 35736342749209)) (node (lf 11732417495893667069982) (lf 1080958476085624876) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (lf 2105581)))) (node (node (node (node (lf 1204357) (lf 2105585) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 963886874261880843) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9150422829054728552500) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 1103490773510832196) (lf 14967070935) (lf 14967070935))) (node (node (lf 647199) (lf 3260715) (lf 647199) (lf 647199)) (node (lf 127555698213028) (lf 8412535036313332006936) (lf 127555698213028) (lf 127555698213028)) (node (lf 99740291179273090748661770) (lf 1080966172667019322) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029942616103) (lf 7010429357724455305228) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108257235091) (lf 3375461) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446929) (lf 819754091852234780) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396644407632502292496) (lf 8486466156383682871372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726117) (lf 7305766419586253045782) (lf 15906726117) (lf 15906726117))) (node (node (lf 85231410240267290920763402) (lf 4295196679) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7010591510958326464662) (lf 1117010363385823260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 134705744510984) (lf 118211661586583) (lf 118211661586583)) (node (lf 974899) (lf 1071965575314260038) (lf 974899) (lf 974899)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 1035947770123173978) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953868503918561476612) (lf 8486457135990288580660) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025212113) (lf 666609712007053320) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2214731789) (lf 3350935) (lf 2214731789) (lf 2214731789)) (node (lf 837765199746654370) (lf 1053925882802470936) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1679437) (lf 9150611983537613340730) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 7010483400919983849484) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 47830836387863) (lf 3244399) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 954863182198259740) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 9150593983432754987092) (lf 16175079633) (lf 16175079633)) (node (lf 61030076833871) (lf 8191093047033168429088) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1946378261) (lf 94567060209708) (lf 1946378261) (lf 1946378261)) (node (lf 34638576050203) (lf 1117019159478976540) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769429) (lf 1103489670912180246) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007269) (lf 1071984262045827160) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3277077) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 1117024658043895920) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 9150620987438333214772) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 792721498568917000) (lf 6913024067) (lf 6913024067))) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (node (lf 130303739125925) (lf 8634040080386325397528) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 1053958868151468096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404901) (lf 693635712381304852) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 6715326495144419672198) (lf 3408249) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 29140480991253) (lf 1053944574500093980) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 16040943791) (lf 882793493800976416) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805829787) (lf 963870384875814966) (lf 10805829787) (lf 10805829787)) (node (lf 532509) (lf 837764092986343468) (lf 532509) (lf 532509)) (node (lf 122610245066955) (lf 1103472079396962336) (lf 122610245066955) (lf 122610245066955)) (lf 16577781943))) (node (node (node (lf 81000834017446539126980612) (lf 3211553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 774702703086764056) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 8634031089679745056822) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603338648727339076) (lf 882809985133166600) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7748434236364146507923) (lf 3277145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 9150638986443679940632) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 1053965465221333056) (lf 7449862223) (lf 7449862223)) (node (lf 61030076604459) (lf 1044936278552674324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10330573015638421454868) (lf 819738704125280280) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437260579116744491030) (lf 1035940071326973980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269653364932) (lf 9150666049822886068324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192074449) (lf 1071957877524906022) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 53328528777241) (lf 123154362794048) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325111) (lf 8634031084182186917932) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 1103509463195516966) (lf 1826911) (lf 1826911)) (lf 1941725))))) (node (node (node (node (node (lf 155653) (lf 17248805055) (lf 155653) (lf 155653)) (node (lf 87045020344130017658339344) (lf 126452897726528) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 860289795624386718) (lf 9150593961442522431532) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105784551419033653416149022) (lf 1103492971191943216) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112159850864772) (lf 3227941) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416508069) (lf 9150359763266782461976) (lf 12416508069) (lf 12416508069)) (node (lf 15638077637) (lf 8486511180285328752694) (lf 15638077637) (lf 15638077637)) (node (lf 128108474425541) (lf 127550328864776) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 29139004497941) (lf 3473755) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 94562295316508) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1080989262411497536) (lf 13893198023) (lf 13893198023)) (node (lf 131407546245323) (lf 828750302432985110) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 101715631349911) (lf 981868290710913048) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957927) (lf 1008922871206674460) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 134700912082952) (lf 1761367) (lf 1761367)) (node (lf 141303419314385) (lf 1044926379995103270) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 1080980467862077524) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1008905279020466228) (lf 14161600707) (lf 14161600707)) (node (lf 8265145767599913156766) (lf 1103512763743715396) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1433745) (lf 3244337) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 8412553050711841521688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 8412670162993851039802) (lf 129206375243971) (lf 129206375243971)) (node (lf 108203214782563847118798886) (lf 666609716570521612) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136283269) (lf 3359079) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678096) (lf 963869282075574300) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085573325) (lf 9150666036628746534988) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177901) (lf 999881586957287446) (lf 16175177901) (lf 16175177901))) (node (node (lf 120409073901723) (lf 117656804573212) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653868811560468630) (lf 1026943867054456860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 134702523580428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007267) (lf 1071984267011932264) (lf 2007267) (lf 2007267)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 12148056227) (lf 1080987064931844192) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 8486466143189543338036) (lf 15369543875) (lf 15369543875)) (node (lf 1013431976714698912) (lf 720657306387382280) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5435957257) (lf 3195205) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 9150503878454858579992) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 963882476215304256) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8781695141208057757862) (lf 765688908372852748) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 84023517546408279848181766) (lf 3408241) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 1053942375476805660) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 8634112170965712289876) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 8560036935707285307424) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302559) (lf 1116987274648551468) (lf 1302559) (lf 1302559)) (node (lf 104466155454634) (lf 810742495222071340) (lf 104466155454634) (lf 104466155454634)) (node (lf 12691900403601495457816) (lf 1103472078994309146) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 8121147479))) (node (node (node (lf 9739988966106397196292) (lf 3293463) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 83567178907672) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 954863182198341686) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772459235) (lf 936836688792256520) (lf 15772459235) (lf 15772459235))) (node (node (lf 5570224147) (lf 3293521) (lf 5570224147) (lf 5570224147)) (node (lf 1062944631225090188) (lf 8486511163792654336024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1026938369496236096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016103) (lf 8560009907512451268628) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253401) (lf 3539321) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 117653516058652) (lf 101716973625493) (lf 101716973625493)) (node (lf 8043744303020015894674) (lf 8855473100950141190230) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 999887084515426336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12819095707) (lf 1116992772206690358) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 954857684640202796) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 1103490771094913056) (lf 999920078253867162) (lf 999920078253867162)) (lf 206716307161176)))) (node (node (node (node (lf 286731) (lf 16040845503) (lf 286731) (lf 286731)) (node (lf 123705863905425) (lf 131950455947328) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362477601) (lf 819754092523339828) (lf 4362477601) (lf 4362477601)) (node (lf 123710025195727) (lf 134703731900490) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (node (lf 15637880999) (lf 7896017195049270280216) (lf 15637880999) (lf 15637880999)) (node (lf 15570878660) (lf 954865381221597242) (lf 15570878660) (lf 15570878660)) (node (lf 9003074085041039229124) (lf 5682263784414951669772) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 46731190509573) (lf 3277151) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226791) (lf 981879282806915100) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1117019159478976576) (lf 16040714439) (lf 16040714439)) (node (lf 129207851638955) (lf 747680007421476886) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 828750302635278484) (lf 1053925884748972056) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107859607) (lf 1080980466318344220) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 16443179016) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818464107210014896) (lf 7231979457584931782704) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013854883) (lf 1035945571099918422) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1080962874132135988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1103496271471706186) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 918817891968090136) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314800843) (lf 8265105217603160948794) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407277777063) (lf 5903633720499123699724) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822230218758660702340) (lf 3342697) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 1035926877187244060) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 8634040113371674230868) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 828750302701420570) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119859250970779) (lf 126450682527755) (lf 119859250970779) (lf 119859250970779)) (node (lf 16711622839) (lf 1117015860944044060) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1103496267310956556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 999907975236354118) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221666949) (lf 3211535) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436579) (lf 1080989263955099748) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295867589) (lf 8486511179185817124916) (lf 14295867589) (lf 14295867589)) (node (lf 1153045214430625952) (lf 720658405899026440) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 10805715085) (lf 3227975) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 8486457120597125791768) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 1080976068271767616) (lf 121510062301387) (lf 121510062301387)) (node (lf 1908841) (lf 7231979437793722482700) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 3359091) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 918836583665713180) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 9150666041026793046100) (lf 5839151171) (lf 5839151171)) (node (lf 16175194343) (lf 101165807894560) (lf 16175194343) (lf 16175194343))) (node (node (lf 6375612447) (lf 98965106720820) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 8412526040109193527340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275530) (lf 1103489671180615706) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2040055))) (node (node (node (lf 106507) (lf 3162395) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 981868287690506264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504854511622) (lf 1035927976698970166) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 855775192826560520) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 8486529178191163850776) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1117010363385823296) (lf 6376005711) (lf 6376005711)) (node (lf 16712016101) (lf 828755799856988180) (lf 16712016101) (lf 16712016101))) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 126450682822684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 9150666044325327929434) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662138960) (lf 891802892078989348) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14966841503) (lf 1080966174210916410) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148511) (lf 1026915279751872556) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305051) (lf 1103503965234642976) (lf 15101305051) (lf 15101305051)) (lf 1153058410315284664)))) (node (node (node (node (lf 548899) (lf 140753462083774) (lf 548899) (lf 548899)) (node (lf 1008894837821472912) (lf 1117004866834595916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5033730115) (lf 837768491032854580) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 1103489673596534846) (lf 15101321423) (lf 15101321423))) (node (node (lf 385035) (lf 3162411) (lf 385035) (lf 385035)) (node (lf 15637881009) (lf 8855247886883911794712) (lf 15637881009) (lf 15637881009)) (node (lf 58829979623499) (lf 1026922976333267002) (lf 58829979623499) (lf 58829979623499)) (node (lf 9003074085041038983332) (lf 6272559594774731063308) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840614172431630340) (lf 3440993) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62126769446959) (lf 1053936877918584860) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 7896161338824648720460) (lf 62128917192781) (lf 62128917192781)) (node (lf 1062978719843958954) (lf 855785094336987158) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269787) (lf 94560953008139) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 1035945568885194780) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 134703730999304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445818463007429755056) (lf 104465953390654) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1117010364392734806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 7896161325630509187124) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 134705073340504) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 927837191354318982) (lf 3244351) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 1008889885857677336) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053962173398221003) (lf 8486529196882861523002) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407143526567) (lf 6125039685380314759180) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 30238247673875) (lf 3457387) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686353) (lf 837769590141796380) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353741) (lf 8486511196778003169364) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929839) (lf 1044919782925336602) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 18143888236557) (lf 131950455947292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424628740248) (lf 1117018059967332380) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 66526963769431) (lf 134702523645972) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 999910174259609674) (lf 1728691) (lf 1728691)))) (node (node (node (lf 73735) (lf 3326223) (lf 73735) (lf 73735)) (node (lf 12148056197) (lf 1117019160485757030) (lf 12148056197) (lf 12148056197)) (node (lf 14295801989) (lf 8855464075059188760628) (lf 14295801989) (lf 14295801989)) (node (lf 6778806339) (lf 1044917583901540360) (lf 6778806339) (lf 6778806339))) (node (node (lf 14027071633) (lf 3162443) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 8265105198911463276568) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1008922871206674496) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 675621313871790100) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 100615985488019) (lf 3506547) (lf 100615985488019) (lf 100615985488019)) (node (lf 6863008549520194945170) (lf 1008908577555300380) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698586323) (lf 8412724221582542372950) (lf 14698586323) (lf 14698586323)) (node (lf 16040943847) (lf 855771896036704288) (lf 16040943847) (lf 16040943847))) (node (node (lf 4228112407) (lf 1080962875676033076) (lf 4228112407) (lf 4228112407)) (node (lf 483357) (lf 819749694476828716) (lf 483357) (lf 483357)) (node (lf 122610379350171) (lf 1103503964831989786) (lf 122610379350171) (lf 122610379350171)) (lf 2023639))) (node (node (node (lf 42334217805837) (lf 3293467) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282290339) (lf 1053925882802176024) (lf 12282290339) (lf 12282290339)) (node (lf 14430101703) (lf 9150503894947532996662) (lf 14430101703) (lf 14430101703)) (node (lf 8634112179769926238370) (lf 909823886718533640) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161207443) (lf 3424599) (lf 14161207443) (lf 14161207443)) (node (lf 4228243499) (lf 8634112137980363456536) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1117012562409111616) (lf 7449731147) (lf 7449731147)) (node (lf 1974505) (lf 936849887495585812) (lf 1974505) (lf 1974505))) (node (node (lf 48930482233365) (lf 83571943637016) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307581975) (lf 954875276826345500) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 9150621011627589025888) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192107241) (lf 891813892429758502) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 53328528793625) (lf 117656804573248) (lf 53328528793625) (lf 53328528793625)) (node (lf 11732412989545260630046) (lf 1116987273641459756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 1103490771363348516) (lf 15101305037) (lf 15101305037)) (lf 2105565)))) (node (node (node (node (lf 1335429) (lf 2105569) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 1008922873824018516) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 918833285130879028) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 1103492972534120516) (lf 14967070927) (lf 14967070927))) (node (node (lf 647215) (lf 3309867) (lf 647215) (lf 647215)) (node (lf 127555698294950) (lf 8633895965198249279512) (lf 127555698294950) (lf 127555698294950)) (node (lf 99740291233317385788735498) (lf 1116994970222854202) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731273252903) (lf 7231790286609372577804) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136283283) (lf 3391845) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 837768490630152220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716465226540220432) (lf 8634040108973627719756) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906726093) (lf 855766398478565398) (lf 15906726093) (lf 15906726093))) (node (node (lf 85232590831888008332066826) (lf 9060220956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 1026940568519524380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 134706147213320) (lf 135804653068487) (lf 135804653068487)) (node (lf 811091) (lf 1044946176573243466) (lf 811091) (lf 811091)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 1080983766396960858) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940561512599404548) (lf 8855392017465150701620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345490641) (lf 720652908340805640) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3288473613) (lf 3522881) (lf 3288473613) (lf 3288473613)) (node (lf 1053937981860438178) (lf 1080947480969347096) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535388921925) (lf 8855473085556978401338) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 720652912099065868) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 47832447000599) (lf 3285391) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 963870381587218460) (lf 3959873587) (lf 3959873587)) (node (lf 15101206673) (lf 8486529211176512684116) (lf 15101206673) (lf 15101206673)) (node (lf 61030076833839) (lf 8560027928508030550048) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1946378253) (lf 963864887317676076) (lf 1946378253) (lf 1946378253)) (node (lf 105015911276715) (lf 1080992560946429980) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332377) (lf 1103496267982045206) (lf 53332287332377) (lf 53332287332377)) (lf 2007253))) (node (node (node (lf 1237127) (lf 3162391) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 774702701744455704) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 9150666023434607001652) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 101165807435784) (lf 6913024035) (lf 6913024035))) (node (node (lf 1543675923) (lf 3391821) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 8855401009271242670104) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1080980466318344256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257893) (lf 828750302298767380) (lf 15638257893) (lf 15638257893))) (node (node (lf 7895918115861830975622) (lf 3424633) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557072917) (lf 1080966172666970140) (lf 3557072917) (lf 3557072917)) (node (lf 14430134467) (lf 8486529212276024311894) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 8191237162221244547104) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805829783) (lf 1008906381149601846) (lf 10805829783) (lf 10805829783)) (node (lf 434221) (lf 8412553061706957799468) (lf 434221) (lf 434221)) (node (lf 122610245066907) (lf 1103473178908606496) (lf 122610245066907) (lf 122610245066907)) (lf 16577650871))) (node (node (node (lf 95117487743109) (lf 3244321) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503646887) (lf 7822194189957278826520) (lf 15503646887) (lf 15503646887)) (node (lf 8486466157489704943750) (lf 9150539923744552026166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727339044) (lf 909831583300042760) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1220629) (lf 3342681) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 9150666008041444212760) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 1080987063388209216) (lf 14027448523) (lf 14027448523)) (node (lf 1630363545429098570) (lf 7674755343157132083220) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10330573011789929414664) (lf 837753102634795032) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 1053954470104891420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098999269653364884) (lf 9150666050922397696102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192074417) (lf 7231979452087373643814) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 53330676293661) (lf 125351036977159) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 1103489672254357546) (lf 53332690034775) (lf 53332690034775)) (lf 140753864851676))))) (node (node (node (node (node (lf 286725) (lf 16577847519) (lf 286725) (lf 286725)) (node (lf 87046200935750735069642768) (lf 126450682822667) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362592305) (lf 8486529189186280128556) (lf 4362592305) (lf 4362592305)) (node (lf 12913153249393488019486) (lf 1103509463866605616) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 918828891648401540) (lf 3309861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637733541) (lf 6715425574329711493144) (lf 15637733541) (lf 15637733541)) (node (lf 127557309087940) (lf 9150593966940080570422) (lf 127557309087940) (lf 127557309087940)) (node (lf 130307497681093) (lf 130849266401288) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 46731190542357) (lf 3490139) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 918828887084204060) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 1117018059967332416) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962059) (lf 720658409657204758) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 101715631349909) (lf 1008889888475185176) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107957911) (lf 1026937269984591900) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 134701180551176) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419314353) (lf 792726998811541546) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 1117009264881107028) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1026919677798383668) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 1103492972668338246) (lf 1843297) (lf 1843297))) (node (node (lf 1695889) (lf 3260721) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 8486340027006813945880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 8486457139288823463994) (lf 129207314784459) (lf 129207314784459)) (node (lf 108203214755541699262988326) (lf 8191020978444014092300) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 810731505810817156) (lf 3408231) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11216124835161333661712) (lf 981883680853491740) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132505178595533) (lf 8265105231896812109908) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906676941) (lf 1044917583902081046) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073868947) (lf 123154362794012) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 1035951066443415580) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 1103489670241091596) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 8191291225207982391364) (lf 2007251) (lf 2007251)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 1117015861950873696) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289283) (lf 8855401024664405458996) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564941984) (lf 101165002031112) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3288604689) (lf 3227973) (lf 3288604689) (lf 3288604689)) (node (lf 3288703019) (lf 7896161310237346398232) (lf 3288703019) (lf 3288703019)) (node (lf 1495239061920104460) (lf 1026932871938015296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9076843046387410583718) (lf 7010555458514021908492) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 84023517546408279781031942) (lf 3441009) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 1080963973643681820) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 8855473099850629562452) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090855) (lf 828755800662294560) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214846491) (lf 819754097288069172) (lf 2214846491) (lf 2214846491)) (node (lf 104466155454618) (lf 7527082324569524437036) (lf 104466155454618) (lf 104466155454618)) (node (lf 12691900407449987498008) (lf 1103473178505953306) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 8121147447))) (node (node (node (lf 1188959098322862084) (lf 3326231) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 56628540137507) (lf 918817891967795224) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027664488512300269574) (lf 963870381587300406) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789635) (lf 87966836064264) (lf 15369789635) (lf 15369789635))) (node (node (lf 3422773267) (lf 3342673) (lf 3422773267) (lf 3422773267)) (node (lf 1062946280693858444) (lf 8634085116382599184408) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 1035945568885194816) (lf 1695823) (lf 1695823)) (node (lf 1908967) (lf 6272631656766815633428) (lf 1908967) (lf 1908967))) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319140) (lf 119852807749660) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 9150621006130030886998) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 1044923081460219936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14966579355) (lf 102263641604154) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 963864884029161516) (lf 35738356244511) (lf 35738356244511)) (node (lf 999920078253801626) (lf 1103492970118201376) (lf 999920078253801626) (lf 999920078253801626)) (lf 206716307046488)))) (node (node (node (node (lf 548875) (lf 140753999085790) (lf 548875) (lf 548875)) (node (lf 88521290481808) (lf 136348502523968) (lf 88521290481808) (lf 88521290481808)) (node (lf 1441187619047604256) (lf 7822239241346715402292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321435) (lf 134704134553680) (lf 15101321435) (lf 15101321435))) (node (node (lf 385041) (lf 3260711) (lf 385041) (lf 385041)) (node (lf 12416589989) (lf 8264952076524132401176) (lf 12416589989) (lf 12416589989)) (node (lf 15570960582) (lf 963872580610555962) (lf 15570960582) (lf 15570960582)) (node (lf 9003074085041039229092) (lf 5903624713299868942348) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 1008900880973791260) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1080992560946430016) (lf 16040845519) (lf 16040845519)) (node (lf 1071986469458690250) (lf 7231916392896497319958) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 101165338640532) (lf 1080947482513244184) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802102669479) (lf 1117009263874179100) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 134702925594632) (lf 52232641372183) (lf 52232641372183)) (node (lf 8892402629997261095088) (lf 7453340386469849055280) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1089541) (lf 3260675) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 1053959969609433174) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1116991671687970868) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 1103509465611436106) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1433759) (lf 3522871) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 954846689523925016) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 8634040099078023069754) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805324288199) (lf 6493929530858903093260) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 954862087049461892) (lf 3359083) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11879686289) (lf 1053941275965161500) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 8855401042256591503444) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 720660608680460314) (lf 1957999) (lf 1957999))) (node (node (lf 119859250946194) (lf 128649974218759) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416622745) (lf 1035953265466703900) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 134699570364428) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023603) (lf 1044943972181147718) (lf 2023603) (lf 2023603)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 13221798021) (lf 13221798021)) (node (lf 12148121765) (lf 1117018060974129252) (lf 12148121765) (lf 12148121765)) (node (lf 15369609413) (lf 8855446060660679245876) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 792716001010696200) (lf 1859683) (lf 1859683))) (node (node (lf 11879456909) (lf 3260743) (lf 11879456909) (lf 11879456909)) (node (lf 3288703013) (lf 8634031073187070640152) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 1117004865827602496) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243941) (lf 1044912086343942156) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 100615985504407) (lf 3391859) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 954865381221548060) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 8486484176279750525014) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058063) (lf 1044936279357980704) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080595991) (lf 98960341893131) (lf 2080595991) (lf 2080595991)) (node (lf 532539) (lf 8486313016404165951532) (lf 532539) (lf 532539)) (node (lf 1558297154224275482) (lf 1103490770692259866) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 16712130775))) (node (node (node (lf 221195) (lf 3195163) (lf 221195) (lf 221195)) (node (lf 10847144912192639614982) (lf 1008889885857382424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 1053942375476887606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 91265370996744) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161191059) (lf 3473749) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 8634103130781108699160) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 1026940568519524416) (lf 7449747535) (lf 7449747535)) (node (lf 1908965) (lf 828759098391920660) (lf 1908965) (lf 1908965))) (node (node (lf 48930482233367) (lf 83571943604235) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296204436) (lf 128649974513692) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531272257522516036) (lf 8486529217773582450784) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1657386792662138928) (lf 1044925280483475492) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1318945) (lf 1116994971229945914) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 1035922479140831276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 1103509462792863776) (lf 14832853205) (lf 14832853205)) (lf 1121531563521933496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 135255903944894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123156108083344) (lf 963886874261880839) (lf 123156108083344) (lf 123156108083344)) (node (lf 5033746499) (lf 7896044232040197341236) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 1103490773108179006) (lf 15101321375) (lf 15101321375))) (node (node (lf 385031) (lf 3195179) (lf 385031) (lf 385031)) (node (lf 101166882275492) (lf 9150395792063801491480) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979639883) (lf 1035930175722225722) (lf 58829979639883) (lf 58829979639883)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237060) (lf 3490145) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446957) (lf 1080958476085461020) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418129) (lf 8043735291414593568844) (lf 62127843418129) (lf 62127843418129)) (node (lf 1071985919098699946) (lf 101165136805910) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 50029725442067) (lf 98959536390151) (lf 50029725442067) (lf 50029725442067)) (node (lf 135802505322663) (lf 1053959967663112220) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 134704133701640) (lf 122609976631495) (lf 122609976631495)) (node (lf 974947) (lf 1044939579503476798) (lf 974947) (lf 974947)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 1008926172358901850) (lf 1351717) (lf 1351717)) (node (lf 55530505150469) (lf 8265096207105371308084) (lf 55530505150469) (lf 55530505150469)) (node (lf 12986944728738332016672) (lf 1103509466953613406) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187857) (lf 3277119) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 1026904284635594776) (lf 102816082649251) (lf 102816082649251)) (node (lf 1053962173263995074) (lf 8634103149472806371386) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 127008828350631) (lf 6493974566855176880140) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47830433718291) (lf 3506539) (lf 47830433718291) (lf 47830433718291)) (node (lf 1080961229026328720) (lf 100059853537308) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085556881) (lf 8634085149367948017748) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856897103) (lf 7305649331493499338784) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214830107) (lf 136348502523932) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 1053968763756265500) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 134700107235348) (lf 53332287348761) (lf 53332287348761)) (node (lf 1108019663920054450) (lf 1044946171204403274) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 188423) (lf 3195157) (lf 188423) (lf 188423)) (node (lf 15369412773) (lf 1080992562489983082) (lf 15369412773) (lf 15369412773)) (node (lf 15369543813) (lf 9150611980239078457396) (lf 15369543813) (lf 15369543813)) (node (lf 6778806307) (lf 855768595756695560) (lf 6778806307) (lf 6778806307))) (node (node (lf 14027202705) (lf 3195211) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292621) (lf 8412679151501408124952) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1026937269984591936) (lf 121510062301325) (lf 121510062301325)) (node (lf 1621357445551800420) (lf 8559964871516177481748) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 118209782145171) (lf 3252619) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 1026922976333217820) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 8634085150467459645526) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994831) (lf 8560145022098342395936) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6375596055) (lf 1116991672695062580) (lf 6375596055) (lf 6375596055)) (node (lf 532533) (lf 7822239236948668891180) (lf 532533) (lf 532533)) (node (lf 121510733439179) (lf 1103509462390210586) (lf 121510733439179) (lf 121510733439179)) (lf 2023607))) (node (node (node (lf 80999653353768227677749252) (lf 3326235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 1080947480969052184) (lf 15503515811) (lf 15503515811)) (node (lf 15503843527) (lf 7896161326730020814902) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 12348751880) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 3178841) (lf 12013756563) (lf 12013756563)) (node (lf 7449468971) (lf 8855473066865280729112) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1026943867054456896) (lf 6375989319) (lf 6375989319)) (node (lf 2040041) (lf 101165002588180) (lf 2040041) (lf 2040041))) (node (node (lf 48929945329673) (lf 774702707851493400) (lf 48929945329673) (lf 48929945329673)) (node (lf 65425170161703) (lf 963882476215304220) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531272257522401300) (lf 9150666047623862812768) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507192107185) (lf 101166210547750) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 18143888220177) (lf 119852807749639) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015911309487) (lf 7896161321232462676012) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832804045) (lf 1103492970386636836) (lf 14832804045) (lf 14832804045)) (lf 2007277)))) (node (node (node (node (lf 1597573) (lf 17249018097) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 1026937272333533268) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 954862082686713908) (lf 14161584323) (lf 14161584323)) (node (lf 14967070879) (lf 1103496271069052996) (lf 14967070879) (lf 14967070879))) (node (node (lf 81605370723245044590002182) (lf 3326251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127555698294948) (lf 837753097870065688) (lf 127555698294948) (lf 127555698294948)) (node (lf 120410416455883) (lf 8855355991966666555450) (lf 120410416455883) (lf 120410416455883)) (node (lf 56631493189671) (lf 7305577262904345001996) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516071190661) (lf 3424613) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678124) (lf 98960341893148) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 101553901350691461298487312) (lf 8855401037858544992332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906726061) (lf 7453376400973216923670) (lf 15906726061) (lf 15906726061))) (node (node (lf 85232590957989897410068490) (lf 116553869918215) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 1035947767908483100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1103463281961631756) (lf 122609976533143) (lf 122609976533143)) (node (lf 679987) (lf 1044949475108126800) (lf 679987) (lf 679987)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 1117012563415990362) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940565911115702276) (lf 9150539922645040398388) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025113761) (lf 792710503452475400) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5435957261) (lf 3547567) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064430763) (lf 1116976278525181976) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388921869) (lf 9150620990736868098106) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 738667310608580620) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84022336846697872777953286) (lf 3309935) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 1008906378532012060) (lf 3691405347) (lf 3691405347)) (node (lf 16174948497) (lf 8634103163766457532500) (lf 16174948497) (lf 16174948497)) (node (lf 13503521126143666995246) (lf 828753601639006240) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 18143888187405) (lf 1008900883591462956) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 1117021358502264860) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 134700241453078) (lf 66526426865689) (lf 66526426865689)) (lf 2007221))) (node (node (node (lf 1368199) (lf 3211543) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 810731499300290584) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 837769590544482358) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181459523) (lf 855771894291628040) (lf 7181459523) (lf 7181459523))) (node (node (lf 1812111379) (lf 3457357) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 9150548914451132366872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707800064226900869260) (lf 1117009263874179136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257893) (lf 7674566191972782178324) (lf 15638257893) (lf 15638257893))) (node (node (lf 7896026202252887867526) (lf 3449251) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1387137825643986964) (lf 1116994970222805020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134419) (lf 8634103164865969160278) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 891800693055733792) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819112095) (lf 1026920779659116598) (lf 12819112095) (lf 12819112095)) (node (lf 434205) (lf 8486340038001930223660) (lf 434205) (lf 434205)) (node (lf 122610245001371) (lf 1103478676466827296) (lf 122610245001371) (lf 122610245001371)) (lf 2039929))) (node (node (node (lf 112711552868493) (lf 3277089) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875364007) (lf 7895981166252251250712) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027382981) (lf 8486466144289054965814) (lf 14027382981) (lf 14027382981)) (node (lf 13134550210374361710628) (lf 999903577189629960) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 15944596496403) (lf 3359067) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702699) (lf 810742494416699420) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 1117015860944044096) (lf 14027448519) (lf 14027448519)) (node (lf 1630363545429098538) (lf 8191291198819703324692) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10330573015638421454856) (lf 83571943931928) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11437512784544503578646) (lf 1080976068271767580) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098995421161226388) (lf 134699569741832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419363537) (lf 7453340380972290916390) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 35736342700049) (lf 125353386082368) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819325087) (lf 8265105209906579554348) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001951) (lf 1103509463463952426) (lf 53332690001951) (lf 53332690001951)) (lf 17249001711))))))
set_option maxRecDepth 524288 in
private def p39047 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21461e98b4a813f214404f513181ae44be27f80b4a25b035c895c50101692226444807aa253143405a5127865a02d242dc93d10b544963b4851ca2471bd43ca5121865e02d288fc071214144764648838a23721bc465511987560e72044c0d10111445e0688082a22b105c8745081a102027a889c2f320b5444606b910ca21f232c46bc96911ad443617f80b4a21701bc17c884b80aa027c42589671072019c003905ea2130ccc05a51078dea1e2a841c0490109233604f90830281213e04f884b109e259c4ab8839119a01940048466a1c7027c425884f12ce255c41c88cd21c6119a882c05f060202d2881c37520d544061ba90a0a1ff101c19250fd8a6602d287dc03100f543e606184f1105942462748055212143de02a8468a1eb030c27b869d105943ce04f884b12ce238428e50f186160b02877c0550012019242ac855013d439602a90e4a1db012404150eb80aa05b40a050e98df61272416c0551059432604f858f2191439e425809ea1cb027c42589671072019a82fd05f04d9433e867809ea1c70024033494f92d6253c3d050db80aa436a870c83d1149414e829806aa1bf015403550dd8a5e193286dc03500c543660b680c105da41aa86bc05520f1435602a803700c9434e2058324a1a318b4290506b80aa422c487889104d60044003906aa11701544208865211542068408270a19f214445bc93d116d43364308870913b243c44e48c792ae231a865c0e9214d432642a846d11a722ec4694875921e21d2444c889013d2136426809ea0df0eec04f906f0335431e182878a90af00cc02a80c10366019442b8110a18b428c10250c380aa02e403b8065218320f442450bf81c604fa152c3bb054942f62a585fd0b9d42ee03882a4a13b0b9c17282ff05810b7606782dd213942e61158307058142de23c85aca16b15242df9048906b20d447850b3a03a18ca480c96b120142c6430889892bb257c4ae485390a6027a475c96b11d542be3688fe0a15b03344a4485790ae25a441d50ab8a0602d2854c0a31291429e02e81e90716056a836c09f20da225a44ac967112942964ab888ca14721f441ec9571079428602b809f2106051a84fc897210e0c82423c969108d415682a8320a0c719f43d09063123542760238082a12701c402c822121260a9c445909b92d2225a840d081111941f602c90929113212c4b3884490632c4c596823b175d209e4448891104e20c441c88d120f94266427809e905b027c425884f104e20b441c88cd20fb41f4033509792ae233284ac891121e2342849c22104d9424620b8468a11f105c2c7846ea11b0c24160508b80c6001409f5089908e421e4b488a2a10b13f405a507fa0fe027a430c95710c1420e430908192ae213a83fc851201204fa454c831115141f6004846890bb259c42e507b80ae00d4060816d20f3018c829c09f20a620e2439c93d10e5419e8338888a0ef073c09f5075861a0e82839c967111121be4b4886e9193259c4645071813e41be437906d92d22132431c863127a223a835c13f00c641a642e906792ce20e2832c96910ad3f4e7e9895920c725b44a6506190622242498c96b1261417e448809f1062214a82ec309057d416e110826aa0b303c40d85057863a415604f88a120a7259c4254949808a020a419c83312914146297878aa09f206c3a68810915f1ef422685f70af520de41b88aea09b1ef43f6504b845a08bc3db50498ae2411e47887e5106b20d44b1504582a60e82455c96b1155410e3df834306d12f765ee83cf17d94106114802ca07f18cc2a3891511da15c2456c96d115940f6378878aa0770ebc3de834502460da281cc13d06fd23b64af88ec90d720d443548ff92da23fa81bc8ff12da256281ac7b90de21fa24a8c7a11206257c4a8503391d223ce4b688f2a06340bc3db47758eea1ff2817c027005219d2816c23306160af2815c7cb0b6e04f42c9502986120aea813c307057940962fb872708b2136a811c71d0be2129c26d50218fc2407e318901d92ba257c48a501b8f761a343fd857aa033151c2b75017844e08941e55015878e0f2c112901386120af2808c59f0b2e03ea1b1c36301da049a2d5c4230b55403e282842309710006003800105da09b4190888912ce22823f7c7cd0fdd403628581eb0b3e1892191c2ef06460fc445088b192ce22c2805c8cf201324f443146af8d521abc3db5007868a0d9a802c0ad005908a611382290f6d400e28384b8a0031e2c3ca83051fff143c05a4ffd81de15927fdc5f509c1147e276851f0c0e2384484c96712113fe62fa84e4842f028405482128423085c05182109fef1cac3fe4ff58f721f343f64ff3815e084a7f8c0d3066d18f628d88c912ce23822d5c505096116962d587ad0b4918ee31e863b0ff93fbe3df82570d293fb620e84cb1fd713f42584fe984c209340164fe78f8e17043f24fe584560aea7f1c4950e013f863f1867d1fbf256c48ec96b12393f763d3872b1fb717d43fe4fd98f6a1eb41d5827d07413f5e24a85d09fab1af47df4fd38ca61e827e8c5290a7a02d27e7c7c50b721f927e6c0f903553f2e7e58d390b6235627e5c5b50b7634ba7e4c7c70fc93f1e7e383cf07b62d727e3cb7107aa326a5f9c3db07c22fca7e2cb7107b22c5a7e1c5570ab200b27e0c3170ee53efe115830705013ef62fe854b0b99) (ReplayFast.packedGroup 6 0x78406a912a92bf015c2c789692016051a422c03900ae02ec904895f10ba2112904c1bf00ed0fbe177840b07dd481e01b92058186019a901c66b0e1d4806177840b10a622441f751ff817a130401e807aa3fb00dc23491fba23a01928fcc3050f02140c3b046198c3247de2ad85e2a3eb078c07881a88c9717747e646458c961fd432240638816072c03151f382ba47c61d58162a3df07541ba813ea3db156c2f6860b0bc547ae0c9815aa3d303ac8f3c1db035102fe05f803d098601ea8c9c71b232547960d481ad01f2178a84fc2c5043a427a8f1c0d3041d47860ee8214a2a319cc8a846b98d661ae43db51df8cea1eda8eec47d0915476e1818336a3b31f5c40751d78c22190a212c427084a1eda8eac8d308cd41be03882f520dd41b603882f5077641b28e9c5f509b54746833826ca17f0dd485f886304d5473e1ba80dd2226218c09f51cd800a01a28e5c5530af542c685882a8a3931d4440751c78bfa081a8e2c21b21b6419c13551c386860d9a8e0c50b08f946fe02e81e9016946f631f8214a3771f5440e8611102546e603290c100f146de0f5815aa36b061410751b38e3a1c528d8c759101d46be332868ca35b1c643a48712a277017489d51ab806201928d4c5c9033d469e39187fca34b07b420251a38bee1ff28d0c723233f206c3fe519d860607b48964fff83da3ffa8cdc129026203b41b351998aa622ba8cbc41308cd45560f4805d22a94656176869b0ece1d027ffc3111ffd464e3328714a32318bc86f90a3a146081a8c7c37108091e1641c80668f071e143c187fca31b163c0a3518b8ada044a8c4c38b080945ce8b98404a30f216c00b5185883611f28c1c22120e6225413582a906e245028c0d141055145fe2c2869708f945f61148262a2f700d40335179a0c2210486f51778f9a1fa28bac4050faa45ce188880ea2e318fc109516f89fe11f28b6c7d5101d45ae0f4916981d2056a8b3c6511fc1459629d8794a2c70c4489451618a621e5284fc2eb213e0a9a8afc71d0ff9457601380f306d2098a8adc8ff0b99453642e9076a2830edc202513d9072437a898d06900c91086210841f0f6d4496032906920ed3fd640c8ff4a22b20747ed50fb83be083a87cc81d0faa184440750f782da41da87ac26b21d7418442080668747059486f439b87361ebc1d150e9a12a11a2873c83d00cd01ae02a806aa19f0764867488980da222282fc05920bd420602c9080a1b3032c89250d380e643e2868c2ed21e9209e02d8826a0f7072483d488d80b22232152c0710549430e062851aa12713b4868508f85de434a7e2c07321d125b6039911492d713ec304496989e6423a42bc0df10ad259e03690c28fdf1ee43f7495f839245024abc061226125560e490ea92a7072486c494d89d643da4a5c06d21f52506179909280cf0154033406980aa01a2032c05500c9066e037819a84d70164135407b80da01ea153c071054d0676037819c833f01bc0cf446b80b611aa234c05b08d101de0368076893701cc24d446780b6119a237c05b08dd11b602d846c84df0164137427380b209ca138c05904e1051e02b81468283015c0a0414380ae050a0a2c057028904fe02b813e893301cc24c407980da01e2154c07105511276039849c927f2fcc7e2493d8f72453249cc185227923d64af88f4923f257c48f48dd92d62372415c957105523e64ab88f8910b255c442485992ae216248cc96721cd20964b3882491ab259c49c48bf92ce235245ec8bf1179106648c8418922f246448b49079232241a478c91911e124d64a589349253252c49448df9296237a490c94b124120be4b6882e925f25b4497492592da249245dc8bb128124b645d892c922322ec48848fd917623f2473c8bb11cd243e487893e9257243c4954887921e221a486c93d121923ee49e88fa90ff24f443f482992d220a2462c9691189220e4b488828f4325543d048c192a61e82417c94d0f4110664608418802f20bc00b482b9056005a414c829002d2096412801680c7030402a8062a2270164889507781c6015c83b515986ca012c0c38126a09b1f3c8265035903e40d21b1c04b06c51a3e3dd868e86d71efc1b5436d8f7e0db27eac05f1fa90a0602f82808fd31ee43f4457d8f7a15f20adc05d02b5058602e816082c701740b1415f80ba057a0aec05d02b91a363dd868c8d2b1eec34a46918f761a42349c7bb0d25160e3de85828aff1ef42bf457b8f7a15ea2c0c7bd0b010da63df836886df1efc1b743678f7e0d9a3f5c7b90fd51fb63dc87eca197060c86550078f7e401a7dfc05f1f7d455e40e87fca2ab0c44855515382f2081a862c05d03ba06140ad4063a18a018a8a8c6710059453e39582e0a29b1f3c3f4508785de031c205831c912f421c44b48b380de07441dd82f904420dd4154889712d222cc1fa50bf83a201641ba90be80d7030c03550cfa19e051c8a5c86511220fd2867c601219e0fd223ec06108f9452643088b4a28f1c7c17151458e92416e40d88149173422c448c90f117121d643a8890911b0be40e883bb20b60fd444689571169236e45d88daa28714c426d486d92ce21b201dc06d017a0b4401d8076a28303740b3813ea27f00a4230513d80be07741c6815aa277077405a51398056118289bc1510b5144d623c85a8a0db41b415451338ed61482136c05904d9)) (q (ReplayFast.packedGroup 6 0x39429c9d39302da05cc76953939dba05a4782539184e6218c0a3538f87ae25fa9c6c23706260a627abc3751ead4e2e39191a2a713018402f874d0d914e1e02f805d07f60d2c1d253858e52097493c8366a707017c02e834307414e06030805f26ff198c363537d907e233c877d0ef08cd4dee385870d0d810fbe0e583eea6f30bb482f4827904e09b29bbc7b10f6a08d29bac2c106960f1a9b9cb930b6a2e929b8c21b26df0bec13650e7817213cc2e584150982126487388d8a6db146c9b5d0e711c54da600f802500563f0c2bf48c789d212f424c843b118e23628e4c81b23914d9e3ab866b0d814d96268841d09614d8e3eb88108bbb17740d853618b96067a9afc1d905fa0fd29aec1cf01c6051a9adc05703ae214a9acc0cd01054d5e21587b6a6ab177c2d5479385e609ca3c7c78f0fe61e4a9a9c0f50b36058a4a0c1d5028d0c6603986fb0442417c136894111260c6445d8740a47335443db4c8399061f1c8dd8fc707f6485e5a383db18e13fde3df8ff69fc746ec87c83110c22207432381df1acb190c9078fd09aa31424383842b096532c6308881d0c86154c91c85a2990720743e287c70f82320c6b28d510c1e204c1fd8cb119d535963e287c7190633ac6b283fb19630f3c6584d658f8a1e643e087c70f8633ac6b28c83103a204c40886170c2a1cbc3af8755079e32c41a58d690b9228cc1e283c70542065490b8d1f1fae3f8c9a8c9351209485e05a853726a20af403f872b242d4d4601381aaa42f485c7fd534f89261bf2548ca91269e29c40848b86a69f04140878aca95232a44595810718714d3602e80b4a697256c48e867aa6931d349a3c7d3101d4d163e187e0a687154c3ee87b6a2df12348b78490a683194c33d533f83be4ad299ec4a709c54c963319324a6771f742d15339869204741b653378e62196437e5335888a115c0165333875e063a89fc01b227d4cc6024808aa65f0c4c3b7532d923e251a995c24f05bd4ca6127836ea64f10bc2bf51d1a3a2019a992c6dd0d19413e3e9904ea64723c42b753218e421ff298fc4951f794c76373931b88f2123276ccedd1db206d474c5319a49a18ca89ac7d922694c5e2f9925ca62b13d4989c743121e214a988c6530cf94c3e3d9836ca61b12542e6530b8a9215c281cc7cb20714c262a385b30ae140ce3e5813d0b66041c2c990330ae14c1e288848ea42713c490948378f8e0dfc3f2883712c9430647889631f91252e01880652182252a3f6c7cf0fd93af60dc8ebca60b41a409f4231846208cc3db530384660f2a980c901122618ca97fc07105d6214a97ec4f1082e11bc887849ca5f7035c2a152f980b2086c41252f789ea105c350846ea5eb038c46652f3896612e4978c5f125114bbe03984f312314bb617c81d921314bae05e80c71c79345e2b684bd1a2d4ba610d823ca5cf047c1b74fa98c52181a7aecfa90c5218bc7ae4fa99f5218b47ad52e583ca0f040d452e381a64aa2970c0d303c202d296fc2ff05aa4b7611282ba9f773eec7c286a11f5d4b6e3298fe0a5b315242e752d78daa1a0c96acfdf0fc54b4e40e8642a41f017490746818ca61a02968cfbf05314b3e25f84bd1d392fee66d83d917f54b3691586fea5971dbc964c83312c14b1e4ad88eb0ae14b164768932a58747ec23352c19d4a05c4745520f80c216923cdc0d5019a3a8a1c1c4eb241e11b21bdc37b0f360e0a95bc7cf256d4afe37d909ea57b1a8423652bb90324ada95cc6bd05014ade37b87e8a31701048c552b5861202d2959d00f0b564ac638e8710a55f20fc03252ad81ba038c74652ab905220ea954c1df0169233602b88cca19b073c0cd90cd02814a9e027802ca54b207440752a38cda1f6c3db489785d60c7444b90ba854f0bac10e82c5054d4a8627c869908d142268448320a53f1da4192529d83c603c40b1529b83ca0f041848404a5330f048144c8d969e0f6c646503f8b5e40fa94bc6510cf94a562a385af0ae14a4e492891aa0c719448315291849e0d9a947c3d7192d4a362f987fca51717cc2bd52898ab61792098c0eb035104ae098801b02554a1e2aa88aea50b15542bd52838e321ff2940c0d10a8549fe48f8932a4fb207c3fe527b8e421e5293cc7b30d2549de2f785550af947b625391ec8f3b23ac48e867b0f3a15ba93ac5550b0149ce12e836ca4e31ba4346526f868a0db2936c7dd0b5949ae3ee839ea4d3114c933c5530afd49962298582a4c7034c32181e120014986411853b0c99497e49a8702a4bb154c2be525b88b21a4a92cc7bf0ff9495e15a83caa09316c482452558cca1c3a929c5f1094e178a928c7dd02a6169a927c95b0fc94936489891511d625742b887990fc9492e217867aa49319a4333802ca48f15542f152458f5a178a884c32b2211490e3d187fca4831d4c05a523f86221d8291ec25706cd48ee229857aa47311fc2bd5237856a1c4291ac6650d1d281e15a83c4935b26b41ed8a0691bf237c4825233868a0f12918c225057948be0398071244548b638187e1245725744995229920625743f252278a0248962a080b4a447194c38145d18a921742910c7d5102d487e02c88d1212e418484c800d04d9487603984f51231486e06680b4a43317c42f45217896a12e420e8ff8a2e303548b85215908e232a909c417242311a4907d11d00cd48360ed864aa417) (q (ReplayFast.packedGroup 6 0x497c48250498a8e4122a51c479286152868238576a93f0f5c64e527f8b7615da7e9c639203a1f9a77fd27f0e053b8e7718fd31eba3f4c77f413391e604cc2c9549d8a5e190aa4bc10f2091517636f868e9fa717c42f285630f6a1ec43d3854525120f1c3fe945d103a3f4a824c7c520913f4e15884a310320fec61583df07ae26645b98b6916de2d9459b802d0b761f1419d94950fca3f4c5b5545d8be217943d387fd0f6a0f1c15885630f624a2425182a1292e5172a4dcb3129330f6c616545d8926207440c83fb18562cbc4cc802d292a522ca30922d07b62cac5998b1b0ca651747e4522d984e30bc6168c210ca61b543e2922ca92f17c42f287a7233d525622e825f0d25524e0ed80b4a92314cc272548fa91652361ef83d716d1522e59483db18495226375868ea8c7490c4094ee39dc6518ca405487a4564d12a3ac2530d29519e93f867ca8c70ac40d39475093e128c4cc946328ce00b2a3ad47529015216129868ea907256c3f054819eba3bfaa3fc1fb156d51f61ea8b1ea8f73bd476e862d1df151e6613947787b62caaa3ac2b1034e17c427284a308a226640164c2b98560f7c1eb8b6298572c8c1ed8c1e965f2cbc1ed8c2a93333e9c4cc54738dce1b12a38c20314bd51be40a88130fa64842a36c7cd102551ae2da8ac6a8d31bd48b0546781ae09441735465865e0b9a771c49f0946020403f8ee2a8c70ab40d280b49c6b38d4314862f1bd93b8e7718f5d055a069405a8fa787be0f5c4ce4f5d87ae0f7c1e88b4a9eb30f5c1ef8b6e9dc7518c0d38efe9dbf3b7c314862f1eba15b47714edf9dbe3e9c3158f58a8c7266401682b11dff517c77f54618b7616bc624545f87b60f3c58e4e359bd618b471a545da4561c0a77fcb1f07aa305276fc56d1dfe18ac76f545b8b7616f454b499993320f6c4e6536d818a4db2873c03521cd47ae0f591eaa0df07448375191818a4642836c1d120d94576074915ca88b0104a225423818a508aa0bc509282d4d2e368934aa6fb03149be48c7882a231a94fc0cb253d4bb602c92eca2a703048a94fa989da3ea21c1c0c50705257e0eb895ea39f07548e750bf85f242fa75ec7c51d79503638f940ca3c3034c8f053eb81be4faa9b0c1d326c14cf62f8933ca6871ef49a152e9806a4ba295ec4f925794b8e18192e2a067151c81950cd81c64332904c039241145964119164a2c31c8c8b042a585ea0a92849c0c92125423e063908e9f8b13d47e2496d89e225b24b5c1d912d525a602d896890af05cc42b449989d212629ffc1e727fd4fb601c93ec99631f5465852eb81864baaa2cc6cf252d4ae618792b8a2e307848b852558e3649522eec1e70bb945de40c9176a693206c9a4545783ce192a816c70920593f961838fe4a8ab1a8441354538bca1ed41e554518a2a18c2a27c7af0789513641a8fcea8970ab405a544986960e72372c6e50fdd48a69148fbca88f1444217848aa88b15b408a484f909e000c00792c2a88748ac3f254418f661b1aa1fc6650e361a3aa1ec16d0d9150ee0618826a87305cc0198062a86f0d141e35435882611aaa19c2c5210d4846284830b0e161d82413d211104d1e4e1108792a8631f542ad861b0b4550be30d9288a85b2074409542b809604ba646cc8d079e0f545b14f9d879e0f545b24f898daa1b4c65a4f2f9f3a3e9437d8f888d0310d43404ebd8b62151c2ca4eb39d663af479754298be615f2a13c0d701a61912a12c3cb05aa4052691cd49086a348a4b3c03112cd177607c85dca84718bc290542184360be4135541f960e2c4421a8b08a83b15542f2541b83ce04c2a0cc66f0059126620a84bd0931505e38592f2a04f08ac813518983ca0f041849188a3b34764202541581e2429aa09c71d0ce21294387541190464f32a07c2230501503615a82e09a7716cc2db85b91a754d2e3e1865126961f8aa05d40b143a16d450c540b8b7616c451454098ca21b44a03d3c30fc54dbe350936ea80b17dc2c054038e4e1eec88a456f8a9215baa00c5450add081e10483db040d4ffe2ef81aaa7fb42ec44e92fe8f070dc494d44d789ae1e0a759c1bf03663aca9fdc9f507b626929fcc1d727ef163c0a053f5a53e1da49f9c3d906414fc60ea86c8a7df17c427053ed837e02ec03c53eb807206e4089485990b221c29f4c7b10b014f9e4b087e0a7cb17dc2a98580a7c7018402f87d90d8d4f861ba8952a7bf20e403253dd92c21f9a9edc371210127ae1e789eaa7b320d43f353d780c201743d887ab0b594f563e287e4a7a727d41eb89d0a7a3030c1768919119a20e40028064a79f088482f507d85e641f2451c88311454f3639287fca797008400c87bf0f7a04b29c3c7d7270d428e85190daa793048c9e3c9a707be274a9e2c7e1278720bc4ac53c18cc61a3a9dfc7b10f5616a2364c2f922051b1636487ab0d894ef6007846ea777217409f53b9894e1c3a4eac3d713a94ede10d9378a7131f4c9c453b5882e126297ac1cf25e94ece14a8790a7631f549cc53af8bde1ff29d6c3ad0fdd484600a800724214eae390868ca753231441d53a78ca219ea9d2c5f124b14e8e41c88c908cd4e8639487fca73f436c41c8269123147f620991fc9d0f018474386a11d014e768708320a737017c02e8e6f1e1a05b47a1539980c201742a985a8a5771f3495d53979cee05bc728539582ce) (ReplayFast.packedGroup 6 0x547619a80b48fd7207c3f5551b8a6a1922a8cc30b0789449e19a9126aa2f1f6423c85a28fd71f4437983ad0fd52f363e6880e923f1f0c48f4bc7979a2f1c91c8bceaa2b2bfca89c3d9163d4d5e2149356aa2316c42dd8d54aa1f14ec3c54885910a08f28b6c3db22d9543659183d707ba2f92a7dc5090169518e3ed944884bf518c12f94fb163e542e1ee8b04a9f7518c12f83d729f554162a28570a9f70f6457f54e1903e13f4284903ca8c7097c9a2c3db07be45b61f08bc48657011c042425f85b2097c195916d103e4d14a5984b3004a442405a82e301a21bcc3ca5345814602c4259801f010a53828b6cc2b22da5302921c31305c145b616c825f0656206ca2783ff248653b49a48493268a518c5b98b1f16d22db459b85bb0cb21f0c19d87e512b624c44a786fd0a8e1cbc8b68b64a8c70b6412f832b1036513c1ff9243268a4d24a8283d729f62cca921c5ed248612cc01280b522121504171921b28c54d1612f934905b20f6ca8283df185e30946138c1d185216ec21a86d1295e4d12a84c4fd0c85541e13e86c686570294059832b09660b8c00f8084aa0b0cc492f550387ae2ca2a80c3df184953fe0688084a9fb23c42bb54fb96562c8491c8b2c8baf10ac33a425f85b2175c198881b056253c4259802500521ba499a868d0d2a10ac12f802ca9f30f5c5b654f78cc61b6c34754f596420f6c60e54f38bda1ff2a78c4fd0a121e42a77d3350d1949f62b181a70bc93bfe27e84b2923f1b443f145d785420b6424993490bae247c61583d707be2dac5b08b6d24722dca48fcc2b1ff25304a3c94ab24461b444998eff123e0f6c9a08435183948e621a934a8baf206c3dc87cd28da49f440783bd0bae48e2a76c3fb0fae204aa75c43520313bfe5908b2b086a3bfaa74c7d90d81539e1a592a2a8a7108c28284b2a4bf094c17042d985b2497c26994e0a89f513c409525fa4be514aa72c5b1172152a61a583f90789514e16c945307961ea48cf5453a8a606ac01494a90971538e1e281e50355538619882e2a8a70b64251849f0be2514c0d281a71332442417082e30102090c01654df8bee132c27e857b0aae155425c54dd8faa1edaa6dc95b12023ef2a6cc1fd03f22b8aa6bc4b909fa1392a6ac20303fa29c2a3fd47f16d5534e1ed8c26a9a307f453a54cf8c6640743f054cd883a15eaa65c933123e4d02a64c81928d9531e1f1922098330f3c60c54c587ae0f4464954c387ae341a1afc33b06bd250e2ae802c925f24bc4a14ee387f63b8aa5fc81d268d0b6616c9480a97314443b654078fb2168a891c6590f86501a771c7d7102d1ffe47889228d971f4c36545d18466089434742d99dc60b6489185d10ffd510e3e19443266d52ae59683db18515246a5f8b26a90f4b147fc546f8da64d12866c7b10f56168a81bc44f26492546217868c926f0e7c482c1e30e0303c40d545d18f76124c88a94c1120a0f7c1eb948d18562dcc5b385490e02174440b92210f821f5c3e98b65166e2db47de833b0cb225422e8c5490b760edc1f183fb166e0cec3e388370fca256c47589010ae217447de90cc8e0316ec15084930e5e142490887010972198c499841d12ba1a3436687e6920f10bc3494905a9823fe461587bb222a403c1508493293624145938b290b76241c3ea87d7164a2c6c7de90371f91241e80782a1092624dc40b83fb16363f244ad8931266e1c0c4838b2c926f1eec15084930e5e142490887010972198c499842912ba1edc7e4834b163524161ed8c25184616ec48293370e021c0c614872f120f193ca3749058a9224cc49b88ed120e2412a37c7d30dbe1b02866c10921991ffe89182d91dc61ffa962c3df07ae2dca916c6d50edd3fe659983db185d3d66a5d949a965f256c3f149058ba206ec2b847ff8ffe17d440e87fd28de1e8c1ff880f0a1212e4a61841d0a6e01fc7fc47ff8542124c91687ff1eb2523461583df29720f5c5b98b6b0b76194c36a8703126625743f348c192b61f9a3ffc493291630ac59787ff293623045998b2b0b76194c36a8703126625743f08fc90f822c6c1fd881691830f6c6178c27184624142dd86530a9206ec38192c50ae11ffe3f884930e5e14243ff8701097224cc49a8429085625743db8339069623041ed8b33163616ec7e448c1985e309c6118c0d0ca615243e388c0a45b30ac91694c128de0fec2499491101e1f043ea83df07ae2cdc5b28b6716d60cec2a386530f42241c7de948ca45b53041508493291630aca489347101e1f54a30922d07b62cc45998b2b165a1b54a439336a92351bc1ff8509101212e4a6184290856107403f94ab0ff25242a61c4b9004a4ad2891cee3224553067ac8b2ea97f0f6c61154bd87f20e7aa5dc3df29730f5c5b851238f721f3440c880f0a1212e4214842b22450b66a5482d8a96f3ff43db54b58abe1edaa59c7cd239152a62848527066252a277fc6531dfe19ea921d1c91036490aa58c55f02ae49b2a57c79d12b552b6087810914c952a637a878e85b30cc416c51238f9a52aa16ccee329520b6489154ab8f6e0ef440954a99dc612e401282e709a60ab403f80b524bf0ffc92f54a787be2cda879c0cb21e5525e2a39496a24712e420e8531224549f63dc927ca24713943fa9122a94b041c85a4905920a307aa31c8230c91497e40d9462920b308c61385d10ca6)))) (q (q (ReplayFast.packedGroup 6 0x581e2dc8ad0ac0b33442dc8aaeac07353457e85b31ad5580667685b3157d57fe2978644abfb57f42d885bf14fd57f65fb85b914f9300e5fe8c030b662a12afdc5a9236e168aafccc6f157604f467455f78dea3e8262cc6d10daa3162912c4bd26d914b62969224abeb194c37e55f38a76123aa8ec13d1e2d489e9a4904f0dc654741fe9226aa3b4d243a6904f0c2a1e3c1fe951cabe31f1ca9d55efabb20d9aaf6c5490a8e3382af5c42f2695475e40e91d6abd30ff43a9881085971b3c39882caaaaf0ff4aab83c48a6f185405a45258a6e149405a4d5595c616e46aa55e58b6a5792af3c5c1159557962e08ad6abc716d469455e18fb21edca0cc66d2831450e391844d2285561e3379586a34f10bc8d355df888e1602aeec6d1252d4f769ee867cabb716d42dd8bf6abb3091412a802cabaf1f6c13e866d08e61b1aaeac3d9155d56163ee9584a547157495155d3a02a0db2ae8c0fd2529573e40d874d26921e348ce878aab9b23fc96c55cb88f251ca9eec92127b9519e310880e8597519c4a2891d12624c4416595b4a997532cada53fd85d64ff2ae4c0cb0ed20bc482a524f8f8e493aae3c2a10e5e1bfaae2c35d1fbd570e19a853f0f1d3f7e3f08fdf262157062df85b115a956fe4ad9035923a23ac98890350ae1237e4798958898b237c262515ba2b6246aadec09f121a1812aa3c34b2a8e5122addc5510682253a980c5af29d53ef62db93011f7956e610185bd0c6540d607e823706d91f3e3e79034ab6f08dc1b354678ca61dbc16382cf28ce56d632986fea07b0ec47fa47cb827a1f2c2a585fd217a40f42c955b38c4211d42d255b18a0e1892ad7c50926ae12e287ec52321f94d469a886fca253018489445758aea1ffc9a048ed91da4b62a8ac5472a2956b607e8576ab5717f431955a9884a11f2600cce907b23002ad3c0f502bd56962ae94dcab470f6455a55a18aba11c4216559f81fa0db2aceca0f138b0f644e2559b8a0e12d2accc2570d21565e2ae87b6937f13f425a490387b226fa476c90311da15ba815c54b0bfa40aaacac3170edd564e22b8690ab23141c259558f8a2256362fd8630a30f0d0419f91870221562e3a8852b0f15562623c848eab0f09dc363558587564112ac1c21d1056209644c90ba887b2094461843cab03198c348557f88f253a2abdc7db2af553de39094f6aafb1c8434a557b88f21b1aabcc7c7208e15ba80fd01f0fc955de2a48fd6aaeb096434a553388921a4a966d2cd0fc554c6a989532a7871f0c32c93c328dd55ce3e387c318f155c61ee8bf8a7b34f642b9556faabe0f1215bc023046a0adc05a556d8a0e14245e6556b8cb21cc437f4bc997920f646105569aad22a3c2dc8c4097a32f441ec8c2caad317042da8a8caacf150c2455565aabe0f1aab1ca850b6e300aab0c55329b9557e1a88353005955766388c6f266e31b2aadc7c70f8a319aa6bd4d709c5556612c8690aaaf0c2c40855558fe62042aa9c0b30c4940b61e2902d0f6d467e3dd8721233d49c63909270aa171164a78c41d096553863ed827d0cc61b7c36151a78a8a15ea81bc727206d441e1a583fb078d131e1a583fb078901d628a8075098d40f647a8902979b20645e64ff98dde1a325dfc25f29811bc65df83db1a2112de397878c84bf3fe440f825f0de2469c25a84fd0a1212dc3fd903c896f1bc412f8ff9234e441c25b54cd87ae33e2962c3d71a01469e39185f729c212e4883c42929991bc612f85550bde3fe48839453299a12cc27e86f1091d441e12f85ef1ff2207c3de91a69ff3441c7fc9107258948a668383db1769441ea8592292aa612d440d934923921ebc25b8029096a441c058849303560f2c1509223295624cc4ae891ea20f10742158029016206ac8838725079653c416a869328f1551e81383c4a0270f2c80983c6a453542c12f83df2aa612d4aa391c90faa1f0424983d716d22d9c9148b64aaa7097c3de87230bee467aaa3c5f32a8d554685987e4aa9f10bca9d554d9fbe1f82aa5c669048e1a3a91dc5550bde48eaaa4c7d90f6d550e1d59462aa17550ca859543220d551e4119508aa8b0f7c5b5554384be1ef439285ef233d55062f78555009e012c2c0553f8f720d2c3e887b6aa7b0d2c1e6553ba5aa4d02914c5b5245154569a09323a646248a6a9c5490a8e354a8b6d50b220d0b6621485a284bf45b412f82d92a170f5c1ef950aa2db097c16c9107a2da545216cc72305b1097e12f84b5096e02cc05891c9005600a43d791070e4a0af40d583caa20f097c40d84b50a1213f488354dba9b61f825e7cc2907b22f3aa98c3d72a6154cea998bd2aa730a841e5553787ae3432927c33b129e493aa9ac4350f39518e13e9462aa630f745fa551387ae33faa59c3d719ed097e12f8c2a978f163c753425f84be1c8c3fd87f30fee52cca988bc707ba1c94a8983d717e9544e9a487230e4a544c1eb8be324722fbaa89c7210e4a0f5c5f64bc78ff61fcc3fb872329664d2439087252a262f1aa99c3d9185d2f1e5e38bd2a9671f34a3694b3101e12cc6a884290bca0efc3db553184be0f7c392916ca9fb53f4491552f834a0ffc2f287ad102554b64928958a15f19443e190aeaa570cec3e4882eaa530cd43ca50c7a18e1e52a93c6eb0f2954963ed83a0aa47198c3ed95068bc317843db5521815e083aa8fc3d71655) (q (ReplayFast.packedGroup 6 0x4a060278ed49043133c94047e990421fa2b42c05d2aca03c401656838d421a6c7cc543b85da50eab40c1db01aa4212b3fc59d0b2e08c2b3bc1d70b1258b2b3ac4f7232d59ce275858b232d59be211900f256619ac23e5663860e02d2aeec4f1082e119a8dcc4c123710afe15f82bb04661c3aaa8c62b039a454aa42c0f127fd507627e84cf0112021400f8047281a12ca9f1c1cf028146360eb918ca7bb104c2b6843aa46b1c6c3779234a7a71d5452253c98e3e1bbc3329484a78f1994388538f8e921e3297cc06100be1db439787310d96281291dc7490e21291e2f7941c938f4f4c95d816925f248ec4e3813d271e291a97cc5b50b6e264291dc9c706e201741da8f16948f271c1b8816900ba25e42db813d1e2e4aec1da49c7938e291c4ec89dda70e2772523c3d7138f291c4e349c9a70e272280ec21504063d96030805d1e0e163c7af4a47a70e27244e6458d8b1a20ba522c06100be51ca521c66b246d18d624684890d9a14443f1901d0c6929060b682151ec928de1eb89d6945304f47834a1da576283a4fdd20f13e927261e789c893d309a435249dd87a2279a4e9c4f9043643a2072c0e501ba15c24d3c6f90ec1240eb3e86308d3f16ecaa84169a78e27ec34f81691452018402e87d50b521ed49488902930f1f54030805d0ab6290234fc16914521f5495d8a4713a6290c3e183af130e05a4514806100ba4e6450e869f0b5a186c51b94a5134d1a7e0b48a290d3e27741d789872576291c2df89e913a6290c3e187b50ab628dcacf90b48d3f1f7434f4a418c3616b24f4c23706e2274c52192bb148e3f241da895b04ae2474aee8a4093a705a4514806100ba1b9c9df93e282d34aec523806100be1f149e48169148659bc4e986e70d8a1cbc4f489dd027a261c1d7829d05360c4c12b8a412476291436a922d25934b243f1523b82d2290c734c6e7271127a63ed869f874e4e0a0b4d3c71cd24f240b489dd027a261c4f492bb148e018402f83af053608dc12b8f791f3229042c5869f27b939a69e4816913ba04f44c389e92576291c02f86d1148239a44e98257075e0a6a734c16913ba4aec52386d1148248ec2c2869713d239a43698a450f8a0cec3f2895b12b223acb31864f105d48ee2a3854b143a48ec51b4e69804a502c229916e82d359dc97c416782d2059c73452f993d202ac050805f053a0a6c4fd92f9066e093cb3952f993f6017c4f4829d0662240a4f4d2f913ba59d44f489d2aceb017c02e83a706861f5c1d049e9a70e0f444f452f9a79204f44c3967525f24aec52387c500be0a5c18986cd2576291c03087e312c21bd43778833148a29049a587732cfb10bcb3dc51109114be636692bb148e1f1411b87e312b61bd4377891d148a51645204785806a4be43c25679867220bab3bc3a7278d4f269e496752576291c02e89870b7259dc78389fb03f2269ab3bc0a9014208529e4d2bb148e01749e489870b723c5a9e4d2bb148e161402e93c928163c5a9e4c05d2792063ab3ac3af278d59ce1eb89d2a5574aac03356718dee4eb2b37c3d713f54b1e96387e0acdb163c961566b90364d8ab34c91d12624a5cb33d5b5046e0a841705665810a0b9ab31ca2924e210bc2298a1d2816406291bc71f246d598639084532649597e185823126e957a61d48368a93b17d4a4e537d89d64df294fc2f1253d575e40d95e8a96b1b9caeb51438bee450aa4ac72b2929496e393925aa8bf0f5ca2f533d8e3a4cf2904c0bb241151b640c946ca73f1ca4a5a52858bde4a12658c5f319614c5602c939ea19f015c867520180e64c5283fc05720fd460e0e59200a1470bcc8c144df8182428a26ec4df0ff61372874c6a121d24dbab2ec88f107e0194003826ca58705b49be900912aa004c00292c2a5eb01bc97a4649903a17b4324546d8f9a203c188946cacb71f4c3af8810acb34d243a6904f0db646743c656578d1a552c99a565586920da2b29c0d5215559461ed8b44a4831d44920564f968a0f6c637564d860a4b82324c60f0c91592e0a9818eaab30d3c1a687db2702198caeb93352ab25852b24cef71cee05a478b564782ae4efab22c39f050a0e92b21d6152c3159060a583a0ac7f1eb43d780faac7b199c225868c8c33186405a563b8f661eac1cf563990de20eaacbc6bb0f6d558e3ed86c6a96b19a4125868e8ba3174416054898aba10b29cac7dd2b2d4e4eab18c049f0f4e4c72e93951c8d3dae22585570b013da63ec94b49d931c84a444ec583da0f1a75fcebf1f0e3b241668f6a9d7f3afc16282d11d893afe75f82c91ed12f7e1e78bdeac6f0bfc1828710ac6b0bfc15d563383c60572b18c34506d158be0f180f102b53b5620e802c9c9358ac7708e4902da3b52b16c0dd028158ae7338e5302e63c1a733c16702d2399ab14c4290961589e02e81e901ea250c0b1562587420e740f4815cac47163c97a56218946136ab0fc55f01f558763ed96150f6d586e07a87b6ac331f74a5a474b8e2a1d2c15d5617868e0d240165615869a0d3c016431985f60c629e8c05927a1584e99c836d068e00b2b00d6052c0149b63ee855f069e1eda822c7dd2089213e02d884e82b3056493640ed81da03bc3db5611814e02c410a506d844241b2b00d60119bd5816b0285b12c0a16fc558560f8ac212cab06c019004a0184230848cac17054cb04c3ab0321) (ReplayFast.packedGroup 6 0x4b165c781091665329e69e86d50da2329a6b7c5bb0b7e2ba26a1cd431a9a1b3c6a44d478f761ee4b90810915fa1b3c5794ca78b7e2bda652d7350f761e943d187bd0f4e11e436086c70b52168c13e830f03d6056c00d8029091e123487e8460985f2b5436687a50f46351c617847904f61b1a617cad51a8e1ee43df8c2f194a54dc62d4ca5ae6a1b343dd87bf194a329c9628c52994f34f43df86d518b2043c5dc4ca58f521fc43de87f70f7e498c196878d06160c441e28ca5194e0f4461d4ca58b763136a668c4c985f2b546a38ca51a8e35bc36786cd0f521fc43dc87f70f7e530c6178c5d065a1e341858311078a0f3c60d54c39a8e35bc36786cd0fe21ee43fb83d71a2635c619687530f1935be3dc87bb0f7e530c62b4d658756592a652c6cd0da21b4c6b286cd0f761ea43f887bd0fee1efc69e8c39065a1e341858311078a0f446524d65814a03f4a9497350f761fc43fb85bb1aca35bc6b8969d865a49043c64d6fae6a1eec9318bb29acb1eec3df973b021e498c62a4d4795aa03f4b98969d08f254a436697372e6a1eec05a971d1ae634f42dd8d471ae21b446b24d478f761ee43de86d30daa35ba69ec7bb0f7a351c36986d51a79351e3dd87bd1a821b446a355298f461e9c0a885a703c2062a6b9c7f10fee54a26b2c4792e6e5cd43fc87a30fe21fdc3d3970b0b4e054405a8d651ae654a629f9528ae1711e4b9b97350fe21fdc2cf818b03c2482c97080b50f2a5c746b9569d8d9a5cdcb9a87a30f7a1e9c2d485a3091e054405a969d24163f44b8f97390daa5c2c5d585bb17195c2eb858ee0ae731ef43df973918565cee3dd87bf0b76043c62557398f761ef45c385bb17495cde3d187a708ea168c280848eae6b1e8c3d3805d00c216a2b99c7b90f7a1efcb9986cf1a9a043c62e57338f721ef43df8d49021e316ab98c7b92e5f1efca43572d96e6043c6174ad58f722b5467687bf07ae3122b94c7f10fee562a800c32d04f20a7256acad50f765ca43df90010daa5cae621810f17254006623810f17312b56b9485bf0b761b34b95900115aa260c93150018d9a1fe43f887f72e3214ec106820b0c862744800572b8b761fe49309718ae531ef43df9727986a0f5c66852638ff21fc43fb853b22ca498c9304ad78b7e2b5ab92c7a30fe21fdc3d380a708ea14ac80085a2ae4714fc3ca57218f721efc57c810918b55c7e068848eae3b1fe43f8853d2e3708343264ac78f7a1efc5468a6b021e2b1a622c7bd0f7e2e54622810f1a555c663de87bf172231040878d2693a31ef43df8a19134a043c4e857178f7a1efc6688c21021e2d92b8ac7db07495c4e38f866b0e213e5e7bc8f1906ea3e5a966c6590e621b4c96657118cd61d54388570f956a0f6c53752438542490ab86c1e32e17186c380570986262482b83c309234910a621485db0971518e1fd9462ae0b4864a0d85e28f3b1e74a4157038c36178ab80c7550d815bfe3fd857aadfb1b9c14d56fb84a61ca434756598bee11642bd5643ac8600b236dc81b0e9a1b6c39096590f155936287964c97971d545e64bc5978a2bfc0fe8bcaadf31f5431188129d8b079c76256f78fa61d5436156f58ab658a2732c0c3018e032c73256f381860bac10e8035058a0c74451823cad83030c3b596c09e9303140608f48ade3015406182eb013d5bbe87090daaddb1b545d756eb8aa61f740a985a8a75f1ef49d750218f8a17f481056e994d22cec1d58192a4a3154c92855798b7655e28adc5490ca610d433d849522b55b86026857aa61b152c98645e18bc20f2a796c71f056a0f241e287b301ee4ffc38a4eb1adc23cb4758477d8efa4842b73c7270d295b9607580ef0bc9470e1d391c2a3a714d48e956e38616594ab70c1bf1d613fe638d8ff89acf359c57c85b31a915b7e17c8270adbb1c2c15e545589f25152b6dc0b900cd5b663b0850f10255b5e2fb8582a1d3190c06a86469dc33b846e181bf1b413b860dc81b31b453b6e7528edb036a3b8275cc4f9082643a2758ceb903663ac2b6ac2212da713e48744f2d83723cb2b68d2c90ee54e5e9cb817902da3c5ab67c027024d5b3611882baad9708c481450e1a1c20c72b64c41709e211a2a78c4fd29e15b1e0f381a8ad8b07ac0b056c39f0e2982690c21d058a225a63acd21027a31d2459ce9b1d163a3474988b31d29415e03882eb058a415ab60c2eb06493e4e7ba83751f255afe5d38a7304062db2b19c0f12c6535be6b78d3d0b7635e29b8c505084611f2496c69b26e2224c49686d6ad7b487c23496bb801e5ae600a905ead6f5adc10181fd14d55ade55881fb16c95ad621585e90bca1a4420e9590a78f1c6c9e3545d8cc65172b59c4fb0e895ac602b805907015abe36886a6ad5b17b430785e4ad57060cb54c0e902bd54260f481608c1b1834a8485e2ad4f054c0c856a582460dbab51c7c322cd5a86061939d00cd20d680c883527a944e6027913904c55a7e274851cad3b168c2d481eb016a14fc247569b809e098ab4cd617005a04641b4569785120d9ab4ac1230afd10ae3d885e50bd210acac856938faa203c30d96918a0e12c2b47c7b50f5e169ab46d68d150216ec53e4c0597fa30142de8a84ad1b17042df8bf8980757f4601532da65a19eab45c5f709c95a2625785e2ad0f157c2d45667819613b482b49218ca6248449a96670cf9))) (q (ReplayFast.packedGroup 6 0x4563d287a909020a34149829500a2120c06c82b70059044e71095511bc5042e71b95511bdd040623f84831c4500e600b80fd03260eac0c587a30f4e118c01c929d290a168a01cc0171dc2059401980691076419456a80fd0326211c06e80df022200e42b680e11b62369c6d18485038e46446d640e187ba259a06ecdc31bae36841498295241237141688dc8807300cc034883f11f620ec832883911922b5407e87bb0f7a1efc2e296e916462e1c08987c70fc6004c070895908d61944a95401782ca03f43d187a7002e0404a94810b01ba16a40c280391c1636340198069107220ec46490652bba38340dc8da527d652146e5403981fa0404a948017022a00cc01c8d7f03730334109411582021e9c3d180dd0b5206146c680dd021604548b88488822b040406e87a70f4616a40c28e0b15aa0cb400b810101ba15b40b280691072232408a84850dce210c473883b108e1e9c3d185a9030a03f46b2810b2a521fe43dd87bd0fee084c05280b7019a034c11d837908c212ec270948506fe36b46e981b900f10dfe3dc87bf09d6146c2dd948686f35774208841d08ce13ac716423b803a013c1408296822b388cb9b848f1c5603542a195dd099638ba06ec10b01fa04046b2973502ca2b54285859f031e04542b68569047200cc03488391082217445480dd1c46370423f962d06fe38cc04c808d1c3220349718e3927ea381a06ec03300d220e4839885d112a0154231848109060a3414982951b76387c6fc8df31c020374b1693e302860dfc062837304360bb40498dcd06f23854955826d2536203432d8dfd1c4a1e8415386fb083108e66cd84811b21045611c8033047203f408084791aca0cb40b28ad50f761ef43df8069107620fc832888311f61714ab987e312b6247411d8c3b187a307c08a8c3928b20f64008823c847703f4080810b0b3e063c3de84791aca059411c8069107e23ec2e2957315aa1f8c4ac88ad1076419441c885d0a6e03740a1837f047514de6e0829306ba36e21bfc1d52c5908ee19d837f01ba0f7c089423981fa0404085859f031e0cb40b28ad51b3636042408483051a0a4c14a80dd1b22365c6c48d871b1608e442d918b07be511211cc0cb04360bb43dd87bd0f7e223c453826b06ea363c4068d9d0ed2350461e823b0641042e080816515aa1e8c3d385a30b4e06140858e131b1a3844241803300d2383c41f862911f6170a085c56d1c26120470441018f7a1efcb9380170f7204043df85bb28c20f5c67641018f7e31041eb8ce2802f059456a87bb0f7a1efc31385370166274431f8d3d0922122437385c70b8623dc47c88fb10ba238c41f8d7308fa31146248d29186a2e0c50d8a1708221f0c328810b0202005c11c8fe09ae71224248816501fa167c0c782951ae636ec6de8d81018a43526b9d62d03aa023404d90df1b2e363c6c58521101a1da46ce45c793a218fc69e84910dce189c0b287f90ada36440198069107e23ec6b985c69a7b274431f85370416189c0b28ad50f761ef469e84811b3638cc0198069107221746fd860b0b3e370406e962d27c6026c6eb936d035612ec89f4dfb81661e943d1918504f636663af86c29a7b10bc4e8863f0f761ef424786e71b3231146248d3d269634a2624c7b90f7e31226ccc42f1b3223ec4e8863f02ca1e8c3d385a9030a382c707937d1b1936664e8863f091e1b9c31381650ff2171c2e18d73a3ae34f6622934b0f761efcb9549d18a6e0ba4b8e816515aa1fe43d187f10f4e190c29789d1090a11fc8418d9b1c5636c471b85a309ee02e442781d303ae07646eb8dc11c3247d41fb929c93a31fe43f886430a5e14dc059816515aa1e8c3d389d10ada388c6c88e21090600cc2d18e1b00d213dc41c88c910ba577423396771c3a10446dd84b10bca47d494e83f71a7927463fc87f10c86189c0b28ad50f761e8c3dc87bd0f7e1e9c2e188f711f6232441f89d109061b9c2d18c451a6234a461a8b83021601a49a58d932cea36624e8ce231b3601040344537841614dc4e887f90fe23f443214537ae3a082c29b89d1ae6a2742196c7f90fe21fdc19686f522ca14ec9308643091e1e2c030964c9a8f1efc8b64d3d8f461ea413c9118989334f46244d43a48243e269ec7b90f7a34c40878b9a994f18848e4432d95aa315c0b286f52e52366c019806910722174653832d1a7a1ee43de80b51a8e502c51a4d3d838a0774b168dc0865b05943f887f7065a1e34185830f062237fc6fd829d1c32473c0c28dc0994f059456a86f51b3600cc034884111525ca462b876301fa1fc43fb818b1bde017465380b5065a381c3c6908f06223862653cad51bde03f40c5815103d638dc315971898af1bd46b94c2f8a825c6a56acad52e6a1b343dd87b90f7e30bc6528ca71a7a350c62b97209a871eec3dc87bd1a8534f669e80af014a5cd436687f10fee5a7269ed7350d9a32946538d3d28b635cc6a386231ae6351c3d187a701621fc42d391bf2df1351eb9a9725016934f6b9a86cd24c6530a653c6cd0f7634f42df8d4724c6329c57695e78da62bc26a3c5bf0b7653343688ae29a7b1b343dd87bd1a7a498c62e86d12bce34ca62ecd350b822b3262bcd4718ae1b3c62e564b8c46169aa66c5bb0b7e2b92a2dc7bb0f721ef46a187b90f7e351ca2d8c50a9871eec3dc87bd0f7e2a44653973314f2) (q (ReplayFast.packedGroup 6 0x3d5c7a2463d846e503231ac0f7035118660c991f10315171e13e829c8b8b145431c45c38a8e16c42b845a384ae114cac0456d8a92041c2b845699d663b6a29bc4532395137e2f9926489ab11e4a9144d1abfa0f64b0244cf903614c4391878a897f12549a885cc859b0b341648ee888770cc43c644198f5e1ecc360437f8f5e51021bcce910cf23a721bbc2e5066d0d6e4b4911b26c10cb63e9866b2e010ade2ad85ea84df1c9c346424b8bee11649f4925a847700a42b092192d8e178a11cd54d268106fe0dc82b12add06e601681a72ac906ce15a940d022f0b940678084822b19a4125925a8227093c170410b8c861fec3c54109886a4d02080c7a50f4611e4a8340e1a0d2050a044c4750b5100fe10d826e8077134484140398dea0cc48b04017802e00ec3de87bf1855005e00b80390f7a1efc3dd8a9101122a2c2b6803e8113005c56a803907be1ef43df87bb15221ee45348a7914be15b42b4808914e619443e187e32812256c1ad891d0cfd02263738ca4807f1efc3dc8a9701121b9c01f40898f7e1ee454b8ca5007f4d2c549403b8f721efc2df8109020e2cca01cc7bd0f7e2b1c62485bf1706041461a401781fa005c0c9803900760a4c0448033007e361a044c165065a005c07e818b03260eac01c803b051a0a4c14a808902022b543738113021612243dd87bd009206e423080e1022a18bc7148d9706f24474034411582ca0cb400b80fd0316064c1d5803900760a3414982950112040437381130f721fe43f8864d0f7e0454a898c50822b1eec3df81152966312a08ac7bf26963132085c7f90fe2193424081150472378c6f98e210216073426f41138ff21fc432680fd03161ef4217856d091204545c2810b9c6a042c6f4410181a2120c242811300820402089cd911bc637e47008e1b01820bb4a2a94391c4a455470a41018ada04046c98df500d220ec832835d022d04062b680d10826040425d84cf08760dfc4618069119257746ca4101820201a46c28d891b0e362c10d8eb9018e36748aa85031b1e150c0e5840b0c4e08142e188fd1101040641c883f119223ec8cb85c309ce189c2a1408981fa005c0c9803900760a54149828d0dce0eac0c5832d02ca040408980d1090a02246f28de31bbe37746c28ddb0ada010406182ed04363ae48e280691be220e441f9155119223ec6f096750b8617141bb86348113034402e87a50f521e9c0d980890976148c267842d037e078c8fa80f1056e00b4017837f00d236446ca8d930476577446488c286ff20e441d88c9118a08ec70d95dd1c3908ee2b693dd0876105471341bf9b9a360c6e7804127ba4ea4034408981a21fe43fb8089010a0b0c170802f037e37346e38dc5043608ec0348d82847720e442088c9115208ecaee8dd124223ae46ec41bf81a201740f1929d23ea1c04a0e82ad0c31044e196801701fa064c1d5803900761b9c14982950202062c0b287bb0f7a1fdc2448049022607ac07081b303724cc489f846105860b840b181bf006601a441c8841119222a41bc823b9c06373c843929b1c2d06feb868d828373038425d84d10372362c6cb8d951b26399431784eb0c7a57720dcc03300d220e446481b92bba38a431784e926d906e67138e2d0c5e13ac9b640e180921eec3de8de51b0a00cc0348839119257741bc80e11bcd044e3fc87f10c9a1e8c3d385a32e2e5c640fe8e351bd1040607e818b00ba1fe43f887f70902120c3268115022612ec26d93710a0a54a40dc8101037e0b8403f944b23e906e66f68de31b0a37a40208e35037106fe0d9810b1b06374c6ea8033037313b49b641158ff21e9c2cf900d253a4dc42f441138ff21e9c08985e3120a04540d9810b1b0637446e98dd51b9a00cc2769224822b1fe43d385e30f7a37b46f18de71b8637a42e58d1682271fe43df87a728a616ac2f291f5281a45b2080c7f90fe219343de87bf0202042cab88c36821718ac3178e3082031fe43f8864d01fa1efc2b6810f1dbe38045e28c4f062e309201dc0fd03260eac0c5832d15aa1fe43dd87f10f7a1e9c6f7803b0366375c0f1929d0e025cdc06e859f08e2191c2f1882109220124070c4d108c100ee0b28ad51b3600cc034883f10fe03f40c5810b0076167c06ec48d091e5c7c03cc4d5210500ee56a8def1b3603f40c983ab03161ef494e8c491706375c2dd81c722a500e607e80170326059456a80dd006601a401c883910762324423803b1bde36c471780c127da06fcaee91b9097e38ac0808e328077059456a801701fa064c1d580dd006601a441d88471072232401c87f903161e9c149829500763b840f1929d2e061c0201dc7f705ce00cc3de87bf007615b4a86403b822601e405c803a80f3369c6d584812bba36a201dc07900760382089cdf71be65774240811281c3380470284850902577425f8e2881bb1eec3dc87bd0fee1efc6cd8d851afe1b9c1498295037e361c1738d8b10620b445888b19161215b49a5403981fa005c0c983ab0316059456a803300d220ec41f884720ca21fc01c81151dc2037406f918b01c206e47158def0202071c8c88e3283731b9c14982950226167c9b841139b5237d401d8e0281c300cc034883b20ca037c088918b107e21fc0858113090203846d4411581fa01743d187a703c64a74a4291f501e2168c23a8471022a37bc6d881bf0215) (ReplayFast.packedGroup 6 0x3a6246cc41712da236484b92a09b4756a474f4da183b63a3a6cec14f073d366e1c48e989b2f01c49e74d959d2a4a6c7464d939b1a38ea6c8c6a109f2425c85284691b1f00549b74d8d81960beca2a4d8b9d3a362626594f09b0f177c8074d81811a1a6c83e88931176360c37c86fb1d4236048074d858ece0bb410c800704423a5418482bd05860c84452883d00ce38ea6c1c7670d360bb439f474185da016482f885320aa0864110890f05863a543a0929920521be41de9012908f1a6c6b988469b03071404d82650a22360c3cd8e8f038e07346c04d838a0a01843b3869b05da4ad474a907d112641cc45d88390e821be4a2984cb11cb3a749038e3a84cb026c75188a11d3e23946c182651d35360e0ec81d11b033a9c2ef8e8c91cb108c28287670b5612e425d86f90a3a465448788e484cb3a8c4508e9f0846018418986cd0ece1a6c04d81c505da09946cf8d811d1a071c0e781d31d1e3a2c753859f0bb6174c9b88d8302ba058400d83712c3a09c433588930856239c25d90d89b07061414e4d818d36026c2ef8ea703ae3a2c07892e51d2a41f44498d7f91761d0a6bcd4151d3135ce001800d23a11ace34b80610d7a3a4c176875f24163a8c71d87470d663a823a3c07309d2212a359ce3b0d7a3a4c34b81e11b3e203474d86b31d161d1c1ba8e9d2dbe419c90346b388e611e4359869700c2348c1b896df20e620e486f806702ca00bc0ae80f52c3934f604681d51d16167cb198165193f437c71d474788361af474587472b224d5437c870b101a22ca3a3c6bd1d2601843558ea92c9a3a5c17684bb09963a8c065876b101a3a6c0ea86bd1d2607846cf8e9b0e8e3a349aa8d3d1ae51d1e74d86bd1d2610740f08d9f032a35cc2cf8d3d1a4656443a3870b1d2a54f41dd8c9e9ae7345c71d4d3d8d66018420e8451089a11e4691961d01ea176c2b24d2382c64d4c07986b89a2f3a2c9609102996729b474c48a191424a7c45082f10ed2032c9f948a18d320bc43b484eb114232ae46a874297c33a5c17880cb28aa3a4c5f08c49850a3a625f0ce9705e21da40658e91006a019c42088a906420f641924bdf85e2032ca2a8e9317bb0a3474c4a6d838a29b474790c5030a03c40b08e8d03a63a9c308821094db07140e381cd03963a347538e9b2c5e4a740b285850b3e38ec74f87eb212e20f487747eba3123a5444c87eb1d260c3414282891d223a5c202821d058a0edc85d47eba53a167c8c48e951d3e58bc71d858502ca1fac47dc80d1d551faeb6a92bd001247ea3e7d36f1d3d1dde3b287671d463a5c18189568a3f1a8420984f908dd04b619a829e81071f5c40d83fb10221d24aa340178d7a0c3c2868017010604b423e4083802e07b40ef87cf010614ec322412d8056100c1404083802e100c041408794d229bc2dd8a788107005c0f681e90faa020c2a985a6810711c4286801703ca07b43a492f307fe206c35e830f0dea4ae4116940f01065a5c35e830f025e4ae4117801d281e005c0f281ed0146458476488fb010e1af4187940f08c6099462783af025a147c3bb87ea825b29b45ee8ebf07b204b256ac5bf0b8234ca536c7eb1d7e29b42df957301923172536c3d3195616f465947eb95aa1fac5368a8397ea0f3c5f04a6d8da22f7c5f747eb9f563edc79a8fb91d9e3a148738f6e8eef3afc3bb83d315551ddead185bb2ba9147e5718a8315962bcc2dd8ebe825f1c9419881128107005c95c8027003a07a40ef8083025e062a096cd0719ee16ec66b40c9923e54b46244083a572009c00e812d0146005c28683b508e207940f6874925e61af418786f503d2077c0e28763189e1ddc3c083312a960ed4238858501061244217846109764fbc5368eb10fd63bd477c947b0192147a652ceb11db129b67c396c314d229bc53c957914d9165e2cb859d2095314654483df14c9313ea07829e989b3d3472e81711e09312632896ae988b05c40bb81791da13016b968cde98070f6c58c4bc587b62c3a56ad68d18092b1e2d087b69437585493540179036285c35e830f0a1a11f401582810fae204c0f581e12c12005a422c3d707ba0f445ed442799a6330c9868cd0802f028c50b86bd0a1a11f400f8017084e0cc404144278dea028c8b08084802f285c35e850d061e11f401582810fae204c50d81eb230a109c938801f002e0a0cb22834305c6098a3f5ceb11db9005e50b86bd0a1a0c3c23e802b05021f5c40981e103ce185c0f58371003e00a437a80170fd63afc14f8385074e109409388451bd51fae35e830f0a1a285c23e802b050207ac3eb828906620e7c1a1916c8987130c77e84c11d45130e26184bd1d41005e35e830f0a1a11f401582810dea461400b87810921005e3f58371003e00a437a82df053e0e141d38425024e1ef46018ac7002e3b8469d96e90b6229e2563cdb3059a367a50dc6bd061e143423e802b05021f5c8c2842724e2007c37a87f70e4a1ddcad483850686098c14f4a1790365be24e8c3bb0551252e062936b10b523f60b6814491f700ac1178ec908c123e66918d78908b36bc6df88451b6d23de30a91c89187013c23048a78172252a440c04d025d216e25e969e908f0bec425419d839e4024439887f0282471c0ce4149829203ea418c1a5286d20861e581e507891e9e10586448f43082c323470183ce17540d6467f9e12))))) (q (q (q (ReplayFast.packedGroup 6 0xa1471d8ea91d2201540358e2d10823a9c4548bc71d360bbc9778ea10c023a2c0ee8e8f081650cc84383251d2a0b0c755822b2db9180674c8bc71d360bbc71d806b108222a41468ea91c5a3a9c41e80551b420a147488e3710da217470388b91d563a3c0ed8601255a0c749fc82c51d3e3f5474a4bc79c6e21746d081c503d2079471c8e8b255a3a7c70381411d562f1c95c4601838a07740ed81df1c6a3a2c74692ad1d360fa41f2814100de067c30090989c7307140f481e503da3a2c95693f71d4d38de41c806b1c750c96178832480d701ac7114da198923a446d08e229c6b07740ed8e8b20ee3a326d0ce3b006a0dc406180651072217470e8e99051a0e347548e8b224a22e46d08e8c9c3b077c0f481e51d1e38747454e339b363a6a718c0c51c5f13b48724e2d83d607b40f08e8b11723a3a715d4351d3938a648688ce9c4f3a94960817903ba3a3a712c28d1d25384e2c7846c9c0f381c0ef8e8f1c2638860b68e3a9c0f38ec703806f1d1a076c747816d1c41381e71d8e9b05fa0714703816d1d323a3c144828503c23a5c7488ea7018600d427d90e49c0f38ec74d82fd1c423a3c0ed81e11d1a3a9c27d8e25006a3a441418e0701863a5a712c1e11d4e13ec17e8057038a41e40618e239c323a5a710c8b91c2f2f747544e1383da3a9c27d81e51d1a38ec0608e171c2522e670c88b89c3b43dc74648b99c3a3aac71d8e9b038a02bc74b82ef1c3e0dc445c4e1f9c763a6c20582ef0182312474880352dde0b0c1628e9504563f547df82bd1d3e1a5c38592131d41387671d80c11d36386474b8767211e2294624883d1c37436c7484e1985123a6245cc0c1081622e41f943258ece0c92703c06f038a381c86b4e178162028c0548e3b011e0bdc17e82f11d2a3a6c74b933f03d207940f68e8f1d164ab4753816d05063a4401a80651072217470acdf912a9384e97a8df98b123a926c0c061016a4ad418683031d2a3a4c74b8071044237e40618d8126f1384617d84e70e85383e06290e4978f08ac74a82231d22008c70786bd04822f1c74f4e0f8b0a00ac7068db11d3d3836286847c8b2f0bdc75582eb1d2e09042cb4e09813a023c174805f082e382434b8fbf0502503c74a80271d220bac01a8e9700ce20e446484670b0a382c745858f0b2e3ffc7534e0b83d2058a704c08f2426381e01a8dd69c0b0bbc17e8e971d56035c2819104840f14541034e0381a644ea2b2c05f07261edc21080f51f861592700c28b1d2d37fe187850d0ec124b67488379125937f674b8dfb852a3a626fcc69d0d363a7c8b18eaa9bef0c1c74a807106023a5c1878eab00ae0ba406584ef0ed24c4a139c1d500ae0dd46fb90992142429400882729bef002c00693909beb0c346c98e929bdf0ba418083031d263a6c110837504e6218c9ae4d238ed243ca18cc4f5063123f60e481cb07073a2c1ca8e9a848338ec10e82370d7a3a7c3568ea90d2e02dc053803500ce484c41c883b10823a8444a8383110622a474b82eb058a0a9c12083210df20de43b5841d1d46132c259438381ae3a8c1c184eb09de3a7c35e8eaa8707034c74780d71d4602dc05180350d2e01c46cf88fd1d3e0e0c2c28d2305ea0bdc74d8eab0d6a1aec6f78e8b0b1e37ce4068ea69bdf0e540b180f32c35348e02a907b12323a2c0e381cb1d1a3a6c1ca929c91fb034c74780d71d4600d46d686971072210c83988e711fa3a4c35e86b11d563aa43b294231d4923f610e82f304d918be71d803501ae3a8c05b80a31b3e027427484eb09da13bc7508e9f1d4e3aac2cf93711a461af41b890f51d25165e71d803501a63a3c06b8ea3016e02940e4816d1bde3a4c2cb84e909d637c47508e9f05024dc41b8858500ca41a447e4597816e38ec06b8ea301a63a3c6f78e9302da072401a8071014e02946cf862f1d3e165c140837100ca41ec41c82f510ba3a6c0a28391072e1614ad4462f81a63a3c71d816d039201c402a80d71d4602dc961858f21b63a9c41c883d1232373c17b88fb1d35165e05b8e3b01ae3a8c0698e8f1bde3a4c015816d0392029c6cf847d0b0a165c75290db1d4e18bc41c89090c0d37c66cf84e909d613b47508e9f1d4e165c9b84def80e205b40e482f320f61b2427684ef1d3623ec7534ded82ca05b46f5c15b1d1537a62c28e8f1d4a062c317859f1d4e13b40e686069bcf0bac1629141217536de2c2858f1b6d36f66de8e3a9bcb23246cd8fd51f7e3a7c34b846c9bc7030c41c88e121be05e4747879b09da18a46d44de18b3e3a9a6efc0b70f363a3c6eece3b1d4a376e0bc90de9bb30f04b834dd79d320a147484dd58df20b02009c013002a0504431826c9ba7233c468900920c20504008826c9ba30edc0d44dcf80e20bd484c46198c3237360c28e989b970bb41798e9722223a526e4c09101361e6c06984eb09d213b42778e971d3e3a847538eab0d664dc230cc1530296053c30c4dc788424a9a6e2c05f1b3e436c0328e91005e088c01b802d08423a726e1ce99071a3a2a6e0c3951d2536fe0f5815c9b7b3a5c065803500ce20e44648be11d56143c2848ea71d4236bcaee4dbb8f3638ec01a8dac9b7300d49094db782c63a2a5e3cfff178d36ce008826a9b63162c7524daf8b0e3a926d6c0c500cd36ae1778e9a9b53032c8994bdf91423aa45ef8e3a9b4f0b141904da5871a) (ReplayFast.packedGroup 6 0x367c07880f507320e5474d965f1bf921de3ae8097812a0ba40108027002202d404b82c11d2a0bac74b86b50482375a35ac3350ec1025e1748021002202d404a80290036009c6cf955f012e0b541408761066a0fec6d58e9685ab1ad4acb40978052008400d955f076e025417480db004e03d42b180f91d1612e47468ea1012e1a5c35e8e9f078e0d6c6f9409785020fec9ba953c812b023c17480db0052006c010802700223a4c17d82f905da0bcc7558e9b1d2e3a546e58ea3012a4b8c7478e3b012e0edcaaf83c11d1a0b5415e942522123a444068761006a3a9c404862d10ee03d42b18e8b097205b475090db2c724d8243bc697013a023c6cf87b70d723a7c909936d1d4212ec6a842d59d260be474d82fb1d5637cc74982f31d2a0bec755870b1d421be417c8e9b012e0f0474683b705da3a5c04a8e3b00424b8c747809d01b6172c9b0887110ee20f446d849d00120de475240979d260bb474b801105d2025471d82f91d3600849718e8f1b963a8c1798e9505f63aac04e808f0052009c6cf82c10e1210141a79619101a38743aa8ea701ea3834745966d1d3d025674982fb1d561424750850d1d3e105c2878ea705e63a541768e9705f23a6c04b809505d2036c0138759057a0b0416a83b707823a44746821b26c221c441580351c75372e17d8eab0022140c6e54e1d90121c243db4e1b901e1eac3874d798a121c1c979490b82ca015427685fb087e004475292c102f235e474c8e8f1d1a0e2c853806f02c200a406d858521f6029406984051d2e0edc7d4890b121a21bc04f96f126c20bc474a8ea1282e3aaa43dc09903b229b41c58e9a8c0b18a4276843f11ce244428d8da909763aa42d584810b923a7443d86048c0738ec314843f21be13b421f88391086242447386030a3521ee314843f03ae074c0e681d91d163a347478e9b01e235e486a884311ce21ec70d85851c3935e60b28d789c3b18a4276843f21aa20e4421890911ce430c301c4bb0b5617243014e1b802237340ae4e1180aa018431484ed087e00446cf9099123220f447090d5218621ec0b292c10976108c28285ab0b9256f42c2847d1c220584354801b0ac65872708c0550c5210fc00890992b7a20f42c490d51d1605940ae48bb8d360bec1368893117638426e0c05700b237047454e0589de13e475189571d3d0fce74781c906e202dc74b801102da036474c83891d36381420583f3116a20f41428e1a9c2b036c0d492ac9bfb0bd474a4da183aa015c21f88390016246417c82ef1c463a4a4e8c03512ab0a0c74848c589de0bf484c487b887e144475084c309d2146a36cc30521550de6060817900c9078e39784631bf61b120cec89320e6234c41c8469001201a2035d0610f2500460088ea3087e01ac2768ea71b4238ea035ce3b10f63a3c0088ea3087e01ac749819d00de000c0058e8d03c607947458e9b02da44c48f7419d90f63a3c0088ea3087e0de40358e93038a36844258ea705f23a6c0f481e50db23a2c74692ad21be20fc0db819c90f70044751843f06f201ac74981c503b6077c71d8e8d22163a6a21fc0c51c750de671d837900d63a4c17c82691d361b644238e1c86f33a94713843f00060de2436c065001211a2008ce3b00223aa44368e9b03be07a40f281ed0db23a3c74592ad1d4e030424284831d3a3a7c01b913127f121b60088ea91bfa389c4368e8b03ba3a3c06081eb1d4e0714205887b041218ac752487b9c4e21b474581dd1d1e03040f18e8d00de07ac753806b1d260be402c81c510f621e443f909b1232597470a84f70d2e3aac4e88e9e90db389c0358e9306ea0be40088ea9118a38d474780c127c2471443648c590ca41840358e9306ea004475481c50d925084061886d9d220a4474b401180d63a4c00880c11d1e07740ed81df1d163a3474d83751c4e38d485f9009000e038e41f8068802300440358e93038a038c74f869d2d7a0be474d86d91c72211e83490de8db3077c0f48e8f02da3a2a21fc06b1d26368421f8ea681c7038c750807300d63a4c6d08ea700223a94713843fa1be20e441e885d25da3a6c0f481e51d163a342c492ad27c5038e0358e931b4200440e2847f1c4e3a7486f8037107220ec420886d118a24ac0d28eab06f20bcc1768e951d2e1c2c07191f886f3389c0358e9300b2071483c806f1d1a078c0f28954834b0bec42340e388f21a5c23f8e9d1d4a514c80784bb0a5e133481b80e3044a0de436c9511087d038e2e481c5015e0b041db81a51d1a17940cf87b501c60f1c0f48e8a9c5b08c416040119c2a3aac0488da11d4e13dc74f80111072389c86f4da180d63a4c0e281eb03da07847458da11d353856048809d00d63a4c0e284fb1d4e07ac0f689559a2e3a6a008d07310da217404e806b1d26255434b907d04da09c474a8219002238b474583751d36077c0f68e8f1c2a3a9a716c1c5016202bc0f181eb1d1a3a9c2798ea108461c2c703c2c109720edc8d4495590ba2254048806b1d2607144aa8e9b13a23a9c0f581e11d163686a1e8e8e92ab077c0f481e503da3a3c74592ad1d4e2554279858526e23a824e8c091013a01ac74981c5016217ec2798ea108464dc468b81e31d1a4bcca0b86f91d2a08844e84bc7a58238ea035c06b1c7522e63fd879480d7389c711806b0c03030c71d406b9c6e07140578e99051a)) (q (ReplayFast.packedGroup 6 0x78c24c8e9509ce0a9474d805901e23a34037809507723a7c28585050a1a3a9c7508eab03a6172c90e86fb10aa20e446d87088773025c74981e309323a54273805901e23a34037809501b62274755850f0a123a9c75081d3013e21cc1dc9360913b088427380f11d1a02549b786a11126365c46981d312163a9c20b85071d41078e04b8e9301e23a3407a843f10da3a8c75584ff0a0213f474f8ea70bd63a8435085cb1c76030c0608e971d1e3a942c381e31a9e053429491e08933139c1528e9b012a126474c838b14d9126627380971d2601640788e8d00de025404f8853213221544399061212e236c24c8eab113a141474f86a11b1e242e2738468913b03c4746806f012a139c04b8e9300b2027c439885511b612647559099212e0a9474d80db004e3a8448582c1076e4d8444e490b9d423aac273806f012a016442a88db213220f484b86f90e12172c44ecea70a163a7c350889b882e11a2384c4e7093a105c74f850b09fe3a9c7518e3b1216437a24cc4e701b6009c286850f0a123a7c7538ea10b964d8420b8dd4854b025c749805901e23a3403780f3012a036c01383e303a212644368e2910e60a94273850d0a1e142442a8e9f1d4e3a8446d85cb26c2105c1dd889b09390a967148873093221b40788e8d07c6025c74980f501e6009c6cf82a50d2e1ae474f88070e123a52403c1d1012a036c01482210776365c83e819f09e2222c2e48ea1213612e437c82a88e131d546dc42a580521264759886d01e23a34037809503a2025c749805901e603d40108011016a35e4429889d07c6036c01387091b723a54110906f07c20a92384c0591b3e1be440387b70e123992759c49910da03c4746806f012a074404b8e9300b200a407980f50042004405a8d7910aa236c714887307c6036c0138d9f1d4e3acc75085cb26c20eec74a8db90e121be43db849d082e3a7c2d08e0c9d673a347598eb9897212cc2f885e49d67016437c870b1ccb41b474a4d799b3e399475384f709e63a7c7508ac79c1a35e45634e659b3e3ac474f84eb1d4639942788ea09ccb399429c87492b213ac62cf8e0c9c53126443680f11d1a074404b8e9300b201bc07a80f3012a00840088d9f107e027c27380b51c523a9c75884eb09d23a7c750859f0d724dc2758c499107e03c474681d100de025404b8e9300b221b404f80210022139c6ef80b49ccb1d8471ac707100e1eda714c4ed1bbd21b60108011016e10fc05a85031d4512660788e8d012e3a4c01080111d56126405b843f016a3a8c27f850109fa3a7c7538ea10b9636bc436489b8df236e474a486da5ee38a44b544999d5603c474681d1012e3a4c02c806f012a38d471b809f2132243484b84990b0a21b474f86a12d7211ba436c58501e23a340e880210022167c7538ea512d63ea42e485cb1d463a8487e85aa893303c4746806f012a074404b8e9300b238dc42a88db10a6243c4368ea711361a8434d8e9f1d524dc42418ea109023a8c2e584991d39226e04a96b30df2226a436ce370052470474f80971d261a8402c80f11d1a01bc04a81d1213220f484b8e652d8a05944368e3a9ccb025c74986a101e23a34037809503a24f6a71bc0f301e213ec27c84f51d4e3a7c750901126e138d63e98e34913703c474681d107c6025c749805901e60254013889a9c6b1a5c75580f11d1a07441f180971d26016407a80f3012a009c6cf87b70cd6226e6dc8e9504420eec44d82a90df63a846cb8e278052008400884e709de12cc87e8ea2913701bc04a80db1136426c439884d033e13e427a85c91d3e403c7504db9878e0b0204bcda5012d236601a90e4919713e471d8be1051620b434c8ea8812f03d407980271b3e0a0404b8e9f0d7f1adc35f87b6812f367c07a80f3004e0a0416a8eab0d2e03c4746809508c6025c71d88cb1c4e074c75385070a023a847518db917c1232e27c80db004e10fc0618ea31d2e13f4280828b1d423a9c75484170b9611a446c88cb1d2a21bc46b93611bab12741db8dd49c4f367c16a8e3b1d5613e434b806f1059025e71d8021002202d405b8d9f01ea03cc013828105aa3aac27c869701e23a340378095012e20b217ecea905770a1c74840978042004405a81d3038e3a9c747879b25c22f8204ac0271b3e0ba404a82fd1d56389c14080971d1603cc07a82d4812f0ba40108011012e0bf47558027012a389c1408757016a1a5c15d8e9f013a026406d8e351c6e38ec71c813d02da11b474c8e8f11a60a144218dbb1d2138e66d881409c6f36c40a34e3585d2009c04a8e2705021a5c15d8e9f013a219c4698db108d938ce3cd8e8f1c7605b486f4e27812a386474b82ef1c6536e674f828105061a5c7488db91c750aee04b80951b3e0aec7508dab05fa3aaa6d5c029004e4ae435e8707069e389a17ecdab01290aee04a82bb1c660d3c04b80950052367c17e82f51d563a5435e87091c4f58647064dfd87823a3215dc493012e025417480290036008401380111b3e0a0495c866b24061ac435f8eab24aa1c5c38e871f1d520bf417882bb1d363a5caaf877712ae0a0c3db8ea31d2238ec7e180351296118474e4097812a025c7558dab85e2388a43bcdfd028d025e04a82e901b6009c04b850d0a1e142474f8ea71d4221dc14083711b563a2c2c7918d1bfb402caee4dab804e025417488770502) (q (ReplayFast.packedGroup 6 0x4aba070c0971d16036c0148d9f03ae07240e78ea71d1e3a3490680f71c761afc23e85852582038486f409f84c63a5c04f82fd9c323a4a152c4e91d563a8435e8dab0d69027e04b8e8b03aa01c402b809506ea0c64273850b0a1a027c7538eab116e4d7a131c0971d16075402b809501b600a41318e9306ea0bf4273850b0a1a4bfc75383b91d55098e1318e8d01f203dc04b8e8b03aa015c0138d9f0d7e0a9405984e70a16143414092ff1d4e3aac1b883b991224d7a152cd9f04c63a3407b80f90d7e0ee475080710052009c23e82a50b0a13d41fa8eab06e24ae21dcc2631d1a03e407b80710052009c6cf850507723a4c35f847d054a16141fa837125723a64755828d050a13ec7548e911d4e1d9c6c386f9213d0fd604b8e8b03aa025406d914b12810ee62828319812e3a2c0ea809501b600a41ba82fd84ca22d41fa426590c242940a3917f0f25098e04b8e8b03aa0f8c15080db032a098c0cf85c904ca0bf4750900f0df222ca17ec0db012e3a2c0ea8263033e025403885c905fa09947498375219e3a9c1108029063211f42c290a126ba125c85843198d2e0c643c98eab111e1acc45b83ef1d1d0bf628585051d4e172c750426580e20a840ca8265054b025c74581d500ae025484c883d1d320a1471d917b1d21099604b8029004e139c13292b90d7a0d3cb0f847c84cb139c75584fb09ea3a9c750966f25661ecc8084263812e3a2c0ea807100ae02544388873107a218404f81e31d26098c1878eab09de3a8c23f88e484c7139c04b8e8b005200840138011016a098c35e8eab09de377a131c28108fa0dc42c2935c83c721c48528221029b0dd41354097812a036c0148d9f01e203cc07a8e8d00de025c0f1814d1d560c14188830b061e3a5c74d8e951d2618041dd805904ca098c74f8eb11d4e2b1c750936109e641c2131c097029a3aac1828e9701e23a341888e9b06163a541dd860103c6025474c8e3b04c605940c290df1d1e20e420588b107e1098e04b814d1d560c3c749826306163a541108095014a0c1474b826d0d3a3aa41888e9b22263a641b880f11d1a0eec300801102c20a4c7488d21081646ec10a8e8e84c7025c0a68eab061e3a4c02c80f11d1a0c4474d830b1d2a0eec11083051d2e18040f180b300de025406d80291116429484d886f21320aa40cf84f10df2098a132c097029a3aac1878e9306163a5411083051d2e18041888e9b016603c474680f501e602546cf86970d723a7c403887504d9053604b814d1d2e0bfc1808e951d26099444582a50d2e41f2152c2651116025c0a68e9706023a4c17f8e9504421f3c04b814d1d2e03c418180f30e5e02cc014847d20224882132c0f11d1a025c0a68e9706063a6c17f8e9507760c04749822103c602cc04a80db0052426c43782a9033e1be437d82638b9212e4750414d84ca3a7c1318e931c7601540788e8d012e18040f180b3014a01bc04a8029002209ec71b847d2132053441e8ea521be05e41078e8e84cb098c7498e3b00aa03c47468097061a3a6c1838e95077618040f180a500de025400884f910a622a4132840b1d1e46d474c42658c02348419282fc84c718041318ea709f638ec0f1805901e23a3403780952132425c42990610022099474f86a126de420400a800706e211bc83c858502ca0582132c1e301e23a340378095034b43940d280371d52120474e42638c02025400d80270022099427784f91c6e3a8c74f86970b3e11fc2418e9d1c763aa43b39207125a20e44209073115224ac13883210dae0dc4161867702c23a641d7826284cb180471d81e300b203c4746806f012a426404b80b3005209946c88e9e84cb167c23e86971095078e04b80b3014a03c474680f501e602540148021011a026c0e981d11d4e3a6c7ff830d1d5638ec74981e328aa3a7a0f1c0111b3e36042cf8ea90d5e11f204bc0f11d1a03d40798029004200446cf80971d26078c05a80b707723aac24c8ea10d523a7c3a28e8f01aa380c74b82a503a63a9c2cf847d04ca1abc75442a5804200440f180b50e8a3a3c3cd83b91d56380c74b876909de02dc1528e9b012e3a4c0788e8d00de1c243a047458d523a7c24c8ea107723aac04b874509de38dc7138ea30cd6120cb7b474581e23a340e3870909323a841dc8eab004200440f180b5016e025c749805900de025406d8029004e027c4298873121e365c3a28e950df2381a384c6a91d3e126475083b91d56025c74980f11d1a01bc07980950d2e1a6c9b88ea9202212042418ea51d4e3a747518e111c751aa61dc8eab004200440f180b5012e3a4c04a86a889330ee475580210022078c05a80971d26025424c8e9f0d5302dc24ed4551c7512661dc8eab09ea008400881e3016a02dc1528e9b012e3a4c02c80f11d1a03d407980950052367c24c847d0d2e1f4c3db866b0d523aa43bb92010e86071c49d8e8f214a380c1368d851d2d12661dc8eab09ea008400881e3016a02dc04b8e9300b203c4746806f01e602542c290111d4e074c2e5809f121a18221dcc0210022078c05a80b7054a3a6c04b8e9300b203c4746806f01ea03cc04a80db0052009c6cf8809101a1edc75381d307723a8427985cb013e214c42a8873121a418446d93610c120edc2c2849905823a548c7911289331be4335849d1c1a105c74f43b98e0e3ae20f1c0971d26) (ReplayFast.packedGroup 6 0x3a8438584b8854b025c74580e11d26078c1ba8e9b04f63aac04f8e9f09ee37ca0f1ce97033e0384749809f1d3e025c74580210022078c27384eb016a1e6c71d89531d1d078e74b86010851067e300827b1d56038474980971d16073c04f8e9f012a036c01480b306220c2c74d8e9506ea0eec0f18429033e13c42e48ea10eb612e213dc0e11d26025c74581cf013e3a7c04a86a109f209ec1ad8e970c0214741ba82a51d350d6e13d809f1d3e038474986a1012e3a2c17f8e951b6237ba13dc09f1d3e038474986a1012e3a2c06d8021002209ec35480b7087e038c05a8ea306ea140427e8e9b1d4e3a848a0835a8d53027c74f84f901c23a4c35080971d16073c0378057012a214c42a906111a614749b78e3b002a001c237813d20f1147604f8e9f09f2025c74581cf012a01bc0708e930d42420213dc09f1d3e13e40708e930d42025c74581cf00de02541b8908101c7027c74f80971d16036c0108011016e10fc05a8ea30a0213f4753895f1d41038604f8e9f012e3a2c06d8021004e004407080e3016e10fc3008ea31d2e0c0488286d9225a0a0427e8eab1d4e0dc41458ea11d521a644af40e381c2038c04b8e8b039e01bc04f8e9f012a09ec7558e99051a3aa471d8699105909ee03780971d16073c04a80e101c6027c74f80db004e0c3c140837104f5038e04f8e9f012e3a2c01080270022139c27c84f709d63aac7538ea3061e594c8968281016a0fcc71d40e1832a025c04f80e317ba0382071c6a91d460654071830d0a3a025c74581cf013e3a7c06d80210022140cb2980b51d1e38cc41c8e3b10ba05b471c46a9832a038c186851d0d2e025c74581cf00de027c74f8057012a13ac46588551d56234c312ce131be5147604f80970c0221b474b828b01c1038e0718e168853027c74f80971d1601bc0e780db012a09ee6d890a081c7065404f8e9f012e3a2c01080110d9a0384187886d01c6139c27580b51d461e6c71980d71d1e20e474b8e3b10ba43dc0b683711c3d038e04b809f032a1b34070830f10da1a5c04b8e8b039e01bc04f8e9f012a20b471d40e1ac7e106436087b101f5027e04b8e8b00ae02546cf80e30d2e027c0708e930d7a1ac47558ea908523a3403781cf04f6214c4878e191d2e1d9c3a1427b81c60384749827b0042004405b843f016a13fc751442981ee03e435f40e19c76038c34b80e106e2025c745837508523a6c04681cf02723a3494d8e9522f241f2214c0971d1603841ba8e9b012a038c34b809f1c760a941b880110a3a3a5c4ab8ea3087e365c2148e948a3b38ec04f80e30d2e02543008d73109510a694d8e8d00de212a152c30306123a5c74a86011b2d027e71d80972582027c04890de813f139c07080971d16027c75184e909de13b47508eab1d4e0a94749826586ea062e4068e9a813f139c06d809b012e3a2c41c885d02821614070801109063a9475485891d4e098c74b809f0a7a3724312818b24ee45dcb8785af0b6a2b4a04fc841115220e4839809109ce038c0708021002202d41328e930d7a0c34b318eab1d363a5419283e5013d0996071869701c2025c745802100220dd483e8e9b256a3a52131c0971d16008400886a881c7025c74580db0052099423e85850a3a3a8c71d92c101c6026c048814120d210a2071c02904ca14747518e3b08fe3a7401b8097258211f42c28e8b01b6098c75381d70282402407142638a3a3a8c13280e1012e3a2c010801104c63a5c354d19d01ae3a6c88283751d25098e132851d1d4638ec2418ea9012e3a2c01080110c02098c0e481d51d1e3a6c3cd8fff1b023aaa28ec26501c20dc404b8e8b012a0084288843f0d523a9c71d92c10d5e026c0e481d5039e3a3c74d8e8d25c63a5c6ec8e950d66120474e90d51086239c35c851d09764d5426146b98ed223ea35ac037087e252c28e8ea109764d52359ce3b087e3aa486f876b108222a49f996c08d5f00a4132847d012e38ec960843f0b0a3a2c06d884702811aa621f80971d16075c2768e3b04c700a4132847d0b0a025c745809501b61aa40a0826311991aa604b92c087eb02547df8e9500e24392132c0971d16025406d84e70a16141427f8ea71d423a8c0eb8073087e09945e388cc84cb025c745850b1bf23a9a070c0971d16025406d80e109ce142c28284ff1d4e3a8475181d700e610fc6fc90a081c3025c0709009107e38ec1fa8e9304ca3a5c96084968933481c74e44978c02437a214c47f2582435474e42a5812e009c6cf84ef09da3aac75392b91b560d3c6c3842901f509960088d9f04ca0c0488289571c0a0a9475143f59c760384804883f10ca418404a831907ea3a5c048826487eb02540a1c14300cd0c669028143800e09aa070c0971d1600a40088d9f07ea3a6c18c809b0392073c7478e8d01ee03e471d80e11d26050c23e84970d723a8c3cd8eab090636047544143812e3a2c06d85852582050a24bc2651d2e02540148d9f08fa1a5c35c82711d56224c3b48d7e81c302340704319812e3a2c06d831887eb025c74580db03aa0c665e3813e84cb025c7458057012a036c0148319060a0c0418182ff1d563a4c74d8e9503aa01c41329099087e3a8c2418ea90d361e4c83088651c764b048f743b990c61e4a18cc0971d16025406d8021002202d405b80d31c763a3c0b681c9027e41fc131d0090006)))) (q (q (ReplayFast.packedGroup 6 0x43f405b8e9728a6019c37c883911aa360a04fc42300c2372c23f8e9d1c7613fc00780111b3e025c04f8e972bb2481c41c889520e6038c87e84b128a6354437c870b1d2a088483e911305521a5c1b883b71c1a156c3ea94dd04520d52071ce3b08fe3a740088061012e3a5c903883920e620f4300831106163a6c74a807120fa444c34b83751d163ac475392ed1c76024423f8e9d006e019c41f887f107241cc04d809d09063a94030800f0022367c27d84f31d563a8404b8e97013e3124749829d01b60c441858e9b1d2a345c8898371218a056c747816501c318ac205820881b7004403084fb1d56025c74b84f31d42024423f8e9d006e019c41f887f1072026c752965321fa3a3ca2981790c561be438582091d2a102c8518e9a813f108c030809708fe120c27f829900a20c3c35e802d21fa3834117822d2dea537204bc0d70db101ae7478e3b02da01ac0c580910136017c04ac6c91d2501ae008806b060a44b2035ce8f1c763a5c03584e7002202d404a8e93101a0fcc71d806b02da387a04ad3e1031501ae18783111d264f8474d400f9b3e00a404f8e9f01c23a3407b80f9001e139c27c84f709e23aac7538ea10bbe38d425c400f813e3a7c06d8eab001e3a9c71d80971d16025402b828b00d6038c13d835b21c5036e035800f1d4e027c74f81e31d26038c04a849c80d70a2c0f18e93013e3a7c04b8e8b012a099403583b91d561a841398e9b06060c2474b8e951bea41f4751889311a64bdc28f8ea11fda3a72035c0b30516078c749800f1d4e027c74f80971d16036c046843f0c023a8c74b8263060a0bfc0a38eab1d2a2194350806a87730a2c0f18e93012e3a2c04a80db06220c2c74d8e9503aa0dd488f42658516078c749800f1d4e038474680971d16025406d85df1d4201cc13283b91d560c4474d81d522010ee613280e11d1a003c75385df1d42172414581e31d26027c74f80971d160254350827325fa3a6c37d83091d290996059828b001e3a9c04b8e8b01b6023421f86011d463a5c131830505fe051c7558e9510be235c0708e8d013e3a7c2e485df12da3a820f1c0971d16027c74f8db11c7609941808e970c02025c745830d1d3607541838e9500e202540f14265801e3a9c0708e8d01f203dc04b8e8b012a036c0138d9f01c60a2c1328eab05aa09ec140837121420d6e0ea818a84cb099471d809f1d3e38645f0428b813e3a7c04b8db11d1509960078ea701c6027c74f80971d160084751920b1d1e072471d816d1b62027c74f8095109d038e0108011016e10fc05a85011d45003e1328e93001e1804711400f81c23a341ad800f06e2009c1328e93061a0a0494d8e9500e21a5c04b8e8b03ae027c74f8057012a4322007c2651d260d6c18680971d16075c04f8e9f0b1e038474680f901ee025406d80271b3e463443388d301c642840388073001e3a54750846f07821a5c85c82810e1a0e5c3db40e3813e3a7c300886d01c63a5c1458eaa86b70994749809f1d3e0084008835b077202dc21f86011d463a5c36c83011d56038c145c69905163aa21dcce9b0772027c74f80db012e3a2c1ad918d10ce234c43082651d26075c2c780e11d1a03dc02b8095004e42846e7800f1d2a11bc183869705021f5c1cf43b986b6027c74f80db012e3a2c8c6886711a6099474981d70b1e02541448e9708ce180400790a086b7099474980971d16075c04f8e9f0b1e02541b88e191d2e3a6430082851c763a4401a806710860fd487288d30d2e4ef2132c2651d1e027c74f835b1d561a8404b8e8b012a0ee40608e3a8773075c2c7819e84cb099474b809f1d3e0d6c75586a10772025c74580110a3a10a4071837106ea101474d43b9813e3a7c04b8e8b01b60bfc1818e951d360dd41dc918c8a3b0d6c75582651d2e027c74f80971d16036c1db851d06063a6c1ba935f2292463228ec2651d2e034c04f8e9f06b63aac35080971d16075c2c780e11d1a02540108011085210fc75196811d4225a410781651ba510a604f8e9f06b63aac35080971d16075c2c78095033d0d6e1328e97012e3a2c0eb809f1d3e163c04a80db00220c14436827b119a0d6c0b291e31d1d09ee0708e8d0052009c03880731d2a09ec750435b84ca3a5c182886d012e3a2c0eb809f1d3e163c04a80db1c422332132c2651c750a96350819e84cb180404b8e8b03ae027c74f858f01c23a3404a8029004e067c3508eab04ca01c40398e951d420c2c13dc5090e160b040d384b884cb025c745809503ae027c74f858f03c7036c96088cc833f487cb5d846e81c3067c13d8eab01c23a4c04b8e8b039e01bc04f8e9f012a036c0108011060a21b40f180b501a6035c71d8e8f1d4605b4275962320fe099475341e384f63aac04b8e8b039e01bc04f8e9f00ae025427385090a1e21547508ea711a6078a0cfc27b1d56025c74581cf00de027c74f8057012a3a5c30082a510aa234c0cf85090a1e3a8475381e3882e163c233419f9d2e180404b8e8b039e02540378057054a2154488884d2136038474981e306ea3a6c1b8819f04f63aac4068ea706b63a540708e930442027c74f80971d16163c0e780950052004430485c90b963a8425c86f923010d6e04f8e9f012e3a2c13d8eab1d2e078c0708e9306ea3a6c4068ea70b1e18040e7809500de015c1528855122200a430485c90b96) (q (ReplayFast.packedGroup 6 0xbf41c68eab1c76004417d808d221a02d474a819d060641f474d888f20e622dc4868839028e3a7c27c8826828f38ec86f8165028e4b02046c2fb1c76004405984e7011a209c74f89570a1614147518ea71d421d943a388bb03a607641108e8d1d363a541e092df04363a42046ce3b011a004a1c6ce3b0022025c1828ea3016a10fc273850d0a12143c74f8ea11d4e424403988d1212e418490980351d220a0c74992ed20fa3a6c74a875925be0f041de9424870737847454325805a106c2118e9d10b63a82131c3250351050e74f8e9305da016c21f84e7001e00446c98eab0a12143c7508ea700e6105c1318853123242648308839212e119c6db8371028638ea131c00f0022075c7458daf1c76577446888d320c2210c86f814302ca098a1bcc313044636f4748435b9d2e1dac300850d0a0a3aac750835b044608ac74892bf1d290d6e2828ea10a163a9c2868eab0c02003c1408355034a38ea1aac1d703b20e0a0d2c05500e60bc42738d2321ca4b3c017841b200903e670c8ea50a16017c02a80111d2e03e423e859f1d164b0424b883d06aa069405a4355887e0c34183830f1d363a5475581d500e2231207cc41b1d3a00dc2118ea10a1610fc033894b0ed61da47548eab061e03e2192c3b707dd0bfe17f88fd06e23a5c300800f0022366c74d83251d320e341c783851d16371470a9304864b0bfc47e83710c02003c1db834b07de22d4448883d211637141cc8e8a85ff05b46e141cba3d63a9a0d2c2ff001e004474b8e99028a0594960838d02b505161428e91108222a441c8895001e0c9474d81451d160e3449c81a503963a3a0a2c839112a0c9474d82851d222104454885d014e367c0ea81a506e20e3c1c281450b0a162c6d141a5816e02940d282811f7e37c474a879b28663a3a192c0a5050a3a44008838905023efc10c8de71d290bfe6eb82f5806a0aa605b80668517003c00885850b163a2c1ca816284f741cc464936f002a4a82139c00f02ca4b048538e9884cb0bb4300800f002220f485290df06320594960826386e2056a117cda909023aa2116ce9d006e144435c894b1d4212440a0c84311ce20e442e82ed0c02003c9b884810b0a3a743028ea70b3e3a2c96081e31d361ae4116814127fe4ab2116c09b039e1ad474641e39d16075468b40f99086239c41c88bf09d2120474e92cf006e252c20a90d909361d8c4d38eaa8123199434940639d323aa47128ea9011e3a5c74c80911d1e18043bd801100b20bb41498e3b1d2200d410d8ea502f2471486d83711072210444a9073115209b40f180630d2e3a6c4068de71d4e3a5407c92111d41018e0bc908707c2018a0f1c31106163a6c74a82c7210d024606a86010ef6140c0f1822f1d2a20e444a822d1d260c3c048422f9c76019c01b84851d3908b6007801120e641f4889869706e2431474583751d360c443b086f92145078e71d80d50ef6140c008830b2dc644ec0308e8b1d3e3a94960858b21be4474aee8ea124221c2c34b8d891c550246008805f0d5a598c14387611d2a3a4437c82a6811f37ec754408d81823a3c6e686011d2e10fc7518011033a01740608e8f1c063f44b0840138c023a5c21f8ea3002206744ab8e9f1d1636c49608e8b0c023a5c21f8ea3002206744ab8e9f0122023404781e31d4e44b402f8e930d3a004c6e9846883c74b0474586011d2e10fc7518011033a255c74f80910412078c709805f0d3a3a4a104c8cf11a6402442191cd27f1067671d86011d2e02440078011060a0c0417f8eab1d263a5434d907d1126234c1048e9f257a06742c2816502ba4b02104ce3b0c023a5c1808e93060a3aac34d82ff1d2a41f4447890d116e0c0c74d80c11d1e08246e68147801e00440ae815b0b0a167c1b88ea726be25ac44683b70b92051a104ce8b2582180474b83011d260c0c74d8375060a3aac34d82ff1d2a41f48398839111e402404691cd027d078e00880b7087e3a8c3008e970db23aac4ab80b51d3e13f495084171d41069602a8fbf281e3a54748807105ea00d483c40e3912a06940718e94834b13d4700822b061a01cc1898601034a0a1c7df83951b823a2c48c81cf1d1a0f0494c82c103631c7c17341a591921a5c358889b1d3d038e37d80e31c01051e0d88e8c81c70a9c15d409f890611fc74e8e3b00aa018400780111d26372c04f8ea101c63aac04b8e97053a481c41c9073028e3a6c0d28e8f2dc63a54889837106ea431474541a58c0201540078011039603e468b8ea70b3e47ca0a3c01100c2025c74b86010622594c7478df301f3073497740e3813e3a8403980611d26372c71d847f1d3a00dc24184ff0a22004427a80e3016a255c05b879b053a019c0d28e8f107a072c0e681c9038e3a6c7538e8b1d1a0e2c3f540e39d523a4c34d84f5082a01cc71d8037002202946c08e9b01c63a5417f8e97053a180490381a5107207548398e8b04e20dc453640e38022088483e86fb111641cc84d88d710720aa47e28069076e0eec2e492c120b23a3204fc0611d26372c71d847f1d3a00dc75284831d52003c008809f1d561a6c07180a501f23a5c17f8e9520fa223c839890d10720de403380691d1e02340488165258246f40ae82151d4e1614313860681f33aa471d8601240e1d9c42088a927e60c92071c47f1d3a00dc2418ea909fe018400880b512ae) (ReplayFast.packedGroup 6 0x50c74f81d503b20e0a0e8c0e31d4603840a18e9f00c2004c0478e9305da38ec300800f002209fc74a81d11d3a00dc0c290e51ae620e4039800d0d2e41cc4848ea126e209ac2828371256a3a6c1ba8e991d16056c8628de883a309fc74a80e102863a7c0308013011e3a4c1768e3b0c02015400881d1213201cc7508505016a0c2c75583250d2e35ca192c1431d3e023c7498481135a1a6c754427f81c2004c0478e9305da38ec300805500e242640e8ce3b0026023c1328e92830b00dc6d640e381c2050c74f80610026023c74982ed1c76180402a801109fe09fc05a830b1d2a01c40719099107a0612071c27f02863a7c03084ff002202d41888e9b06163a54070808f1d2607640e880e31d4e3a3488990671a790c1e0e48e8e84ff3aac0a18e9f01c2004c0478e9305da38ec24182651d5224ec3b3869b0e850826007801102ca056c1c38e9881c3050c74f80610026023c74982ed1c76180400884e701c2078c9608e9b256a3a541048ea304fe3aac23f8e9d006e019424188391d5241cc34d907c841308247538013011e3a4c17686011c7603840f18e9b02863a7c03084ef1ffe3aaa13fc2091d4e004c0478e9305da180471d80e103c63a6c0a18e9f00c23ffa104c013011e3a4c17686011c7603840f18e9b02863a7c030801109da13ec2798ea31d563a84188908481c3050c74f80611c76004c0478e93001e0044070815b02ba0dc42cf8ea709da13ec2798ea31d563a84842830b1d2a444c8398839030b481c23f8e9c81c3026c0a18e9f1c76004c0478e930c02003c00881650c32058c2cf8ea51d4e13b427d8ea31d5645541328e9b10fa3a640c280e11d1d050e00780110286026c104827f0b0a0ba60ae861902c5050e0478e9302863a8c152801305da38ec300882685770dc4007801102ca04e46f542a58d420aea13fc20900ba0a94278827f1d410a960a18ea30026023c74982ed0c02067c15282bb8d3a018c755427f82863a8c008908502863a8c009808f1d260bb471d860128aa3aac031830b0d3a3a5483e889320e6234c41c846b00124812104c013011e3a4c1768e3b0c023a2c104869704fe3aac41384f71d4e36c40c583752dbe223c839900910722504002920484ff38ec009808f1d260bb4300945484133a2c009808f1d260bb471d860100aa082475586a109f20a944d6905f21022464003813d27bd082674581431d46004c0478e9305da38ec30083130022018c366869d135a50ec86990d11d423a9c03582091d2a41f483988392582437a104d6e324221c2c012877f22c256420a1c4630026023c74982ed1c7618040088d8d028613ac75588270d2e1a7475482091d2a0c2c05a805d1d1609fc15d80731d421bd490842bb80aa246484c90e521c620e4852800721be04f4135427f83aa0aec74d4209811e3a4c71d80131b1a3aac231814304123a6c188827f057646fc74542bb83ae37ca153c5d5035509fe0478e93044201c42758e3b00260bb43008055001e004448c909921c620e4852858521be09ac0b2813d04fd08260478e93044201c42758e3b00260bb43008055001e004410489192132438c41c90a50b0a437c135816506ea09fe0ae8e8a841313ac71d8013011e3a4c1768601001e00440ea8e8b01c609ac44990731072481486f800902ca05742c291d481c707547458013011e3a4c176860106e232ca047c08f061e3aac00980e31d461da427783071d2a01c41868e9b05d2017c3008e3b001e00441048e9104462f7c74f82a71d4e03e434b847904fe058c74581d51bed0a9e71d8055001e07647178919005e2384192420980e2015401a82c5043a019c41c8841112a22a415390bb04f60c741f387331231038e04783071d2a0c3c75580130c0238ec5ee8ea90ece3124748909f04f61be437d88a51d4220f46c48498811f017c008808f1d464214750820901c63a7a104c08f1d46017c008912e81c7023c751805f0022038c8958ea681c713c4039808f1d46017c00986011c76082475480631d560bc407190e5006a0aea071ce3b001e00441aa81d903ae3a6c74580e302b620e41d1420989e2004c3008e3b002202d42818eab0d320bc486981a584123a62047c05f00260c4c71d801117ba3aa405a808f06b63a7c4508eab06f2143c28482811d4e3a841b883551b86163c43b95dd000a234c4218dac811f38ec75480130c02003c008838d1d3e1af4285850508f63aac7538ea104fa09dc0b1808f03490e3634b84e71c76004c3b5860100222284755850f0a123a9c7509091212e234c47188431b52424c86f86271d1e059410a427b85d6369a104c87b011f075c74540139d2e004c047419d8a22130c4a584151b5a1cc441c88bf0935051e6f68e8e811b221c420401385fa004c008869b0d3a3aac74f83052251004e71d808d00ba017c0308e8b00263a4c74f8147033a27841ba8e9b1d320a3c748821b006a019c41c88c920e609ec1368eab013a18920cec08d1c76017c749805d00260dc401f8e91051e3a620a3ce3b011a018402f8e9300ba004c366837f028e0dc43ed83a1051e3a4401fc03f006a43aa0a3ce99011a051c030805f0d9a0dfc3628e3b1d3e0174745800f0022203475384f71c2636dc0eb8809119e0824363890d02ca0a3c9eb860706da189c4e341479c76017c749805d00263a6c17c81e2811b))) (q (ReplayFast.packedGroup 6 0x3604a8e910436053441c907304d601cc00980b71c76015415d800d1231053604a8e911c7600d40b14095801238ec9608094801b01c4037800d1d2a3a343c1826a812b050474b807300123a2c0098e3b028602540eb81c91d4e3a3c3cd81471072210c83988e7029a3a7c6c688fa829b004c0048e8b03923a3c3cd81d71d4e073c7468073014e028471d800f1b3e48340a68e9d0d721ad20a6c04f083600b410c822904da167434b9184828f004c05b8c9e812b0254009414380123a2c00980b71c7601c403780931d2a3a343c1906a828301cc0048e8b002602dc71d80d31d1e0724835837101c201c40378d9481c30024745801301a63a3c0e48095816e38ec02a905280e700247458013016e38ec74d81d500e63a5c0698e8f02da02547118073802602dc71d805500123a2c74d81d500e6426485289191072038474983750631038607080091d163a6c0ea8e3b00aa004c05b8073123220e40a08e9d028600bc01a8e91028b088c00980a5014238ec00782810d2e00b476a841b1d42434c74f414380123a2c74d81d51c76015400980b700e6246441c8178828338ec01b814280e7038474d80091d16004c050800f00e201cc001800d1d2a3a840a08e91044a4a0474e8143107241cc0a68c491d25050e00980b71c76003c008818500ca1e6c0a3414180123a6c00980b71c7605040f18e928283004c74d81411d1e1e6c71d8003016e3a641468ea90ed6019c42088a921fd050671d806f1d1a002474581d5002602dc007801102da102c86d8839035222c41db83f081c33a6c0708e930282050c74e800f00e23a5411580731d42004c05092811d22002c1b880091d16075405b8e3b258205120bcce3b02c70aa40094145827e41a486d41438282002c001837100123a2c0ea8013016e38ec0a18e9701a63a3c0b6930500c9050e0a0806f1d1a002c1b880091d1607540098e3b001e00440a1879b1d1e05b409f88651122098a0a1c31306e2002474580130a2203640a1885d027e059474c81451086239c1468ea91b52189c1084145830a38ea0a1ce3b107206120a0c37100123a2c0ea8013016e38ec02a8919213220e443081430282061474e414380123a2c00980b71c76015400780111d461e6c06b8e8f1d2e43dc8c18dd11d1905060048e8b03aa38ec00980b70142003c6cf8e99070a0e3c07188d91d21038e1118dc681c300247458e9b03aa004c05b8e3b0d92036e5e38009802638ec00480d31d1e036c0bc8ea481b7038c0a08e930286036c17c83fb1d35036e0a08e9301b641cc071837122263a540098009028603843ee814501a63a3c05b8e3b00aa47141358e91001a0a3c48c9449038e37f20a2c0130012035c75180e109d613b46f08e9e8287050474980db20e6038c1b891131d2a2424009800901a63a3c06b8ea301c2161405b8e3b25be3a4410d91c5284218bc04c82fb1d363aac4068ea70c5a181a0a0cda501c7002417e80db1212004c00480d31d1e035c75180e10b0a038c74f859f1d4a3a9c0e68fa881c7036c46480130012034c74780d71d4603842c280b71c76003c27592bd2bba11b47558ea10d2e1a74754877d1d2a0bcc42781cd14da072a06dc839002600240698e8f016e3772004c0e11c763a5c0048e9f0b3e3a9475380db107223840718ea309da18a40c2822f1d39038e00980b71c7603546ed8e8e81b703840048e9f0b3e3a9c7528e3b1d2e038c7498013016e099447180db1d4613b4314851b0a4208bc6d492cf0ed23a747548ea11d560614355814081b7242407080091d3e167c7538ea501c63a4c71d85850026029406a8e8f039a18ac06d860680133a5c0718e9305da03842c28009107223248398143054a09b400a846a828703842c280091072232474b80e31d260bb40099073001e3a8c06c84eb08ce00541358371218a3a62004ce3b002602dc007801100120e8c0ad40099c763a5c0718e9301c2161400980b70142003c6cf83710fba0024753859905ea019c86f8e91006e08241148dc71d3900261768e3b002613dc0a181cd1d1e1e6c6d68319001247544494143802602dc71d8055033e0a940a18ea281c7003c00880e31b4a056a0a1d0e3000636b2071ce9701c2004c0528e3b1b3e054c0718e9f0b3616842cf8ea520963a9c14092b90d2e1ac47558ea909f60bc46f187671955038e0b28013016e38ec89e80e102ca3a5c2c28013016e38ec00788c91d3224e414280d92bba3a947488ea121b6051434b846d286a13e474e8eab1b1209043858e9481c3003c00882e8811f16d42dd8cd08027004c30081431d3e03840e8808f0a160694753408f9c76058c96081431d3e38ec009808f1d2607440b18e8b03aa3a6c070801100c2075c7538fff1d56360475480e31d461da495a8e9505da180413988411152369c74c82931d21058e11680e31d4603840a18e9f00c2004c0478e9305da38ec007801102c605741b8816504e620e4839911304d609c474a80070d2e4dc48c280b51d423a74185819d1d5509ce71d8497002508b60a18e9f08f209fc74d81d101c63a8c07081431d3e018471d8013011e3a4c300801104e63a2c0eb8ea71ffe3a949608eab1b02437c7548481045909ce13f8e9b0b0a038c75180e102863a7c0478e930026180471d859f1d4a3a9c13986290c06099475088e30a3608bc967427f83a2) (q (ReplayFast.packedGroup 6 0x4b1a27cd2851b12491a27ac5f30c8513a63dd93a089cf140c00444c58b72547224dc49b0a6a1c8c411820b041a4904407905b0f221e8c3eb8303080a126c29a85f50e46208c9e68bbf23a613840249358898723ac2e1449d820e51342e1422b8f7a08aa24dc8230bea546a24cc3f31f7e0f1224bc7d90b51121625387f50fe61c5438987b11002178a23dc47b0ff61fd470d447b8bce178c8f287ad0f623b8c40b929b0e2d11be3aa92030e2e1c7c7f2446d8fae5892235c44f24e111a625397050ac604a40268045267910fe2fb857a887716a407495fa88530ae411a441787f6211220ac7210d1d0fd609e8f1c87e70c3414043f19202244c0e0863287df08dc85740918e3602421f3c33d129d0f0630d855b24a50eee3e192c90ed9015e02b805502fd0ee62a387c5258d0ea63d9834f069a4cd49d54147828e19d4817801d024d0e8e40f843a87331bbc7f743978fa618543ae880e871f113cb73438d871a2c141e78b02871b0f64428438587c20f6c5f54383835206bc0f385e286f30074013812886d70c348d2435b814a54821aac4e50be212e426e43258fa6204a18cd1731025060eb55818321965be40ad43079b5a13ac9d142ff84ea411217ec4350ae90bee077894285eb492412e807285e70974b0942f1808a53fa174c0eb03b606aa15dc0cd05530114042409584ba1fec04a927906d90a964119282851708447a6427f8e9209ee3ea881b102109ce38a82e50a124d92138c6e7053d099638e93b884c73ce433c8f5a84831c7c15a82e4845f14543b6422d8e46208c7ed422b90464a32111c7491021086640d8d708413595caa59249266a55d20a7c14f069652f2103d61706d9078e987869083ab10d433d41d188b650120e7c6630dba564a0e6c3430752047c1b541cb865e0a620e4c479038f09f4a3941a58fce05ec4358962833f0cc43929164833b11e49bf418b849e470a0bcc20d0c89058e0b18c9082ef0f6c1e78b5282c70f545b34159814e46ec20186110c8a56cc0a9820e829b188c0ac41478052007c093413f9a7604fc2df85c11a4d051602f830f29f5050ea668c5c828317f47de413f9a76356c69d85bd1a6103860708aeb15a616bc56f40f983ce56c2071d64901c63b4c0bb8e5081c705c40b58e4681c30384ae08ac881c316eca3540db892a1314986409f903a23dc61780b4813b017c071409ba72e313204cc42f04710256225845f0af2584a049c44d2dad01ce394869280e350fcb5a406f8b6253aa035c653249d019638f82b50e29018e092954124dd004e25391b28023096c092836c801f1fd43f984db222e138a006c7b30f560e72005c72904a65172004c3112551001607581aa8007000c0068e93000a3a6c1778e22800b00347498e19001e0dc40068e9300123a2c71d800b1d1e05b4001809d002602dc74b80d905e20bac0028eab1d2a3a7c0318fbf1c121b3434b86bb1d4247f49bd8d8a801f00247458e3b00163a3c0b68003002602dc00780111d2e0bac1778e951d36437c9728839229a3a32008c00d1d26000c0048e8b0026004474a859712a900460088e9b001a3a4c0048e8b1c76002c747816d002602dc00792e51d1a274489240118026035c751800d1d2600247458e3b00163a3c0b68003013a026405b89d100ca20e46d093ba801b3a6400182f91d360bec75580130142372c75180091d1638ec0058e8f02da027404c80b7001a3a4401a90db107e210c43f88e7101a3a9c3169093040e4db2006c00305da0a3c74b400b8006004c0698e9705de3a6c1758e9505e23aac1768e93013a001474f800b107237941458ea48017004c0698e9700060bb47498dbb1bad001600182ef1d360bac74a82f11d560bb47498d9b1fa9000e0048013016e38ec00180050f3613b4277800d1d4e3aac74981e303150016001806f0026036474780051d3e027c6eb80091d1638ec0b6806f1d2e01ac00980b7014a004486d88391082225445480711d2a50cc0058e9a80e32104454883911aa01bc74b806b0006001474f8013016e3efc7ea86970d623aac754876706420b0c81386f90e7d01be001809b00123a2c00980b7014a38ec00880d701a638147518e8f1d5613b4006816d1d4e3a4c40686c91d3501ae001837100d63a4c04d80091d16004c05b8e3b258241aa035c0131c760034751879b01ae0bfc747400d800a3a7c71d84ed09de3a9c75586bd01f100160048e8b002613ac27c84f71d461e6c755806b1d4d000e06d80091d1600141838005028e210445488391192002474581d71d4e073c7468073001a3a4c00180e11d2e004c3cd806f07220e5c0388e9f01263a4404a8e9504560f0494c81b12171025600980b70d7209ea049c0130f36002474580a1001e367c0718e9d2ce63a92038c0130f36002474581d71d4e073c7468e3b1b3e03e490686be80df004c0028147107222540048e8b039e3a34039800d1d26000c0708e97014a004494d8e951bae002e10e8de6800b01cc0068e930006038474b80091d16004c05b8e3b00aa41e40178005006e00d483f8e9d1d220dc40a2400380123a2c00980b7014a38ec008807100de024c001800b1d2a3a3403283c1107221748c7813e801b38ec00880951d22086c00980b7014a01cc0a6883920e609ac1b8800d112a050474b8de71d2a09b40048e8b02864a6c98a81cf1d19) (ReplayFast.packedGroup 6 0x596a269c7b7095b158c2b0802c8793107422793c709650efe32c8731097d0e8e40e942d0c8e139c32142c58fc6256c498850f058a1bfa16cc7c30e62247c02396a30a1e2584690883301961db2078c4d92105011e3e192cc807745b438f80f10cd600eca4d87490746011a078d16d163e517c15a92370e161d5401d949a819f01942849236808f2cb4a43803b293645b458f945f056a1c7c4cc8713278e48dc59587b30f56208436896a3046e50348848507239100ee596916d163e517c15a871f13321d8c023803b0f66199492b83c510422cac078948705b21cbc38983fd2d4608dca068241019e02d425084ad0366006c0d542d9a90e45b4a2f87c30a1e5a8c189863c81e31d8c5968047007645b458f945f056a1ecc41083c50ce21e9438f899901e21cbc389956d07fa20645e680b50ffa174c19784b100fe22d2078cb1f28be45b415a87b3078a495c0ca86651656208433887ab0f4a193c3d88b2d0e3e266416c876d0ede144418988b5281a08dc42f9297034e03c448d8b27098e0ff440c88ff124a2c6c3fe87c90d460efc389956d09a612c21dfc463101a1d642d6921b164a42f43228b2885b345b415a871f1332251448e9459046e50341fe832f016a55b43ac8712808f45b436986cf0dda521a01dcb1f28be45b403292370a121cbc59682b50e3e526c4cc803b1656011c3b78945128e24744ae9459046e50341209637019e02d41ff8821123e0f241df9486808f517c8b6806513320c4c45a940d008e08dc85794870bb20b64257955e807745b458f945f04a650341208091019e00ea16cd16d28be17643d7833907b60f5c2f08b1b246e019428482b50e3e266459383bf079220341888bcb10321c2c1ff8b2d293602d43e487d1003e107425282d903662c9411b854b1006418c376c6ed1655200e36686cf0db22caa3e8c3db07ae2c9c19c945f22da48dc03285090e3e2664258955f00fe2254a4a824118562cac11b85490d9e418a1dfd45f06a60efc9ff94c88bb31ee491b8065056a1c7c92b83c51042200c3fe85d90f9a3f343db45e18f72019415a953f0fa20d2ca5485e11f9a495a403d4f507ae201a45fc3d507a22cca45dc71f0ce60acc38848b783ae599a45ac2b5228d22ce7f2905d073922c62d89606817f1d9c90a80be8c6b07941df863480030bb406180012d412286061939d240d227625e86fc9137408cac79252912b1ef48d14893a8de48acab54891977e1be2447c55b0b4d22367d296831ef121fe1ef8b0a859b0b34001423b9022593440940f78c6a03dc05485f10476585a43ec4410d711dee3bd910f2bb921de41185f50a6a1e5427080cf10ed21ee40d938e8e0310d4a7e81d48bbb1774a0d87010af921de27090ed09b521d6159823490e759643d8925a90e3054c1d5926a90df154c92e96eb0de6106c2bd486d8dc61b22433c7552405219628484b08947094c198957d094601e4173416f82de390a431c15701f52186030848e90bb585442e485f84860944016485d8fba41d450d485b836a259a42ac5532515214e874820f0c8d041642992c5020e041461f485395a629e40878a9680f702ec03d485181824fc2427cee502ce3c22425c635206206a2423c7b3069e53ba3f6cd770b7a35321c3c3870b510eb61d687ec9087312c59581fd184d1bb633286ed2df520fe10181f916a920b62ad861b285e1f548fa85a6903f079418c480787be2d82400c329224118ae3158cfb175207e457347ff95d22af40fe8a7680ef0bb40da80768f9f1bac3e747eb9aa2178a3e7c2532af91ea668283d718a91e7664a83db16ad1e6e3d787a90f6a38b21c8c7b30f5e1ed411890b921e21b0a1c1c7b30f5e1b0c1c88810835f0e0c2f440f781ee06ba3c9c793182e0f54592479387be0f445a847838f8a152c2fe87e111be16423bec7bd27151bce08d8121005911be335846e89f317bc27c44e781aa139a1d1c6f30745060e074818289471c84a9341018dce040211dc4a3047507860f091bc8c1b17b430646c98d92413a3bdc4f12769140639585008eef14f40bc476789d6465a3b2c72b2749088e40d82228e971af46ff47478bee577a3a2c66b2ded1d0e3328ff88e83030c7a4473f80625b6a38bc6f52b851c2e38c923a8e13017cb314397903a0e5a37cc5ef248d1b6638d91ae81a31f54653407981a201e236bc7190e9513be27795c885b3108c16c46c9a712573a35dc01b22b905ae0b58e668d7317c4b1046b58bea4372359c81b2b151ac630f952e84bf1be412f46af989e0a72356c0cd2105177e066808481f3177c07c46ab80964102354d1b72442057a32ec12702560134942462f8bea19343f984da8c5b21848528db323dd0a9e0f380eb054d02f62ef900280ef02f4844807686d74d241b5904e8c5718ac0fd820316dd18aea688aba8c5310d42dd879c8c4b048c92e440d881a3f4a30cd4af0fcd182618a87390edd181e30d85ef2862514c92346058ca24c0436787ff03a9180e083929487cb0f9428f443d8ca2197421e4601827a06922eac7210dd25c8a2e5c7bb2641172685993d48b5f18748e445a18dce12422ced0bd036e56aa2cdc491230a123a2cbc12108aa15fa2bad04b0531148619c894e8a3f0cf481c42098dde082228ec4430af5146e3eb910706960fec49b450fa5961f8a280c44f09ff1bbca3a44fd820e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d2c02e8f050b1e4fea04cc0990b1618fc9fd865b8b76018402e85a5119e17ec07e93188c7f162c04c85bb0c4e008c13480a90142018402f805d12de08544bd8f051e963cfc72e87c71f920dd434f896509ee075c45e93d1081d162e04c85bb00463e9c13481ef03fa26940c4897912f63f244ad88eb0b16173e07e96310b230f3c4be458b84d24c2c4c38984831301740c840998b763e9c13480ab015201749ea854712b623ac2b880fd0b1607bc0c4897912f658c478b84050131162e2dd93d512b623ac80c842f12c6245c030967b0c7113ee411820488f7184490743998fae4e0a1bdc5bf0b722862134c16501520284107805d0135099607e85c281330264030805f1f260dd42c58f768133017404c8f150b163e5204cc06100be01747c98f1a8047008c04c8ff5141d026613286ef13fe02645068269140a1b4c328837b0046017c11b8297073219ec21783130f860184244839b8a225b421ccc7c30132283436992d486f7026450686d32d45099604c8a0d04d22814369802301560284030805f04ca0a7411b8313066e094c4ff9459123a2514983877284d30264506802301560284030805f00ba1b9c362837f0e5e0a741898337001627fc3f78a0f04d254944ec42698daa1f1c287409981322814370805f00c21b14011829d0f02123a132c02300be0a6a102c72524b1026637a8098818f018402f8fba818301842dd848f0a7605a204cc0c10046017c14d829d06620264030805f111902664dd8a1d0da227fc12b8098818303044ec80c713ba2732063c02300ba017c1cd88092705030650e802300be031c36686d105360a744ff833104ae0302063c02312e2018402f805d00a6031c40686f5053a1e0410282691f463e7c7cc8f191cf2075c2c784f7018a438a102c05f1ef1031e01186f500be01747cb40239332031c0b48023141a39a450280a90142018402e86f5040a0ebc1d3848d141e25fc10a89d9085e1704b158fe712b64d2c47589ff24fe114c4f940c78046236c50640c1937602661ee89cc80eb1c842298398804701d40118205141e031c04c87d5130e18444fc816900c20dea04cc205141e031c4fa87c50fc6256c4b088eb1066099404c87d3140a03044ff80610dde238c3a1848b14121444073c7310ed902661028a0f018e27d43e287e312c220cc030805f04ca026450280c113fe1bbc4308f851f5e1444350876c818327d41328205141e031c3e287e312b223cc4ad8901004601d44b8806100be014c328934b215e10bc02184890a220eec23d81690c1e18fc29789f913e2152c218894f0b22274c2e7821f01ce39bc7a180c1255502661028a0f018e018402f93d30dce4dfc504848d013227fa132c205141e031c3e287e312c220cc4ad80230b6a16c42dc816913e625fc30783ab075e27e44ec89cd0a960cec4a7864f04ca282497c86530cb214444ff8a050dba2182132d3d3140a19444ff84530e8508163e68819256e0992011d20f0046283c3e682648047483c4fa807500c21f1406387e312b6256447588ad07661b9c3778a0513fe4d2c21784890a220eec3978731141211ec0b4881d0046203c3d6820488f727d43e285b5203d0ece030805d1f723ecc2c58f2a818f1b4c50287d3018d0dee9cc89f30b761f9c4ad896311d6245c481856e80eb17ec03a8a0f0f9a483c132c6f707660ec43f489c680eb01d450286e700ea28143e980c70bf6018402f86c526fe1b1c39789ff0c9e4f5c4fa87c51fc24e3428740c780c2017c36686d526fe27fa03ac5fb0f861b4c3f1895b12b223ac456865b0e5e1cc4504807502d2207487c880f13ea1eb410280238e5e207440787d713b220541f190f913ea018402e802312fe04f41bd80258d423c82011c81d101e1eac05580a9102a476491b87ad21f227d40568025004652744f880c713e653ac4ff93c724aa4a64b5684b0840b20742d885b913e625fc063c5f32852061c32340758bf601d42da89fa80eb196c3988a090e7213ec39787c30da61f8c4b1891712b623ac2fd806100ba23940b285a513ea17f42ff89f900ea09943d8925280eb1f8c4b1891712b623744b880a90142014c00c89f10b8a1454b6880c70626246443c820507aa021423d89e7116a124c03a89ba91cb17ec4bf920f13ea17f44fc88e50aaa494c4f885c503f62672472c9f50152189c050821512fe01744f9962b2529196e2fd89fb0bf6196c2da88fa8cb71a5c32d87c30da61f8c4b0883312b623ac2fd88e511f723ec0b448e58ec602ac05687610bf608bc2fe89f113f2494c2aa89f3203210bca5c90228cb717ec030805d0b4a27d447d81690b6a239221ec65b08792396030805d11c923ee030805d0b4a27d43e186d30fc62584419895b11d620743b685110912190c21785f313e616c480c48e7806e383a472cfb10b1e3ca2471c42f08a640644f948e18246266246fc6510d9e19ea46dc53b0dea218246cc2b90795235e2aa8fcc91ab1f143e389da919f01740c748cd8e1e1c5418596cc91970c243cd489d8e6222743b64859820e170a401c34f10e11f462018a168f93576c5ff85b117f1066e42c819a8f4b42e417045658e4e4f021c9c39302a6134c2b246ed8bb6141cb14463d8fba16a49df87b5027d17862f985828bb33f0c2c0413fa72a590a070c13f01c116b6379857e89cf152c66944d9903a) (ReplayFast.packedGroup 6 0x6400a80ad0fa61b1c9df864f27a64e04362872f08f6031c0128a3314ae12347e785b91b12256c7928f831f5a3ed4498813d2d921bfc84a9112804b008423d80ad00321f4c9c0806100ba017c36393bf0156031c06480250b9d032602e8fb91e5605c4744402588f602b400c80150fa64e04030805d00be1b1c9df80ab0042031c288864f27a61b1439783b31f9e16e436a895b12c23a0c7c18fad149624c441986fd004a1dc2063c98f1306262436a83b2818311ec011898f03f226d2010c5110156018402e805f003202b43e986c7277e4f4c9c086c50e5e0dfc23d80a103c22034b8a8021018212342178d89018d030646a8a57018228ba010c05f00ba01841bf97150d8e4efc9c0847b0192036c01089db0b9e19fa06dcf671eaa1b542c589de819301744c789e3146616e451440c780c2017402f8019002a02b43e986c7277e02ac1bf971508f6008c063898f13c628cc0ff85b9027a4e6c78e8f231ca63c841f484f1104d031e030805d00be1b1c9df837f2e2a23549c086c50e5e030451585cf2a750306011847b00ba00843f2896110661db43b886d5081626241fa89de8157018402e805f003200543e986c7277e1ec49e9938122ee1b141bf847b0132008c050899112e628d452c848d091e10bc6c480ab018e03040f0880d1c924e6cb8a83b513ca0d9409e8f0b1e3a3c8c7908f0704360fac1f484f103fe417a060d17708f6264405480a100ba3c940608a411d05031e8bb847b1322008c05480a10bf6030480e816881830184247847b015214bc40e960d0be6214a055c51100c201742db85b302d2289c29785f3142a02ac2f18a3f01b612542c385891e3d02ae2fd860f01b628fa010c47b0b72085a00cc0ad002a11ec4c5917714aa00642df85b90156288200cc02308f6262c00c81f91355006623d80a90142083c8bb8061091a294c23d898b00ba008400c8f671c921a845248453025102b600a847b004602a4050806100ba1bd49c491771316295424785910a2205a410a82030b8258ac31c8915249a257451093d501574ec4516402589e250ea00ac0ab22ee02ac0128015149e56740308099091e1444246842f0ca21a5c23d805f015a0a6412783b513ae0f449c389ee815b0c4c1988a5b0d424cb43b940ab802a1bdc0c440258dde0054011806100ba12342299177004a28d49df96fb13890096513847b1322026401185b3004a04f44f283a7146d0096030805f00ba3c34790869d1e4d005600a847b015600943778988804b02ac37787c3002a0304012869f138211ec05480a1015a083c50f85bf08f60174010801902523922056c6d3004611ec04c80a9014201749d88a2b0b7202b40b48215138e080cb1583a70c02277a056c7c30da61f8c4b08833015a17cc23d80a901422074107864c815b17cc3de86d30a221db43988a4b0e3e455a055c7c30046005406080250da61f8c4b0883312b623ac05680a100c2123424785111f820324055837b089a150c3b6872f018e43e42dc8a2a86f70184246842f091e287cb06852f08cd02ae00a87c30182009401186d30fc625844198061091e14447e080c900c2008c3e186d30fc62584419848f0a223f0405580a100be0dec19b829904ae18fa1bdc061091a114c34b80ad015601749e496fb0ec24efc1bd80c681931b4c23d805f131225dc9e48253131a0a641898780818300543e1847b00c203244ad87e30fca1b3424680c10b2205a42e0898908a62602064c8eb0776005421787c308f6018437a86271312123c2c884530a2205a44c085bb2032407c06489828c4f11ec01180a9014201842c88169042a1704101939b1ebe1a747b3459180c257ca233c5bf08f602a4050805d02d20854b15927e804b11ec05680a100c2263c52686ef091a123c2178453089e28942a185bf0fca256c475856f203228f4519860b241d0056011809900c21b44328891f12b6247400a802508ce57ac1d383bb13c612341498591079e27b22c8c47b0046008400c926f025249bc07e93b1146626d42c6c5b903f21802233c023123e256c48e86510da219ec21789d50777018410fc6f5091903262fd920e804b11ec030898f0dea492c24640158046026448f895b123a194436887df08f60184a2c867b046e010c21787e9076a0d5c313831306360c5c244851107761cbc39b8731002a1fbc4bb898d281a164200ac72f123e256432887c3004a2064033883910762324441823d25d2005410f80c90b1a119a40cc05f1d0e39ba012c06100be01740128f0c8fdf17040b485b9103a43e41bd89bd145e17cc38f92588c4f1f0c31347e981320e9c4cc47818f861cc428747438b6a172239cca5325ae2922350c6d50d9e295234fc3d90045196e2fe94508c7f0f5c4dc46278da601849a5967d2da1173e36686d5270228aa2c5c05f00ba3d0c1ba8f0683130624011447b81320ebc4cc43998b76430493f42698b6220d204cc02304d202641cc42178732008a04cc0230132085c1ed89a0842f238446740999fea008c04c818987b626da04ccfa704d2008c04c8189042e25e21ccc3db12e9085e0b4847b1306173c8244189813205a446780fd2092008c030805d07b6269430885a481333e9c1348099042e07bc0c4839912f1085e2dd86270152028410b82151e99085e04c86271f4e008c32d89c927061f0434f8061042e)) (q (ReplayFast.packedGroup 6 0x62c1d08b1111662534151821114e2080c7a3495587a22caa0e3c4770eba071a4a6c6cd039a11bc0a5802c8bb709f4abd446f84ea091414d41cd84aa07321c1c3d50f3904de3eb86cd12aa25343a2832d0eaa19ac2378fe5256604dc38885db0fe61fdc1c187b6929b3f1c369894c92ab062c4a9c79d07a251e24a6cd0107b62eba4a5c2fb2a91251e2ae88fc928b03ac09449438ee203224a0c4a5001d24ee0fd85c489fb16fc27e4939886a54ea448c42f10a914d641185350bea19323abc5f51fed14163ab93670a0a480a3e5c34b03ce0f1a13fc9050749078640d87490e32078411140f98e921c6413f8223228a1ebc3d580f9078d1e8630b87a08b9316d42e44141892a050215fc4670c1e22420f0c2bf03c106660cc87ca926f5b6440848b7916e05ea497d71b0169214e40e86b10c1e214a496c55311f90e8e1d1880e9257160400c85590aae096c124802c924b0aac16f491f814a3fca48dc81503be476248cc7d30eaa205a48ac0a70162083a310c6210169140e28184dc92230a8c398956b125e565226cc40109b11f363e683a31799243e13b9376921b1d8440b490b8d7a0a62446c37906d90e4e9a486171119005600a83928bb300542ec4909802a524a31ec0150c79134e00a84d2895b005425643a3802a0e8a09fc015027d16b600a85ac90df005443746ab802a1aaa11dc0150475217e00a885e9003005440046f3802a1bca42ec01510b9211e00a88468937005424d4903802a449a179c01505e5025600a8094875300541d44207802a081a17ac01505e90bee00a82fa91ff0054a0c48fd802a578204fc015013d23ee00a8dc691cb00549404097802a025a004c0150011238e00a8a1a837f00540df48e1802a58720dcc0150371236e00a92488db7005436d48d5802a55ba467c0151a85232600a968091830054b4c48b5802a4902104c0150411223600a922690f70054b0b4525802a149243cc0152c2521c600a961490c3005487e484b802a576241cc0152abd20de00a9564906b005499a4827802a4cfa40cc01525c1203600a92b48fdf005497147e9802a44223cbc01524351e0600a8fe8816b005405a4773802a3f42016c01500591dc600a8fc28e731c9436447078f7e08b2148c2910f21161e11b85868a5b0fec8dd4179802a1f5406886112376575c1ff852d02f202d237ec72f297d1bde39591148ddb19c4ad246a181020b9234fc345075e4a4232bc34b07f621c22e4c5fd0b91121615a84848cab07940d48563109518fe30796ad2c1e179a233c7490c1e085c23391450f5a1f5c385929b2d5918ee1c595088b9f1b542e74629886a18a43cb8799264619ea31bd535290513363d787b3068e088c814870a87e30b048788309102106ee3a48723103618dc266878a836f17f40dd930b207e23a40db95cc837706ec1f892d88b1720ccb84876e857f0c2415f858b2d9507868d681e10e1518de00a87190e92206c3c581d91c361c3c8ce87ab0445189e00a87d726c6467440746018e5e43e22e7d5351181164619687450b5611ba2c5c7ad2c521bb48d845898fa61d54aaa88668b0f0ebc80344f181fa49ba275c25724dd11ee00a84ad2d1200b2233c5ed0c1e1ec43d585e30e0e085a1fac3fb2a850eee3db83b3802a45421bdc0150c1e0e8c10b43658232085218bc7551485085e30792a4842b0054af740f981f21c3a0f0c6712d21076638c887a8313183c40e864682e3048c93b41698e3e1ff209dc61b0b4d04de33587550e22036e3f993468193111c21f40bf8b1e02fa063c8232a1d03062dc8600815b097417340ab8b6a408200cc01906d902a609c81d9106d017e02f836c81431ef404cc5f322ad01862d9901880bf1ed4a14405d8bde49d2029c7312b2900963b0880e80470c54010c6d30f0100663da8580802b008c04c8015015a006401286cd08f61bdc14986e713162954010851100a628b43e28fcf0b725b444ad896112c60c5c18a831b120220cc48b89c30eda017405080a880bb018402e805f1d02163c729405f80c2017c02e80ab1f023c847b6813d007d02ae02f805d28aa163c78640a980c2017c7418f8328aa3eb2050c51108f6262c01180a100ba17ec0f08e49279602a40b4860f0a5e18ec51d8a130e3e4c3452840a9840618da029c47b1316008c050805d241e17ec0f093b10c2228840b48143040618ccb15924c804b1b9c5294021802a006437786cd00421b9c0308a2d091210bc907847b131602a4050806100ba1f549d886110b52288410a81430a8a58ac9ec4021804200640308489085e1b9c00c86cd0f8a1f8c4b0883312b62474056801508f6018402f805d131626b452487390b7219ec916876d0cae195406580251d0239bc72984eb02764eda012c06100ba014c01a8dad255620e409b88c9129a3c82010c0210d3e1cbc00c802301320a5400a8293148a270c528940d13d5008600c87c5002a1b340308489085e54ec3738a488033018424780ab00c2017402f8019015a1f4c36393bf0c9e4f4c9c086c50e5e144401080250182031c5178a2b0b9e12343b6842f128a24749a040c788f601843e280c7131a262424686d52a9d031e28880611f9e256c4b088eb126220cc3b686d514960dec24686fd089a13e450884951471030623d80a90142263c51980c10b72083c7b24025804202ac030805d00be) (q (ReplayFast.packedGroup 6 0x155c80d46698d9a1a4434a87b10cce19a43fd86f30b0113fe39484fe93a70eac366872704de08240a5963a92a3193c4a849738d9a1ecc1a788350d2123966b78d390b822b42466c7dd0f761b34332871b287e1b644b996fb2a96107e4e888e511f6107c1a588cc89ab1b3426a49d184b2091c01649cd8686048caf440ad8e5202b24e4c6910d2a1ec4b7f49c78d9a270e34881e3134b199c33486ba933b0294059854285e71aec179498f87560a7a4b9c7bb0cca49b24b4c2572385257e5f483e116cd1a36366883511b61a324a6cca10b6a328a47ec5bb07b623da047c08f19c616c466a48f7a9ca2e12474d6bf03f207f4572454186560b8a29cce771dee05cc7a645278a72149c05a4101814e02c410940838d9a040447e80830fae23dc2a0853b0b35233e3eb84c7204e25a243bd02f01d919563eb84030c2e204a099c9730e4604cc43b45418106040436687d1119e18442a0463d938218f2286c95f15ae34a2215c42b1a5616e4566442b8b7e16c456c410b8a76208c2478491230a142c286810a82671cbc9a74083810604040998b6b07ae263c595413387b6040404183df131e309a041c8fd0da2020c5d388fd07b633e2041c10111d21b443eb88fd026625344d2899d0caa270c53996bf172a3f3c4b189172b562e7c1eb89c7074e0d0c0c58083139210aa32ac5c10b6a2b62215c7bd0fae17bc4c2842b23ea19541cf49c98f7a206c3668531099e1c8c2fb9143089a51a427287512b5e0174854890291d31c64474499d929a084409986d111fa040436687d101a2466448181d90c0e12d44e18a732d7e2dec5cf8bb70b8226724e1c3db134b1b4408088fd1385267624a8f60929b04cc36888fd129a26744e388fd0da204cc4a683d7133b26745b641338da2040447e8133028608444e183d7138e0e9c4e496bf134927260fe8f4c938f0f6c59649c5a05e49b24e1cb6d07be30a44c7c3a70316053e041838c82671f5c080881b0d9a0eac8008133131e0fec0a7966b044626043a8898d2a8d23a63eb881b0d9a1d2411189890f1507361ed8b88826704040e683ab11fa1b4440d8cd916da16ec67387c5026630a40c5808307aa325a099c5470fae0f440878c97252a0d2c1fd94ed11d20e7c2fd8132839b1b341d5900110361f4406896a7042626044818c570922263414f9161039a44e24e0c3db07b22c424dec3db14e126ee1ea8b6a93730f6c9b949b799ee0f6c5d249b587b62e4a4d5c3db170d269e57185bb159526961088b2d074e3d324d0c3db172926761ef8c2893330f845f7499199f216d4673494d824625342219368931f1b4447e83db079e2d624c6c6cd0e4a1fa43ca4507948e141c2f4c5550bde06be0d780eb0bd1262e3b887b69313100c2008980930f0f6c5a849858f7a15543db49838f7a1dc447049818a5614fc05a497f885e40624bed5e31a6525ee15882e0871b0e341ed83e107aa2f6a4bcc04505cd179e1fb83f9016915862b085630966479c2f3438bac6650da0aec3430716057407483688d77049435d49778bee25d42be857b088e1bca4bac5f70aae1dc4379845b0b0525ce411872320a122e6b70857c8a83208ca138541117243a24b8c7fb0fea1e3247ec8fd020125be4b78a8b0b7230d24b7c5b10b7e2a323a7c74f08ee1b124b5d1bf032123f613e86cd0e9a4d24827840308021b14285871701691dde1ed8b248c7b2dac1f08bec88df11dc05a413782a60eac8dd861121f256ccb5387770011040608081370daa1b4447e8d0a839b0e9c3668153039a253423784710c7923f636a86d107ae31640c583d918150e56221802c83930f5c61e41c78daa526c36a94ba829b0f7c5b84101872a1b342ed87b104fa11e41bf81c90202591c0e3875f029a23f405a848f091a035c4b544d9872e13643d04395826e1b4436a8395177225bc62c818b07c2302a4b7c1370daa1b441eb8d0a88db0f6c67e4395872a04dc36a83df2932062c5f94395872a04dc36a827d0fb62dc41eb8b3106860e9c82183a101d211b22e3c5c71ab216e457445c78b8216d456e4395826e1b543ed827d075622cca5a86cd0536212c598885f07ba2c5a09bc1370b8d0a8e1068008826f1b4c09b839d0da62ebc09bc2a3026e1b3423c91bb0c2243342d283952ac525ae0278298929b1b341d5846f039a25344b5802c92db0eac36688b3053623ec0168425091925ae08c9332925f0f6c68246bb823a00b2151c2a30b8f34141ed8bb285471b4c1518baf07be314c0c586ba873b0f6c68042a3925e1b3409b87db04fa0e5c15183df29a60d0c1d3839d074211b4b1980e90b8e0a6c16e87ef194925a640e834b07f653b41d286172c6605741e6802726e90a8e5b583d716560e9c0c582a3071924be09b84d9103a25a23d0c81d0f421dcc497437b8bda0dea4b4c7db0d9a09f4a5a83ab1166171c14d885f066e3fc4425853d0326124432685792855257e2dc85b1159525761c18b6a92af0f5ca3c48b3869e59021d1c81d07451ea632386170ee504de09b8bb30f52062c1f08c088f531ea409bc1370da622cc5d79463074e2556a8f8b6a916704dc3698383074e062c15186bb87c2301a1c1c3db07be309a151d00704aa062c3df834b0d9a1f6c13e83a10d76085447f84252ac504de09b838317662d5c5d28bb10da62ebca5a87db04fa2dac4aa8343074e) (ReplayFast.packedGroup 6 0xffc50b4689801a1f1c3e18b4307be304a1d4c7c307511a1ea298d89091919a6104954b0bbe0e3231accd90b7e2ae2313c36b08a6271c8b6436b86d61754368863c8bbf0d4c12b901301d649ba2eac5d516260f645b645d587b626622e8cc6d07b62d0a2d7cc850b7631e22cdcad5134d16062ad92890bc647d4a2985a48acb18d40f2813106d1150622a844310f512b63ec84790aa610ec92e44a387b21f2224bc7b5069257ea20fc7d908f244da1b5d16d001a1b341b5838d2692413c0f6874d0e2e1b343e995d7130202d43c782890e9d0dae9a4904f03da1d3438b87d306d60d14aeb90072c6202d480a85af00090dae9a4904f03da0dac2028303053910563ec84792b0e404cb17849728ae1692201c345200e48c41e24401868e22321e9c90b091506763ec819c87531f143e38c7e874b206c1cfc725094500562f680148713150417040158f560052171c0cd05c50dde2f4927686bf1cac44a42838c1e18d4a16426f8f7a24b2123c7e512b622ac1eb835f18d507ae2a985f701921bcc92e4149834205220c6c04d0251056612b856482ab04ac001414b86ba528209bc13707a60f541e88afe826f04dc5e183df160504de1f083dd163904b6366873881f71efc127869f075e04bc1c8836681af212c9374083875e1efc1a290072c62091412a811911fe252a006c6cd01061eec3eb800d01ae199438d86d92c7a117c43887b72a961dc206bc00d0106114c27f8083026e003407d8453138e035c1238259025a177c041800d01ae091c12c812d0ee2275c09b80fb08a61f5c0a587b311b6591407481550b0201743fa89372aa6204a0a5c083001a035c1238259025a1dc422989c7026e03ec3eb87bb0f6e0d2c256412d8cc652d44c140d78106003422989c7026e035c07d86cd2b021a4434a87b10ff616042ef86950fe656043eb8689102603a46df40fb88a61f5c36687210db6206c3a9826f075255f4b1e8e0d091626244c0964503d6204a06bc00d026e1f5c04187bb0d9a114c4ea866904fa556412c824712d900363eb80830f761b3400686650e3650fc36c96fb2a96096406b8029069e1edc26980f52c8a0fec81493c723261d6422784b081af1c6c33287bb083d0036041896901060034129916c80f3245432240158f62183c3f58216801b005400683fb01061ca41c6401581ae020c3668695001a0fec20085d1071a0e24197812c801b03ec31387d7010600343f98729126e204418584c70719003609b80150fae020c366954b0d1e1a543d9800d01ae01e41d29633220e0e3414c8329065e4dd4096d08305c901e631380fb01061b3434a954b026e09e41448457025a0b9c03c8085014e166a096c627057a277c0ac40d781061b341c7400d81061b3434a868f2a9603ec09b80150c4e58ec006963304f24dd41c7829f01ae420c1bb40d7814e035c2cd40fb81061b34390826f0ea203ec2018903071103ee041872104de1d4436684150f661ec43a9881b025a08240a580fb02aa4d3448185d481f71c84104881b0fae204c1d280fb0512079c2ea88b482970054095412d90361f5c409826f0d9a04b4b1d81eb11690056141834f0fae0eac0a5839f07f6020c313801504b2091c0c6825309590a0e04186270756005412c8247031a094c36682090fe60a0c2efc3fb095b21140ac42838fae24dc4088279060a0a720c6c7d70d9a1c8440d83a90d1a052c459839f0506262493d401581061b341c787d7026e1e8400a87b10c4e263c1d5829b04f209d43338847029658ec3dd83fb1c5a12b4343838d0fa2063415482e4831b006c0c685df05c912b627f84ac908f1b3410488350e5212b619b80a701ae477200ac6cd07560a6c13a897304f2263c3dd96fb0d221edc22b8015084212b47fe8ff103191f46197829e8f431c8413787510ea60eac3eb86cd082a04b43d980b508063672313c08312d2020c2ccc00b22d913563ac84b0888b03b409444178f4218541d1426f90361b343c586270f1904de0418969026e1f4426a949b0da652aa0acc9db17a104de04186cd026e154c22992691392406c02588db01d6441c27f8844826f04dc1fd8f5c826f020c26a87d1119a05641378457088a21c43eb84172c8a04da20bc7d70f76055c10488db0fe653742cc8812826f020c26a87d1119a05641378457088a21c43eb89e1074a1fcc1048137102e1d2ca584137810613543e888cd02b209bc22b844511c621c43eb83a5051209d413c89e10fe610bc1ab81370e4e17ec30d841705c24dd40ca83d707be30ac4768b66882f409c4ef426f810613fc3e884d5082e09ba393c1430da623922cfd2fb09210e2614f8389053109be46687d70d9a09bc0ab82090fe61c9c40989370b3e2674243426f919a1f5c366868904b2091cb2287b3108e21c413787f308e2204ca44861b2b351a2634886950f661fcc4f041378f761b341d581531aca0644ad9813708ae111447187ef131e2204109c68924d904de0a995b30756064409b86cd092203542a189d30806084a0acc81d237643e432a84010ee605643b047d18106206c3e880d10ea60cd605a83350ba9135626a808293c31f5c1d28279126d1d4e20087532cd5277e263884493bb186c8fb49db8da62f3a4ebc4530be6275a4e3c257138d275e36689c913ae15ea4ecc7710af5275e2ab855913a12756229916f0cce)))) (q (q (ReplayFast.packedGroup 6 0x400692168d1f00c4313c00d0daa2d041ed8c6a806300c4313868e8d5f16ec3f2895b11d611e4ac4848d0a2210bc80f85fb2802501a347c07b000218b67e3869f127d189e03d80310daa180e2e3869f0c79171e316879c806300c42e386030da200045dc83db1a15180e00085c7006224bc18545c78062000418586d30daa0e72018c03100f50dfe239837e8a2754143db436b99ca170c66b40318002171c3e3862700620dac49f8fc708da093c93780fd0fca256c475851307b60d5494a8b988a27337494a8cea86d71f1c36a8513136e118c3f2895b12b223ac4798603170e29c41b58b928c071b541ed8cd719ca180c55b462784221f1c2c284790a2624fc7e388e508da093c93780fd0fca256c4b188eb10d6245c3478a7716e22e345d982030c4e0e62347c3db19ba2af4682927f03f6189e21c8679086618e40c083071e6d144e3e386d50c5a26dc2cd87e512b6258c4b288eb10d6245c45e8627170e29c44d48b6b16ae080c4e08639049e144c3b5926f081e03f41f483eb0302239c93f46278daa1b341ed8cd7156e51fc0838639288e49fa2e3c001001a1b34313868f0bee11342e386af0f8e1b544db87e512c621ac36d8a7116d62e4c09e82030d92270236dc7c70daa1f944b1886b07b60f8455b8ce528fe2fb409e86c982f603f4495468f80021b3400686270b8e1f1c3f28963122e1abc36a868f0d672de41ed8cc68d5f1efc49f8fc7049e0d14348d339002223fc05c85d888db11b45d5468f8daa26dc2e294d528fd18b61e789ba8b8f171c36a854c8c4f11e43ec8553092e10ec1b6824f082a0e32256c5f309591536af28d5485f322b409e90390702086c17c826d111620a432f854d105d0d9621d836505f517663e987b6849b093420045998fa6366229fc8c1004e0852295c123262d14a612b84f3075e0d9a279c7b3068e0d2441a959880f3184412381c700f1132622989c6898323fc4c2440b9a0a1b4468543c382be5aa42ac942886ef4a1494385550c1a0ddc22184b2870700a4259436b827a3af21b2c04d26350d561ed8b8c8323064405d8e0a86570ebc1b29630837b06f4264430b86161b4cb764259856208d205cc0b90ee1073e12c81ce864722c469785bf15b90c863e9837a80f70c8436981490b3201ea190c00129360004a5d430b97721b445d942ef81fa01720e3c529038e091a14ecb870b862e4a13dc7ad0745091e8dd923f21f1071e29e84792376184487c91550b4907161ed8b40836b0f6c5a341a388a613fa0c9d16f0aae4a2a03dc00100f50526a5583df29f103764d08ce68177064c074819081730ac4487407b838e172a01ecc4307ae3392018cfcb0daa1a3a00bc4550886093c43c40018346000406e800d0d9a17e2000c6cd03461c941988627002e068c366800d0e4a037419885310bb204b412882430ee214fc195877f0a560e249d78fbf21e20c2c4df835504f60dac14e80170346217c22183ff038a0edc06e800d1f7e090c128823706620b0c3b187df076a05940a480fd03064564000824705de00f403d8031017213cc9f88f0280f70be47318e611c9a396c8ff8375064100f617780bb036a00f445393f11e1e1304788403d85f239d47398e4f007a13041ba807b064318b442442ef85de3ab475b8e3d25d64fc2177c1b51d5e214471f4247848e0e0c17792eb06420c8c4528e59107a46aa1c1cf731cd601dc7b8432388160c8a123ceb51d8206d620592eb064500060e280dd001a3efc0d1833105861d8c0da80011d8a091c1c180bb078600c445384f31f1e13047c644f385da5a821e1c0591cf639fc73e8e71007a13cc26082ed11110e0e7668ec71c820bb445042479efa3b0c7bf80771cd9000606e800d1f7e068c16183c300021a420dace5f1d763d4c7a880778982229a000c00d01ba0ea436681a3033e0e9419882c30ec600043688843048e0e0c9b940018d5e01dc0008967036a3cca03bce7b1cae39c401e80768d5f3b1c0008e408d233d047618f3110b639b22ecc6cd03460cc4392881b0f1905263b8857f088620e40a4802c8a3b1dc428e8127005a110c2ec451d8afa147437946898e4a0cc4127842683d307a4409468186621c9400582530259189e40d87948ac7306461443cd87a24a3a096c2991f7e0b8206ec12d0345005e0d180170146029c29f881b1319005e0d186cd002e1c9435940178d9a00340d18725074a1b2440d80390bf20cc43c68355033e0f3400b82430ac61a348788388802f0cc414c8fbf002e037416f45f9866217e409743cd8d9a068c1d287250d92206c01c86890fca256c498891d06621e343978219001a0f341c4828105420a6411b8c2b100e530434086ff070619645d745f99f7e093c14c45cb870625522b1c08f0d1e23f4368846b87ae30ea213c7a505310f3600e82432cc90dae1ff81a18052006c46a8837055a068405a435590361c9436687e9116a1e3212dc25b023e49ba0d1c627034509ee13d82dd8faa0b721a9c3b50d5d0b7605a91bf2c95082630f86f883471b341b587210d66068c8b289030412206c29d90c72a960af416e838c866b109c66d42dd86a60ffc0d083cc83471b3440d836b0e421acc16e8209043200a425985cb0bf20cd42b1861f034617aa13dc81b2df222d413d42dd8e4214c41c7844f08d6458416e866706a91a3ea88897c8d1b) (q (ReplayFast.packedGroup 6 0x936126807b02ba00041bf854f0d921e342d1813d0c7a1b7c3a6478d94ca1d2e1f08a7a8d932cdc1f08bd48b4701ec126868f000205741bf955b0fc2256c48e9311046e4ce4937812511fe03f41c2854f12b223cc1a2902b018207ec5b387d313090e161c28b688a9f2f9c1f08b6486ff0d141ec83db16022c3c52e8b0b0f8e080ca6785c90bf62c343e985ef0f4101ee03d888106fd134632984d086ff1a5c126800b049e062c03d82ef000221e43f0895b0b8e215c64682110efe141c3f586e706fe0db481a80fd0a8e168c25a42ef800221e43f0895911e6256c498891d0b8e215c9a09311245e194c2178043017212d42ef86910d8640ac2a782ef0f191b0e62f83d5166d1a4653283d5153d153e3f0896310d625644ad813d018205f40fd80550a9e2d2a2efcb6907aa324a25acf9d191d02e61ed83cf16aa2cd45a88a63205620fc0bb82ef018101ee127824d0fbe0d1493784b501c2004499c86e7017223fc457825900f517660008d3718f6177c56745258a8a176225ac001049e1f9c4ad88eb24de03f40c5824d042212d42d185250b862d8c66a8c65155e07ec060452584222ac45b28ce303f614922d1c8eb07b6168c2e18b85167629a42efc2030181168e1ed8a6b1722080c292c6e71ecd12d612783450f7e1a42126c4b5049a0e32268c5472cf240d2126c4b5049a134437385250b4618f2292c15d096a093426883a12ab61a3c2f980012a761f8c217895b0af6247449887ad0dce1b0a1d0c3d907b629742dc8b0a849b09340ac84b5074218f20acc6df02b10e8625a87bf049a08b434783a102ba0d1400084c92ab608e47ef842f046e49bc20087d3103a0c94aab90130a4a03ac0d582170c921b9c3648ff10e960a62264c3d907b62c2c5808b091f92151cadf43a1899209360ae84b5115606360ae80010d1e0e8431e86df0cc6095c126959924de177c0c643a191420e84aad863711632f941f08b62874319dc1ec83db1616507ca8a8b0882bb0d143ed827d074e51241d083f902b922ae25a88ab0c7a1b7c2d148ab896a1a3c00088ab2ab61f8411c895b085e247449886e725161eb436148ab896a00041ec83db16022974585813d0dce1d32450c88d16c20f845f1488d87b20f6c583468f8d1e2fc41f08b6e8d1f0f641ed8b14896b1efc34788810dee12d2444d601079e22242d885bf1545222655085b91941220642d888107aa3e742dc8a6491032a7c2dc8c8e90b70f6c1e78a630b722d4225ac18b0d1e002c25a85c710b621e63e287c72ab60f3c630485b80021dfe35f8637191912d634783970fa6062c000877f096a215c35f86e71f6e12540bb81628d7f1afc64583d516c1215e4288c9907aa2dba428c3db079e2d6a35fc3db079e2d32347c24f0f7e49bc1a2868f103a1f4caab8397064a02d441a86e70d7d21265ba83db1985211e0008b7d0c6e2e2a115c7250455211666683db16fd210e5de83db1a1d20de37384730882123207dc6e301f520d6395807f28c9207e00f879d81020134a6b439b8e56020402682e709ca0c4c1cd46bf8fa6002c40e8397064a555c3b980b5065e0a6435f8129009a124235fc0ef227e1afa283c72b049e4ca494883472336020484e43918f6a0d843ce41318bd212cc05881310a0d0dfe1bf83908d7f1afc24542838f6a0a0cb5646a188421186026846087231cac3df83910d4221ea3f5c24f21720a248a747d18fa61f423ecc7d908f2154cafd47e9839e4a2a264c6e709911f4647f898a8f9319b4ad247a586861f6c1d3827d07421efc0ab92a310951e86031898524fa23fa3cec7470ed51e363e38ce119222acc4fb854f867a0f9c2a782f88eff20742aa860f2d5a207ca16476b868e1aec0e8887a8ebf3cd47808f6710ae3a123a7c64d01c11d361a28fa11e4e5aac94e95d28db70ffc1fe80b488070d1437383af065600ac014801f0cda11cc1a29007202a1efc3e984d30d8206ac3af83ff080510563738414864b0ffc762832489cf139c66846c98a5e1b9c245453f875e21ec29f407b8d76110c03d46c3868a1efc9888653046e49bc99c812511fe1edc3b88277046a571c36144c98a5e113424841cf88aa110c35d8771285101ee08e8125250a1aec3b888ff08e610b44df84868003000403d40318e52455a000c6db0062095c36684f306da03f429484c900021b2449f81cf0f8e13fc217871b0e7201e419194a08e731c6c23688e5208e49fa38dcb8d07b6337236dc6d30062095c36684f306da03f41c785290992000400681cf0baa13fc21785d10f8e1b6c03c80dd08564f544ad88eb2032073466c471787b629ca36dc6d30e4e1f944ad896311d6245c2bb8d35159a346449d8b88839f095c200800b039e0e342ef8128853b32f43688cb880630a74000803108160f6c185462dab3e4c22313caf11a0a35046b08fcf07b20f3c4ad8c09197223ac12784f1261100c6006803100020a7464186cd00f63f1c49f862d049e1a3c200926f01fa0d9419187e512b623ac31383db157a337442c8cea8c4f2e345cc930914ed0e761e184c4853b189c36986d500020a741ce830a853b1f1c03d8031001a1b3431e824f0b8e1a7c93780fd0d1e10041b2850d0fca256c475829d07b60daa1b2c4790fb20d92347c24f24de0d142f98011267202e42bd88ff08861aec12cc27704b100c6018868f0d93) (ReplayFast.packedGroup 6 0x7d453241f18fc2256c48e9341085e4c440218931245e2584494859505f219644b1886b251617841e1854501fa0f9c16c841503e21d2a20aca6516e204f420a40b98326019c00c841f00020e7405c863c882b1bd479340b987521f844b089290b2a0be44b1886b12b223cc4ad8931123a4c449a0922f046e010c2178415082602e48b644158fc2256c48e9341085e4c440218931245e2584494859505f2258c43585e101fa1a44209c3db07b229721cec3db07b22c2a0c9c68f00cf006420f83a900021f844b1886b12b223cc4b0892912b624c448e80670cb20be40c9841526224d049178413008610bc3a38595073a31443b5c1f507be07c461280fd20560174611439d8fbe0ed41ce876b15111d1e610873d87be2d9220ac001083e006403381930b95104e3ef8001083e00640338193076a0f5c1008413042210547a64413873a0f6c52f420187ae1dda0c9c3a90fc2258c435824f2672057c0c9841304022adc09e873d049e0d5c115805f1e16341407e804700425bcc0be4201849e0ea43f0895b126224749889341245e10bc021874703ee29941ea82d90dc62af20fbc7e112c224a42ca82f912c621ac4ac88f303ea07c407e926f06da017419c912307aa152c64841f1827a03040be81f103ee43920fac13d16d240ac5b3805d01fa03040be820103ea43923a3c91d268210bc32c83a904564a2c2f085450f6a04941f3929105b21f0464d441396ca33941ea82d90dc633aa0ffc3e705b1064e12783a90fc2258449482f90326165420989bd2672057c3f0896310d604f40ff873d8422132478341ff827a017c78580fd018205f40fc81f303fe00d44d490e488270ea43f089611252165412782f912c621ac4ac88f31066256c498891d26224d04917842f0086104c05c83db049e19643718a77008e008444e82a106261c5e8a78a668dc71bd42fc40b98d2203f493780b88d2304f4060817d03e607fc87245958cb21cec23286a288271f844ad891d26224d04021842f126248bc94585e10a8a1ed407e812522464a441a0833f0f8201541264193849e0ea43f0895b032626d41ed87e112b624749889341008624c4917896112520be44b1891710d629ac5c896b7079e2d4493780fd02f6060409c86391c62533a17cc6590e7a27a20c9c24f123a017c4da8125268210bc94587b525221f0407d4067a982093c99c86e302be03fc0c98b6f157657e403382110c563c1a033c24f2672057c1618019083e0ea400087e112c621ac1ce805f1e163c9c07e8295051a4d2c060817d1e263c3402181f700ce0bb48704193849e03fc3718019032618ac1e783db05df000453a869116b5064e127841f00be04949a5842f25161ed494887c110a103fe5cb83db19d1006620f81490032175202ac7e112c621ac4ac88f3027a03042ca817d03fe104c02a40198586107c1d480010fc2256c48e89590f4e26b44b1886b06ae093c99c815f01ba00645b68ab9140634049889341085e010c07f80c1032607ec1ce8cf881ff03f407f836d06720be20c9c13d018205f40fd81f700ce33e40c9883b051a220c9748f0c8033000420f83a90fc2256c48e8959115a1e9c06e824f11e61c5c9a0842f0e8e006480392910f6a4a2c17747478bde17cc1ed87468e2f2ebc57687a103f21a4200cc24f123a0ea43299341085e006407e81250f9623a406087168f974a2c2a287c107ce2a9c2c68b588f834a2c1278193051a1dc415893768f4f2edc1ed8d088f4b0f5c54947a195da35741f28cb48497496c4d2824a8f33057c0b08027015e0af23c1c70711411dae92785450afe5aa41ef83d71e2e2d9409e8a648e9b39241264747974e2e54539902b173d1a5699c82f500e61ecc00842f38e5258f49cf869508be0bca264c4c929b251fc67b46e380022ec45778d031abe0f3c0fc8cb70d2313c406046898f6a1daa294c6ef0a5113ce37784f286570d14195439f8dd60e7a1fcc3f90f95176e37385da8c5316ec31446558b6a1e0a141c7af0505067636e819c833f1bd40cf46138c261e9a2d1c81d0ca90ef61de88ca8a37155c3a3405b80b6438a139c2730e21015602a92aa88d317c423441b38e3e06ca215c42b1acd141e3ef83b500023e82264cb6b14e2080c5d2441f8106000437387df076a3e8220ccb3f0406298220ac403163e2a240fd8c2488070f6ca388b28874323dc2dd85b5170509c6026919a812f5aa4b2a815e81070e840418097071a0e840418403012f0ebc127869f25225a9464687b50b621b9c13880fb08f2562420f8097083103ee7ce89870969020e07d838d01f60e841d787bf00020d14041903b0656401cb18923d0056007c336823701fa1a3c31e93111fbe248c3cc87c10f8a1f1c47884d30ae2146c63b40fb87420ebc005824f0d3e03ec99496a5191a171c7e3811f0b9e1afc41b853e8743056403d838d068a10543d291c282bb1b7cac0415982b209341d08c8d0b7e05747e386e30d110e860c5824f00f64ce43ec43658b7e093634883db079e298a0aec159191a215c00585c700f600042e786bf0e56141c3f587e712c2162c39795ca82b3093c937807b02b2062c200815c831b0f6c534415d8dce0d920acc34500224ce4137407b80f60e3403d8001068a0574347837f049a06340ac863d0992556c2a787e112b6256426888b086ff0e842a785b90f19))) (q (ReplayFast.packedGroup 6 0x3e147c8821b05da09ac4458883047e08f421c8238826703d4029801901bb0f6c59d406b80a603d403583d7182101ae02980f500d60374543949714c1037624e83d7163501ae07a805300320f5c607405586020a02029c0f500aa014c1ed8a6a80a7015407a8fc912c220cc4ad8931123a0064000806b00f604cc0be8053073a3f244ad88eb09fe13cc21795ad24e5014e03d83571f922584419892912b61f1c000818d039203741ed8b9900a62c2a0e4c72b07b62e645ca8b93036b1cc42c5418d800226d44988fdf0ca608e4a9a84391a3e346c02980470e624cdc10e86a32bba05fe11e888711a105f66978d2b0cb2014c023802117ee0a84189824f229e044c68a8729113a4d04694413380d61bd409981f70e4219a2099c01901ea01540be8fc912b600040bf89b50dea24c432983db031a067c099418d972208441018f6682ff0f6c5c9953516ed05f61ed8b8280d7015410080f480b31bbc7d0405581ea3f244b0883312b624c4475891d00320004035807b00aa016404b81610dde095c80c85c3085e03f40f141619f922584419895b0f8e00041ed8a7714e629c4029804700423f7ca9a8a5d05420c4c11b87168153095c279826506d9025e5668ad10cb2014c023802114fa0a84189824f229e044c5608729113a4d0456540599f92256c47580010dea06340bf8fc912b625643e384d113790156035807b01ea3f244ac88f3115a00041f2813d02c2151c24e8ebd012e01644d68bb916b202a41a0833f036a01545d780fd09d5016604b81610a8e01ac7e4895b11d6000489180590672095c31640558a8e04f47e4896310d6256c47587c70ae605f401b805481531f1c09e8fc912b223cc2c984f7115a2584419895b2072253c1c080a907d2197c33096d32d7a0c6c3b7405981ea006400080590c4e06d63e381ff1f9105fe4bf82c682c303d4035807b0032000404b835500b2073204bc13d00d60d5c00086f5012e3c9c0b0929d2d5607743af40f387b60f645844097812e3c62035c0f50fbe0ed40bf8547036a072420f8fc912c224a400081f300d61bbc0798f190f4a1f1c32c873122460dcc352406b87b6087c549806b15d9087e32c924f14bd07ce57b8a950676448a0e4c7df076a087a0bfc41f01ea006400081b502fe0f5c545417f839211ac02cc13d1f92256445683e512c621ac4b0883312521f1c32c82f90b2a014c02387310042039c352831b00b2099c9fe90bb03e62264060817f107a00cc6d642c78e423fba07ac00101ea319c00c8c651532556c3f0895b11d6216459b41ff92b213444ad41b58dea141a07ac41f2ab600043f08961106624a44ad8931036a03d46738ceb0cb20be40238731266e008407386a32bba032c46888a9058e0c7207ac31f036a556c00087e112b623ac00c80f504ae0fb466c81ff15710fb63778257071e556c3f089611066256c49888eb0cb20fb45578abd155a227480c43ed8dde095c33b83572ab61f844b088331252256c47583ed082a3dba1f6c25719ba07fe279862c81eb00043f0895b11d603d466c8ab910b22db207ac0010fc22584419892912b619640ff80f5008e1cc401080e70d4a032c13383ed19ae151c1f384c5858e225a1f6c7e112c224a432c87310d4a016441980e70042032c023859512b222b47ef82d920ae0fb428f40f580021f844ad88eb19ba21645b840f382be058494e95092d8a03cc013802901ea02bc0588db91d721d8479744158cb20be402387310042039c10e82c501960c74451823e874b00044ac895b19ba134468241ff8cb200045578abd156e151c0ff431f836a00043ef83b51f421bbc18f8ce719ca308467583d105b10c7e3ef83b50032087c5578a89157a151c19d93c31571087e26281612d52077429c41b58dea556c00087e112b623ac00c87df1f420ed40da87211fde10bc0fb821f1e4e153c09e9019155d087e12b8ec90f665aac1b641f78dea0e920dac7df0dea000400c8fa1076a556c3f0895b11d624740e281b5085e4d0455b8ce500c2335a0e2c95912b6336468084d119cd06d63ef80010dea3eac7d083b52ab61f844b0892905f206d42a780010dea1f7c7d083b51f56556c3f0896112520be40da86590032087c23193710d4e1a8c7db86fb1f161e64793813d06e62abc2a39122836b0d5c3b182c3049e0cc40978f6f1f223efc021831f1f0a2294133888480cf1bacabe401980ce00640fb965103ee00640e2841503ee006420f8001036a1064000841f07521f844ad891d268210bc94585e1024a1ed400c92910f8217261ed83cf166906d62e881b508330f6c1ec8b00836b0ea43f0895b123a4d04988804312c6245c498856707b6106459e8b3f0c72172446386e3266e06d220ac1f700320f0e1eb83db163507de00c841f075200043f08963122e256c48e8a9918de319c6359311268208dc021842f03ea2cdc0fb8c690bc204941ea83e118be2f543e0900683ef2cdc498856703f60f8431c85c917aa231c371955c83eb529c60641f18e4a0cc437a812c832724749888237200e093205cc4ff22d9006600c80678dde114c27f916d04ae270a00cc41f0752000400c8067032602e42a7863d0fc22584494859505f2258c435895911e6256c498891d26224d049178237008610bc0f881f50e961f844b089290b2a0be44b1886b12b223cc0fb876a83eb) (q (ReplayFast.packedGroup 6 0x16402b825700ce10bc76487b303ee060c03a816182c203ca0c1c05900ae095c033842f1d921ecc0fb8075030506d6661849519a5060e3e388b102c30db407e94a081a31aec1b6407b8cb2224c3528221098901663ef83b50002016402bc0570c7a00043e3807b0fc22584419892912b6247402b80190b0a194c9a0931101a20f5c1ed814d800245b41ec893f010605fc58940d1800201ec02b916d01060e342ea893f076e0b62045c33d182901ee02b863d00ae01ec00c80010f8e18dc37a80d110360e34450868d1206458202bc1ef036a093c041814d01160b0c03d80190b0a00040b080791f92259445e8963122e21ac4b089290f8e13241e7805707b626a45d78b57174a196417c818283df06d40eec0830dc506d60a6895701150536045801900f600040a680830dc605842c287c705863f244b089291066194c31b8fdf0472256c1ed83d7036a1cac3df8931245e259445e8963122e44540ee8bb911d22e9c2c586392b721cbc3b485fb298e103a0eec2371f92259445e8963122e21ac4b0883312521f1c17c817f136611b40c18fc6836b2dec5bf817f80861cc402380e70d4608740bf8766830713c4062414d87ae3f241ed87c70c6e25843ef83b516421cacafb8b310b161cbc39890f9165a084420186e71e9d022e045807b156e00043e387e112b623ac00c895d16d615b4677861b020e258449480831a020be4127835712c621ac41989fd14020b0c3718d0500f2105401080e70422132445b8f3a8117022c00c807b049e020c3e38001029a159c20087c700021f844ad8931245e258c48b886b11d608e421c89610c6e1efc2b381b503061cac2c591150e621cd43998ab919f22db408381fb03b9060e3bf83b7030506d63df8ccd16e22af47e3856d068a33cc2f8855b13ba175ca6e414d829a4f9a045c07b0f8e00043ef83b50fc2256c48e93410116159c09586e71df652b42b58a8909fa2c7a045c0010f8e1f844ad891d262208dc03d81f10f8e1f844b086370292201c39581b500a501ee045807b03c703cc458407b811601ec0f781e3135507ce40d820483c73f244b0883312b624c448e824f0586020c00c80010dc6025c00087c71fbe08e40218fc912c6245c43589611252256c498858507b632345c4926f01fa01e40f141ef811601ec041800119ae2d8c66c86e319ba0f5416c40c5840605ec0c086390c6604e406284ed00b61a9c351837509de103a0f1c3cf245e194c17c81e32b6a57d4351821d21765774469889e83c71cc439d8d39040607760bd81810c7204e4707414d86621c9437a881b096e2482045c07b01060064000814d0116154c3df87c713820e342ea934b1fbe0d14217823706ce472c9379339039b0494099408b829a020c3e3801900021f844b0883312b6247431e919926824c44217885524ce0844092808b031a1bd41c2893f0baa22840e1c731045d06367b38ecf05a6070c582414d831a053400087c70fc2256c49880830032466437183db0d662ecc5d79337092a181c5ce418d829a000400c80830f8e1f844ad891d268210bc42a8963122e093c99c85530f7e46648e592670dc604941e780f507b64a44099824d107e2d5435f85c51f8d053600087c7010600640a68cb10422132468087c70fc225844198929049e0d5c79c86e3082a34120a6c01900021f84041814c8307332416c8844829b256c48e9341085e21543298963122e25844198931049e4ce42a987bf2332472c933812501ea4a4437181330bbe1afc7e3889d0b8a2db40fd824c82671fd43ea94dd030610ec2d38471054e4c0c01640f58f5e125c238887a80f730ac03d80190aa600043ef83b512ae1f1c3f0895b123a4d0421783d72516100c145407b8fbe0ed403d80188153188c310407b80021f1c3f089611066256c49891991f421b9c37a81490b96201c32c8239113a014e0a68c2c803301ec0298c81003231ec54e849d168901ee029818d1802063407a8133000201ec1d480530fc2256c475801901522fea0c6c05301fe006402980f500f600041d487e112b222b40998257031a256c475897f09fd06360008acf19b634b41f2818c8267014c099868e831b32a49378b8b01fa1632099c01900a603d403d824f00020ea43f0813312c6245c43589611066256c48e87bf031a1b8c0e68d6315b628c46af8d692a6a182446f8d1d08721cac88a83cf1aae32bc10195b924de18e407e84ed0a3205ec0c0813921c9073600c805301ea01ec127800107521f84099818d12b623ac3df8547039a2bd457786512a6a0f9c5618aa90e56445493795d115cd073600c805301ea01ec127800107521f84099818d0a8e256447988ad12b623ac1f28859027a164c2fd8bb1108e0bbc0f795ff0c55063600083a90fc2258c4358959115a2584419892912b624741278d3f14462b3c6968d4507ca1944654926f01fa17640cf8d4b0c12237ca2c80430d22119439b86a28267256c4758cdb157633a442c8b6e81eb014ca60406b9f7e0a5a030c35b0f2d014e07a80530832063409980f5000201ac03d83a90fc2258402980610e5607241ed85d1168e06d45a0406187521f844b0883312b624c447583db0ba22cf45308b471672196444e806083931bbc0e4418d826603d4000806b00f6014c0c684188393095c1c7418d8dea0ea41ab82c3049e0cc40978fbf1ede) (ReplayFast.packedGroup 6 0x60c3e3800114e2194c03d953b1fc20ce419e842f046e00441008a62820f025c09987c700022adc0838133012e060c3e380010fc601eca9d895b06720cf42178193002207d454f40978306025c0998183003200040be81cd07b6154c3e387bf14e2194c0ac41cd87b605fe53785b514d505f655a8ab70b6a2ac42a986530f7e1f1c0acc7e32a763f844ad842f046e09340c9926723964ce41a281cc8267060c0bf81f1026600642df85b90f8e00043f1895b12c224744988833043a05640fb81ff02f9087600c82058fbe58040ffc00b03ee01e20bfc01903fe1f1c0f881330b7e16e40c183db00021f8c4b0883312520d5c1618b870ca654ec7f08159033e2e240bf8b8c83ff07c409980190b7e060c66b801916c600041ea8159033e18d416c8cdc83e3060c04b81f107b604cc65881f1026600642dc81830f8e00045c981ff10b508060fa836683e3060c04b87c7003216e40998183000207c41ea8cb10002323c67281ff868a194ca9d8fe1002210bc11b900703eb05643e041f196ca041c5b54133803217042df8133170a0f6c66a4133803217042dc8183000207c41e780970f8e1efc1ed89b717222d54329953b1fc2154c1a2842f046e004409941f1803217042dc81830f8e0004671809719ee177c1a280110aa61efc329953b1fc210bc11b81338afe15ec99c8133200d060e0c18c5103bb0f6c1eb8a5e830700642df8c2b030600642dc81dd03461f1c00087e312b6247410081ef90aa10bc9a0895683bb060c00c85b903ba17cc29b874683bb060c00c85b900021f1c3a3810712b9060e00c85c1291d05861ed9502826b54045b4412f951616ec547408b8676022a083c8912a7501ee3f1895b0ca654ec4a7842f00f503c62f684fa81cb07ec5f5407b8a8a4a2a039c7ad2859019e39280a506661e6c1704023984230740378c1e8033008cb278023018a0004011807300ce020c12780190e5201ec2e883db168e224c921802080f731b4638946f0e62224c4b082a110664cbc1704019804601cc0338083003200041ab82c30b0a01ec6358c6d18e2194c3e1946f0e6208e44ad89610b1624c4419872b113a318a062c4190d9101ee3f3895b12c22474494883307b617445a08b470f86196446f817f28b101ce0ee80678046015e1e181f4806f2f5c9858bd88047008c34780730046015c00c858500ce020c127807b00f218ac4218851058649bc07e80010f8e1f844b288bd12c6245c4358961106624a44ad88eb07b629d45db89af13622ea45c5818102f618242e28399006e039421e80c480f70064658807a81970f6c5db407b80ce093c03d802300ae01cc00c8067049e210c04188510586161493780fd00021f1c3f08965117a258c48b886b12c220cc49483db14ea2edc4d789b117522ec43288609018901ce011868f00462aec00087c70fc2256c5b794c10106015c68788eb0032093c039809719b6041c2bb842f09fd025e127807b8dde0bca039cd090f7e2dbc55d80010fc2258c48b895b123a340c9d3842f00e6336c31b94a5199633c41ea855b0be232641a2926f073604a481794dc80e7215467d862b0b8a466466540578046015c3474059abd6340a02bc023003201640338057033e01ca03ac877025101ce127840106621c94173812f00021f1c3f08963122e256c31588eb07b621445c58a75175249bcadc863901fa011409485fb0a224c2c17d802901d61bd43c78ba1282e17aa02bc067010607dc097824f00b2006419880010f8e008c3f08963122e21ac4b0892912b624742c2822b042218ac1ed8a7517622edc4d880571751019e01194c080b300043e380230fc2256c4758abb16de53040fb8d0300b2336c31b856d199633c440d876480b300641988023157600043e387e112b65304127808303ee340c684812f1416258c48b886b12c224a448e8585045633ec315821100af18e4288865110ae4e9c94b926f0562010c07e86bb02f6060420881350e820c1c3c286a680471f1c00c85850002015c02c808304ae019c3f0895b12c223ac4948833004601cc03a80f3071a24fc2ea834524de1964a2180e70e62058407e84bd0d464c2c3bd4075804600043e380670fc22584419892900b2020c3e3838d127e17541db80e700421cc4065807a80e7008c00087c700ce1f844b0883300ae016412b80830032092c03983d907b624fc2ea88a101ce32c428a8b0e80e7019c02b805904ae008c12580010f8e1f844b088331252020c3e3838d127e175445083b701ce0084398851700f5008e00087c700ce1f8402b805900321ca4078895b00ea24c404183db004601ccb7d8fef0f6610bc93980fd009a528446d871b191a060c5c4402387b61ca416187c70fc2259445e8963122e21ac4b088331252256c498891d0b0a1bbcb7d8fef0c9e1ecc217927301fa1ce4a5080971712268c4cf8b8500460312078c07500ae1ca402c801900021f1c03387e112b624c404181f100e65bec7f787b3085e49cc07e804d2942236c0f7871a80e71ca412b80f1270a01cc14a864f02260a8430086fe81e3020c39482570f76091c8ab91bb0c22207405380b101e245d40568295200d07c639486ef2df63fbc3d9842f24e603f402694a10e72236c0f7ccd9191a060e0759539112501d602b80590032095c3dd85530d2a0bcc22f844b0d0a21eca6e40678f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x21e07e890111d6194c000853b01e2040c4a7833906ce061c29a86450bf60cd417e8086820757b4273407b804600cc00c81230be615f42c181710f8e10bc2ab8545024600043f1953b12b62dac677807b08b625d431e8249040d01ee48088dd198e12540de8fd6804701ec019800112ba45b416187c70fc6256c49888eb123a2564329922f2a764c4421780430242070458f8c211396008c60f81030bea14bc39585470866136c1ea882f09260cfc91195f510560bdc41241c18f8e07343f1412191d61f1c0ea8c210b86307a03dc03300f60062045c6530cf6469c417407b8f8e00042f9808b00f645b2045c583085e54ec4ae407b8f8e17cc090895d2a7601ec217808b250a15ec0c98770836f23ac12e9385200e0dbc21780fd030715dc6464095812a097434a92731ed6117c43d40ff803203760918059875e4ca2019c0590066032e294801880ef048c22992650afe4da43fd87b10ab21e04349405980661efc3e380190002032c3f1805912b62584047807719ca3344675854f01ba3f7c395823701f6162c937834504b61cc408c9035038a23fc292407780021f1c02c808f00ee1f8c4b1891712b6240447583a501fe33dc1b5863d0b8e167407e81c104b633bc93787430c72171412485fb0a22331c39585f110fa49f401640ff8f8e000407f410d8e56218426d40cb8066006400087c700b2023c3f1895b123a04346728cd10a9e03ec06e93410e4a0d14298842f206a032caf6410d8f8e0164086860282fb1a7c2e3410d811e1f1c07fc7e312b6256426888b101cf1a7c64640cb8be2124426d84890dc24dc2061c725091212343c480b985e20b9a03bc7e312b2256c5b28b6b09a22d8a02cc7e312b6240448e812302e2024c02c931100d301a411b833906d900ce3e38019000200cc3f18961106601dc05c808f018640dc04b8b1f184a308460f8c2d1852151c1f080e71126008489183d50a320cfc44b4097867630ac0a483df012e448a061c08f0f8e1f8c4b1891712b623ac403916d18561ca40618b1f184a3084616929503821712061c6ef02f902e600c803300ee114c05c40778f8e00043f18963122e256c475896100ee023c07f916d01862c7c6128c21139e272c6138c1f019630b408682690206194c2a3872b0866253c0e0833f0b161d0c31c88290e6a1ccc2ff8519109901de3e380010fc6256c03b8093250e22bc2a2895d22da194c4a7808b032625d203bc7c70fc6258c48b895b123a201c03b81cf07be52342da8b6480ef172c3299341085e4a1403b8c251842526c32d8c2280ef493c1ef8b650a962d9a019c00100661ba403b87c7011e1f844ad872102fa308460f8269085e1f3c8b6417d811e1f1c19d818302fa1cf203bc6e92cc22752019c7c7000200cc391853100ee023c3f0895b123a03fc0618b1f184a30846138c1f26820f5421781b70382305461187430be217ec12f84da8187030caa240ff91d6257432981d501fe30920eac33b07be253c61580978a8e2d9203bd287115e450c3d685572006472425c40338f8e0064000916d00ee00cc04787e112b623ac06580970f8e551404795c4839b256c061c91d06ba4c42019c2c30ec6059437a8331006607340e787c706762cbc034c653123a253c9a08545264d00ce7808e851f2200cc03480c3108222a419340778f8e000407e8077011e025e3f0895b11d62574011809703070f7c5b14077803200040c18077030e57da0e7cc250b6a30820e6ccf70b6a33920c9c351056206361e588210009060e8b683310dea0064090811b0e4a00040c682430306109a0c6c7250f8e1474016857912e21234397846308e6264432c86a3124e59a44ae418380560cc442f872512f501de00c87c700021f844ad891d12ba194c988867b085e059400086f509223a141788687031a3b3c7db82c300ed05f64758547203225444a741338bc2073c124805e81ff307c94a8c2081bb3314a9a8cd08197008c61340978fc2256c4758637010f170c6624059998e33dc672931f19dd0066043801915760f6c53a4019810e00642df805919b60f6c5c54059812e00642e0808700b2037442a842f0be612b429b80cb26960f6c5d840dd87b62ea202cc08719f612b42f988551a1214dc02c4097803216e407f8087812e021c54c83db14c1025e04380190b7e025c06e8c64812f00642e085b9010e025c0998cb107b62cfa099c5b907b62cf204bcc67196231a2043c087012e104c0998097812e021c00c85bf01e600642df8097010e22c20acc08319b104ce043878c812f025c0438413010e1e3404bc0870032170404b813302b217cc29b817c8267025c00c85c10b72021c1c285f30a6e153a04bc0870f8e00043f1895b123a04cc04b817d8032021c1bf4133803204cc2e0808702b30f645e24133803217042dc80870f8e00043f1895b123a0e142a7809790aa10bc9a0863c810f0064099809702b2021c0c181ff02f9060e00c8133012e0564102808682b3025c09981830f7e0064000808702b20f6c3e387e312b624745388a690ca6075437b8a6682fb00641ed8a690b6229aa0acc001003204cc04b808703061f1c5578ab70f7e54ec21a86f71559021e3ef808707b6041e55785bb1569025e0c187bf012e17cc018809702661f1c00081070fc6256c48e815910aa10bc9a089bc82b3041c1ed80970266) (q (ReplayFast.packedGroup 6 0x15440cb8fd6806708dc4038431008610bc32982c3263a052444e8033293600b423880c28067194c456833b07be54acb58803316cd010601187c700b23f244ad805f22da1efc1ab890111d600640b2800107b60f3c1ec888d071a2c3c1a28159127e021c0798637008218f45868721025a156c1309015034e236ca6e405f80b23f244ad88eb0f8e006402f8069079e025412e872907b6037c08886bf025a2122088c09504ba1ca4000815903ee3f1c096871a81bf2e140968b5480d301a402fc0590f8e017c00083d702c2201c0ac81f72935017e16180590002017a04bc7c7250a10bc1eb953b28f1017e7e4895b12621f1c1ed83d7079e201c2e589970ca6017c11c8fdf085e010c218928501072c9c24a95bb021501062a4930b0ade55dc24a85cd0082037c0e9819b022101de37386ae80b3006402c852922da006402c8077012a1f1c00087e10106256a03bc7c700021f8402c81a300b2002c0a4880712c220cc3e380011856094c0fb84ff0dde3dbc217814b184a070c61640598032016403b863d0f8e0004450838d070a3f7c31482371162048c937407780b201a600c800102fa1f1c06e869f0efd01668b687c7000201644ae805f985618dc403405985861f1c00088070b9608e421792850f8e08e42188fdf00861f844ad89310ca6256402c83df07aa272c6118495021615441a0882e80b31f1c11c84311fbe010c3f0895b1262194c4cd8b1f16ce0f449278033892a15440854031991a16c407d40238032008c018805900be01a40198077012d045629785f5103a1ad432190ad0c1e070426e40778e561efc88a406980660f6c1d0405f8046016408a8019006201a402f8077012f0f6c1ec80f30b622c2a03bc12309bd01a608a80590046128c02f803100ee006202fc11500b200c43e3802300021f8c4ad801900d2017c079891d07b6025a034c4a30f8e00043f1895b024626e432980691fc1045600c80310a52045204ac1230129045601880590f8e008c00087e312b6247400c811500be0f6c1e780970d3e2d3a04bc5b102662dda02fc0010246017c04b823725b504ce0848b92822b0164018802300320f6c06e83a080df0ebc0374067875e019a02cc019004600c402c8529022904b693780fd023e04642bb88db120d045608a800113821f1c3f1895912b60f641ed80f309a22c2a08ac0010d3e171c3e387e312b2256c64684d101f5042e91795f524460bdcac14097824604cc4e04087a0760e3202cc0310032048c81d8059071900ce0918092806305c4018809700460064019808707b630ac2d88b24810f114c26f81bd251500c604b812d010e17d40184087825a045404b87c7004600043f1895b126223ac0b881cd010e0f6c8b6949b100e00c459287290bda4064593842f092a4c9499b8b2c810f1c84374808722ca0a3ca2e810a839b0f6c591412d825a025c280916c825b45b404b812d022a1f1c01180010fc6256c47584ff085e0f5c0e69019188230cc0ac8c46839b30dc618815918790716374844f0a621242096c0970dd21a048b64115812e04542f980318f7600c48b6411582e2025c0118019025a071408a916c838b1f1c000949b02c2201c0acc51502b104b604b812d0bee467a096c0970e4205c4011800107b61f1c3f1895b12022ca45928b2110364ebc98f8b26812f008c00c8001012e07141eb812d188616c461c412d8f8e194c7f0953b00861f8c4ad8931245e059409640518102114402841c5812e008c000801907ae51e40b287c70fc6256c498865304723f7c9178043025b1f1c3f1895b11d625641ed8c2b132e2c942a384330b86461c41740978046255c0008019004604b404b85f30f8e0714a9d412d825a255c011412d825a17cc00c87c70046000411c81c5885e4a2c2c181bda50a155ca2f916d036f064c379412d80460004096947702e30f5c011412d8f8e08e41eb842f07b605840968b2482b31034b68412da50a2c9c05586550a22118c244409787ae00ce1ed81610b6a2c92011c023019600ca041c3af036d00ce0418023000200cc04b412185061eda04bc6ef22da1ca40058253029204b41898021012e526a08ac11512ea5962019c0190066008c2f9845324ca1bbc945811b1392155c4e840838066008c09080830dd6042a090c023006645b4081c823073d021e3748fa080cf1efc39293290d3e093c1989291045a047c1738067010901ee37a849080df194c48e894f26220ce4adb402380de339403d8cd700021f1c2d887e112b623ac2e180fd0046006402c863c80df194c03d802300661f1c00087e31fc2256c11b808700de040c2a784c301fa49bc1c641038f8e194c0008fe119ba2f94162873102b101be3f1895b11d601ba078d371091101be3c1854f00de22c2043c0230f8e194c0008fe1046e1f8c4ad807b0066021c937836d0672253c08180f102e212d2043c0230f8e0004a9d807b0f7e00cc0438cd1086a1bdc662408780321f1c019802300f600043f1895b0ca63f8411b808701fa54ec2178171129e0ce41b38187024206f4297862f0383403c24441bd80021f8c4b0883312b624c448088eb2a76194c2e188490e3606d419a889d2bea17ec37e8cd882431efc37b80010fc6256c47585c302421c6a0b8c7bf0206151c66e86f7024300043f189611066256c498953b0ca6330c44e832119b1) (ReplayFast.packedGroup 6 0x22842e781e2839b07ec0fc8cfe838f1b3c57e41c58ee21fa20e1c5cf0d7d070604d824c837b29e41ed8abe836b104c3c641a9888e250444a41a78e321b5c387419dac5e45ac1e3419b95be2bac5698af315f22b143028afc82b305646bb8d6b0b6e2bf20ccc4af0bd1065e23e848883131f543ac946681eb1ecc0bc887a81871efc06180f50dd905f6143848c82f312948d94173923a51620b8c1432696166a0b3caf91a9216f46ba41638fda2bf2041cd251af635f40418d4c82b32f046b58afd191233046bb81991ad905363d78483092d052e21285a882770e441b64133909e05cc0b68ed6825b3da44a3802c822b059c72a40d18f6a155c06840c390f6030a088c4a50a7d042e085869b0d3a3e6a085cf750d323dea083c63b0715040e0268444817f0b2405f40ff8052007c09440f3a3360dba073c7bf01fa0d8428940df8f7e0d1426940dd810a029471640cb8f6610b2061c6bb06d102b653c83d51555027e698813d18f9025e5e083d519810256138836e810f1b3c041c6510e0101ee3eb837a80ef207422688af01263f7408a40678bea168c3eb8753013d015e01481a88043041c2e085bf19a9006601080c50042015c033801880af008402b406f861e2042034c54705f9019e34f80338b921b0a010c03300421a3a019c0210066006434f885680bf207414187d3072e555c35880b480a717b48ab40438bda0622020c55b0faa04ea019c0212981008e2d88636804300640108529006645b2010c7c7004200043f1895b0066010c011916d07b60d5c4b08833125224742c2863d0ca654ec0a69310806700cc28080330046010c01080010032014c02f87bf0e56010488a8c8d0f8e1f8c4b083db079e171c7e380690b161cc4a518b5880bf014ca2f802080a70064029869f00661cac02180210002008c02f87c70fc625841ed83d729360584595858b0e6201dc0a4405380321a7c01980230f8e0084000805280bf17d47f1405387b60f5c6158b2b2a9e017a021c033038a008400c8043071a00048b689c10f8e01ea021c0210032010c029806728bd014e02180010032008c019802128be010464687c70fc6256ca2f80690b8e54ec217805280d31f1c1ed83cf0b8e05dc5aa85490b7601a2021c0190d3e000401980210f8e0f6c1eb8b2b008654ea010c06f003214a4010406f80de0e34037863d0f8e0064010800100f71f8c4ad891d0b0e4c42037c01900660084037807b023e046417a84490a7d01ee12e872b06da01ec3d9953280f709741b682070f665252037c0010032008c01980210082039c0be87c70fc6256c03785490d3e058c2f8882c80d31f844ad86530a4240d2029c91d262208dc498872b0be21d9429884db0926488c150914f0f0e1242020c5f70c4900868b68033008201a4029903700420522034c0330046010400087c712ba014c39587e32a762584217858b0e624c740a4405f8aa610fa020c041038a00ca02ccc2307be2d9a020c0230032016402080330f8e000409a895d185616ec11c8043885e14c403d404180464664019c0230f8e006400080330082010c2958069010e017c07987e3071a0f6c44683d9127e256c1a28b0d123a240449884952aee020c99b81950baa0f2c813819c80bf006401180330082010c295805e810f008c01985ed1fc5020e44680f30212270202fc7c7000222c445089390a5218f2021d16d0083008c00c80330082017c04380830f8e00043f183cf12c220cc1ed80430d3e2d72043c05f0f8e010400087e312b624c4011803301060f6c1eb880729361f541bd8b27092a002c99b81488107017c081803280bf1f1c00087e312b6258401180190066017c295806901ce247487c872f02fa04244228fe30ff6162a034c02300320164019405f8f8e010400087e312b600cc011805f123a07ba02fcc2b100e1f1c3f1895b123a04244ab4059904614ec30987d50c2205e418c404384ba1ca487c861123761cbc3b7876d0626144405682e10c8a0ef415d9272808301640658059008200cc01187c70032000402f87e312b624740218cc70d7e4c4411b900724de18440e381870c89010e4ad891d008624c44808069010604242e38cef068a096c2a484952aee173499b81950bf63404a1b83cb08f2545c15896270b49020e4ad893119ae06d430095f480d317b4305869f0b01017e020802300661f1c00c8001165e247402f806902f21afa034c10902f2171a02fc179191901660208033100e01644ae800b0292067c02980218e52011c01082a10626497a02ccc2b0f8e000449c404399ba34140848ccc808300cc0118855085e006429580012be2114c4ae403380460064000804100661f1c8b6838d00860f6c1ec8b0f0b7640ec0794043a2da0e142dd88b10aa6048cb4a9269085e54ec31e40338066010400c804307b60f3c07f80590d3e2d5202cc5bb01cd010e02185bb0d3e177a021c0dd01cd00ce16180410002201c01983db07ae0f3c0b085bb1856010c0d18b2a80871f1c3f1895b126224744cb86770ca654ec9888097086e10c40414033808204d42dd8c2b0066068c4ae4033808204d42dd8c2b0046006400087c70fc62584419895912b6010c2a985972a7610bc9339285023600ca021c3d128f900ce4038431123a4c440218931058601647ae8193006501664988901163e272c61184950216))) (q (ReplayFast.packedGroup 6 0xc6003824f029e005c93780310385056e00b8007049e0db41a487b524de0ebc0a7818b00321c7c217815b06260a54194832f21060b940d3818902e208440d287e712c220cc0c090a70d521cbc3b78fc6831320748dd818905b9069e3ef81cf02be069c108874c834f057c3d7881d034e075648a88270475056e0a78017085e001c127836d06921ebc93783af0316006438f87df05ce05f484186ad0902028c24b815b0e9a073e215934b0a1906a6111870b2e0e203a00bc007002e093c1b687b50afd069e0c081a586160f540d44181822a093200bc017000d05f6003818b003205ce12792d1045d053e003818b27920062003c00712d2001c12b80d1a46a0062062ce490ad2298c1e78a64813b0b347734007818a001c0a7809c818f04944a186ba800f027400c87490e320344063800681a3027400c81730e9207540be82450f7e078406887ab034e0814385417d90361d243df928302fa1c2c8d687ab0ba6203a0bec71925ba1bd410c4173813a00640629007099a0d9a068c71910361d2406881e10f221eacb1a870a81a307847f581ee813b03441a180c50f7e0e348039631048a09543eb83fb220e5124b2280eb013a5a14212817c8273080c0fc40d1818a0e3480382452c62034410f81cf071a0d140629007048a00640688255034a58c40c682370fbe1efc09c80ff128a04a40c083c701de387487c850d0856091c1d49166827300643df838d068a0cac0629007006e04e40b941cf871a0314803824501a258c410f838d0272073a078c0f109b509963d691e92d5908b64a685b10b7632b210ec7c30f8e16ba0f4c61b0faa20b402087f503d20c620f1c40b0daa1b4c68041a99f120a72062c3a7003206a406281e30f7e17cc15242058dea1c6440d874903b21e2cb1a802b1fd503160d483af018a078c658837e83c70e9c068c0d1003106d62a987bf06c2047409281e2818b0e9c00c80c501a3001c1c640c583520e342f983af10a60e9c0d48019071a0344062863c81a30d143df87d30cd60a2c11680d10f6d03161d381a919620ebc2f983a9040a1f944ad8959018a06d449f85d512be153c48e88f311be152c09e8593085e17ec13d928a840b0e9c0d48cb1075217cc1c683af020e0d1400c80c5036a24fc2ea83d907b61b549a58b0b052210bc09e926f26723c9c10e812507660a3421441e38766537209cc0190f7e04e400341e190361d240f0880e83ab1bd426740c78dea031a0d4c3a700320e343df8007027206a41c9817283531efc0038139075e09920d2c60f0bda074c23d41818fa61d5433590f9296d04e638e9114800f001c3a4881b0e3203e41fe83ff027206020c2c0f907fe0ff43a4871910360606803898103a904e600380f907fe0ff438c87bf10364a0c3a4812d027249bc0c09339275e15e409283b30e1e16ac37a8981090d060638c886d02e71754450863d2472078a09cc293051e0762096c71910361d240dd8527276500de33887d30eaa109436582870d81001e1a287bf000e0f8c1e38037200e58c411b80eb042a24fc31e80c50daa1f1c0b987d326ae162201bc007075e24fc31e80c5057a06d436a83eb0f8e10241ec840707b60a443f1899513265b442878b0f24de258c28c88c5058e170407e886b107a078c0c081850c3100d609286bb0e3a06a2003c3450f7e24fc31e80c50daa1f1c00390072c6208dc122825501fa00dc1ec83db161e3f840b9864f0fa604b40768035161500deb18900704aa091411b87c7068a1efc1c280fd0c7a24fc36a8fe102e6193c3e9812d01da153c01ac7d10b6a0ee40f14007818a1f1c31e893f0daa0ebc3f181b512b625644b18965115a21ac48b88bd052249bc07e82bd07b20f6c587899504061704a6786390b8a103c0608181034a13b428c876911420c54585813926b643941e0805b20c2001c01a9199006e081413642bd8c7a24fc36a80c50f8e0a4493780fd0fc6258c48b83af036a0d143df8385057a047409282c503f62c1416382cf02e608b43e842c7824a04741d996d10a1e145439788a128264ac415c86ba858b170431e893f0daa03142e280c1114246642a742bd8b8218f449f86d50fc6258c48b81e3039e186496390b5085e151444d895e852308dc145817283f307e4587428b85260a143a24277840607e45d642718b7e15249e24233831a08cc135d013047e00120e6cabf039a2dca121c44d2d1508fe05782bd104104ce09983d9048500de47583d9006e0df43cf823e81bb095c377838f0f7e1ca427f96fb273e115c3d887ab213a037408b42699a220b2c5fa416382c6020a0b9c7e312b624fc31e81730ba9099e3f287270fc509960da81e30b7e073a130ccbb079e341a12cc66f04b1097e12f83cf07aa2dca0e1c1c31f8d097e5af83db193909761e783db16bd096e2288490849702b411585b301f5092622186ba845b19ac11642478a1a1b54191424396e60f845fa422b84562e3a11fc57103c508be38f8112845b09dc21441c3991a070c2e3422b87b6337a099cb1907b62fd208ac133022a392a110c5f722bd035e35d80d6843f04940e2421d824a2762102c6510d464a4c33e40cb8f6a032a0d3c671034d0806182833683ff0f6460141f5997e0f3c6864117822e0b820f8c25525cd015614f8055053507be3d581a683ab0a443c541d38bda49f20e7c93f0c7a) (q (ReplayFast.packedGroup 6 0x456c67a4087a452032c0b386f107b619443988ba3097e2e02034c6f5023a04943df8361074e154ca6e88db0faa0a541d780af0b4e052c2d48675090259fc8e587fb0225014637a83b1000e025c04a80fd011a1b341d786ef00a22b1456f8ad315f601a45794051800e0ec41d786cd012e025407e86ef00a200c407f8461074e5aac04780e1042209dc7838f5b013e31d447c80872451023e1d78097012a1bbc07f8461011e011404282f1014e065a047c00707620ebc3668097012a03f43778051011a0a4c20080b906c20a5499582e70ff6023c156885301fa014401880ff08c248a406580e9122a0ba423e8db909120ffc29e880c81d320743d4874e81970f6c5dd8b81010e2e3a047c0fd011d025e37a83af0762001c0de800707620ebc04a80970422049404680cb010a0bc405280a70ec203cc6898d111a1a333c0e680e919fd03ce10882770de20f6c5dd8b8117822eb4074c7310a2a3d8a065c09501720a5499580cb01060ac412492848197001c1d883af012e0234063c0c71a22333c67681cd19fe050467a40c784ee1bc41ed8ba317022e6c0a08bac812f025405c8295103a17cc06280972655031615d82f10c99025e1d385f3103a1bbc003808d0762025409280b90542071415882ab012e031494587ad126e0e8c30b8404818b1b34217825d1a0e34446868731299502e637a80b8815f45a486580e9236e02bc058890c8173001c04683b10dde07fc6898d0704d2343204ac293000e0ec4937825e811f0974018408d8526015414a940d01070ec403ec00704bd01ae003813280ab001c1d8813280a3580c04140319a0e58046868ccf010e337a017c21101c239240cd4017835a07940f38812800f1efc3ef80070586062c12780190e3e005c18b945d0eaa19ac436803106ce4ca401784bb222a504c344887b0102013408f82110dce55fc07096a9013603dc05c86d50ffe098a017c007049e00c41b387b50316006438f80170fa61d5418b80510e8a14142c8829f065e441430f8919268e15940174031800e062c00c80170eaa22ec33587d30e3e093c3df8031282601443a2828905ce020410380ed0059014637380168063001c0c580190e3e005c43387d3062e093c3738745065a14142c8842300620a240d840318eaa22ec33587d30f7e00c41b0804509a500c63aa971306da081c3da807d0e12187c48c9347253600be3fa85e4802f001c0c58019049e005c017836726520d1c028811f0a7e044407a803105ae015422080cb09061372028c007049e00bc1b383470316015400380310652005c127802f06ce1ebc3da9329200e1efc0c580190e3e445441a805101e60254040806b0152169c0a6916922d6069c272406b84225aa40e04051802e001c127802f06ce0d1c0639328806301ac017c017005e001c0c580190e3e093c3df81f30e92206c19881bb0f22135c173402f80621efc003818b00321c7c00b9115075e093c41a814f05860d5c04787d5018a10040be831305120ca4054805101fe030c017808104b614440468727043a5b44472408d83023dbc7c28e851d9e086c11e808d0e7d03de7b38e851e4e3b3c0b688a6818700b417d80e90b4d014602880c2818b06d409d408f8f7e001c0c580190e3e005c88a83af042200c43ef824f0752023c070826712b623ac09180c501fa0d8407f916f085e11444a2925703050316937836d0692057c02880f501ee0b5c0624123800e062c00c803102e5023e003818b0032005c1279339072200441d98123051221d40474123800e005c0c580190722004411782b3011d00c61d787bf000e062c00c871f002e445412788350d9a0a54a0682e7045e020415982af011e00c43ea80c302520bec07480fb8152169a061c36d040e1ecc25284412b4100c610887df01c200c41b6834902be1d3205ccaa5079e2ada018c3a90fc62564479801901fa11a4018408f8bee11344ec4017800e02e419880b9000e093c00b83670f661ebc3da93290316006438f808f0186047c29f80331002188c0a885a68187001c0c5824f0032053c00b932901720ca4197808f01f603f480380c303d2070c10e802102ee323485a824c8187001c1278367068e4ca40c58019024a030a07dc3670f6a0622047c007049e005c9949007029e03ec0ad81230386023c1e7822c83030c2c1ed81e282b703ec1088007002e4ca40c596a9049e401c0e040fb800e02e4127801706ce1ecc3d793290316006438f80fb023e14fc01988010c2e082c0c8942c81f71efc003818b00321c7c04c824f002e401c0a787df1112070a05cc01700d7001c0c58019049e01ac117403389561d643874017800e062c00c871f049e005c06080330e92206c19880b90f2103060d98045048100ce1d7803301820d9464640c18066053c0e14033802e0ebc003818b003206d444087bf000e062c00c871f01320ebc00b824f024a045c15986bb033206d41d480fd029e06943f2895911e600c6019824d01f6030401885df03f640ac5b34031879e20fa00bc00703160064127926f06da1ebc3d980170e92206c0d44017802e001c127836d06921ebc19c926f075e053c0c5815b006206040e7817d065e125c24884750a85073e36681e9038608740a1859b004219440bb8c8d04e209320d3c7f52df106068dd8611214e5a3a0b8c71f022e1c54388801f09a9) (ReplayFast.packedGroup 6 0x1af406d40758c625c3c6438d5b20662eb202fc00f0fa6018c1bc80ff00a20d1440e82170c1e17b4aab832503a6017c3738773005a212c324804d01a60f4a031c051068a003c031811d098101c601c80fd001e1f4c0288345000e1efc0c682a100e203fc1bc8ffd0f6e198c335826b049e0ab403a807901c219ac32787d30de208ac6a9857111de24d437f872f010601f41ff8ec5102d020e37386b7091901f637381cb08de1b1203cc051068a093c00787d30f7e013435086e7128a20d41e383ff016a218423b848e80eb01441a28039031a01c41bc800f0f7e1f4c07f8ffd0f6e19ac13582ad049e198c1cb881d0eae0c9435080b50dce1dcc0e586b7091501c600387bf001e01441a28039024a04743e8824504b204ca01cc05124de093c035402f87621b92012c0492139003e81e8007001e062c099400f801e009440d8039004a01f43df800f10361c8c3fe85f10efa0d14038807504d600bc015832a80eb1c8c40d83452c6249bc1228293051e08fc10c85270f2901c603e87bf001e206c01287230ffa1c1c07c818507fe0ff4096400f801e1f54038807d068a00943df806b049e1a7c395883524de01e48cc840101fe01d433a8081009a537417382e50ab60ca43ce80a90fea24dc40783ff016a48442814079878200d615a818c801f01f41a28025000e1efc035869f0e564a4488a81070422003c03c80e1006a2afc6398ced039a28a203cc07d004a093c41a844d00f1003e3df807d004a01ac3959115049e49bc34f800f068a001c0c682a1006a2afc6398d0d19da33fc6898cf51a2255ac81588f5126500d6003800f00fa01ac34f87bf004a1cac88a8071049e49bc07e803480f30d14008835f00f20ffc1fe8805016a127c37c40798e5648cc0df8831055a218435c40358de20f6c5dd8b49178229e45d68b9b176a023439882770b6e04f42c5886902f5003e03e8345004a003c035824f0d3e090492b926f01022512007c7bf004a01f41a28221089a00d400782b5090a063201ad26f0a3650142ac884a801f1efc1108345024a00d400782b9094e0632038c1c9004901be22e869280ab476c40a4025a07a01440128345252201aa028d03d00f900961d38083075e01541a2824f24de067401287d500a2186c447405180aa02b41d38083075e0d14127926f033a00943ea80510f7e064c0c68499055a01bc03880790d420a64ad9859e80f3093c3ea96fb0f62072c07d4071875e0154127808324de0d141d38193033a00943ea87bf0aa604740a580d680df0ebc02a80ad00de01e4012406f80aa093c0418033818249ba018c2332ac200be1bc826a804b01441d783b1000e015412780ad005e03f40378025042200cc0438071012a03fc070819b0062118413b8f5b1e723d9c33c9228812b0d841278051074e1efc2f780970fe61ac404c83c507fa027c35d849903960a6405a84a90129027e015809f28a63bfc247409f8aaa1be404a880b0ae902662aa85ef049e3efc15682b1039602d435d861d0952178a04bc361002202b41278051074e045c7df82b103961aec12482a905ce0254a2984a92acd025637c82090c3a2002038c361049e01441d383af0e524e7cb7d82f31fde12643d887ab0cce01340e58945037e045c03883ff101a1fd430e85eb1aa2203a043c00700aa02b41d88033075e00bc07e80dd013e001c1d383b1075e014402a80ad005e5aac012803301ba01bc12785e90262514c20e802b0952021c24582f125f60b7a043c2111f7e423412e8d1318e60734043867e804b01bc0178055075e00942f68852804b1efc1d3881d29e61c7c2f680ad049e01441d780950c920ddc20080ff004a3bfc3d681ae80df015405683af0762001c019806f018e2bf45628af915be2b845758afb0a9617f41df406f805e01441d7806f012e03fc230916e812f00bc02a80970326087a04bc5f3074e2074019802f00aa02b41278051075e025c10f8647018a193430b86150ee620044924097903a0d6c48a82bb0ec2246c40c92d105bd01be1d3881d00aa02b4019802f06c2093c02883af0e524e7cb7d82f31fde1eac026806f004a251404b81cb2aae0f1c1ff8773016a18543224033805e03f402a80ad049e01441d783b1000e1efca1f80c10132027c38f8361015a093c02883a70022047408b83b305663efc35d80330492072c2a184908133030407e943f0e3e026404fc25d006100be02a824f06da0e9c056809f05060ebc1a4815f00a21eccb7d83b1000e00bc2a0805c815b01441d385f8813f0ec402a824f24de001c1d383af06da0d240af80510f665bec1a387af013e02b4012c81d00de0a641948937080a02c430b802480df0a041f9806e813f0ec402a824f24de001c1d383af06da0d240af80510f665bec3df871f02e23efc14c809f015b08440ac8087022a02b204fc7af103a0264056832f03aa092c7244097922a0ba41e387ef0531025630785ed122a158431f85e3011f0e0c8f340318062344a046cbbb0d9e2ed2043c2610d9e07d2034c37b04ca010a028c0b9012a023414a8293075e1efc02887d500d2021c375872512f201d2043c095075e023405c805100d203fc1498401074e1f541b080fd052a1b341d880070f7e02bc37780750cea01e402294dd02c64cac17385450ab61fccad983f1055a1d8440785fb2452021c6888ccf19be)))) (q (q (ReplayFast.packedGroup 6 0x29424682930a5e005404282df00fa0274541407d980a0f6403e40a5899644fa039c2170f5a2074055405d903a034c00487ef0606017410b87ad0c1901760ef85ed00ab202420b820e8013034c307881d0bda50b440a87ad060a178c284800880a7183c40e85ed01b2014c06984e904020152029c60f0bda0294307881d00a6085c40a87ad03be5ab494d93c700ba083403980ab8c1a02d2039c0b307fa479c014940309650176307881d00a620540ef82170f5a5ab448a8061179a001c1da929b278e006407d90f9253a4dc406c85ed00ba2324071830d07fa13a45428abf15562bec57e810b122101763078053103a205410b87ad2d5a4a6c9e3891500e6542c02e40738c1e014c5e68007076a207440a82170f5a5ab494d93c7003243e494e9371122a041405583c91dea3bb47778ed31df23bcc05f8ef080a7036428481150ec21c1402940098c1e242400480732d59045640e85ed09d2183ca36875b000e0064a98405780ae4792089d4ed290103ceb5495a7280902ae08281548093094c024400f8f8a116400780ab01e614442499024822301140758126821f077454441078bea0052081c1032bce2bca081c6d1038d03be095812701de15ea07fc007024d03f6003948681f754dc0038c5a81f32a44019810481b3001c0cf916c81a3001ca60409d81a20272048c01d2d9d01f606c8bd280931ca433282b5012201f4009804881ef17cc3de881d22be01da012c04f004903d63bc877481e716d4a6d40a5a48a0dea051c0a501461012076ce49188a03b40b581751c9903b6622816f1c8903a611f81ab2025039e00a80ca81c321c409f40df85c60e2206ed6eb08e21bca04ac81d0129001646b8005285102b61a780ac81b717cc43740d997fa043c58c40d78f6a0d3c45c81270af9034600182cd05a23baa067c07f01b1032e45f949f183503261a58a06818f08c408b40c586960fec50340c18b723082058c34d05fd029e0538533032d02b62af8862813f15740164047a81a5202010c02107ae011a038c3cd0ac501ae73c88a71d95011e09785bf0b8230da019c007003200cc8b69481062e00ec1f7814880771c7415a8241010201fc04f883911aa208436d803709421c4a019c00700660f5c019801907b600ea019c03307be00640198015046e42bc9a29481062e30a2019c015046e00648578b6d22da0c5ca404015800e00540058957000e002c4ae8015802a001c4034015800e0052011c07121390056019800d2902011c1eb83db007653040358b250f8a008c00a81610b6a08e43f0842f12b624048838195217a02c200ac00d004630ac3de803b002901ae02383d707b600ec0199481069645b4006800b0182058405685532686441c26380510c0e24141588443226a19d2023c033290245b400680c50e8e1f140118c2b008e5304329806b026a16d411c87e1086e256c4b189011262245c88384c7032a0a8485e870300b2124c463958d0df101ae006802318561ef400ad16d29020d2c2f994110fae207400a83fb220e0e8caab806b26c624dca2b82d480471f1401140c5818204d48b69481006600343148c2b008e0d2c9a187bd0fba002c1fd84c70562181c028806b084209f433a40c1a90214b4019405187f61f5c1a591cb24ce1fd402840158f7a155400a8120817319ac4704033803202e440388a100661afa05cc007003245b4a40871f056a011c615843526965c440a440b1964e4a1459140af90025032056cb230c522c82054c27d2df9027e33881788133155c06440838a5a233a032c00722f9015e02b8efe80c70ad4796944e808f0ad40d980490182006c00f805d007e1ecca719256807f019406784b08017011c00580470106026406880470fb653dc331869706e2018c3ef815d0dba51743f987fb04fa176ca7085990d8e11fc14c8ff104021d3c05b8f6f1f0a00fc742409981a2011c1d586df04fa0a6a04bd60107ae25ba04ac7d706960fec9b19519126d01c60228070811b154c2d64079800e30aa023c0d1000e023403c94c12902052426382a1008e3d62046c1f700e9021e1d58fa08107114c0ae407d856a09ca03cc09100ea01e4024c1b300920902029c7bb00a501e6003948080eb001c8b64071822e0aa405282c080d709fc1e340638d9a50fc000405f884200e2017c02f272501461e382a7102500e611491de806f1d6c3ac80b4806305fc2e085b9172100be01785c10b6a29fa017ca810b722ffa007c6cd0db20002003c007001e00bc0c583a70dca04ca017c00f005e00c43df800f00a20d1401b805f0f92186c01c83cb285e0adca0b92f10fea5a4a01cc03700be156c30d800f0fa658bc85b40318f7e003c0288345006e017c3e48039033a00c412782590d76018c3d8913480c71f4c081931c806301441a287bf001e1f2401b87d3006219ac3aa80ed042a11e4365828d29d100de00787d300a20d143df83af0d3e0cac0f890072c6200ac336803701be09aa02fc03900e2003c035807900a20234127805f0dce020c0e5807524660ab403140758dce072c1fe8063816a1d7403e405f801e01ac0038051007201c402f87d300c601e404683452522093c070837901be0114373848d092211dc28888010456021c07385fb11d6244c03a4079801e002c3e9806306f203fc028804d00f20ff40dc408d87fe20c2043c29905ce) (q (ReplayFast.packedGroup 6 0x154c3de822900be44d40ab88fa8047499c0259343004a154c01c9134803b0074004c00900aa037200ec0090aa600742bd88b9004500760049199002e1f742a987bd0ff615e4028801c804b001c0a34009a332068c00f80170fba154c3de925d005e499c9a187fb08aa002413780248047001c014401d803a008a01ec5f7103d00e60ab80fe80635314a4540298062049a012c6750072007600e80c6803f009401e8029069e0d341a58343002e499c00f8040804b00f41a7834d06960d0c00b802503d6049c9f24041ac16049a01ec03d069a0d3c1ca403d869a0d2c00b803c8053005c1a5834d005200f600f80258aa61cac04081d10096427200fc01f0aa622e43fd8025011a499c1b1802280530d341a180290be6036c06b4029869a00f43fd8028807b00f41af834b002e084448f810124a21e6c40c80de807b154c01e88550c824cec20d8870807b0d343fa802990de084200bc00700520d341a7803d002e010401684232dd6049a020c029069a0d3c00b802d0886005c014834d069e1eccad0802c802f466401e804d002e001c014834b007a012c073403d807a00a41a580410aa607440039267009e120400a8053019500f602082510079011e38888650e2900f60208553000e0744014834b002a00f4065404180520d3c1a6802f005900f63ee8553070e0172017c44324cd00a6014855324ce1f743de800908aa0eea014c7dd000e4d0c339867129021c7c2a987bd24ae0ad437980eb02221aac1724017a3961fd41d640098fba055c01e855f0b4e00c400d80272d0e00bc23f80090f7a44fc00b8d470ff21fdc0568029017a13843df81e700fe02d4a4083f70341005e00487f102ae1f7401880ad008e01040628016808f351c004c1570abe44d401e8031015a1f742d381e7138a011c92e85dd0fea0fec03180091021011e0ab855f226a00c4056803d138a006c013802901c21f74b43848108fe00bc2d381e7069e44fc02380651aca5914400805701da033c2f3824c80af1c7402d82111ff61c348a340478036009c0ab855f226a02b44e287dd005e079c0038d652ce2015c10880ed021e0184042806707ba01f4400804680cf3b941ae8f3c80c3240c0ec405783ce47b40d680af00e900f602b8007089e00f2018c1570fba009c2af91350b4e00c41a7802900c2001c09587bd0af2114cb4d9645007220140b440618062001c095844d007b0054b38948680630d3cac28031007a015e3dd8212807b055c01380310fba5a1c24093ad0abe02242d380290de604640b2969b11860a14401960b04f20b0c25d81ed0f2e01ac006948680630eac1a7815724d600a400d885d004e1f74b4380c30a1612040f680bb016a034c14f402f88ea5a1c04f85a8800b089c11294e3202d000e01e8031005e00644e680030b46015c3c98005220d015e018881d005e00f400c89cd0be645b4274801900021f143f1895b123a00bc01e89cd0b965204a609311046e015a01ec007007a16c4615403d800e00f202bc019006200bc083801500ce136404a403d80c21e4c03b8031005e006401e819f010608dc02b80948107006485783f5029101de04180150116001c03b408b8b6201e2041d403006101de129806197920f7443f4031800e00c40308777184101861ef83d716c900c62da948e805f00c4047802f00c2001c2e54061814220742f9800700c213a4345928b0f5a1ed400c81372aae020a017c0070fbe1534ab4806107ba094c017403181a2001c01883db07ae043c2dc8b248063023c03b8031103a0d7c3de85f322ae001c00c800101161f1400a82db098e1e4a045c0070be6194c3f18fe112b6256448e808b06b2030408740778062025c3b18677011e01dc39680a0812f025c018c03107be001cab440978ca6023c00085f3012e320c3f18fe112b6256448e808b06b2001ca4d4097811e17cc00c87bd000e1d4c8ab8725010604da047c0070fbe025a042c10315ee2bb436a80fa80fb01f452e8a7b03fa2a0203ec13901ca2c1203dd4c100024c4202dc91500b501ce00383b480db00343f1406981de160a030c8730015017692e87f52099016e0ed806080af0eac0544055875602c2029d25d0fea24f2021c2530a02002a01bc5e7019100261fd834b205a192c88340038642010c00180690006001c2f6860f2dca2074358837b0f5a178cb56865d0c8643a40c388c907fa20540048037028a13e4a158296800701ec30785ed0f9a000c029805700a6001c00187510622015415187ef0d9a0d4a02bc1df000e119c30785ed042e1eb42f196ad177e028c20280b3041e2efc24d808e80ab077c0038467003217b43a88311054610141da82bf020a36d407a8efa80a7001c00184670c1e20742f6942d102a1eb43d187510bc65ab45df91e70052468425940038c1e20742f68055285a20543d685e32d5a076c0018037010a076c40e8815242250b43d7852f078a015a001c0552376183ca1687ad2d5a4a7440e88150bda178c90893712992001c029805d016e083406a80cd076a13d407c80031dea3bb47778e471da63be4779806d09da0bac0eb858f00b50156307881d0bda43a40ef85ed00e60c4402a407383be085c3d696ad253601cc1fe807d041d021640e860f0bda190a03ed0f9042e1eb4b56929d0bda183c2f19371179a014c02e927723ce006c00392d3031e) (ReplayFast.packedGroup 4 0x1ed413a894901e2446442f8523004a08d200dc007089a17dc01c801b00d100e600380930bee11340168037024e011412194df09c500de00380390a66148c01b8074807311342fb802d0486136c250800700ea01fc01bc037290100beb3880fc805b001c395916c804f11348cc85330b42029a009c673004e0ae41a8802f0026538a011c371004500763dc972f0f7a000600e802d00f219dc00c800912b624c448e8001000e53040848039100d00b600380218042172a00ec7df003a001ca408007009245b200ec007005a007201cc00722da53042e594812682194c1fd84c7055a10bc15086ff24461cbc2498ee326c60fe43fa810c805b00b48b640238fbe008a017c35111b100b606294808043010c03a400b80de002a004c00d0fce0024001806d0f8a00841ee83d107ae2f9c0628c8e8043003403687e70012000c3e2800718422f241e780c5182d00260108007001245b2010c00d0fce001c01c802102a600bc0164039903a18440038112805b001c03687c3005a001c03687c3001a1f9c0a1865700e100be7ec9134805b14b4038402b8056001c1eb80588057001ca48402980221dc2012c309104e25aa011c0070039007e395803c803b521c01985ca802f00ac38f86730566011a002c0050059002600b801f0346007400480230fba))) (q (ReplayFast.packedGroup 3 0x5204005800e8027001c00c800912b6247403d400380060002007c01d0171002e00e94e680074aec8cc92870056002c07b8013000e000c018800f0f25000e00180130066001c00589528027001c065800b800603dc00d8019002625dc00180190e3a00cc003844d0bee46640798073042215ec03487b10136007c049804b0015007e0118a9a80374a1c00d81bd000e026404981b72a61006e0038165250e11342fb801b0af6024c03487b50ab2024400f80e8803711342fb858302ca4a1c099803b06c600d2001c44d0bee4664016802f001a00dc001801b07564a14049811b010e15ec04c802712ee535c37387ad0f62) (q (ReplayFast.packedGroup 2 0x155c2aa8033001a00244ad891d002a08dc341842f000a003c01f802929010016019800d0012256c48e8003002a08dc98894c100660034004895b123a000c00a82372622000400585550ab2155c3da80750022001442b400fa50a005a005c003002a08dc009807504a2001c019800d0012256c48e92970292) (ReplayFast.packedGroup 0 0x95d8007290e001c01080750006000400587b10f6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39047 : (runProg 6 (evenMask 217) (s39047,get4 s39047 0) p39047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h69 h78 h84 h96 h100 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3245 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,(R Z4447 u96 96),Z776,Z776⟩,⟨(R u127 Z1597 127),Z5281,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2412,Z6502,Z2412,Z2412⟩⟩,⟨⟨Z292,Z3475,Z292,Z292⟩,⟨Z969,Z4777,Z969,Z969⟩,⟨(R u100 Z1847 100),Z5477,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6865 u68 68) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z446,Z3735,Z446,Z446⟩,⟨(R u71 Z1161 71),(R Z4922 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z5638 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7168 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z572 u28 28),Z4010,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1365 u28 28),(R Z5010 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2187,(R Z5962 u68 68),Z2187,Z2187⟩,⟨Z2914,(R Z7614 u108 108),Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3302 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4570,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5343 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2444 127),Z6618,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3545,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,Z4816,Z1023,Z1023⟩,⟨Z1900,Z5542,Z1900,Z1900⟩,⟨Z2632,Z6895,Z2632,Z2632⟩⟩,⟨⟨Z481,Z3780,Z481,Z481⟩,⟨(R Z1205 u20 20),(R Z4941 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2055 u36 36),Z5723,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2809 126),(R Z7274 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z637,(R Z4082 u78 78),Z637,Z637⟩,⟨Z1391,(R Z5032 u78 78),Z1391,Z1391⟩,⟨Z2235,Z6038,Z2235,Z2235⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7764 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z4650,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1739 100),Z5383,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2490,(R Z6722 u68 68),Z2490,Z2490⟩⟩,⟨⟨(R u7 Z339 7),Z3629,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1075 u69 69),Z4849,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1931,Z5584,Z1931,Z1931⟩,⟨Z2660,Z6960,Z2660,Z2660⟩⟩,⟨⟨Z515,Z3825,Z515,Z515⟩,⟨(R u57 Z1251 57),(R Z4960 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2076,Z5776,Z2076,Z2076⟩,⟨Z2848,Z7414,Z2848,Z2848⟩⟩,⟨⟨(R u30 Z664 30),Z4230,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1487,(R Z5054 u78 78),Z1487,Z1487⟩,⟨Z2261,Z6226,Z2261,Z2261⟩,Z3018⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,(R Z4736 u78 78),Z910,Z910⟩,⟨Z1763,Z5422,Z1763,Z1763⟩,⟨(R u57 Z2525 57),(R Z6785 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u1 Z396 1),Z3689,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1124 u94 94),Z4881,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1974,(R Z5617 u96 96),Z1974,Z1974⟩,⟨(R u100 Z2698 100),(R Z7078 u108 108),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z544,Z3862,Z544,Z544⟩,⟨Z1317,(R (R Z4980 u78 78) u96 96),Z1317,Z1317⟩,⟨(R u121 Z2126 121),Z5804,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2874,(R Z7475 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z740 71),Z4350,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5233,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2339,Z6314,Z2339,Z2339⟩,(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3255 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,(R Z4454 u96 96),Z783,Z783⟩,⟨(R u30 Z1609 30),Z5300,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2427 u63 63),(R Z6538 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3498,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u84 Z1001 84),(R Z4786 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),Z5506,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨Z2596,(R Z6881 u68 68),Z2596,Z2596⟩⟩,⟨⟨Z456,Z3750,Z456,Z456⟩,⟨(R u71 Z1169 71),(R Z4927 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5643 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,Z7200,Z2758,Z2758⟩⟩,⟨⟨(R Z593 u68 68),Z4026,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1372,(R Z5016 u78 78),Z1372,Z1372⟩,⟨Z2196,(R Z5978 u68 68),Z2196,Z2196⟩,⟨Z2923,(R Z7650 u28 28),Z2923,Z2923⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4594,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5347 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6634,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z327 71),Z3550,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,Z4822,Z1049,Z1049⟩,⟨Z1908,Z5547,Z1908,Z1908⟩,⟨Z2642,Z6899,Z2642,Z2642⟩⟩,⟨⟨(R Z488 u78 78),Z3789,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u84 Z1209 84),(R Z4945 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u100 Z2061 100),Z5755,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2816 126),(R Z7289 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4099 u78 78),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1423,(R Z5038 u78 78),Z1423,Z1423⟩,⟨(R Z2239 u108 108),Z6074,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z2953 121),(R Z7812 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z895,Z4674,Z895,Z895⟩,⟨Z1744,Z5388,Z1744,Z1744⟩,⟨Z2504,(R (R Z6744 u68 68) u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z343 7),Z3642,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z4861,Z1079,Z1079⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5603 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2664,(R Z6988 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z520,Z3829,Z520,Z520⟩,⟨(R u121 Z1271 121),(R Z4964 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z2853 127),Z7439,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4258,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5199,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,Z6250,Z2295,Z2295⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3436,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z935,(R Z4741 u78 78),Z935,Z935⟩,⟨(R Z1788 u36 36),(R Z5436 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2542 121),(R Z6791 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3707,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z4886,Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z5621 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u100 Z2704 100),Z7084,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z548,Z3868,Z548,Z548⟩,⟨(R Z1337 u94 94),(R (R Z4984 u78 78) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2140,Z5811,Z2140,Z2140⟩,⟨Z2888,(R Z7508 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z748 71),Z4394,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,(R Z5239 u96 96),Z1558,Z1558⟩,⟨(R Z2346 u125 125),Z6330,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R Z3259 u125 125) 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z807 u78 78) u96 96),Z4530,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1659,Z5318,Z1659,Z1659⟩,⟨(R u127 Z2433 127),(R Z6558 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3505,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1009 84),Z4793,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u108 108),(R Z5513 u96 96),(R (R u100 (R Z1870 u68 68) 100) u108 108),(R (R u100 (R Z1870 u68 68) 100) u108 108)⟩,⟨Z2610,Z6887,Z2610,Z2610⟩⟩,⟨⟨Z461,Z3757,Z461,Z461⟩,⟨(R u71 Z1175 71),(R Z4931 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5648 u96 96),Z2030,Z2030⟩,⟨(R Z2767 u125 125),Z7242,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z597 u68 68) u108 108),Z4042,(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨Z1378,(R Z5022 u78 78),Z1378,Z1378⟩,⟨Z2210,(R Z5998 u68 68),Z2210,Z2210⟩,⟨Z2928,(R Z7728 u108 108),Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4607,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,Z5363,Z1718,Z1718⟩,⟨(R (R Z2475 u46 46) u64 64),Z6678,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3606,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1054,(R Z4829 u96 96),Z1054,Z1054⟩,⟨(R Z1919 u69 69),Z5556,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2649,(R Z6922 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R Z492 u78 78),Z3803,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u84 Z1221 84),(R Z4949 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u100 Z2068 100),Z5759,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2826,Z7323,Z2826,Z2826⟩⟩,⟨⟨(R Z651 u69 69),(R Z4107 u78 78),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u84 Z1435 84),(R Z5043 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2245,Z6094,Z2245,Z2245⟩,⟨(R u121 Z2961 121),(R Z7829 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3386,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z902 84),Z4694,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1751 100),Z5401,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3649,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,Z4865,Z1088,Z1088⟩,⟨Z1957,(R Z5608 u96 96),Z1957,Z1957⟩,⟨Z2668,Z7038,Z2668,Z2668⟩⟩,⟨⟨Z526,Z3837,Z526,Z526⟩,⟨(R u121 Z1279 121),(R Z4970 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z5793,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z2859 127),Z7453,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4278,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5205,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6270,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3445,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),(R Z4745 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1793 100),(R Z5440 u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2550 121),(R Z6830 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3713,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z4891,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),(R Z5628 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 Z2709 100),(R Z7129 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z555,(R Z3923 u96 96),Z555,Z555⟩,⟨Z1341,(R (R Z4988 u78 78) u96 96),Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),Z5840,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7580,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z759,(R Z4426 u96 96),Z759,Z759⟩,⟨(R Z1577 u63 63),(R Z5243 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2382 126),Z6346,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3291 126) 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4554,Z811,Z811⟩,⟨Z1680,Z5335,Z1680,Z1680⟩,⟨Z2438,Z6594,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z314 7),Z3521,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z4800 u96 96),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1893,(R Z5517 u96 96),Z1893,Z1893⟩,⟨Z2619,(R Z6891 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z469,Z3763,Z469,Z469⟩,⟨Z1198,(R Z4935 u78 78),Z1198,Z1198⟩,⟨Z2050,Z5712,Z2050,Z2050⟩,⟨(R u126 Z2800 126),(R Z7255 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z609,(R Z4058 u78 78),Z609,Z609⟩,⟨Z1387,(R Z5026 u78 78),Z1387,Z1387⟩,⟨Z2228,(R Z6018 u68 68),Z2228,Z2228⟩,⟨(R u57 Z2940 57),(R Z7752 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,Z4626,Z873,Z873⟩,⟨Z1732,Z5376,Z1732,Z1732⟩,⟨(R (R Z2480 u46 46) u64 64),Z6710,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3611,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,(R Z4833 u96 96),Z1067,Z1067⟩,⟨(R Z1923 u69 69),Z5574,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2656,(R Z6936 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z499,Z3818,Z499,Z499⟩,⟨Z1235,(R Z4955 u78 78),Z1235,Z1235⟩,⟨Z2072,Z5771,Z2072,Z2072⟩,⟨Z2832,(R Z7407 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z657,Z4190,Z657,Z657⟩,⟨(R u30 Z1455 30),(R Z5048 u78 78),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2252,Z6178,Z2252,Z2252⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7849 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4714,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,Z5409,Z1755,Z1755⟩,⟨(R u57 Z2518 57),(R Z6780 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z386 u68 68),Z3665,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1108,Z4871,Z1108,Z1108⟩,⟨Z1968,(R Z5612 u96 96),Z1968,Z1968⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7058 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z538,Z3858,Z538,Z538⟩,⟨(R u30 Z1293 30),(R Z4974 u78 78),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u121 Z2119 121),Z5799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z2865 127),Z7463,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4318 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5214,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2330,Z6290,Z2330,Z2330⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨Z269,Z3469,Z269,Z269⟩,⟨(R u84 Z948 84),(R Z4749 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1799 100),Z5468,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2576,(R (R Z6846 u28 28) u68 68),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z431 65),Z3727,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z4896,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5633 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2719,(R Z7134 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z564,Z3986,Z564,Z564⟩,⟨Z1361,(R Z5006 u78 78),Z1361,Z1361⟩,⟨Z2180,Z5855,Z2180,Z2180⟩,⟨Z2909,(R Z7595 u28 28),Z2909,Z2909⟩⟩,⟨⟨Z770,(R Z4438 u96 96),Z770,Z770⟩,⟨Z1591,Z5270,Z1591,Z1591⟩,⟨(R Z2396 u78 78),Z6418,(R Z2396 u78 78),(R Z2396 u78 78)⟩,(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3246 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,(R Z4449 u96 96),Z777,Z777⟩,⟨(R u127 Z1598 127),Z5283,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2422 u63 63),Z6506,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3489,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u84 Z997 84),Z4778,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1850 100),Z5478,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6878 u68 68) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z447,Z3737,Z447,Z447⟩,⟨(R u71 Z1163 71),(R Z4923 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R Z5639 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7191,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z575,Z4014,Z575,Z575⟩,⟨(R Z1366 u28 28),(R Z5012 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2188 u108 108),(R Z5966 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2916,(R Z7627 u108 108),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z3304 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z4575,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5344 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2446 127),Z6622,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3546,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,Z4817,Z1032,Z1032⟩,⟨Z1902,Z5544,Z1902,Z1902⟩,⟨Z2634,Z6896,Z2634,Z2634⟩⟩,⟨⟨Z482,Z3782,Z482,Z482⟩,⟨Z1206,(R Z4942 u78 78),Z1206,Z1206⟩,⟨(R u100 Z2057 100),Z5745,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z2812 126),(R Z7279 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z638,(R Z4083 u78 78),Z638,Z638⟩,⟨Z1392,(R Z5034 u78 78),Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z6042,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z2949 121),(R Z7766 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4654,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1740 100),Z5384,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2501 u108 108),(R Z6731 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z3632,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,Z4855,Z1076,Z1076⟩,⟨Z1937,(R Z5598 u96 96),Z1937,Z1937⟩,⟨Z2661,Z6962,Z2661,Z2661⟩⟩,⟨⟨Z517,Z3826,Z517,Z517⟩,⟨(R u121 Z1265 121),(R Z4961 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2080,Z5777,Z2080,Z2080⟩,⟨(R Z2850 u63 63),(R Z7419 u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u30 Z666 30),Z4234,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1490,Z5194,Z1490,Z1490⟩,⟨(R Z2264 u36 36),Z6234,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3427,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,(R Z4737 u78 78),Z915,Z915⟩,⟨Z1765,(R Z5432 u96 96),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6787 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3691,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u94 94),Z4883,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,(R Z5618 u96 96),Z1975,Z1975⟩,⟨(R u84 Z2699 84),Z7079,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z545,Z3863,Z545,Z545⟩,⟨Z1322,(R (R Z4981 u78 78) u96 96),Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z5807,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2878,Z7482,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z742 71),Z4358,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,(R Z5236 u96 96),Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6318,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3256 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z791,(R Z4455 u96 96),Z791,Z791⟩,⟨Z1614,Z5304,Z1614,Z1614⟩,⟨Z2428,(R Z6542 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3500,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u84 Z1003 84),Z4789,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5510 u96 96),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨Z2605,Z6884,Z2605,Z2605⟩⟩,⟨⟨Z457,Z3752,Z457,Z457⟩,⟨(R u71 Z1171 71),(R Z4928 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5644 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,(R Z7211 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),Z4030,(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨Z1373,(R Z5017 u78 78),Z1373,Z1373⟩,⟨Z2198,(R Z5986 u68 68),Z2198,Z2198⟩,⟨Z2925,(R Z7683 u108 108),Z2925,Z2925⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4598,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5348 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6646,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z328 71),Z3564,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1050,Z4824,Z1050,Z1050⟩,⟨Z1909,Z5549,Z1909,Z1909⟩,⟨Z2645,Z6900,Z2645,Z2645⟩⟩,⟨⟨(R Z489 u78 78),Z3799,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1212,(R Z4946 u78 78),Z1212,Z1212⟩,⟨(R u100 Z2062 100),Z5756,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2818 126),Z7290,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4102 u78 78),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u84 Z1428 84),(R Z5039 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2240 u108 108),Z6078,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z2955 121),(R Z7813 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z897,Z4678,Z897,Z897⟩,⟨Z1746,Z5397,Z1746,Z1746⟩,⟨(R Z2505 u108 108),(R Z6746 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),Z3644,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u30 Z1081 30),Z4862,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1951,(R Z5604 u96 96),Z1951,Z1951⟩,⟨Z2665,(R Z6999 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,⟨(R u121 Z1274 121),(R (R Z4966 u78 78) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z5783,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2855,(R Z7446 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z713 7),(R Z4261 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5201,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2310,(R Z6254 u28 28),Z2310,Z2310⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3437,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z938 u20 20),(R Z4742 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1789 u36 36),(R Z5437 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2544 121),(R Z6807 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3708,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z4887,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R Z5622 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u84 Z2705 84),Z7107,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨Z1338,(R (R Z4985 u78 78) u96 96),Z1338,Z1338⟩,⟨Z2145,Z5814,Z2145,Z2145⟩,⟨Z2897,(R Z7518 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z749 71),Z4402,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1559,(R Z5240 u96 96),Z1559,Z1559⟩,⟨(R Z2347 u125 125),(R Z6334 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 (R Z3260 u125 125) 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z4534,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u1 Z1663 1),Z5322,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,(R Z6562 u28 28),Z2434,Z2434⟩⟩,⟨⟨(R u7 Z308 7),Z3506,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1011 84),Z4794,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1871,(R Z5514 u96 96),Z1871,Z1871⟩,⟨Z2611,Z6888,Z2611,Z2611⟩⟩,⟨⟨Z462,Z3759,Z462,Z462⟩,⟨Z1182,(R Z4932 u78 78),Z1182,Z1182⟩,⟨Z2038,(R Z5650 u96 96),Z2038,Z2038⟩,⟨(R Z2769 u125 125),(R Z7244 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z4053 u78 78),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨Z1381,(R Z5023 u78 78),Z1381,Z1381⟩,⟨Z2212,(R Z6002 u68 68),Z2212,Z2212⟩,⟨Z2929,(R Z7734 u28 28),Z2929,Z2929⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4610,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,Z5364,Z1720,Z1720⟩,⟨(R (R Z2477 u46 46) u64 64),Z6682,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3608,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,(R Z4830 u96 96),Z1056,Z1056⟩,⟨(R Z1920 u69 69),Z5570,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2651,(R Z6928 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z493,Z3805,Z493,Z493⟩,⟨Z1224,(R Z4950 u78 78),Z1224,Z1224⟩,⟨(R u100 Z2069 100),Z5768,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2828,Z7344,Z2828,Z2828⟩⟩,⟨⟨Z653,(R Z4109 u78 78),Z653,Z653⟩,⟨(R u84 Z1440 84),(R Z5044 u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2246,Z6122,Z2246,Z2246⟩,⟨(R u121 Z2962 121),Z7830,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨(R u84 Z903 84),Z4698,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1752 100),Z5403,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),(R (R Z6760 u68 68) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z368 71),Z3651,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1093 30),Z4866,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1959,(R Z5609 u96 96),Z1959,Z1959⟩,⟨Z2671,(R Z7043 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z529,Z3839,Z529,Z529⟩,⟨(R u121 Z1280 121),(R Z4971 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z5794,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z2860 127),Z7455,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4286,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5206,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2323,Z6274,Z2323,Z2323⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3446,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z4746 u78 78),Z943,Z943⟩,⟨(R u100 Z1794 100),(R Z5441 u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2551 121),(R Z6831 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3716,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z4892,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z5629 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u84 Z2710 84),(R Z7130 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z557,Z3967,Z557,Z557⟩,⟨Z1355,(R (R Z4989 u78 78) u96 96),Z1355,Z1355⟩,⟨(R Z2160 u58 58),Z5844,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7582,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z764,(R Z4430 u96 96),Z764,Z764⟩,⟨(R Z1578 u63 63),(R Z5244 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u126 Z3292 126) 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),Z4555,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2439 127),Z6602,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3522,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z4807,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1894,(R Z5518 u96 96),Z1894,Z1894⟩,⟨Z2620,Z6892,Z2620,Z2620⟩⟩,⟨⟨Z470,Z3775,Z470,Z470⟩,⟨Z1202,(R Z4937 u78 78),Z1202,Z1202⟩,⟨(R Z2052 u36 36),Z5720,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2803 126),Z7258,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z620,(R (R Z4069 u78 78) u96 96),Z620,Z620⟩,⟨Z1388,(R Z5027 u78 78),Z1388,Z1388⟩,⟨Z2230,(R Z6022 u68 68),Z2230,Z2230⟩,⟨(R u57 Z2941 57),(R Z7753 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,Z4630,Z882,Z882⟩,⟨(R Z1734 u36 36),Z5377,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2482,(R Z6713 u68 68),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z336 7),Z3613,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1070 u69 69),(R Z4834 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨Z2657,Z6937,Z2657,Z2657⟩⟩,⟨⟨Z500,Z3821,Z500,Z500⟩,⟨(R u57 Z1239 57),(R Z4956 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2073 100),Z5772,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2837,Z7408,Z2837,Z2837⟩⟩,⟨⟨(R u30 Z658 30),(R Z4202 u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1461,(R Z5049 u78 78),Z1461,Z1461⟩,⟨Z2254,Z6202,Z2254,Z2254⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7851 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3417,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4722,Z907,Z907⟩,⟨Z1756,Z5410,Z1756,Z1756⟩,⟨(R u57 Z2521 57),(R Z6782 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z387,Z3670,Z387,Z387⟩,⟨Z1109,Z4872,Z1109,Z1109⟩,⟨Z1971,(R Z5613 u96 96),Z1971,Z1971⟩,⟨Z2693,(R Z7064 u108 108),Z2693,Z2693⟩⟩,⟨⟨Z540,Z3859,Z540,Z540⟩,⟨Z1296,(R Z4975 u78 78),Z1296,Z1296⟩,⟨(R u121 Z2121 121),Z5800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 Z2866 127),(R Z7464 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4334,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5222 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2332,Z6294,Z2332,Z2332⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨Z270,Z3470,Z270,Z270⟩,⟨(R u84 Z950 84),(R Z4771 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1808,Z5469,Z1808,Z1808⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6848 u68 68),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z436,Z3729,Z436,Z436⟩,⟨(R u7 Z1148 7),Z4899,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z5634 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2735,(R Z7135 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z569 u28 28),Z3990,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1362 u28 28),(R Z5007 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2183 u108 108),Z5860,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2910,(R Z7596 u28 28),Z2910,Z2910⟩⟩,⟨⟨Z771,(R Z4442 u96 96),Z771,Z771⟩,⟨(R u127 Z1592 127),Z5273,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2401,Z6442,Z2401,Z2401⟩,(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3247 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z779,(R Z4450 u96 96),Z779,Z779⟩,⟨(R Z1600 u96 96),Z5296,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2423,Z6510,Z2423,Z2423⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3491,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u84 Z998 84),Z4782,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1856 100),Z5489,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2589,(R (R Z6879 u68 68) u108 108),Z2589,Z2589⟩⟩,⟨⟨Z452,Z3738,Z452,Z452⟩,⟨(R u71 Z1165 71),(R (R Z4924 u78 78) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5640 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2748,(R Z7192 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z578,Z4018,Z578,Z578⟩,⟨Z1369,(R Z5014 u78 78),Z1369,Z1369⟩,⟨Z2189,(R Z5970 u68 68),Z2189,Z2189⟩,⟨Z2921,(R Z7628 u108 108),Z2921,Z2921⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4578,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5345 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2449,Z6626,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z321 71),Z3547,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,Z4820,Z1044,Z1044⟩,⟨Z1903,Z5545,Z1903,Z1903⟩,⟨Z2635,(R Z6897 u108 108),Z2635,Z2635⟩⟩,⟨⟨Z486,Z3784,Z486,Z486⟩,⟨(R Z1207 u20 20),(R Z4943 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2058,Z5750,Z2058,Z2058⟩,⟨(R u126 Z2813 126),(R Z7287 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z641,(R Z4086 u78 78),Z641,Z641⟩,⟨Z1393,(R Z5036 u78 78),Z1393,Z1393⟩,⟨(R Z2237 u108 108),(R Z6062 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z2951 121),(R Z7768 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z892 84),Z4662,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1741 100),Z5385,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2502 u108 108),(R Z6733 u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z3633,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z4857,Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5599 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2662,(R Z6978 u108 108),Z2662,Z2662⟩⟩,⟨⟨Z518,Z3827,Z518,Z518⟩,⟨(R u121 Z1268 121),(R Z4962 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨(R Z2851 u63 63),Z7421,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z705,Z4246,Z705,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5195 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2266 u36 36),Z6238,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3428,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z917,(R (R Z4738 u78 78) u96 96),Z917,Z917⟩,⟨Z1782,(R Z5433 u96 96),Z1782,Z1782⟩,⟨(R u121 Z2538 121),(R Z6788 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3694,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1127 u94 94),Z4884,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1976,(R Z5619 u96 96),Z1976,Z1976⟩,⟨(R u84 Z2701 84),Z7080,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z546,Z3864,Z546,Z546⟩,⟨Z1328,(R (R Z4982 u78 78) u96 96),Z1328,Z1328⟩,⟨Z2131,Z5808,Z2131,Z2131⟩,⟨Z2884,(R Z7483 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z745 71),Z4362,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,(R Z5237 u96 96),Z1554,Z1554⟩,⟨(R Z2344 u125 125),Z6322,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3257 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z802,(R Z4458 u96 96),Z802,Z802⟩,⟨(R u30 Z1620 30),(R Z5314 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2429,(R Z6546 u28 28),Z2429,Z2429⟩⟩,⟨⟨(R u7 Z304 7),Z3501,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1005 84),Z4790,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5511 u96 96),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2607,Z6885,Z2607,Z2607⟩⟩,⟨⟨Z458,Z3754,Z458,Z458⟩,⟨(R u71 Z1172 71),(R Z4929 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z5645 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2764,(R Z7223 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z595 u108 108),Z4034,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1375,(R Z5018 u78 78),Z1375,Z1375⟩,⟨Z2204,(R (R Z5990 u28 28) u68 68),Z2204,Z2204⟩,⟨Z2926,Z7697,Z2926,Z2926⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3322,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z851 65),Z4602,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5349 u96 96),Z1706,Z1706⟩,⟨Z2463,Z6654,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z329 71),Z3572,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1051,(R Z4827 u96 96),Z1051,Z1051⟩,⟨Z1911,Z5552,Z1911,Z1911⟩,⟨Z2646,Z6902,Z2646,Z2646⟩⟩,⟨⟨Z490,Z3800,Z490,Z490⟩,⟨(R u84 Z1215 84),(R Z4947 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2064,Z5757,Z2064,Z2064⟩,⟨Z2821,(R Z7297 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z4103 u78 78),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u84 Z1429 84),(R Z5040 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨(R u121 Z2956 121),(R Z7827 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3384,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z899,Z4682,Z899,Z899⟩,⟨(R u100 Z1749 100),Z5398,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2506 u108 108),(R Z6749 u68 68),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3645,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,Z4863,Z1082,Z1082⟩,⟨Z1952,(R Z5605 u96 96),Z1952,Z1952⟩,⟨Z2666,Z7001,Z2666,Z2666⟩⟩,⟨⟨Z523,Z3833,Z523,Z523⟩,⟨(R u121 Z1276 121),(R Z4968 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z5786,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z2856 127),(R (R Z7449 u28 28) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4262 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),Z5202,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6262,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3441,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z4743 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1790 u36 36),(R Z5438 u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),(R Z6809 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3710,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),Z4889,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5623 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u84 Z2707 84),(R Z7108 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,⟨(R Z1339 u94 94),(R (R Z4986 u78 78) u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2151,Z5835,Z2151,Z2151⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7548 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4410,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1565,(R Z5241 u96 96),Z1565,Z1565⟩,⟨(R u126 Z2377 126),Z6338,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 (R Z3261 u125 125) 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z809 u96 96),Z4546,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1666 1),(R Z5327 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2435 127),Z6570,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3517,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1014 84),Z4796,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1879,(R Z5515 u96 96),Z1879,Z1879⟩,⟨Z2612,Z6889,Z2612,Z2612⟩⟩,⟨⟨Z464,Z3760,Z464,Z464⟩,⟨Z1191,(R Z4933 u78 78),Z1191,Z1191⟩,⟨Z2044,Z5708,Z2044,Z2044⟩,⟨(R Z2770 u125 125),(R Z7248 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z599,(R Z4055 u78 78),Z599,Z599⟩,⟨Z1384,(R Z5024 u78 78),Z1384,Z1384⟩,⟨Z2213,(R Z6006 u68 68),Z2213,Z2213⟩,⟨Z2930,(R (R Z7737 u28 28) u108 108),Z2930,Z2930⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z4614,Z859,Z859⟩,⟨Z1729,Z5373,Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6690 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3609,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1058,(R Z4831 u96 96),Z1058,Z1058⟩,⟨(R Z1921 u69 69),Z5572,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2652,Z6933,Z2652,Z2652⟩⟩,⟨⟨Z496,Z3806,Z496,Z496⟩,⟨(R u84 Z1227 84),(R Z4952 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2070,Z5769,Z2070,Z2070⟩,⟨Z2829,(R Z7393 u108 108),Z2829,Z2829⟩⟩,⟨⟨Z654,(R Z4110 u78 78),Z654,Z654⟩,⟨(R Z1443 u96 96),(R Z5045 u78 78),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2248,(R Z6130 u28 28),Z2248,Z2248⟩,⟨(R u121 Z2963 121),(R Z7837 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3390,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4702,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1753 100),Z5405,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2515 57),(R Z6762 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3661,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,Z4869,Z1103,Z1103⟩,⟨Z1963,(R Z5610 u96 96),Z1963,Z1963⟩,⟨Z2677,(R Z7049 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z531,Z3840,Z531,Z531⟩,⟨Z1282,(R Z4972 u78 78),Z1282,Z1282⟩,⟨(R u121 Z2115 121),Z5796,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z2862 127),(R Z7457 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4302,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5209 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2325,Z6282,Z2325,Z2325⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨Z267,Z3447,Z267,Z267⟩,⟨(R u84 Z945 84),(R Z4747 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1796 100),Z5462,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2556,(R Z6833 u68 68),Z2556,Z2556⟩⟩,⟨⟨(R u65 Z428 65),Z3719,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z4894,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5630 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z7132 u28 28),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z559,(R Z3974 u78 78),Z559,Z559⟩,⟨Z1358,(R Z5002 u78 78),Z1358,Z1358⟩,⟨(R (R Z2161 u46 46) u58 58),Z5845,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2905,(R Z7590 u28 28),Z2905,Z2905⟩⟩,⟨⟨Z765,(R Z4434 u96 96),Z765,Z765⟩,⟨(R Z1579 u63 63),(R Z5245 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2388 126),Z6374,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4562,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5341 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2441 127),Z6606,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z4809,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1897,(R Z5519 u96 96),Z1897,Z1897⟩,⟨Z2623,Z6893,Z2623,Z2623⟩⟩,⟨⟨Z476,Z3776,Z476,Z476⟩,⟨(R Z1203 u20 20),(R Z4938 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2053 u36 36),Z5721,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2806 126),(R Z7261 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z621,(R (R Z4070 u78 78) u96 96),Z621,Z621⟩,⟨Z1389,(R Z5030 u78 78),Z1389,Z1389⟩,⟨Z2232,(R Z6026 u68 68),Z2232,Z2232⟩,⟨(R u57 Z2945 57),(R Z7757 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),Z4638,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1735 u36 36),Z5379,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2488,(R Z6716 u68 68),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z337 7),Z3619,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1072 u69 69),(R Z4835 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1925,Z5578,Z1925,Z1925⟩,⟨Z2658,(R Z6942 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,⟨(R u57 Z1248 57),(R Z4957 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2074 100),Z5774,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2838,Z7409,Z2838,Z2838⟩⟩,⟨⟨(R u30 Z660 30),Z4218,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1484,(R Z5051 u78 78),Z1484,Z1484⟩,⟨Z2255,Z6214,Z2255,Z2255⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3422,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z4734 u78 78),Z908,Z908⟩,⟨Z1757,Z5415,Z1757,Z1757⟩,⟨(R u57 Z2522 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3672,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,Z4873,Z1114,Z1114⟩,⟨Z1972,(R Z5614 u96 96),Z1972,Z1972⟩,⟨(R u100 Z2695 100),(R Z7072 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z541,Z3860,Z541,Z541⟩,⟨(R u30 Z1305 30),(R Z4976 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u121 Z2123 121),Z5802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 Z2868 127),Z7465,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4342,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5229,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2334,Z6298,Z2334,Z2334⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨Z285,Z3471,Z285,Z285⟩,⟨(R u84 Z952 84),Z4774,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1817,Z5471,Z1817,Z1817⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6850 u68 68),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z440,Z3732,Z440,Z440⟩,⟨(R u7 Z1149 7),Z4901,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R Z5635 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7158,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z570 u28 28),Z3994,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1363 u28 28),(R Z5008 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2185 u108 108),Z5866,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2911,Z7597,Z2911,Z2911⟩⟩,⟨⟨Z774,(R Z4445 u96 96),Z774,Z774⟩,⟨(R u127 Z1594 127),Z5275,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2402,Z6462,Z2402,Z2402⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3254 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z780,(R Z4451 u96 96),Z780,Z780⟩,⟨(R u30 Z1608 30),Z5298,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2426 u63 63),Z6526,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z296 u69 69),Z3495,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1000 84),Z4784,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5492,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2592,(R (R Z6880 u68 68) u108 108),Z2592,Z2592⟩⟩,⟨⟨Z453,Z3739,Z453,Z453⟩,⟨(R u71 Z1167 71),(R Z4926 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5641 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2757,(R Z7198 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z584,Z4022,Z584,Z584⟩,⟨Z1370,(R Z5015 u78 78),Z1370,Z1370⟩,⟨Z2194,(R Z5974 u68 68),Z2194,Z2194⟩,⟨Z2922,(R Z7639 u108 108),Z2922,Z2922⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z5346 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z6630,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z322 71),Z3548,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,Z4821,Z1046,Z1046⟩,⟨Z1905,Z5546,Z1905,Z1905⟩,⟨Z2637,Z6898,Z2637,Z2637⟩⟩,⟨⟨(R Z487 u78 78),Z3786,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1208 u20 20),(R Z4944 u78 78),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2059,Z5754,Z2059,Z2059⟩,⟨(R u126 Z2815 126),(R Z7288 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z644,(R Z4094 u78 78),Z644,Z644⟩,⟨(R u84 Z1422 84),(R Z5037 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2238 u108 108),Z6070,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z2952 121),Z7809,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z894 84),Z4666,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1743,Z5387,Z1743,Z1743⟩,⟨(R Z2503 u108 108),(R (R Z6738 u28 28) u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),Z3635,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1078 30),Z4859,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5602 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2663,Z6983,Z2663,Z2663⟩⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,⟨(R u121 Z1270 121),(R Z4963 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5780,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2852,(R Z7424 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z707 7),Z4254,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5197,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2267 u36 36),Z6242,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3430,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z932,(R Z4740 u78 78),Z932,Z932⟩,⟨(R Z1787 u36 36),(R Z5434 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2541 121),(R (R Z6789 u68 68) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z404 1),Z3696,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1128 u94 94),Z4885,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,(R Z5620 u96 96),Z1977,Z1977⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7083,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z547,Z3866,Z547,Z547⟩,⟨(R Z1336 u94 94),(R (R Z4983 u78 78) u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨Z2885,(R Z7484 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z746 71),(R Z4370 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,(R Z5238 u96 96),Z1556,Z1556⟩,⟨(R Z2345 u125 125),Z6326,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R Z3258 u125 125) 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4462 u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5317,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2430 127),(R Z6550 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3503,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1007 84),Z4792,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u108 108),(R Z5512 u96 96),(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R u100 (R Z1869 u68 68) 100) u108 108)⟩,⟨Z2608,Z6886,Z2608,Z2608⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R u71 Z1174 71),(R Z4930 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5647 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2766 u125 125),Z7240,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),Z4038,(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨Z1376,(R Z5019 u78 78),Z1376,Z1376⟩,⟨Z2207,(R Z5994 u68 68),Z2207,Z2207⟩,⟨Z2927,Z7699,Z2927,Z2927⟩⟩⟩,⟨⟨⟨Z35,Z3323,Z35,Z35⟩,⟨(R u65 Z853 65),Z4606,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5350 u96 96),Z1712,Z1712⟩,⟨Z2472,Z6666,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z330 71),Z3579,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1053,(R Z4828 u96 96),Z1053,Z1053⟩,⟨Z1914,Z5555,Z1914,Z1914⟩,⟨Z2647,Z6906,Z2647,Z2647⟩⟩,⟨⟨(R Z491 u78 78),Z3801,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u84 Z1220 84),(R Z4948 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u100 Z2067 100),Z5758,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2825,(R Z7303 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z4105 u78 78),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u84 Z1434 84),(R Z5042 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2243,(R Z6086 u108 108),Z2243,Z2243⟩,⟨(R u121 Z2957 121),(R Z7828 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4686,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1750 100),Z5400,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2507,(R Z6753 u68 68),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z363 71),Z3647,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1087 30),Z4864,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1954,(R Z5606 u96 96),Z1954,Z1954⟩,⟨Z2667,(R Z7032 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z525,Z3835,Z525,Z525⟩,⟨(R u121 Z1277 121),(R Z4969 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5791,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2857,(R Z7451 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z716 7),(R Z4263 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5203,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6266,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3443,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),(R Z4744 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1791,(R Z5439 u96 96),Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R (R Z6814 u68 68) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3712,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),Z4890,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),(R Z5626 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7118 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z553,Z3895,Z553,Z553⟩,⟨(R Z1340 u94 94),(R (R Z4987 u78 78) u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5838,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7562 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z758,Z4414,Z758,Z758⟩,⟨Z1574,(R Z5242 u96 96),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z6342,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3263 u125 125) 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4553,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u1 Z1672 1),Z5331,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2437 127),Z6574,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z312 7),Z3519,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4797,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1885,(R Z5516 u96 96),Z1885,Z1885⟩,⟨Z2613,Z6890,Z2613,Z2613⟩⟩,⟨⟨Z466,Z3762,Z466,Z466⟩,⟨Z1197,(R Z4934 u78 78),Z1197,Z1197⟩,⟨Z2046,Z5709,Z2046,Z2046⟩,⟨(R Z2771 u125 125),(R (R Z7253 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z606,(R Z4057 u78 78),Z606,Z606⟩,⟨Z1385,(R Z5025 u78 78),Z1385,Z1385⟩,⟨Z2226,(R Z6010 u68 68),Z2226,Z2226⟩,⟨(R u57 Z2939 57),(R Z7739 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z4622,Z864,Z864⟩,⟨Z1731,Z5375,Z1731,Z1731⟩,⟨(R Z2479 u64 64),Z6702,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z334,Z3610,Z334,Z334⟩,⟨Z1060,(R Z4832 u96 96),Z1060,Z1060⟩,⟨(R Z1922 u69 69),Z5573,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2655,Z6935,Z2655,Z2655⟩⟩,⟨⟨Z497,Z3808,Z497,Z497⟩,⟨(R Z1232 u96 96),(R (R Z4953 u78 78) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2071,Z5770,Z2071,Z2071⟩,⟨Z2831,Z7404,Z2831,Z2831⟩⟩,⟨⟨(R u30 Z655 30),(R Z4114 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1447,(R Z5047 u78 78),Z1447,Z1447⟩,⟨Z2249,(R Z6154 u108 108),Z2249,Z2249⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7838 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),Z4710,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1754 100),Z5406,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2516 57),(R Z6770 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3663,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1105,Z4870,Z1105,Z1105⟩,⟨Z1965,(R Z5611 u96 96),Z1965,Z1965⟩,⟨(R (R Z2689 u20 20) u36 36),Z7051,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z535,Z3854,Z535,Z535⟩,⟨Z1288,(R Z4973 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2117 121),Z5798,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2863,Z7459,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z723 7),Z4306,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5212,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2326,Z6286,Z2326,Z2326⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨Z268,Z3449,Z268,Z268⟩,⟨(R u84 Z947 84),(R Z4748 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1797 100),Z5464,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2560,(R (R (R Z6844 u28 28) u68 68) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z430 65),Z3725,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),Z4895,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5632 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R (R Z7133 u28 28) u108 108),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z561,Z3982,Z561,Z561⟩,⟨Z1359,(R Z5003 u78 78),Z1359,Z1359⟩,⟨(R (R Z2162 u46 46) u58 58),Z5850,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2908,(R (R Z7593 u28 28) u108 108),Z2908,Z2908⟩⟩,⟨⟨Z769,(R Z4437 u96 96),Z769,Z769⟩,⟨Z1590,Z5268,Z1590,Z1590⟩,⟨(R u126 Z2391 126),Z6378,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3301 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),Z4566,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),(R Z5342 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2443 127),Z6610,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3525,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4813 u96 96),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1899,Z5539,Z1899,Z1899⟩,⟨Z2629,Z6894,Z2629,Z2629⟩⟩,⟨⟨Z480,Z3778,Z480,Z480⟩,⟨(R Z1204 u20 20),(R (R Z4939 u78 78) u96 96),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2054,Z5722,Z2054,Z2054⟩,⟨(R u126 Z2807 126),Z7272,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z625,(R Z4081 u78 78),Z625,Z625⟩,⟨Z1390,(R Z5031 u78 78),Z1390,Z1390⟩,⟨Z2233,Z6030,Z2233,Z2233⟩,⟨(R u57 Z2947 57),(R Z7761 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z886 u20 20),Z4642,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1738 u36 36),Z5380,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2489,(R Z6720 u68 68),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z338 7),Z3620,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1073 u69 69),(R Z4836 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1928,Z5579,Z1928,Z1928⟩,⟨Z2659,(R Z6955 u108 108),Z2659,Z2659⟩⟩,⟨⟨Z514,Z3824,Z514,Z514⟩,⟨(R u57 Z1250 57),(R Z4959 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2075 100),Z5775,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2847 u63 63),(R Z7413 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z663,Z4226,Z663,Z663⟩,⟨Z1485,(R Z5052 u78 78),Z1485,Z1485⟩,⟨Z2258,(R Z6218 u108 108),Z2258,Z2258⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z4735 u78 78),Z909,Z909⟩,⟨Z1758,(R Z5418 u96 96),Z1758,Z1758⟩,⟨(R u57 Z2524 57),(R Z6784 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3675,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1123 u94 94),Z4874,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1973,(R Z5615 u96 96),Z1973,Z1973⟩,⟨(R u84 Z2696 84),Z7077,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z543,Z3861,Z543,Z543⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4977 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2125 121),Z5803,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 Z2869 127),(R Z7470 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4346,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5230,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2336,Z6306,Z2336,Z2336⟩,Z3071⟩⟩,⟨⟨⟨Z289,Z3472,Z289,Z289⟩,⟨Z961,Z4775,Z961,Z961⟩,⟨(R u100 Z1845 100),Z5476,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2584 u58 58),(R Z6853 u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z441,Z3733,Z441,Z441⟩,⟨(R u71 Z1158 71),(R Z4921 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R Z5636 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7164,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z571 u28 28),(R Z3998 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1364 u28 28),(R Z5009 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2186 u108 108),(R Z5954 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2912,Z7599,Z2912,Z2912⟩⟩,⟨⟨Z775,(R Z4446 u96 96),Z775,Z775⟩,⟨(R u127 Z1595 127),Z5278,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2408,Z6486,Z2408,Z2408⟩,(R u127 Z3242 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39047 ok39047)
