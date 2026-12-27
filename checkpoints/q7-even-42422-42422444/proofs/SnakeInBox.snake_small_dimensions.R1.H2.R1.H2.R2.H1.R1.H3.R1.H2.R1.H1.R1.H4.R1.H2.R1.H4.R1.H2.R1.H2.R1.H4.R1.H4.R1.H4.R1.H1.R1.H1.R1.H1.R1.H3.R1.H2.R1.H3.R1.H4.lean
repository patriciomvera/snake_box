import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s39257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 8191147093527231856678) (lf 57349)) (node (lf 864779649745649808) (lf 1144037459715145824) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15637995717) (lf 981886979388424244) (lf 15637995717) (lf 15637995717)) (node (lf 65428391780423) (lf 6272631650169745866760) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 79174032212100) (lf 774704900767711243) (lf 936857586492899398) (lf 79174032212100)) (node (lf 12550774955) (lf 8486340029205837201436) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 981890277923356726) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 6272568601973985820684) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 981879282806915083) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607889) (lf 864793387331960872) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748119) (lf 8265123232001670463546) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531562716496056) (lf 855785094202769428) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407060603027) (lf 981886982408585274) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117051) (lf 7084387488397454164012) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826911) (lf 8855446079352376918102) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8191246163922941165590) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3408225) (lf 7969885243834116915238) (lf 1597573)) (node (lf 11476983971) (lf 837755296490520604) (lf 11476983971) (lf 11476983971)) (node (lf 15638077577) (lf 963882476215304244) (lf 15638077577) (lf 15638077577)) (node (lf 1071984270166769830) (lf 828759097586614280) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 95117487743109) (lf 981870486713761803) (lf 7969930296323065118788) (lf 95117487743109)) (node (lf 95119232770189) (lf 9150539909450900865052) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 1080980466318344246) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192074449) (lf 8560036924712169029644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 112159246352436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 1144019866924613672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798001593970114710) (lf 9371900858127027437632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 8560226080294565445652) (lf 3162371) (lf 3162371))) (node (node (lf 2214830093) (lf 1035933476472012864) (lf 2214830093) (lf 2214830093)) (node (lf 869299194036617376) (lf 7822338316140471222316) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862871) (lf 9150621011627589025888) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391789) (lf 6494001599448057430048) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 855785096081817648) (lf 1409392645)) (node (lf 56628540137507) (lf 8043555121041219354652) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 1035945568885194804) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803303) (lf 8560145008904202862600) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187975) (lf 9328558120) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 94561624227880) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1144040757645852726) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 3691175955) (lf 131950724382772) (lf 3691175955) (lf 3691175955)) (node (lf 105015911276699) (lf 1117010363385823272) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930391) (lf 9372062987713613070400) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260681) (lf 6125057705276382412822) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 1035944471588290644) (lf 6375612447) (lf 6375612447)) (node (lf 945866985711370435) (lf 8855401020266358947884) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 53332690018385) (lf 5534689829625983565832) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 1071957877122252832) (lf 3277119) (lf 3277119)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 8781623053369664536624) (lf 7231862348606289805445)) (node (lf 57727649128487) (lf 1116978477548339228) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 1117024657037197364) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 5903624713299868942348) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 131948911853575) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446959) (lf 116553870114856) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544182333624451366932) (lf 8486421110491804434490) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130775) (lf 6272631656766815633428) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959255) (lf 123154362794038) (lf 5972959255) (lf 5972959255)) (node (lf 434205) (lf 1008900880973856812) (lf 434205) (lf 434205)) (node (lf 122610245066955) (lf 9150548947436481200212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7969786155846221561878) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 1144031962157006934) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 9372062976718496792620) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 7305586267904576503816) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342667) (lf 7969786163542802956324) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3359067) (lf 882806693175001126) (lf 548869)) (node (lf 1008911880453079184) (lf 1117019160485757030) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027382921) (lf 1116994970222805044) (lf 14027382921) (lf 14027382921)) (node (lf 135805726957799) (lf 7969732104954111623176) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 352267) (lf 85770967105564) (lf 936859785516154954) (lf 352267)) (node (lf 6862972516324592599178) (lf 7527136358968959959068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 1144019866924613686) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452495) (lf 7674521151578461880332) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1543675923) (lf 1080958476085461003) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 981886979388424232) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441649815) (lf 9371927876426256826426) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640414) (lf 936849887495585812) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120409073868947) (lf 1035930177937129530) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 8043618180232095678508) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690001999) (lf 9371981935014948159574) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 8560262110191096102934) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3424615) (lf 8191291208715307974694) (lf 1204363)) (node (lf 1351717) (lf 1008892084880736284) (lf 1351717) (lf 1351717)) (node (lf 1044949476048404616) (lf 1080976068271767604) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1908841) (lf 8191147077034557440008) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 1035913685262712860) (lf 8781650087062056714310) (lf 112711552966797)) (node (lf 96768634470540) (lf 9150566931048665137180) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101206735) (lf 1035945568885194806) (lf 15101206735) (lf 15101206735)) (node (lf 132507124957392) (lf 855785093665898508) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5704491029) (lf 116553870114827) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503480342) (lf 1117004865827602472) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401685) (lf 9371909865326282195008) (lf 5973401685) (lf 5973401685)) (node (lf 3252619) (lf 8781650059574266019860) (lf 3252619) (lf 3252619))) (node (node (lf 10805813403) (lf 1144019867529101376) (lf 10805813403) (lf 10805813403)) (node (lf 106115221553312) (lf 9150503889449974857772) (lf 106115221553312) (lf 106115221553312)) (node (lf 122610245099679) (lf 9372063005305799114848) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309873) (lf 8560036935707285307424) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 1044936280431722544) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 9150359765465805717532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 1008926169741606964) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974505) (lf 7674737322161552801800) (lf 1974505) (lf 1974505))) (node (node (lf 1302667) (lf 102258474024971) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 954857684640038952) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 7822284280641524072506) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 7674521155976508391444) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838921751) (lf 139646432870407) (lf 5838921751) (lf 5838921751)) (node (lf 104466155454618) (lf 1080983764853276712) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711950553) (lf 9150539935839179931724) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 7969732112650693017622) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1117009264881107028) (lf 4228112407) (lf 4228112407)) (node (lf 11953868503918561476612) (lf 8486484153190006341676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315920) (lf 828743704423596040) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 8560226086891635212320) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3408255) (lf 891817192172601406) (lf 319495)) (node (lf 57727112224777) (lf 954848888547098652) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432077) (lf 918836583665713206) (lf 14027432077) (lf 14027432077)) (node (lf 13503584177088541540398) (lf 6493920523659648335884) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 5435957257) (lf 139647037456424) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446953) (lf 126450682724392) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 8043735281518988918842) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050661371723990) (lf 7674593213570546450452) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5972860937) (lf 131950455947318) (lf 5972860937) (lf 5972860937)) (node (lf 69823350956091) (lf 1144008871808237612) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 8855419056655101018196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408153) (lf 891813891356016662) (lf 3408153) (lf 3408153))) (node (node (lf 6509830173) (lf 1080983766396960858) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 116553870131252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15637979301) (lf 8559964864919107715080) (lf 15637979301) (lf 15637979301)) (node (lf 3211601) (lf 936849888569327652) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 972878685722574886) (lf 286739)) (node (lf 2885984291) (lf 1144040757645852683) (lf 2885984291) (lf 2885984291)) (node (lf 14564335813) (lf 963875879145439284) (lf 14564335813) (lf 14564335813)) (node (lf 135805324288167) (lf 828753600028393480) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1400971) (lf 864776899422322716) (lf 1071971072872398928) (lf 1400971)) (node (lf 26941055131661) (lf 8265006121918684200988) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1008918473160097846) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913489) (lf 7969687071156861091852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 3624304651) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1116994970222805032) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 9371954898024021098554) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310388927) (lf 1071957876316946452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8043618172539877081226) (lf 1116994971229945914) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019321196232862) (lf 9371783753541599313964) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825498701855) (lf 8855446081551400173658) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326247) (lf 8781695096670051434518) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3162479) (lf 8560289140584953397286) (lf 1597587)) (node (lf 11611185285) (lf 1144000075715117084) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 981901273039798324) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 891813890416492552) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980775231620) (lf 1116978477548142603) (lf 8560289163674697580624) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 9150593952646429409308) (lf 3288719403) (lf 3288719403)) (node (lf 14027432081) (lf 1008926169741606966) (lf 14027432081) (lf 14027432081)) (node (lf 132506722107568) (lf 936849886958714892) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 117108525670547) (lf 119855827861556) (lf 117108525670547) (lf 117108525670547)) (node (lf 2031801) (lf 1008922871206674472) (lf 2031801) (lf 2031801)) (node (lf 66526963769429) (lf 9150566950839874437184) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 828750302432985110) (lf 3449251) (lf 3449251))) (node (node (lf 10805813397) (lf 1008918475777507404) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 8265096202707324796972) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579551) (lf 6124949611188743929864) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522869) (lf 8560081971703559094304) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 8560145030894435418160) (lf 11074084997)) (node (lf 1035923583015338118) (lf 864776894657495068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1144034160575987764) (lf 42336231399437) (lf 42336231399437)) (node (lf 1949898) (lf 8560226073697495678984) (lf 1949898) (lf 1949898))) (node (node (lf 1695879) (lf 116557292929064) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1035922479140667432) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 8486367067296275890234) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 828747003763834900) (lf 8523800679) (lf 8523800679))) (node (node (lf 963857191810515078) (lf 102258474139659) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532539) (lf 1117024657037197352) (lf 532539) (lf 532539)) (node (lf 1558297154224275530) (lf 9371909871923351961676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326221) (lf 7674593214670058078230) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 981902372551442443) (lf 10805829783) (lf 10805829783)) (node (lf 13758931139) (lf 8486511174787770613804) (lf 13758931139) (lf 13758931139)) (node (lf 15101321433) (lf 7674512142180183867400) (lf 15101321433) (lf 15101321433)) (node (lf 3211591) (lf 8560289137286418513952) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 9060024331) (lf 999903583229689918) (lf 1368199)) (node (lf 1400875) (lf 1080949679992520732) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1008908577555300406) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538181550126) (lf 7305577262904345001996) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9731940489) (lf 94561624227851) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191824) (lf 102258474139688) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 9150539925943575281722) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 6494019607249497178132) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1261056276323024904) (lf 139646432886795) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 69823216672815) (lf 954857684640120876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794205) (lf 9371954912317672259668) (lf 1794205) (lf 1794205)) (node (lf 3195163) (lf 999900282413105174) (lf 3195163) (lf 3195163))) (node (node (lf 6510092321) (lf 1117012562409111563) (lf 6510092321) (lf 6510092321)) (node (lf 14430036163) (lf 126450682740788) (lf 14430036163) (lf 14430036163)) (node (lf 1605796) (lf 828750301493461000) (lf 1605796) (lf 1605796)) (node (lf 3342673) (lf 8781695104366632828964) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 7969849215037097885734) (lf 1106053)) (node (lf 6644097059) (lf 1144050653854679160) (lf 6644097059) (lf 6644097059)) (node (lf 14564237449) (lf 1080969471201902644) (lf 14564237449) (lf 14564237449)) (node (lf 131407143297191) (lf 7969741112153366380552) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 80999653353768227677749252) (lf 954848891969896476) (lf 1071978769453793374) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 9371810766343270563868) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 963886874261880886) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 6494001588452941152268) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013723795) (lf 105557411659783) (lf 12013723795) (lf 12013723795)) (node (lf 102266595197074) (lf 981890277923356712) (lf 102266595197074) (lf 102266595197074)) (node (lf 8191327264458147414166) (lf 9150666026733141884986) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204243271870) (lf 7969885233938512265236) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214830107) (lf 954868683179196480) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 8265006130714777223212) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424395685918) (lf 9371981937213971415130) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195179) (lf 936849887898239002) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3309935) (lf 936849888971980842) (lf 872488965)) (node (lf 56627600613411) (lf 7084324429206577840156) (lf 56627600613411) (lf 56627600613411)) (node (lf 12175202411205714526218) (lf 1117009263874179124) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1621361844068098088) (lf 999900281473581064) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 647199) (lf 94567060045864) (lf 8781695136252470034526) (lf 647199)) (node (lf 3154468903) (lf 9150666010240467468316) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 1035951066443415606) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 8191264172823892541452) (lf 811059) (lf 811059))) (node (node (lf 116558232961156) (lf 123154631229492) (lf 116558232961156) (lf 116558232961156)) (node (lf 4228341787) (lf 1144030862041055272) (lf 4228341787) (lf 4228341787)) (node (lf 123709622509781) (lf 9371954901322555981888) (lf 123709622509781) (lf 123709622509781)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 963886874261880843) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9371900847131911159852) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918371161129118) (lf 7231754255613330292744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3473719) (lf 936849888300892192) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 7969930285327948841008) (lf 13221601413)) (node (lf 26940786663461) (lf 981870486713958428) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 1144037459110920244) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 8781650052977196253192) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 123154362794024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 3624304680) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 7822338323837052616762) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 7674566191972782178324) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780949) (lf 117656804573238) (lf 2214780949) (lf 2214780949)) (node (lf 532533) (lf 918828887084269612) (lf 532533) (lf 532533)) (node (lf 14967070923) (lf 8043744303011894837332) (lf 14967070923) (lf 14967070923)) (node (lf 3260687) (lf 6494019608349008805910) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 1035945568885194763) (lf 12819095707) (lf 12819095707)) (node (lf 1613957) (lf 9150620983040286703660) (lf 1613957) (lf 1613957)) (node (lf 123710025179297) (lf 5903633718300100444168) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 7674593222366639472676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2751537157) (lf 85770966990876) (lf 936856486981271620) (lf 2751537157)) (node (lf 102816082665643) (lf 7822257242551085383708) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1144016568389681206) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 8191020978444014092300) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 954857688062918700) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 117653515976744) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 8486466146488078221370) (lf 52232641372183) (lf 52232641372183)) (node (lf 136904835801273) (lf 7453277320681902964756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590831888008332066826) (lf 918836587893719098) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608588390430) (lf 1035922479140749356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1745101) (lf 8265123247394833252438) (lf 1745101) (lf 1745101)) (node (lf 3326235) (lf 7969849206241004863510) (lf 3326235) (lf 3326235))) (node (node (lf 106113677893777) (lf 1035951066443415563) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503909063) (lf 864793387331960884) (lf 15503909063) (lf 15503909063)) (node (lf 61029942616135) (lf 7969714090555602108424) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 7010555472807673069606) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 8560081975002093977638) (lf 90117)) (node (lf 1008894837821505680) (lf 1144037459110920203) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277897) (lf 1008908577555300404) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1138699) (lf 85770967089180) (lf 999907981276201030) (lf 1138699)) (node (lf 11745452195) (lf 8855274910680699322396) (lf 11745452195) (lf 11745452195)) (node (lf 7449862223) (lf 1008911876090232886) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 6493929530858903093260) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 1008900883591462956) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 918836583665713192) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881991) (lf 8486484160886587736122) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904768684216) (lf 882806691967041556) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 120409073885339) (lf 981886979388424203) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117039) (lf 7527109346167288709164) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034775) (lf 9150593984532266614870) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 7969930271034297679894) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204359) (lf 3440993) (lf 8191246172719034187814) (lf 1204359)) (node (lf 12013854883) (lf 864776894657396764) (lf 12013854883) (lf 12013854883)) (node (lf 15638143113) (lf 981896874993221684) (lf 15638143113) (lf 15638143113)) (node (lf 1108013067185733798) (lf 7010555456314998652936) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 95118293082253) (lf 981870490002604060) (lf 8781650085962545086532) (lf 95118293082253)) (node (lf 97318390243469) (lf 9371900838335818137628) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 1117009263874179126) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192074417) (lf 828759097855049740) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1220629) (lf 112155286732811) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 954875276826345512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 8043744292016778559552) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 8191327227616722354196) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 1035933474257109003) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115624272048) (lf 7896125292435443646508) (lf 106115624272048) (lf 106115624272048)) (node (lf 140202833862863) (lf 9371981940512506298464) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178801) (lf 828753601639006240) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 891813893100847152) (lf 2483134469)) (node (lf 56628540203047) (lf 8264916049926136627228) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 1080981565829988404) (lf 13893198019) (lf 13893198019)) (node (lf 16175145191) (lf 7453367386077380771848) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302673) (lf 9060139048) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 837764092583575592) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 1117024657037197366) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 6493929535256949604372) (lf 1728691) (lf 1728691))) (node (node (lf 5838659603) (lf 136348502523956) (lf 5838659603) (lf 5838659603)) (node (lf 105015911211163) (lf 1144031961552699432) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 8043735291414593568844) (lf 16711885015) (lf 16711885015)) (node (lf 3293449) (lf 6272631657866327261206) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1035944469373550603) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 9150548925446248644652) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 5903624711100845686792) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 8560145022098342395936) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3416479) (lf 8781650074967428808752) (lf 1105927)) (node (lf 57727112241161) (lf 1144000075715215388) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980293) (lf 1144046255204073524) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574767) (lf 6051198665889813790732) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957261) (lf 131950455947304) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 117653515960360) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522401300) (lf 9150503897146556252218) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783975) (lf 6493992585651732906004) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972877321) (lf 123151745204235) (lf 5972877321) (lf 5972877321)) (node (lf 368669) (lf 1035922479140732972) (lf 368669) (lf 368669)) (node (lf 122610245066907) (lf 9371909876321398472788) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8560081966206000955414) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1008926169741606923) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 102258474139700) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976446263456) (lf 7674521149379438624776) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391821) (lf 8560081973902582349860) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3391835) (lf 891813892429758502) (lf 155659)) (node (lf 1008911880453062800) (lf 1117019159478976523) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638143175) (lf 1144016568389681204) (lf 15638143175) (lf 15638143175)) (node (lf 131407277777095) (lf 8560027915313891016712) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 614411) (lf 85765531074571) (lf 972891881070067792) (lf 614411)) (node (lf 1417261) (lf 7822284264148849655836) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 954875276826345526) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 7969669056758351577100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 1008908577555300392) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804250415255) (lf 8486511182484352008250) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884563640382) (lf 972878684514615316) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6862900449933387776138) (lf 1035930175722176523) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019871287689390) (lf 8486340038001930223660) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825498701911) (lf 9372026971011221946454) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 8781623039076013375510) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3457383) (lf 8560226090190170095654) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 1035913683047612444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874094915720) (lf 1117004865827602484) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 66528037642343) (lf 8560081958509419560968) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 1035913683047514123) (lf 8781695123058330501190) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 9371927859933582409756) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948559) (lf 1080981565829988406) (lf 16174948559) (lf 16174948559)) (node (lf 132507124957360) (lf 882806691430170636) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5704687637) (lf 117656804573236) (lf 5704687637) (lf 5704687637)) (node (lf 1573049) (lf 1144026463994478632) (lf 1573049) (lf 1573049)) (node (lf 66526963769431) (lf 8265123235300205346880) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 828747003898052630) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 954875280248963148) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 9371864818334892130348) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 9372063008604333998182) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326257) (lf 7305703374689027883040) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 1071957878195994672) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 9371720694350722990108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 1035947767908483124) (lf 1679437) (lf 1679437)) (node (lf 2040041) (lf 8191246156226359771144) (lf 2040041) (lf 2040041))) (node (node (lf 1695883) (lf 105562176487464) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 963864884028997672) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 7896071256936496496698) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7969669061156398088212) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546408279781031942) (lf 139647037456436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 1117012562409111592) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117015867454570708) (lf 9371900864724097204300) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 6494001593950499291158) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1117009263874179083) (lf 6375596055) (lf 6375596055)) (node (lf 1459208065340948484) (lf 8855419034664868462636) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 12986944728738332016672) (lf 7010429355525432049672) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195205) (lf 8781587015776552484896) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3441023) (lf 909831590682116158) (lf 581639)) (node (lf 57727649128457) (lf 981870486713974812) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758931085) (lf 954865381221548086) (lf 13758931085) (lf 13758931085)) (node (lf 13503521126143398363182) (lf 828743704692031500) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288604689) (lf 139646432772107) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446929) (lf 131948911951912) (lf 62126769446929) (lf 62126769446929)) (node (lf 972894631594852500) (lf 8265096210403906191418) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2039929) (lf 7969741118750436147220) (lf 2039929) (lf 2039929))) (node (node (lf 5972959241) (lf 131948911968267) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956087) (lf 837764092583657516) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843419) (lf 8486511196778003169364) (lf 1843419) (lf 1843419)) (node (lf 3490073) (lf 909828289865531414) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777233) (lf 1080983764853276683) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736550504854511622) (lf 117653515976756) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1900740) (lf 828747002958528520) (lf 1900740) (lf 1900740)) (node (lf 3244369) (lf 972878685588357156) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 999900283486847014) (lf 548883)) (node (lf 6644080675) (lf 1117024658312331376) (lf 6644080675) (lf 6644080675)) (node (lf 15638077637) (lf 981890277923356724) (lf 15638077637) (lf 15638077637)) (node (lf 128108608413863) (lf 7010510420318724866056) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1663115) (lf 864776894657298443) (lf 999917876880851032) (lf 1663115)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1035940071326974006) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913457) (lf 8559982881516640485388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 102263641554996) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1144016568389681192) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 8855473085556978401338) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204310257855) (lf 7674701299961603538964) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286173) (lf 1144016568994218042) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 9150593986731289870426) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424553) (lf 828750302701420570) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597603) (lf 3244399) (lf 8781650069469870669862) (lf 1597603)) (node (lf 94569074278532) (lf 774704901304713244) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 1008922871206674484) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098150) (lf 909828288926007304) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 253969) (lf 1116978478823964700) (lf 8781650092559614853200) (lf 253969)) (node (lf 3288719399) (lf 9371954881531346681884) (lf 3288719399) (lf 3288719399)) (node (lf 16175079633) (lf 1035947767908483126) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 972878683977744396) (lf 974931) (lf 974931))) (node (node (lf 85771907383428) (lf 119852807651339) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 1035944469373550632) (lf 16644571321) (lf 16644571321)) (node (lf 6510288981) (lf 8486511185782886891584) (lf 6510288981) (lf 6510288981)) (node (lf 3482023) (lf 7010483406417541988374) (lf 3482023) (lf 3482023))) (node (node (lf 10805813389) (lf 1035940071326973963) (lf 10805813389) (lf 10805813389)) (node (lf 6644359235) (lf 8486457131592242069548) (lf 6644359235) (lf 6644359235)) (node (lf 9371954918371161194702) (lf 6272523563778688778248) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3359031) (lf 8781442900588476366880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 8191237171017337569328) (lf 13221568645)) (node (lf 126455045701766) (lf 918820090991247388) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388872717) (lf 1035951066443415604) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949866) (lf 8191327221019652587528) (lf 1949866) (lf 1949866))) (node (node (lf 1433759) (lf 116553870016523) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1080958476085461032) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8855301948771138011194) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 7969687075554907602964) (lf 8523800663) (lf 8523800663))) (node (node (lf 117657878806662) (lf 105562176487478) (lf 117657878806662) (lf 117657878806662)) (node (lf 483381) (lf 94561624293420) (lf 483381) (lf 483381)) (node (lf 1558297154224275482) (lf 9150566957436944203852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162383) (lf 7969741119849947774998) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1008923973335646294) (lf 12819112095) (lf 12819112095)) (node (lf 1614019) (lf 9150593961442522431532) (lf 1614019) (lf 1614019)) (node (lf 15101321425) (lf 7969660047360073564168) (lf 15101321425) (lf 15101321425)) (node (lf 3227975) (lf 8781695102167609573408) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 9060122635) (lf 1044939579503476798) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1116978477548355612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1035930175722176566) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 7453151215494289850380) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 837764098019508268) (lf 10805715085) (lf 10805715085)) (node (lf 91882494649641645491159056) (lf 105557411676200) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106488855) (lf 9371900854828492554298) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307046488) (lf 828759098391920660) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1261056276323008520) (lf 864793392096739386) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 69823216672799) (lf 963864884029079596) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843413) (lf 8855473099850629562452) (lf 1843413) (lf 1843413)) (node (lf 3244315) (lf 1044936278686892054) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 1117012563684425818) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503777987) (lf 131948911968308) (lf 15503777987) (lf 15503777987)) (node (lf 15570862244) (lf 7010483398720960593928) (lf 15570862244) (lf 15570862244)) (node (lf 3375445) (lf 828755801064947750) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8560145025396877279270) (lf 1138821)) (node (lf 11208532131) (lf 774704900767809564) (lf 11208532131) (lf 11208532131)) (node (lf 15637979273) (lf 1116998268757737524) (lf 15637979273) (lf 15637979273)) (node (lf 135805189808295) (lf 8191102041038283653128) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000833945388945089052676) (lf 954848888546885643) (lf 1071984267011932264) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 8265096193911231774748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62128917192783) (lf 981901273039798326) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792662138928) (lf 828753600296828940) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161207443) (lf 105562176487476) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 1008911876090232872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571222) (lf 9372026955618059157562) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204243140798) (lf 8191246162823429537812) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 15944730714125) (lf 963875882433953856) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8486367059599694495788) (lf 106115691389089) (lf 106115691389089)) (node (lf 105785658223678075989245982) (lf 9150666044325327929434) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 999900282681540634) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 972878685991010346) (lf 1409359877)) (node (lf 30239724216359) (lf 7527046286976412385308) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256455500821782538) (lf 1144030862041055284) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175145191) (lf 1044936277747367944) (lf 16175145191) (lf 16175145191))) (node (node (lf 647215) (lf 94560953106443) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 9372026939125384740892) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 1080987063388209206) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 679987) (lf 8560199054298754662412) (lf 679987) (lf 679987))) (node (node (lf 954848892909928580) (lf 126452897726516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1008923970718318632) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 8855473088855513284672) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 8191075027137100775446) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 981901276059746388) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 8043744281021662281772) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918370892693662) (lf 7453115184498247565320) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522871) (lf 972878685319921696) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 8560226095687728234544) (lf 11074183301)) (node (lf 22542605918217) (lf 1008892084880834588) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920055308) (lf 1080990361923141684) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 8781695088973470040072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187857) (lf 123151745089547) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 102258474123304) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 7896125300132025040954) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 7969714097152671875092) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675913) (lf 117653515976715) (lf 1543675913) (lf 1543675913)) (node (lf 532525) (lf 954857684640104492) (lf 532525) (lf 532525)) (node (lf 14967070875) (lf 8265105231896812109908) (lf 14967070875) (lf 14967070875)) (node (lf 3293455) (lf 828759098526138390) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 1080981565829988363) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 9371981911925203976236) (lf 14295867589) (lf 14295867589)) (node (lf 123710025113761) (lf 6124994647185017716744) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162443) (lf 7969741127546529169444) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2751602697) (lf 85764591550475) (lf 972885284000301124) (lf 2751602697)) (node (lf 11745468587) (lf 7896044218846057807900) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 918839882200645686) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735783) (lf 8559955859918876213260) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11879456905) (lf 954857684640038923) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 119852807667752) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038939215151174) (lf 8855401027962940342330) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708339416) (lf 7674638249566820237332) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 85232590957989897410068490) (lf 954865384644313146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 1080958476085542956) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1745053) (lf 8486484176279750525014) (lf 1745053) (lf 1745053)) (node (lf 3440925) (lf 7674728322658879438870) (lf 3440925) (lf 3440925))) (node (node (lf 123705863938193) (lf 1080987064931844192) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 918836583665713204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616103) (lf 8191075019440519381000) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 7305703377987562766374) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 8781442903887011250214) (lf 155653)) (node (lf 1008911880453079196) (lf 1080990363466727526) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564335815) (lf 1035930175722176564) (lf 14564335815) (lf 14564335815)) (node (lf 108203214782563847118798886) (lf 828752500516749320) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 106507) (lf 85765396856843) (lf 1044943977549987910) (lf 106507)) (node (lf 12550791339) (lf 9150422815860589019164) (lf 12550791339) (lf 12550791339)) (node (lf 14027448523) (lf 1035933474257109046) (lf 14027448523) (lf 14027448523)) (node (lf 17114718415) (lf 828744804203675660) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252833928) (lf 1008900880973791243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080969475564880044) (lf 954865381221548072) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804653084887) (lf 8855419042361449857082) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 891813891221798932) (lf 2089087) (lf 2089087))) (node (node (lf 120407194820755) (lf 1008908580172857402) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117023) (lf 7822257251347178405932) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034767) (lf 9371954913417183887446) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309861) (lf 8560226081394077073430) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335431) (lf 3490145) (lf 8560181054193896308774) (lf 1335431)) (node (lf 12013887651) (lf 954848888546983964) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766020804) (lf 1008918473160097844) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076870068535266164902) (lf 7305703361494888349704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 1008892087498440732) (lf 8191291226307494019142) (lf 112711552868493)) (node (lf 792728653582860428) (lf 8486466129995403804700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078755344) (lf 1144030862041055286) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507191877809) (lf 7674638245168773726220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46731190509587) (lf 112159514787892) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 981896874993221672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 8265105220901695832128) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 8560262109091584475156) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 1080969472745799744) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272032) (lf 8043699245025388494892) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862815) (lf 9150666047623862812768) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211569) (lf 7969741125347505913888) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 936849889374634032) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 8486276978811053899804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 1117010363385823284) (lf 14698537163) (lf 14698537163)) (node (lf 16712016103) (lf 7674728314962298044424) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433745) (lf 3624206347) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 864785690750451752) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1144046255204073526) (lf 6107619411) (lf 6107619411)) (node (lf 16510501042) (lf 828744804740546580) (lf 16510501042) (lf 16510501042))) (node (node (lf 3691241495) (lf 136347495333899) (lf 3691241495) (lf 3691241495)) (node (lf 102816351084699) (lf 1008926169741606952) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 8265096220299510841420) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 6493992586751244533782) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1080980467862077524) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128323) (lf 9371909854331165917228) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 6124985639985762959368) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3359103) (lf 8781695110963702595632) (lf 73735)) (node (lf 26940786647049) (lf 837755296490635292) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1144050653250650164) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 6124985642184786214924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2214731785) (lf 131948911853579) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 119852807651368) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 9371864826031473524794) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 6494001592850987663380) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214764553) (lf 126452897726518) (lf 2214764553) (lf 2214764553)) (node (lf 1564735) (lf 1080958476085526572) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 8265123246295321624660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 855785094336987158) (lf 3293463) (lf 3293463))) (node (node (lf 6509830175) (lf 1035947770123173978) (lf 6509830175) (lf 6509830175)) (node (lf 12027664488512300269574) (lf 105557411676212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913024067) (lf 7969669054559328321544) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 8781442902787499622436) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3440987) (lf 909828290939273254) (lf 286731)) (node (lf 1335331) (lf 1117019160754192486) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 918839882200645684) (lf 14564253833) (lf 14564253833)) (node (lf 131407277777063) (lf 8781388844198808289288) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155211) (lf 837755301658050588) (lf 999913478834339920) (lf 1155211)) (node (lf 26941055131685) (lf 7896071240443822080028) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 963882476215304246) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762097385646) (lf 6272586616372495335436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 1144008871808172039) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1035930175722176552) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8855446063959214129210) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563509310) (lf 999900282278887444) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8043492070650799079562) (lf 1080966172666970119) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287689374) (lf 8855274919476792344620) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332690001951) (lf 9372062999808240975958) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 8560289131788860375062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597579) (lf 3309929) (lf 8191327237512327004198) (lf 1597579)) (node (lf 10773096719422698307588) (lf 1080949679992406044) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044953874766020744) (lf 1144026463994478644) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 62129454243881) (lf 8781442887394336833544) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7526974222789667537028) (lf 1080949679992307723) (lf 8560262142076933308496) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 8486511165991677591580) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101206733) (lf 1117010363385823286) (lf 15101206733) (lf 15101206733)) (node (lf 132507124760752) (lf 891813890684928012) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 46731190509573) (lf 117653515960331) (lf 46731190509573) (lf 46731190509573)) (node (lf 16644571321) (lf 963886874261880872) (lf 16644571321) (lf 16644571321)) (node (lf 6510288983) (lf 8486484164185122619456) (lf 6510288983) (lf 6510288983)) (node (lf 3318163) (lf 6125039690877872898070) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 963882479503720524) (lf 10537361549) (lf 10537361549)) (node (lf 4765294659) (lf 7896161321232462676012) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 5460866824533992112136) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375413) (lf 7674638256163890004000) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 7305766433879904206896) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 85765531271196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1080983764853276724) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081641) (lf 8560181037701221892104) (lf 16712081641) (lf 16712081641))) (node (node (lf 1302663) (lf 112155286634503) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 981879282806915112) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 8043645209526441345082) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 8191029990041315360788) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171532435) (lf 139646432870411) (lf 118208171532435) (lf 118208171532435)) (node (lf 102816283967642) (lf 1035951066443415592) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 8486466156383682871372) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 828753600967917590) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 1144030862645379156) (lf 6375858207) (lf 6375858207)) (node (lf 1459212463387459588) (lf 9150566939844758159404) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1585320401457315872) (lf 7231790284410349322248) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227973) (lf 8191327234213792120864) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3473791) (lf 936853188446388286) (lf 1122439)) (node (lf 10920940892388331929636) (lf 1008892084880850972) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 936861435992506508) (lf 963872580610506806) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584177088541343790) (lf 7010429357724455305228) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 5436088337) (lf 94561490010123) (lf 5436088337) (lf 5436088337)) (node (lf 91880723694654925561987088) (lf 136347495333928) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 8486457139288823463994) (lf 1761367) (lf 1761367)) (node (lf 1693419988264484952) (lf 8191102047635353419796) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261056276323024916) (lf 136348502523958) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 34638576148527) (lf 864785690750533676) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794261) (lf 8855446078252865290324) (lf 1794261) (lf 1794261)) (node (lf 3522841) (lf 936849887629803542) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293661) (lf 1080983766665396314) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 119852807667764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1900708) (lf 6125039683181291503624) (lf 1900708) (lf 1900708)) (node (lf 3260753) (lf 1044936279626416164) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 1044936279760633894) (lf 548899)) (node (lf 2886000675) (lf 1144046255808168048) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 1008911876090232884) (lf 14027366537) (lf 14027366537)) (node (lf 135805726941383) (lf 7305658325498614562824) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 918820094950866972) (lf 1044953873154637912) (lf 1155085)) (node (lf 3020251149) (lf 8855301932278463594524) (lf 3020251149) (lf 3020251149)) (node (lf 16040714439) (lf 1117004865827602486) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 7010483400919983849484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 102258474123275) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 918839882200645672) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 9150620990736868098106) (lf 135804116066455) (lf 135804116066455)) (node (lf 140203773386943) (lf 7969849205141493235732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236565) (lf 918839882200645639) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 7896071249239915102252) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 8855473103149164445786) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 7969714100451206758426) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 8781695105466144456742) (lf 7158066364012550996100)) (node (lf 1368103) (lf 774704901438930972) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1035944469373550644) (lf 50032947060803) (lf 50032947060803)) (node (lf 1621357445551800360) (lf 936849886690279432) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 647185) (lf 1144000076319801372) (lf 8560289168072744091736) (lf 647185)) (node (lf 4228259887) (lf 8855473069064303984668) (lf 4228259887) (lf 4228259887)) (node (lf 15101206673) (lf 1080983764853276726) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 1044936278015803404) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 119856096297012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 1080980466318344232) (lf 16644571321) (lf 16644571321)) (node (lf 8120901717) (lf 8855446067257749012544) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 7305631311597431685142) (lf 3514795) (lf 3514795))) (node (node (lf 10537312397) (lf 1117004866834595916) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 8855392013067104190508) (lf 13356277955) (lf 13356277955)) (node (lf 8265145767599913156766) (lf 6493884492663606050824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408183) (lf 855785095008075808) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 8191246178216592326704) (lf 10000375941)) (node (lf 126455515504774) (lf 954848888547082268) (lf 126455515504774) (lf 126455515504774)) (node (lf 1495239061920104516) (lf 1080987063388209204) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1654954) (lf 8560262102494514708488) (lf 1654954) (lf 1654954))) (node (node (lf 1695903) (lf 117656804573224) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1116987273641295912) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9150449853951027707962) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 6125039689778361270292) (lf 8523800631) (lf 8523800631))) (node (node (lf 117658348609670) (lf 116557292929078) (lf 117658348609670) (lf 117658348609670)) (node (lf 483373) (lf 837764092583641132) (lf 483373) (lf 483373)) (node (lf 1558297154224209946) (lf 9150593979034708475980) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211535) (lf 8191102048734865047574) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 1008923970718318603) (lf 14966595743) (lf 14966595743)) (node (lf 1679557) (lf 9371954890327439704108) (lf 1679557) (lf 1679557)) (node (lf 15101321377) (lf 8191020976244990836744) (lf 15101321377) (lf 15101321377)) (node (lf 3260743) (lf 6494001601647080685604) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 9060139019) (lf 1071961177267748926) (lf 1122313)) (node (lf 10994466657705893576714) (lf 1144000075715231772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 1080966172666970166) (lf 6376005711) (lf 6376005711)) (node (lf 17114734831) (lf 7674512144379207122956) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 864785690750451723) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 112155286749224) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 8043744288718243676218) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775456441) (lf 7010555462912068419604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 864793387331960843) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 981879282806997036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843405) (lf 9150621005030519259220) (lf 1843405) (lf 1843405)) (node (lf 3277083) (lf 1071957876451164182) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910173) (lf 1144034161180262490) (lf 106113677910173) (lf 106113677910173)) (node (lf 14430101703) (lf 136347495350324) (lf 14430101703) (lf 14430101703)) (node (lf 1892455) (lf 7305631303900850290696) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 8560054953404329705510) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 8191237165519779430438) (lf 1204357)) (node (lf 11476967587) (lf 85765396955164) (lf 11476967587) (lf 11476967587)) (node (lf 15638143185) (lf 1144019866924613684) (lf 15638143185) (lf 15638143185)) (node (lf 1108016365787996358) (lf 8560036922513145774088) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 81000834017446539126980612) (lf 963856091224653852) (lf 7969885257028256448574) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 8486457122796149047324) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 1008922871206674486) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792661942320) (lf 7674593209172499939340) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12013756563) (lf 105557411659787) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1035933474257109032) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 9372062984415078187066) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203706269886) (lf 8560181044298291658772) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1946378253) (lf 981890280943468608) (lf 1946378253) (lf 1946378253)) (node (lf 106115691323553) (lf 8855301941074556616748) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195735) (lf 9372026973210245202010) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 1044936278955327514) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 999900283755282474) (lf 2483101701)) (node (lf 56628003282983) (lf 7822194192156302082076) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175256455500754599946) (lf 981902372551442484) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016103) (lf 1071957875511640072) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723245044590002182) (lf 9060122664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9372062967922403770396) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1117015860944044086) (lf 1728595) (lf 1728595)) (node (lf 1666396739890462770) (lf 8781650055176219508748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 116558702747780) (lf 126450682724363) (lf 116558702747780) (lf 116558702747780)) (node (lf 11584834533905444192282) (lf 1035945568885194792) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136903762043093) (lf 9150620994035402981440) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211529) (lf 8560009908611962896406) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 981901273039798283) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 8265105209906579554348) (lf 14161600707) (lf 14161600707)) (node (lf 9371950412022486253726) (lf 7674476113383164837896) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391803) (lf 999900283084193824) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 8191327243009885143088) (lf 13221666949)) (node (lf 57727112241189) (lf 1035913683047710748) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1117019159478976564) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 5534689831825006821388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1140957193) (lf 126452897726504) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 105557411659816) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531272257522516036) (lf 8043699252721969889338) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114800375) (lf 8191075026037589147668) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972877333) (lf 119855827861558) (lf 5972877333) (lf 5972877333)) (node (lf 532509) (lf 963864884029063212) (lf 532509) (lf 532509)) (node (lf 14698569931) (lf 8486466160781729382484) (lf 14698569931) (lf 14698569931)) (node (lf 3326223) (lf 7010555464011580047382) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 9150666019036560490540) (lf 13758931077) (lf 13758931077)) (node (lf 15101272225) (lf 6493929528659879837704) (lf 15101272225) (lf 15101272225)) (node (lf 3195211) (lf 8560036937906308562980) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740061023700435124228) (lf 85771235426332) (lf 1044942878038360132) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 8043618171436002656284) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 954868679756480566) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735759) (lf 8781316788803793485836) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026940553) (lf 963864887317676076) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607917) (lf 123151745204264) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151126) (lf 9150548933142830039098) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708339384) (lf 7969786154746709934100) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 102815008792731) (lf 954865381221548043) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 1116987273641377836) (lf 106115691405487) (lf 106115691405487)) (node (lf 1679517) (lf 8855419057754612645974) (lf 1679517) (lf 1679517)) (node (lf 3178785) (lf 7674737329858134196246) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454621) (lf 1117015861950873696) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027382981) (lf 954865381221548084) (lf 14027382981) (lf 14027382981)) (node (lf 57731273252903) (lf 8560009900915381501960) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 7674638259462424887334) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 855785095410728998) (lf 286725)) (node (lf 8265006124671624773776) (lf 1080990361923141643) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15638077639) (lf 1080966172666970164) (lf 15638077639) (lf 15638077639)) (node (lf 108203214782563847118569510) (lf 7674584199774221926408) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 221195) (lf 85771235524636) (lf 1071965575314260038) (lf 221195)) (node (lf 12550758563) (lf 9371783744745506291740) (lf 12550758563) (lf 12550758563)) (node (lf 14027448519) (lf 1080969471201902646) (lf 14027448519) (lf 14027448519)) (node (lf 17114718383) (lf 7231799293808627335180) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328720) (lf 963872580610506792) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610110881943) (lf 9150566947541339553850) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826438225983) (lf 909828289731313684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073901723) (lf 1008908580441292858) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866527) (lf 7896044227642150830124) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825498701915) (lf 8855473100950141190230) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 8191327228716233981974) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8560199068592405823526) (lf 1597575)) (node (lf 801734203301724323) (lf 963856087935942684) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 972891882010476680) (lf 1035940071326974004) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1108016365720617126) (lf 7969786148149640167432) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 1008892084880637963) (lf 8560289158177139441734) (lf 112711552835717)) (node (lf 96768634470564) (lf 8855401011470265925660) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448525) (lf 1008923970718318646) (lf 14027448525) (lf 14027448525)) (node (lf 132506789224625) (lf 8560081960708442816524) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3557007381) (lf 116557292929076) (lf 3557007381) (lf 3557007381)) (node (lf 11437512780695877238806) (lf 1008918473160097832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 8855401031261475225664) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 8560289130689348747284) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624206496) (lf 8486421102795223040044) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699612375) (lf 9372026976508780085344) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244337) (lf 8191102054232423186464) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 972878686393663536) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 8855211860285916020764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 1144031961552699444) (lf 14698504387) (lf 14698504387)) (node (lf 16712081641) (lf 8191237149027105013768) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695889) (lf 102258474024967) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 918828887084204072) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 7527136375461634375738) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 5838725143) (lf 136348770959412) (lf 5838725143) (lf 5838725143)) (node (lf 104466155454634) (lf 1035947767908483112) (lf 104466155454634) (lf 104466155454634)) (node (lf 16711885013) (lf 8486457149184428113996) (lf 16711885013) (lf 16711885013)) (node (lf 3178765) (lf 828752501456273430) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1080980466318344203) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128261) (lf 8265123224305089069100) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332287299617) (lf 6493920521460625080328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 8191246169420499304480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3383707) (lf 882809992917844030) (lf 188423)) (node (lf 57727649128485) (lf 864776894657511452) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 864793387331960886) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 6272559594774731063308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 136348502523944) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 123151745187880) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368533) (lf 7896161328929044070458) (lf 14564368533) (lf 14564368533)) (node (lf 16577781975) (lf 828753600833699860) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972959253) (lf 126450682740747) (lf 5972959253) (lf 5972959253)) (node (lf 35738356244535) (lf 1116987273641361452) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 8486484175180238897236) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 882806692101259286) (lf 3326231) (lf 3326231))) (node (node (lf 4362346525) (lf 1035947767908483083) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 112155286749236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913024035) (lf 8191029983444245594120) (lf 6913024035) (lf 6913024035)) (node (lf 3178833) (lf 855785095276511268) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 936849888703545382) (lf 548875)) (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 15637995657) (lf 954868679756480564) (lf 15637995657) (lf 15637995657)) (node (lf 135805324288199) (lf 6494001586253917896712) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1269899) (lf 837755296490422283) (lf 1044949475108126800) (lf 1269899)) (node (lf 3288703019) (lf 8043645193033766928412) (lf 3288703019) (lf 3288703019)) (node (lf 14966972619) (lf 981896874993221686) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 7453178237092054122508) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 9060139060) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 1080966172666970152) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 9150593969139103825978) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310388959) (lf 1044936278552674324) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8043618172539944263818) (lf 1080966172666970123) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1144019871287591070) (lf 9150422824656682041388) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701903) (lf 8486511200076538052698) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 8781650060673777647638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3342697) (lf 8560262118987189125158) (lf 1335443)) (node (lf 11611185315) (lf 1116978477548240924) (lf 11611185315) (lf 11611185315)) (node (lf 1044953874766004360) (lf 963886874261880884) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66527500754985) (lf 855785093397463048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046280383705464964) (lf 1116978478555529244) (lf 8781623070961850581072) (lf 7527046280383705464964)) (node (lf 1433647) (lf 8855446047466539712540) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 1144031961552699446) (lf 16174948557) (lf 16174948557)) (node (lf 1085498367650955440) (lf 909828289194442764) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46732801187861) (lf 117657073008692) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644571321) (lf 981901273039798312) (lf 16644571321) (lf 16644571321)) (node (lf 8120901719) (lf 8855419045659984740416) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 6493974572352735019030) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 981896874993221643) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 8043735273822407524396) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579599) (lf 6051162634893771505672) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391797) (lf 7969786161343779700768) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 7674701315354766327856) (lf 10000343173)) (node (lf 95668720124038) (lf 837755296490618908) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921869) (lf 1117012562409111604) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 7674755336560062316552) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433735) (lf 112159246352424) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 1008900880973791272) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 8265006138411358617658) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447))) (node (node (lf 86871553228934) (lf 102263641554998) (lf 86871553228934) (lf 86871553228934)) (node (lf 855786745484361882) (lf 1117015860944044072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 8855401037858544992332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 7305658333195195957270) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 981902375571374166) (lf 10805829787) (lf 10805829787)) (node (lf 1459212463857246212) (lf 9371927868729675431980) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1585320401054597152) (lf 7305577260705321746440) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162439) (lf 8560262115688654241824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3506559) (lf 972881985465417790) (lf 1237127)) (node (lf 10920940888539839889416) (lf 1035913683047727132) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1695823) (lf 981886979388424246) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 7231790286609372577804) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5436219409) (lf 94567328546860) (lf 5436219409) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 139646432870440) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775721031) (lf 8855392020763685584954) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161192) (lf 8560036929110215540756) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261056275651919880) (lf 139647037456438) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 69823216705591) (lf 918828887084285996) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794253) (lf 9150593983432754987092) (lf 1794253) (lf 1794253)) (node (lf 3162395) (lf 972878684648833046) (lf 3162395) (lf 3162395))) (node (node (lf 6509830161) (lf 1117012563415990362) (lf 6509830161) (lf 6509830161)) (node (lf 13893165251) (lf 123151745204276) (lf 13893165251) (lf 13893165251)) (node (lf 15570862244) (lf 6493974564656153624584) (lf 15570862244) (lf 15570862244)) (node (lf 3293521) (lf 8560226089090658467876) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 1071957877524906022) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 1144046255204073483) (lf 3422871587) (lf 3422871587)) (node (lf 15638143173) (lf 1035933474257109044) (lf 15638143173) (lf 15638143173)) (node (lf 135805726941351) (lf 7674593206973476683784) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 42334217805837) (lf 918820090991050763) (lf 1044957171689521246) (lf 42334217805837)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1144026463994478646) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 7969714092754625363980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 102263909990452) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 963875879145439272) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 9371981919621785370682) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204243271902) (lf 8560145015501272629268) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 18143888236557) (lf 918839886160166976) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 8043645201829859950636) (lf 4362477601) (lf 4362477601)) (node (lf 105785658228184424664121374) (lf 9150621008329054142554) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 828753601236353050) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3285391) (lf 882806693443436586) (lf 1089541)) (node (lf 30239321546787) (lf 6862963500321660567580) (lf 30239321546787) (lf 30239321546787)) (node (lf 99739700883462732043010058) (lf 1080980466318344244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361843598311464) (lf 972878683709308936) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 385055) (lf 1144000075715018763) (lf 8781695132953935151192) (lf 385055)) (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 16174948497) (lf 1117012562409111606) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 8191246158425383026700) (lf 811091) (lf 811091))) (node (node (lf 116558702747794) (lf 123154362794036) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 1117009263874179112) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 9150593972437638709312) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 7674566193072293806102) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 963886877550231636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 9150539918246993887276) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161194654) (lf 828739306377019400) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3424567) (lf 891813892027105312) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 8560181059691454447664) (lf 11074117765)) (node (lf 1035923583015338118) (lf 963856087936040988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104460) (lf 1117015860944044084) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15973564586) (lf 8560289124092278980616) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695919) (lf 119855827861544) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1144008871808172072) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 9371810782835944980538) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 828750302298767380) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191810515078) (lf 116553870131211) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483357) (lf 864785690750517292) (lf 483357) (lf 483357)) (node (lf 1558295504352788506) (lf 9150666036628746534988) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244303) (lf 8560036930209727168534) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 1035945571099918422) (lf 10671579287) (lf 10671579287)) (node (lf 1745093) (lf 8855473077860397006892) (lf 1745093) (lf 1745093)) (node (lf 123710025179345) (lf 8559955857719852957704) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 828753601907441700) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541129293829) (lf 117656804573195) (lf 909834889216999492) (lf 22541129293829)) (node (lf 10994520702000933650442) (lf 7084387479601361141788) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 1116994970222805046) (lf 7449747535) (lf 7449747535)) (node (lf 16175194319) (lf 7969660049559096819724) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 918828887084204043) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 116553870131240) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 8265105217603160948794) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775325369) (lf 7305703368091958116372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85231410240267290920763402) (lf 918836583665713163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 1008900880973873196) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843357) (lf 9150666041026793046100) (lf 1843357) (lf 1843357)) (node (lf 3293467) (lf 7305766419586253045782) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454623) (lf 1035951068658057312) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 139646432886836) (lf 15503843527) (lf 15503843527)) (node (lf 57731273482279) (lf 7674566185375712411656) (lf 57731273482279) (lf 57731273482279)) (node (lf 3424597) (lf 828759099599880230) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 8560172046994641551398) (lf 1335429)) (node (lf 12013838499) (lf 85765531172892) (lf 12013838499) (lf 12013838499)) (node (lf 14564335753) (lf 954875276826345524) (lf 14564335753) (lf 14564335753)) (node (lf 1108016365787996326) (lf 6494019600652427411464) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81000834017453136398098442) (lf 963856087935844363) (lf 8560262132181328658494) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 8855392004271011168284) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 1035944469373550646) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1657386792259289136) (lf 8191102043237306908684) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14161240211) (lf 112155286732807) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 1080969471201902632) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 7896125303430559924288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148553160883421374) (lf 7674755343157132083220) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888187405) (lf 1008911878707740736) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 9150449846254446313516) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 8855473106447699329120) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326251) (lf 828752502127362080) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 1044936280029069354) (lf 4630585349)) (node (lf 56628540153895) (lf 7895981168451274506268) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 1008923970718318644) (lf 13758980291) (lf 13758980291)) (node (lf 1908967) (lf 7969849198544423469064) (lf 1908967) (lf 1908967))) (node (node (lf 1187979) (lf 3489988619) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 94561490010152) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1144037459110920246) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 131948911951883) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1080981565829988392) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272279) (lf 9371981922920320254016) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 8781370837496880168982) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 1008922873824018516) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8486466138791496826924) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 8559919828922833928200) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 1044936279357980704) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 8560262124484747264048) (lf 13221798021)) (node (lf 26940786663433) (lf 1080949679992504348) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432139) (lf 1144040757645852724) (lf 14027432139) (lf 14027432139)) (node (lf 62129856897071) (lf 5682263784414951669772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731789) (lf 126453166161960) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688745) (lf 112155286732840) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522515988) (lf 8265060181606887161914) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 8560009907512451268628) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214780937) (lf 119852807667723) (lf 2214780937) (lf 2214780937)) (node (lf 434221) (lf 981879282806980652) (lf 434221) (lf 434221)) (node (lf 14698504347) (lf 8855401042256591503444) (lf 14698504347) (lf 14698504347)) (node (lf 3211543) (lf 7305703369191469744150) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 1117010363385823243) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 9372026947921477763116) (lf 14295801989) (lf 14295801989)) (node (lf 15101206689) (lf 828744803935240200) (lf 15101206689) (lf 15101206689)) (node (lf 3244363) (lf 828759099465662500) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9731907717) (lf 774704906874748956) (lf 1071964475802632260) (lf 9731907717)) (node (lf 11611234467) (lf 8264979100320919928860) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 963875879145439286) (lf 6375989319) (lf 6375989319)) (node (lf 17114718439) (lf 6051207673089068548108) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 981879285827190828) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 126450682740776) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 9371909862027747311674) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905708208312) (lf 8560081965106489327636) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 102814874558611) (lf 963872583899070522) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 1144008871808253996) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008926177527169180) (lf 8486511197877514797142) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3277089) (lf 7969885235038023893014) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 1117015860944044043) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564253893) (lf 963872580610506804) (lf 14564253893) (lf 14564253893)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359063) (lf 7969786164642314584102) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p39257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a040c025003e020292ac72f0139494e532836b14ed45ae8b5814ea4a301bc0a8916b803a45aa927c695094149361c98208a49702248cc52498f9e1cea923c06501161cb491452458ee21f42915c06524551d5605e87dd0ea9490e1d8843ca32f465c05e5241857245da91fc103247548f63e887dd90c21f7291dc091058a03623a9c065017a1d4c42f873b00fa001c90a42ff85fe036291cc0ff040548de383859aa46b01c416380d8a4670714043810d24630c748cc44b189620362917c0c7061148b601c809ca43b039c23c921ca457097c179910722ed48a6238806507620f9a913c06507cd489605e875310be1f9c250475d8eba02f2911c84f0e4d4886383837aa1b3171486c521f8e7e1faa90ec26b0e530194394521b8e5a0faa90cc7530179485e05e875310be1cec03e5215a2f2091a425c86310961af2909c6a7061148463f3849ea41f0cec1ba520d8e7e1e9a905c39505e548262e284a2a40f06e406180d30e0e19bc1bc868f07260c228cbd19704951f0641b87c0a40b1a9c183520385160c0a8c2c017017a4614392479d90361e72900c06f03be141c0a851f9838a021c8fc47cd909e1f328ffc21d055147f635190e08fb31f143ec51fb835e44328fcc37502ee1f0c40d87768e5f1cbc05e51f780ae0a848fac21d046547ce3aa80bca30f0cec05e918702ed47c61cf8334a1b302f425190d90ea547be3758330a3db043c8de51eb8dd60cd28f4c73f0e9509ce19d8272a3cf13142c18552908701c442151e5898213728f1c08904e547868e891df84da1e5442c47bd90c61ef28eec06d009e45aa889c06d009e444a8edc2fd0465476637c8334a3af1fc43e287508e57206c395424f858e093a3cac8450f29475606180cd23394576260853522b91cd639a87fa90870b1c42151d3a23e17328e8c6c90ddd473e434880b90c6202a8e6c7610f35472e2e6911f0de1215642b88548eb71d6c05e51c9900a209c43747f590c61fd28e3c6d30b161c328e2c1d907212196433886522ad470e24580d8a383125c2dc51bf86a628da8dec06f03ba053a8ddc2750f3302f48c287988f2f217c3cb51b98bae14728dbc39305e546d610a8603049946ce427878a8e7f213c39f519980ce02f48cc814aa36304042f08208a35f03541c8519f8f32467c177474990c21d228d2c8610f31465e8cb878aa32707f41d447d380d246923c3c1bb032e02f404d872f8ea6217c3a3472d8fb202f4397875c8e471e1c3c787230e5a1cec3eb91928eaf1d5c05e4729817a1d4c3ab87230e521cec3e99193a32601f28d6c3ad235702f41f387572353213c3e951a78f1e206c3eb51a5842a091a8d1c3b109f20fb28cad1950179468604c82ed0e92467e43087a4a33b013c040519b8126121406c4761909e1d828ccc761232f213c3ab51958eb60bc43d4c72d0f51464e00483e6a323015c119518f85a64636038824e8eeb20dc3ba517da2fa1e1a8c5c85f0f0d1dc643087708f9f217c3e75189817a461e3b8918590c21d520c7c08f031d460e0618302a30303c4040517f821e053a3b1c763106e1e328bec85f0e7545ee396878ea2f31e3c05e872d0eb506460478190a2ef08541224191822e06428bac2ed22e702f43d1885f0ea545c603882d31087086c12747338e66210a8b7c6c90e16432e86586eca2db00840198232a2d703e40405169811e0642867c6c9219d459e29186f0871b191430f438b871a034c1c547bb8cf61c6239bc7370f75459611186c4a2c708fc7a951618a8e457e32286faa2bb137c3fd86f10e6b1cd442d515ba2921ce639c8864a2b307a42e651578d921c323d7c8630f5d1ce639c88510de1455606b85baa2a745142e651518d921bc28a7c2e90d35453687d8034a2971fdc26f51498daa1c323d9c8670f65451e2e491458fea218c410514389321aa28a0c4c109bd44fe25f912aa27b052419247f790ae1fda89dc6dd0e3144e608083a88ed71cd43b5480990ce202289bc80910ce214289ac6410df544ce07f8302a263193437d47318e621edc192512f8fe61ffe43387fea25b0c0417c80d8a2571b6c2969129829213f2893c2cf05114496384869910ca219c41e51238dda44862e4911f90aa215c411511d8daa0dac191511b897e137288cc3810691445e288850d02414456036911381f60202888c573040a080c0e983a2a21f044c099451f8776147a886c10f0265442e689862f161d442617791078f0e217c3d15105818e035410151038faa440641b8762a1ff183c362415783be144c0ab50fd8196034401a50fb843e1b1287cc6dd0dc216ca87bc0730df61b7c37083faa1eb125c06c50f3891243ba878cf231d9a13cc78d50ef83aa16d2876c0f903a2080a875c0f921d301b4040481190be2042873c10f0269082e06080cd040d081610580c3040943962a48702a1c71b7437f50e181fe437e1cf8308a1bb127c86dc7cf21b3217c3f345b785961a3228fc093091a112228cc51f0d7e146222ec093076e11722d9c5b701aa16ca86bc1d50bb612242dc445d88ba121422450d58d9e14dc37850d384420a22868c4a9096a0362867c6ef219b1c2c865c8512193219c43250c78d9a14bc37850c5823e0632861d0c31ada149c6c050c38a5614c46af50c18d9e1bc285fc4cb099a00d212bc221059a095a85ec583098a154285dc23f04d9) (ReplayFast.packedGroup 6 0x19d45039323127b24f44555323810e022c2bd85710afa270c4f389b326264c743f2880e927b0d8449e4907810e022c042835506ae241c455857b0ae215f44e189e713664c4c40787e5263a115c50384990cea4c8617e86aca63f151c898531d8116021498cc49d08ad259e37289d90dba282c295896701164c644d190c110a6202c85e89e70ae20d7445553198dca276436e8a0b0a561b1c36080872632279c98dd1e7262b4c54406531993b24c644c59119030615b445589c3097e1bc442987f509be04bc49e53198ae20d5c455531783c60e9298ac8550de10cf6189836f06794c4e2608556a6230b3c1a191c4a61f1b9438f530d80d21f5c8d4917b0eae0034123530b811611f44135309811a03cc06c5307803a08ca982c05901594bd619d837aa583040496052498e921f422b1c3b10a1b0f9c924807c83f7124c0e7850d25ea158c0fd85b4a60707540809256a207019c27c884f2206052a980c19f01314bfe15a839506e94bf601f80e704d601f297dc2b5072a1d6c3e18374a5f30b241cc9212a5ef045c8c052f58ac64312979c6910bf219aa978c6e50e314bbe0eb814ea5db04440e781a503154bae071804508a602728cfc28d0422467a919c2b9042a0cec18e9232a5d307441ce8208a5cf13c40a552e385964b8a972c6150d89201640284fea5c71a9418452e181fe06bc02a80ad0af204f296fc04d036d0ef61de86c4a30f022415d91868eb3022415d833b0eb14b768be8246a46748cc13b52db859203fc1ce8302a34f13042a84249a34e0922909c10324254b6623a8826a5af01bc0ee80d8a5ab176c10452d38dca168438d52d18e8a1fc425152cf83be053a966c73706494b2e3428716a59346f4963c01d21d14b161658302a5870b2c35183068f3301bc3cc52c18bb6081a95fc33b038a05da95ec37f01b14aee16481e124b143d60f090f4a573171c24f52b7875a0f9295ac67701b14ace2768150a56319ac957c7c50f214ab60878150a557091c954c01507cd4a9624b92a4a54f0acc2fd86930cd543d616b90f4a34f469c1f552a58e2a4a6a951c45301354a8607b81b508d202b294fc8270eba1cec3ec807d00120f92884c2b30bf61a4c88482468c6f091c3c487910f961f6441783cd07d2149c31b529d89f2052a94dc2d70d194a660c9813aa52f206c3365295876a0fea949c02504654a4610a879704ee4a3e19b8388a51b13b42fa83faa5170cdc0bb52898e7e01f2943c05121d148ce919879aa50b17f4941c3ad07cd4a0624383faa4ff0e6c195527d8dca1c5a93dc4b30d6149e616b9277892a03628cfc2b1233e09d293ac71505ae0e3a934c3d50bd5201640286bca4b7040410143b987721b1292ac1c7104d493e02790e8a48f20942e452438af604e291bc0e100860a5c8d05233a3664902916c03102a148ae1259227a34e0f9a903c483240d468604291a0a43b021492a521580d248528cbc069232d1e1e06f8786a43303bc927520b81164872904c479248d46d6159922a8e4701ac39151a380d249a2139c08904e54676074849ea22311d49044867856a482a431c08b24852186241923690bf0afc919485780d646d2427c47b234521362bd9110909301cc92d484588e6489a41dc085245920e602d823282af01bc0ab483780b604f203ec06500f905de0438176848b01a4122409d810a027213ac08904e905e6043817882f7021c0bd43e980d60fa21f3c06b07cd026604280988873022c21c43e580d60f921f6c06b07d90fae03583ea849301a4124424d80d20932123c069048d092e034824a8297019c0a54437811610da21dc08b0875026e042809a813f021404f4455893a115213bc08904ed10f6045843c906301bc8ce482990ae20a2401c85710051ede42b87b68f27215c3c947e390c61f8a3d0c8630f41005e42780168f07213c3c1482790be4862390c85f0e411f6e42f88308f8f217c3ed47b18f8e1ec23b6c7c70ed920964138824900b209c40247fb904e1fea415c84510551f9642287e48e4f219c39347c58f8a20ea417c7c5105d20763e2881c8fe31f143f8481b903620e2416c81b10591e1640d8784902f20dc40b477f906e1dfa392c8610e491f2e43087ca8f0321843c046bd909a1af2393c8490d79005e39380168e4b1c9400b47218e42005a939c33b038a0aec1ba524180d24902937c1bb24dd093e038824ea2c31b7c8b051278122449a887c05b221d112604984488163023405840af811a02ba129c07104a50946038825084ab01c412a428981220a22869c09121a5053e037814e82ab01bc0aa40ad811a02b2055c08d0155054e037815282a301bc0a850c5811e43120c6c08f0319062e047818aa26b1b7c89a425780e2095a938c1d122ff01bc8bf526f810e042c0ca8176a30301bc8c0526d8a861b8437d516b80de07448b550f38bb643ca935c1d50bb2080a907c5d904090fee03983faa2ef19d438e47c390361f0a3c5c2bf00d20714907878b22ed49a615f81c5067645dc1bd878b8f16213c3df52678b162eea3f0c7c50fc149963a3876f90be1dba3c7c08501c20a5c02180988e57005c395878ea4c7190c1845261811e076c92c518183a2053a3ccc1d101b11d663cc8276817b1d6405e404d809a01b48c0525f80a243aa92ec0512229496e081848701b14966081925789120362911c0172446)) (q (ReplayFast.packedGroup 6 0x7c44cc4e078786381c46a88d11186503436d84bf1c2f13f489784dc9c0f381c70b86b1003200948ed832a9c2f033c060807100de01b401180191c2e39448158f8504be416c184839f02723f240ac8f209c2f1b74a04807300e201bc0368fd91c92378c70b85fd13ae05244b24fd99c0e034406780cd018201c4135826320523ff42da8307053a156432a4e0780e201b47f794131fb2098c703541380e201b412e82691c2d3fbe038806d1ca240ac12d8feea0731b7406880cf019a0304039807100de01b403186fd0c9a150c20b841d20f242347b69081201e38d42da940d04be096c01f90451fd20c1c151829d1d6240e404282b90ae215642ad820321123e647dc845108f21e1aa08c07300de01b47b48e31281f057c7db540d91aa0524461540b84be096c7ef540980e601c4311504380e601b4718825f2085501e3ff881ea80b236446188bd2806151c4685403897e5004897912aa7ff03449ff856f26f54ffe35286a727fd4efe46588d511b2034406780cd0dfa1b7446188e9071e16ec1b593bea80304ac49e53ffa2761b741cc86fca7fb43a49fdc01f23194bfe0df92fea7f30acc90a53e58e46091a932c0e3038e066c2a792a324ca4f929fbc20f27eb0b0412353f3827215ec09953f1893e4a2694487eaa7df1f343ef53ed9f62097c7d453eb81aa031c10453e988ca4f9e1db8448a7cb042c0cd8178a7c745948c653e18a9e05ea910c1cd058648829efc1c3021a052a9eec06703961d6a9edc2b90499143e08d850f02a14f660e4814a886b10d433553d786b2301a9ead3d5110604ac44c53d58252049c493402b80e2094401580d8a7a719ec9e8c6e30e2d4f3e36586eca50310ac940842ea79b074c9a253cb8d921bb29e4c27b0ca54f1e2c38550815302a415453c587a60f6401a53c380b202c29e0c3a305b21a6a9dfc58b20e14ef611f9014a7771ebc18d52dd811a02441554917a5ba01f2479cf5b1fee0c7482048ef91de245c47953b98fe61ffc27e4f7b82524e7a744c63f0bd51eee37187ba9d0f3dec744844d1d0d3dee22784511ef54ede15c8826a76b1b7c37e53b382923dc29c6c541271923be1aa88eea76319cc35553af88a6113475748ef86a623ba9d6c08d01220aa29d5c08d01220bf4154491786be245a21ac81b0eb510ce219843523094ea61b790cea74f18c437753a58126024432a53a38a6645029d0c6db22794e7e25f852909bd4e7636d81490a5204a427e912f09bd490e04680290036023c92181b6a737006c0158232a73304fc192456388f2158a9cbc325272b217437753938d9e4e4a398c73110d54e4e19286f110bb1cdc42e53918b0e154a9c7c73509bd4e3637086fea71719d43564e9783363a5a9c4c2c727014e1e11286c4a70b202c41085cca7070224158875aa703086c128537f8b76030c25d523d88f20ec41f6923d08794df62ec85baa6f7040c25d537988fa0ec430183eca6ef180c1f55375811611ec413537384d640529b8c2bf039a1d5a14fc055053d4dbe2e08598853f03d414f80aea6db1b44385536b81fe4da60e980d8a6cf03fc9b2c1d501b14d8e162829d26c30874144535f83a60b241ce8388a6bb3ad40208f0e90cb2194428535b8982154a9a7c06f269d4d66227844d1cdd4d469a88332a6af1a6c9aac73310b14d4637081d326a14d4e73b81631cb9473e8e78552a6a308242a0832b0dfd4d3e03985188d6b125438b4329820203cc73a432186421ad4194534d8a9e10da3cfc7c50f3d4d2e02d8138a69318641285347838604340bb521fa43e12829a2c091059e03629a1c109021a397a052c2fb014a0aa299ec2b104220a3413a5337890217e41f353318d2a0bca995c5092647075c08b8150a62f07641a182cf07110c2e1a19126860b0c2c0628304a2b706c41d24e3f86de456a508c93d0b16282e3f989e7a1921c224ecc365262d270e11f9006927b12fc29284de91572094437413d82ca38fa09bc13d003a04da22cc93d267a15c44f388ab1422021c0459333101a1fdc2bd89c309821164505864b24da276429285eb078613728b3c2cf071d281e32385ec93f3161c2e649b3897e1fd426e4459a2ce214c4058459264627e222cd16710a61f8c22c932b140e26ca997c6490bd5281e98e8a07265b1924996532b8116459c429880b010e4cac4e193130ade279a22cc08b22ce214c40580872656270c98989e7265e459c42987e30116021422c532b91562844043808b26664cda8b3c8ab14221b248b3932b13f24cc44558a110d921bc4298852b138627649a0c3d7267f1324275532b8ae6270c29a932a87b70f6c2f85331927a4cc499ec57713f14cee140834ca67320842e453318a6e4cc299ac3d70bd54cc699889c3266a4cde2b689e6a66b22ac50886c9010e022c2c393150aa94cce2c38554a663048c298914b13ce15c449e514b810e022c98984c122962032997c56f13654cb61e185eaa65722ac8a88a10a6531f2c3f4532790a61bc2992c82110461fd442a84df0d661bc2455c8ab13f215dc49e42ff85ee0bfa991c087011615ac2b989e72626270a4d1c2fd074d262e140865292cf0bf432486b0920f0a041a348ab810e022c0428907115615ec2b8857d2646270c4f389b3140e4c4c33a880f0fca115c24c8966920f241c1ae89a292cf1924354490792ce241c4c583810e32) (q (ReplayFast.packedGroup 6 0x3cf479a8f2d0b76098c23985fd0e4614346f382468a1b0054003850c8c4b172c18f80e9019a08f4060820928860344039807100de189479d8f3d1e6a3cb42dd826308e617f4391824b1bcf0b0415f8f3f0e2a3cca312c07100de008c00c81650a8e04e47678ec104c6429a18fc0cd28860344037806d0046006418f8de70b6a151c09c8f631b810c7e066823d01820824a2185230b961264039807100da37bc0a4899b13a640e42a38429285237f46f68df50786506c2fe831d063e385c3128df29bdf033411e80c10412510c068806d259a37eca0d85bb00da37f40398df500e237b42fe80cf018250ec7fe83091bde50f4a06543b8046006446e8547138204e449d812b1fdd4b3611e92cca85b1b7437e541985fa0ea2a02c06f00da501211ec64b04795056301869aa17350b4468505b828a05048c24f1d8e761f3c1f24875a492026a11ed4430b96126406880cd00e601c4037806d004600642a1854708520f0ca2286f7027221d478e90b90b6a416ca0a826b047a3d5aa0ac07100de50547608f4b02ca0e7c796541580e2057c0ad8fef073e3b9282dc07100da008c00c81391b8a3d8e2b893d49e3b510c2a1854700e601b42e5849908520f0ca2288750dee3c747b182610046006409c807300da505482d8dc71b9e0e642fe8dcb28120c744b2505ba82a0344066815927aa50ec82d9418a8770344066806d073e416c6fd54158046006409c80d1019a01bc0368dc11bce416c9ea4f6380de01b411e8de89e3b008c00c813900de098c12f823d1ec63b3c1cf81651e7921d646c88c311aa5054468423d8046006409c807300da21d411e8f1d02b6393243ac07100da3bbc0ad8e1c847b5024239940d0046006409c806d00c6507ca1d8149028e050c43a895512ca04ac11e823907c6375c074807923095116a2185230dfa1b1c36f941b27fe42e470b85fd212d385e4b289c113ae12fc0a48e16a887172c24c807300da192c21654418256138aa1fc359124d50f64a982e912d150ee487823f1275508612c825b1c4d483690682eea83b0344066807300de16eca0e85b88c4b49d431245cba842506c2e59436a873192c7c454378c961beaa1ac07100de01b4a1a8ddb02d23b02a1ac07100da058c0ae8dc4a86301cc03784c90a3950b64e0823f12a9506e06880cd0dc2506aa10c5cb00e601c40378519284250aca168f87205a5034131864b216950b6038806f285a3d542e59421286250ce36f915ea86314b4a17c96113ee08fc46c542d8b9650840b1942b80e601bc0368e531bce13cc7255429819a030403681f1041237eaa10c5cb284201bc039851900e223544ac823f13ae509e36f86450c4550964cd942386b224aaa10c06f00e201b48168e1b02c63d52a0fc9d712b208fc46a541d899e1472a0dc6dd0b75504e71b81611bbd50169df94051b9201bc036940782b2377aa02c06f277e01b46f853bfa77e057c0b28ec4a77f3b5c0ad8f30a15309343b1814a9f1b378c0ac8dd09e4f008c00c81389c0f057c7de49e780de01b46f394131bf5172e2e580d1019a0304039806f0a86151c2dd94052172381ca0390a904120e7ca0c8f27277e3e347c085fd13cd5066037806d1bce395c71482612819501e06680d10b76008c00c813900de01b4a038de7282705646ea540780de3c9c0b28ecca77f42e40378f2704c63e32854c06f00da37ec7938f3aa14f23640f888ca9c0f42a42a380cd0b9603442a185bb2172501403993b52826501c85386a528320ea49df823f259a381aa0cc06d019a030403782030362505e71c8f7102b63c32a09c0cd01a216ec0379416a15303342e580d10a8616eca02806f2152504c9da941792ca4ecc4eb54138b96033406885430b7650148548547217201b403794131bce3e3413189e78dee03342e580d10a8616eca0285470a46235446c88d113ce5056a0188bca8271bdc2e580cd01a2150c2dd94052152151c291806d0046006479389e7027205246ea89b7025624aa793d0b902b6008c00c940d0272098c79350b980e201bc03680230032386c7aa815b02723bb2854c0d1019e01cc03885f50d1a40ce8539031204617e481950a7a172429c2fd90a8a17317f430190b8a80f01cc03890b1214a17f481454058df2107484649e780e601c44b0895912de259436986250b9219644f3881ea7ff01cc8415247a48e21ba715c2591c554b364b081f112a5476ea03912a9d93057c0b28ec8a073274c0f8899a9ffb01cc038867b0c49172e81c86f90a4649b42a385cb280a23527d3cded04c237ba7d0c26304d63e82703c07100da3e9c6fd82631fa125ee14e83028b97381c93686dd01a20334060832b1ffa25ec2e583810e360e9c2da8ec38ae2080a4bdcec303c625ec1c083a69d87008c00c813900de01b44e989bf12c224dc09581491d8637041358ece92f7078c8ed897b06a6253ca01897ea3b7243c49589271226052418986db097e44ac1d3880706ca4b327fec6dd01a203349ff83990b6a1c6a4bdc35312f5172e936832b0046006409c91db1ffa172c1a98926a3b749b436e80d1019a03047f7839b04061c6c82dc5710b69172e7fe85cb025624da2e5c5cb1046200c1a9890f227e24aa7fec97b0256244a7f7c07100da3b7c76a82631b853f661a989369e433bfc6e382631dc9381e936807300da381c2144e49937e) (ReplayFast.packedGroup 6 0x3541c7511f8b9a447c3764cd386a6334a99cc80b267153c61a994f0aa7b300c1a88c14aa770d4c678553986b20d4c6674cd586a63352a9bc3592a6b0d4c666553398020d44609553186b234baa97c30f06354576095915c9a830d646a04d3186b234c2a96c6d506d61c2aa95c031004204e2a94c35714b1549e3718626aa4b0edc2f55523843a17b298ac6c90a624c54a80552194ba0d7460b551f8c56542442ac85510d54f3e31593ceaa3b0f54744516f8cb618ac8b7551b83ae045c0c6551987863a22a8bc2290be1545635d84dea9a70e04a69551386c20d6454b551194c20d7460d550f86c22a7aa81c8530ddd5376a8194dcaa1b0d940ba8348aa0f18f4a83550b8c7a17aa55dc36115755426368865b0e11541e36f861caa0b0d841ac8a8eaa070d841ac8a989ab3161c2c58d58aa0313049e354f389824f1c36494f2a9ff00d418b84d30d8953f62c98d7ea9f71b041a454f986c2299aa7bc0ef244953d6094915ca9e744dc37754f186b23352a77c53109c553b617d82aca9d753ac1a98359199153ae5fe8351181d53a60698208a9cf173ca72d11f0de5538e43286f0a9c30f542f854df94be0d7460c54dd94c60d7460e43dd87ba536e11885f0a9b312bc32483d50851215642a91d0a6db196c9b654d7839e0362548c36106b22a42a6aca5b06ba3052a5fc3611535432e2fe90ca94ef29dca5f54739e123b5c2e28f0c951751cc1b08359151551ce52a835d181d22464489472a9a7193c38e54d186620e92a67c35319f95336603835714bd532e36e871a840f073c103489986c22262a64d4c906c20d4c53f54c998060d5c52d54c7a98a29e61a9836114f1531652a835717f922461b08359112129de1ac836106a629daa5fd4c1297d530e2988525188953061ae8351149d52fe528835717f151ce441835d12354fc607493f09c7f1b5471f5187838a461a3acc1c50eb1468607091a0a7db11fca394fa19f424fb29dec62f27794cc60779330a6e301a49b84a118da628429bfc48926fd4dbe23a936ea207072c88152f585764bd2979c48125e544261309108a97b11dc90c520981d248228dac0e723694ba607f92e8a8ab010ca2a545b80d2516a9fec2c727f94f860e393e0a5cf072c973537789024dda951c0e325454dae164936aa73b12fc9ce537d83aa4df2902c10324094c06020930084e70aec139511181da4442433c0eb10cd52ee23c886290c307344304857857a215a427c06b109d52e61118252a90f11c4a43548183b65202a5bc1db28c951660209458a3fb0b2c8fe54b583a20542a59c2d5269152c61b59148a4eb078493a52ef822e4bba960c1d5258152be07d92c89077037441d52a180aa4a82869c2cd21a552b6301850ca95712742e454a986b225d61a9897491eb0d641af88f4a94f1b041a354a586c20d7c44054a38c561bbaa50c21b2319527e1af8908a93b04ac9cf549b87021c62a4cc2c704a9525e10d8252a92b112432a54938d3e4d54379535187364d429f2c3ad07d1143628693e4a923125c0f087150b714f6e10a93da9f2b1b9426785a70a2d3a5e1b0836316cd3a467488e971f29523e08180ff0bc5523607d8308a917171c2515489841e0afc12250e7809e439a865c6c921961c22a43c3af089a10daa42c34d0721520e02583caa903123c2b285b8a8ff045c8de547d81fe08042bb8208a8f718743738150a8f307741c7547785020a9a414c65b0e1621ac3db882906461ae4302547588a601140718473075a51d495b87d123521f2c3f583c90a66127aa3ac453008a038c294852d07924ca424f5185810e04340e191849adf14a4296852f1add51ce043806b09de071c39692b6828f0eb42398453008a4bac90e874b028e51c68d483e4a8df51bc4df852b136d51be298852713a54fd630193f48f071d2c3c1822ca8db1fd441085ce8e731ce43845443841e510aa35c5d728d315342da54678ce61882a32c5650319518e11985f0a89f1bcc260944e9d23067c0ca8e90a8c3097c473545f863a2562a2ec35b05dd4a4e00c9292a8b3067ca2c40ab854202aaa2dc089042a1c92a2cc0df013549960249264a8af1b9c2905455852e0272a29c6c30d821482a28c6cd0de1513e39a84dca89b0e7c909544b86c22272a24c4f913a5511e10a92148fa70ae43e9544590ca4742a21c25927f1393e36e86fa9b7b033c06083089323393c2288dbc84330d4c4c842178432085c393543b847e239a715ce2b1c3950a645781ed134d1e1e0438786a8371f743c4540d86c222ba966c0cd018208228a9c1bd1cb93ab604d8eaca14f18ec81cc6e728113ff636487089e7f11043284f3387360822724c6e31ff9385e8e986f29bf70ec421b4df58dca50c26f7c1590b99379e42d81e30e4720942e64625819a030418fc209280908f6a21831f0df208f406680c10046006410494050b97151c09c431fa886150ca2185470c4a1c8c18f815b02be033411e80c10412510c29185cb093201cc0368023003210a41e18de71bde04e47f788d09bdf12fc8a984e09bcf008c00c81391fde2362391c31f0c4a056c0af94430a46172c24c807300da274c2a38429136e0f0c2e6914509c5189618f80cd047a030410494430a46172c24c807300da189439181650a8e10a472483c320721b6c25f93b909c11c8e07480d1019a01cc038806f1e76)))) (q (q (ReplayFast.packedGroup 6 0xefc013851f08621964b4180c501460aa416c937b291a03fcb42867f084e148c379885310b21ebc3fa880b0e662d24b43869b0af6148c1148d94ad0f0d1c85dc7110d8936561868555036e048c18d9141186d15560ba83410aaa1604a534b498de6216439987950d3632d45a490bb1b295a16062863f0d195a0e14086530caa124404996832d031a1c06c83872d015a0e0d6834b0c7e4a6a0d6c17d035a036416582a8acff15c42be82810caa194c248967f0126112401392bd069605f406c82f5035a0aa295ec37d25795a060be834aacff028c17d82a8acfb124c21645178a3a4b3c28b5551885a5544874567b818a030c1c751298b2644a2b3cc4c1097e35f2b3bc1491edd57a6164838e973b57a45ce5129898a44a2b3ac32b0df959ce1c092d2ace31b4c8e48708acdb1b7cb36566f86be2b4aac5c4c52b1559b62a4915ea39f1b4c2c984c5239e1c22b35c0c70b7959a62a486fa9bdf37bc863566786be2b3ab32c5271b09060e0c18348a393472427e51578b0e455a562c35906be2b12a86c4c10aa7214c428880b219254342a94def90a6214442d87f50ffe20946f7531b8d9a4c6c88c515790a2216c864882522ae17341b2965b83c6534298dc1752635538e36494e2975b14ac2988bac979b596c5e64d319a62313ab31c1f102923cc2b17c52b2c5d5986577835f15ad597e5dc835f187556a62c395a90fe559768eb849eacb70d7c627467b8cf64f4c35592bb0d5159663e38746acaf16bc38b565586be30ca993c6cf264d2f0e1af8bc2aca70d7c61c55d790a6575aac5c6db2b15594636f86410df9562e0a4958aac9f571406c564d847e3d5aac5d58b0aa5592e12d816eab2b02f440b859497332e64aca5649865650b2b23c64524d94e16296938521795916370854322611ace35985528e03150c380564382b63d82af4c3592bd159061ad8bca973b2e7460c563f8b0e162c6be52678b0e499ab1ec3591a752e761af8b9cac7708fc3025639a276125ca65558bab1613f2b1bc48f0b6912c625384b0a4ef01cc93b5599ab32564a1dec3bd07f558d62f5805f04654ee625f93b8ac67031c2dd56318c96393a866d0cd0de158be366931aac5b171422b562b8b0255dab14c0d705a25892a49c63105d2524ab13c64b24d9589697885b50e39588e08d8152908f211c2e45621a3b61722b0fc6e30e31587606a84ba89a31344aa343f1ab1642f21e0c4d107e20f026f7d39f1bde13f2b0dc49d0c620b94a495619803e00bc09c5301a28e479206fc0df0e924c02b0bc58b2a11211e4128846ac2b16041b294caac2713142c1912aac230b9485d5167869a459c1a453bba77621a2b07d5c126aa4f3ab06c6590e2d4e8e09593a2abc71b9caf1560baaa6582616a918c8e431c843e483caac0f0fe4aa955e387f2188a2abc6e52b9515462a895e30aad57f63f287f8ab2f1604ae55121a2421bc29c8c4c127212e7e5cf959697272e4cafe4c9f8d9e1b2c64f56058daa1c2ab01c2e52b8520a636a8828ac030c3c3678322abff1b2c62f55fd96b60d6c60755fba15a3f3c2e290b4abf357641a355f78b16500aafac6c90d9e1b2c6605339a3ce160c99c55f386b62d4aaf1c1752bc557c636786cd17d557beaf78c510b06311aaf7c58b0b0e30f2af6cc230b063082af5cadd06b62afaaf4cb6506b63062af3c6310c5e316aaf2c34906960244aec55e38b02574aaf0c08f01220d2aaefc49721dd57762649546abb7031c2da55d9862a0c5c01a55d78de21b3c3668c7eabab035c0638306aba75554ae555d187020e92ae7c5b52b9b125c38c55cb87021c6aae4c35f17b9571e2c19339217957160fc83a6ab874d5c8e855c18cb618ac34c55bfa1f608ca5ccc35f06b22e62adec4c52a8156ee2c59158ab17200c40654d3a9a6562aadcc6290bd556de1af8bc8ab6b0d7c5e855b386be28faacbd59718352ade1b08ab6ab07164c2c38d8296c7560c5b14b6996d20d8c53155b183e2472aad7d00f04be38d25cdc35f17353a5e74b8a60ab5b0d8452455ab8c7617aaad4d0c922915436a869156aaeb0d7c5d9556786be2dc251cca392ace55d251cc35906c228e2ad3c1ad05555516aa286ecab4b206c3eb55a386b22e5aad0cc1706b62d8aacfc12b09bd2e7e1ac8b9eab3b0d7c5205595ab2a3052acdc35f17994c9e187884b264d2f3e1af8bce973f0d7c5cf559986b20d7c5cb559786b62d9aacac35b16c1564e609835b16bd5646291842cab1f13e473c558d96b60d8c52a53fd81f64ff2ac5c381294d562641687d6ab0f0d8c52655858b161c22ac1c36314b956063658bf0aaff08a42f645678ace1b12abec0ff0606034c100557b82921ff43b6816caaf3133c28b55778dba1c5a51cc35f147155d6519835b14a155ce32c86a8aae3126432c86ac94930d7c524556f877e1b12ab6c6470d51518e019802128c555ae25986a8aacf0d74ab3556986be28f25c9c35906be2e4aab3c36316ad518e1db9462aacb19242f6556380ae02b2ab0c35914b5557e99285ceaabb0d64549555b8c7617b2aacca5306ba3032aabd3c50bd555563609118aaa71b9c30e5551884a014c21654a7a94e1c6aaa7c34d068e07640c6554d814e0aa2aa4d5492a970d841a9888eaa9322141ab8914aa8f1b94362554590a6202c85e55438dce189aaa0c5930aa15446a899510aa7f) (q (ReplayFast.packedGroup 6 0x50bc13749b38fea18044e9932f07860f5c4df946f223526164c28600933f45444d98852930b01cc038864328cd18064cf86010c7e42aa300c9fb200a27f4318899f0c02196436086e312c228049d490cf1ebe26141b28907120542aea04899ea00b267c7ecc07300e2509a4cfc60101a2033c3468fd913fa08f42c094cb126e0d4c4c2838106b2267a7ecc9fb13ee18b430086590d964e9c42c87331fb2453c4cf4fd9a3de18044fb86cb13f64e9c42c882b0c5a1964a17860510a21ecc4b086b906460d9439993c09ebb0b641d1460193f618044fe8f5d13ee18b411e85812aee28047ae89f70cb601cc037864b2c4e3e44a2490aa9ebb01cc03886450c41180630089fb01a203347ae89f70d964e9c42887b31fb228044b0942f200a0c8c1868313130a0e0488c96250e3a1594328500581a2033480254158e3a41362ac8650a00b0d9432896250ab21c727ecc65b1ebe3f64481898b13093d7e31896029ebb01cc038863f0c4118064fd80cf018201cc038899f06120ba43008f5d2a4e28027aec07100e6188432289fd0c52474442890c91eba2582300d42f13ee27ec4cf82e90182033c1848071200a196c500860113fa58ac11e460193ee27ec06080cf061201c44cf82e9200a196c50080731ff618040378f4b0c5a03440138f5f274e148c279865110b2274c3ca934f0b4e09b42248fab845253827afc9fb133e27dc36593a710b21ccc3ca80c1019e0c24174862d209a01c47af8fff04da105ca8b4f5f85d218b4039806f00da50547128f5f259a057c7d5504d80e601c483290570c06400a7aec99f019e0334039807100de550ca9389d314020e3c1b594b1209a13e47ae56e387ae3a22a44c4ed28de272429289fc8e57083c3959488a6630adc99852f5838a4bd2a60c359298151560709454adc3043ca5a414780ce051a82dc06720b510ce0458432a40f0b0c90352fb837e4bea948c2b92521011e02383ad09b60f32913c603244e4fd2b6fc2fb05ea0362b6ed1a907cd1a2e371868b0e315b6e08091c2adb307fcb6956d7ada61c6438d83a507465b561659366ada70e141c180d8a79707fc1d341ed83da1732432c865279553b605194ecada33dbc71b815b1e15434e32990d30c4d5b3e35f86c102415b3630b86c4ad9708bc2f656c9818a53a2b63c1d3036d5b161ac8becad8700d40bf95e4ad830d645f456bf986647946244d458a6e3512a03c35116a94efe9df8df1280e3722b5ec1db036d5aee3398652ad73023c048834cad53024cb5456ad81ae5ab2b5bc2c50596194ab5ad55b0ce65ace9b18652ad630b1414455f386b257ca828c5ed20a25abe02f85eaa76318ec9d8518381a6460ab56c0c706054a8e02292a2ad57087cb1a53bb861e4eea983c02f260d5aa61db8034ad4f313c683c3531a0d374eb538edb1ba6057c76556a79bf237940b28f389bf305640ad8df8877f0efc22450479c6e411c12f9010acd7030cb3556a585a60942b4ec6510caa0874b4e540b9a1e162c67e4e219c423814a058fd6ad4730cc1a98ceaad43046c362569d8caa19e414450518caa47d42f6501ba3ca2f1a710d69d1c4102a60548652a00342dc84f8707216939068288e4104be406a714cde909f2393270dce29200209ac70d4e2984c2098c714568d85aa0942866c6c921991ce636487389ab33564b46569f89ba479425f8d78ad3b099412c8e10ad370cac3815699940227d42c189e0ad2f273429289e0ad2b38ec824825f20295a4e7df8e3b02be3dca580cb0106a20d6456d4b0196022b72a9dd53b18715a16b428cf2ad230da41b58c6cad1f41bc82383951f755a366ad85931ac938867fb940b1c415a2e18c83b8ad13017409c4cd599aa0d641a88c0899ab335460d568799920dbc63e568586a630eab41c113022a1b12b40c63d276959fe0ea85ba9aa7354c7fb82631c4157fe188830f18e102a632a8491015217ac1db857d0ae211224c4c353131153ce46c862f13ed44764fe88d912c24ef44fb504f847e44726d2ccbb197218b457e40a981520a9c3518da4815317a474485e90caa1244054932f0d1902a62bb865509221964062867905960b5c2b880a8999b046428e40a9815212ec32a80a90c5210c40d6864b1999365637c90789a8308543ac4ccd8af63334a798d411812365460d8c2b18c2315c1b4849d209d53ceb3f95ff2d024d5c42982e910162b9c5728aef2a022b82666cccd29e1335e5a7823f1b4133361a98359199e333466494f319ad5a0660a8c1d182653cc60755ff8dde4744aff567f980e318c60c8369219d369615582a70146366e16583089b270d4c68c4d7786a62c42580c3531601354e130826b1c212d262ff87268aab08fc5f141ad8ae215f414086530caa124422483b7265e15dc14086530caa12442be8449077e0edc2f585f10062009c0198b492cfe024c2188659035a1a1c33f96812d0e463405182a905b24dec07f857b0c9618a41968d530aaa4d2c0db45558aaa203440787f70e661a6c6d28d77274631826a9cd531696364c65b8d9b1b2e127411f900e835b0a043298655092215f422483b70bd6009c049863f0d1a4a6c06281ad06954eee9dd870a9b2b306c63082e915d935066a08c64969315dc5a4485590aa3ff25a4c2810caa194c2488449076e4cbc14086550ca6124422483b70be259fc2f586290452) (ReplayFast.packedGroup 6 0xe04060807300da14c4378885310b61fd4405882526b617242e689cf0932078c88d83a7078610a414092c28c0b574c1bb83210c0226cc0b986c70ae215b42b7855f28de1bc4429885b0fea20942e488992896006406080ad127a446c097889508a6113475c4377864218044d981730c0a0dda441c353129d181e06880c100e601b4291946f0af20f5c213932f09751816303944b02921812303c5710c0e25642c1895c8c0f1b1c2b88149139e45742bd89b68b130d4c4bf4377864218040b98377140216242c583610c0d2196295945110b61dac43281270c0d21960b681e90c0f15c445a458982e60c841bb8a010ae2180406680c100de008c00c8883113913de0f48ebe876715c4a254377864226cc0b986c70dc60ddc4ac89d7061e2354a0f862f272a0c9a1bbc6e30e0a0c8430089b30d8e14ac2c685830b1213dc4b289e5061e51449c988510f660c9c1bb84bf0ada27021bbc393057e1ffc27f872707660f9c3ea87c106a60dda27bc6010b0626cc29583210d8e13dc37888510f661ffc27f88a9061e0c9c2ff93268c0b0d8444444f78c02160c371807300e201bc25f84f51e9e13dc2b690b889ef01cc03780711e9e257411f88d6864305cc495860109ee21944d985810a561b1c378885910a220ac3d986071daa243c371893b0d8e0c9c19086b906ca1c7432c8eed0c09181e36386e31276243c2c084f91bce14ac37888510f662164415860706ca0e044898f1b86260c8a303c71d0cb2181c776c62f117913de432890f02e624ac039807100de3b5427b81491e9d13ee25f84fa89ef18040b989b310ca3b54487892b0a561b1c37888510f663bb435d84f7064d3bb60b9892b0d8e26cc300852b121e1bc442887ff22553b5648786e31d8724ec6f3c23f11792196300817312560344066807300e201bc03685bb1296162c4328f811c96408c9ff815f1f8e22f41cf825f20a9219630081731256252c2c580d1019a16ec4d9852b00e201bc4328de71ea938c60af85cc9bcf24ac0a4890e90cb01cc0388b491276219431486210cb21ce2432c90f0dd6219419889fc9693180c86549fd80de0c747b849b382e618044d98943125608f436e858b129526ce0b989b313fa25b44ee9489139201bc01180190272152c0a4812b1d9527f60b98601019a03040118019047a1b744fe86f7140204e4761940494031804b4c858b0b0e273a4fec6dd04321b7c0388023003227f44db941f027214cc0958eea93fb01c4037858b13ee5a5c50789e9a2c623a24d9c1730c0201cc038806f13d208f436e86df0432151c4fe858b13ee283c474823f13663d4a4fec9e10b0e15b44e749f780e601c42c584f909e2283c474823f204127a60b9807100de277419889f713d23d324fbc33111ce05cc4ee860100de01b429689f71bbe3dbc131896d1ee608fc20b8e89141127de4ee89e9829225b24e9c601019a03040378023003222bc441c133040607a40938ebe90ff0f5c99748739432162c4ee421992b2162c4b7417382e61b9406880cd0a764d3c2b685b882e71b84363860100de01b4011801902e64d3c2c082191286249c29881391ba6078c121c53123950866300821902e64d3c2c086c700de01b401180190a6e04e43788de71ba5086606886e5019a05cc9a785b90dc21b0430080c100de01b44e48f27025614cc6e982191e164d440c1820282e71b9437386e10d8e14140b98a090483250c4b6830f0c0228644e4807300e2008c00c8139048227bc2b8940c848304ac2c393a309823bb478d8b490fe505ce29186e50dce1b8436386c10c02033c066807110fe243c493894b12761bc4429885b0fea1dac412817304820e44489836f117a0cc44e142418ae224c42c3950c82e7008c00c81390c02249c43980cd018201c410193d51106137ca77915903d2130c2c785cf02da05cc76a803f01d2090c120905a915325741b08571111121fe36385230c021bc437086e50dce22a443f89d30ae227a442987f522ae4e8c4e649e98d8e148c37888530fea26ec4f4812b265a53ba4e9c023003204ec06680c104060cc4a0248a9938245744f283610ae222a243fc6c70a461804378885121921b9443f89cd2a12161c4c0c9bb11ff15c444c487f8d8e1804372835306be0d8443f88b50ae245744fa487f8dca1b9c06880cf0d1e1a3436385230de2214486495090b0e23fc2b8888d131621fa47fc981131623fa4d8c6e500e601bc26789b0937f14eca1849b18b4e14824b0d3550ddd24de0ad81591bf9236670886031c6105c607480ed02e1180630088d8914b150c9a7460192c2180445289fd2c8a274c11e807300e201bc0a4893722c24c7ca1789b1136713bc7a749378c0222944fe964513a625840a4864d00e201bc0368023003226fc49b813902563b3c76082631b8126c645289fd00e201bc36f942f1e9a1bdc7a94985a71e1bb2481c31306ce0c8a452c6010c9226144fb86cb29e6540c30089b31402229433a89fa914b18044d9898529e60344060807300e201b40138019120653644d880af285e3a8404b88a50ae21124802c6750ca128064c286eb00e20cb488e49fb85fa1aaa4d9c9b3130a53cc4fb86cb0dde21643ca87f50c0201c4037932f0bda0f0c1eb8229137e28044fd942f1ead280650080d1019a16042dc88550cb241324fdc98529e64d3c29184e302b6))) (q (ReplayFast.packedGroup 6 0x5cc2a581490a46050c06880cd27260d9438d856d0b691c9e3938581047a033406885b50c02243c4b690c710a61fd4a00856d12a91c9e0b981430b96572c441890e8b97254c2dcc359121d131e37c8f3c843301cc0378f3909f23f120b9c5cb121e172c30080d1019a16ec0b98219098e252c291945110a2432439385b88b97050c0b98219098e172c393d1ef04311c4e3e683ca8b97148c300945110a2432406880cd0b7601bc2e585b902923dc44328a008b97148c30080d1019a16ec4b7807300e2162c39c9083202619645a4862712c916e6038858b0b72471a263c21902e6148c49589e106a625fc1b0835f11fa131c5008739076719644c54241804600642e542198432277411e8a01076624aa10cc6010432250c4a5858b04790866120817302861804039807100de086436d830f02921c4c11e858b0a8e273425f812b28023b147638ec10fe61be439385ff0c46283a389c2190292034406685bb0c0201bc43983311ee1086610c896c8deb01bc4f386f51dba057c76646f582b6059479d42198c02086411e424182e618040118019027209042a388728483034406685bb047a0cc4120431f8da61cc48e3424180de4ecc4b6417382861804037806d02e6090418f86f50a5a5b4237ac6ff13b90c7e037806d0a6e5b42120c17301a203342dd860100e601bc12086f5063e1bd40b980d1019a16ec060806f00da1c4c5008dd30406064c263471380de01b47c38e5302b63c8a37ac8a90c021bd429686f50c02277411e8a010ada14cc4db46f5848205cc06880cd0b7601bc03686f51256277411e8a010ada26dc0958ecb1ba603340608071041204ac1cd8f1528be3baa37ac60100e601bc18fc58b28563e1c0ad90f0848305cc0a1894b13c21804037806d0a5a374c0f1824114325144429885b0fea2094a0089cd0ada28042e6424193c2180411e86fb04321914389417382e62784793831f0482286411e856d140109064f080d1019a16ec300806f28a2216c2b68825140250ac7188f86841713c427785c31e6905ce01180190272034406685bb0c0215b4500823d02e62774120820a8b7327f4809424192b214dc44c420b8a6e538a0b9c56d1402034406685bb02e6034406685bb285608f430080c100e201bc105852d205a3e1c0af8fcd04120e7ca30905c841701cc0378f71212613cc84141738c0214ac0378f872856057c300852b0da6472a0a1c601028605cc10586eb0dc20c842969422841718040b9853702860c84105835d115d082e0b980d1019a082c18f82410ae216e218fc52d0c01082e0a183210dca0c7c4ee4173828605cc190820b047a18161ac8942863f25b430080cd018201bc302420b828605cc1908601019e033403980710b02082c12086dd0dbe1b841c7821913ae27841b5831f20de427480c86f50bfa427a18fc143019a030401180190a8e1bdc09c831e84831b1c4ee86e70dca4d3c504853b04811816104832f2cc5082e30281730c0213b443981430dc62824196896d0c02160c4f7807310ee15c4a14820b1f6d21de038806f09f250ec7a64605828605cc30283208e27162c507807100de27dc4f446058c02162c36e896f019a0304037820903e2052479886f71e710c8630089a7047a1b7437089a90b16266a0b9c1430046006437581730b020c84302899b269e14ec19781390c4918160a1832102e618042c1837713390c861ac8320898f15c444e432182e6180437581430642252c372892b0b0624c41bbc57111210c864878601019e0334060870506d60e3c104832f03e23ed20b9c3210c0205cc0a194e30182033410486eb00e2008c00c832f2822501409c83770dce131c0f889a10a762d2480844c79f7a14147dd437793360dac4ac4321828605cc38280c1019a082437580d100de01b427685bb065e07920b9c143064205cc372942482e71b1c300814302e50c861bb84ed0286030406682090dd61804068832f064226a42dd81f11f790c8630081430182033410486c70dd61bc442887ff0f66214c3d7832f0d8201bc036802300325044a0281230266181419083530e1e1c4c2638183129d131e187814922560c6c7ba83271bbe131c12d86078902083c913460580de246cb31890e86ef13b40a180c1019a082437580d10b6a0cbc190c06f00da07967b88e071c7105cead889a8828718040b989b306ee1814303814313c227d426290c710a21ffc895896e828722d430380d102e6033430285bb06ee0c8430089b30dd61b1c031814310ee1bc4a71873910b60b0c41285cd0b9207940f784770eba1f6437485f507d60cc49ff41438dd60e4c36390c729c61ce442882c30ffe22348948142911b01bc446895c8287431c42d882522b221443ff84c52c5e13f40a1835323f122d64d988a98a6e1802303c601136614dc303489980e201bc816831d1f0d181e2b68606911b0cc49d9460782e60ddc1908601136623fc1d986c7097e37ba302c32102e61b0406880cd0c0a16d42b8855b22322232302c9b30c020c840b9860706ee181444c488d86a60d8444648998d8e1b8c378885b104a214444c83650e22173444187b3061e0c8c192898902be01cc0368e4b0c06396244cc6c70dd61bc442d88252cb61732302c377136605cc36386c10c02033401195d30702529c0ba871d0c0a063444c857b28de26ec98d89b69133) (q (ReplayFast.packedGroup 6 0x9a47084dbfa932381cb5d4db5869a07641a34a9d953a04ac52e4db19b7e3a646da82611b613a66131826b1d3136fe7538ea11b7d3e866a996949bfb3e847d38dfc9e4304ac0948a629c1f0da41b58c709c17382c0f881e91445382e58d81e7145137fe7908dff1bae097c7774e03823a062a6ffd3e304c237126d9ce0b1c1e36cc6ff8e0b1c1e36cc7014d21994a33cc1b38d209a5333fc65783671a51383e705826704d209747074dff84c237faa09d6b70cf21aaaa06c4630ab23ceaa04c3fd0bd54ffe24e85ce9da712fc29384de9d233a4476953ef87aa11b29f1c26304d63b92771c29305223b8a417c0930122195a31cc0390c723f34417874488b7025c22d53c182b63c028d0c03923413f562a386fa9b67098c13582691fa936be6d993c11b5e0a346da53c185220a4c70153b38ad616ea922c7790fc210f229cc4c90a7214727e3c7d91f8d387e1b58e2e9c03213c92293e09b6736cc70082971c3d45ce3719172a727133c2b4538f806600c418c44c79e72131c798427da70e09f4afc5387806a0624af2535b80620a0418b898b0caa0d34248818908910f7e1ef94daa6ab0a04a3b932d855603d40565327a4ba0ea298fc491253511962329304a6370d4c63552e3893a116a94ed6df2c9d485e3e787c8885710ac216921708cf119c982487581c617fc22788749a4b30fc1ac8d249ad714dc6b54aa1954204ac5305257829e00bc1285233896e1ac2915c12b18b9485e07b80f108590dde02483769d8f03bc763520d8db258ea88ec6472ada447435551f9939e526435551cba02a3dcc18e9072a393073c91c51c783aa073cae946279c0e189a850c381074536566ca90a0a2e719fc30e516381f2080a8b0c4972da9455e33f95769fc71b942d8871a90bb0dbc367862f1c5621748e84fdd8dc619fc30f4f1b899e0efa715c23f1e35382e7ee8e2b1c153f767ee825f04b63f8a7eecfdd04ca400a6f0c06500ce01ac6f0514f8b8a07ca8a4c06501ce0ac405e51238a024f8a88ed577257644ea7fec5871ff944363668583224543c625f86d3238e162c29291c8a1970ebc21c93ef079542ae02e910c8acf159c1a6509f8d9e4e9a84ec28106960d1c08e94b70ca9424e3398650a0ab41a42fe9006a0470afc12550218bfa0afc9154cd19a7e33441b78c849fdf1204a564fdf873e4b8a7e6c0dd00f93f1e0df80ed0eb9240e36c823f120520264048fed2092096480a48099012099c12e8ff690133f7c1308fd68d67161c86488090d661c227e2d6d30e353b4e73b8ed3032e3b6a7dbce6f1cca39c4240820f075a489a4b0c9610d3d1e0e02182970f065152750c25f1d413e1ea09816b02be3dba7c1cf8302d6057c7b04f839bba05847134f81807202627b1d68302653d7608681789eab5adc92c4f4fa70e0a2279dc48f27cd3cd60b08dc09e67088430682509e4715340c64eed84c617f42864edd857e209a76ac35317193b360ef81549d8f0adc8b993309d8739b472e8e5f1cca48cc7334ec1806600c4b454eb982b239aa725c2b105e52ab6805831d20d12a4e55681f1152538c607c81d1041129b65368a29047e2ab2703c221059a46326f3c10f23aa053a5a4d4a100a203148744ab3858e0c2250cc04f0271283e07c8208941312341dd83fa940317ec9fb8791105e18d24fed30d07ce27de0078015242927d62c581f103d22a324f4c9e91a7207a454c49e983e2079c55949e7ab4a19aa4f2c48308ee17224ebc4830ce11986330858f0e11274e0878152939f0b5412a49cd83ba05524e0c7f5293926ee073920d00f926ce2c185cc933f11c425047018dc21c024c4c6e50e2e169c4c0c48f089125fe36186c10a3525665db853317a5253e29b85351761252e32d862b275124ee86795c306ca3d72489cb610aee28ca47fc0ef08ea45d247ec05f2d51235e29284552bfa446a46ac527133d22d603795e5022e00d2457c6030bf64212398c6d50e624522454c065242d22662269482911b0fec0198252910711fc95b473988e613cc95b472781fa01b40f092568deb024416680d88bff11e41d883e48b13045ca5b44f583964a721bbc3ad09b60f22120c6750d55086633a865284170ddc300820b0432277429b80cd018201bc03682412da250142a5857b04050dde10c83308483008c00c93f28433082c49581730286180411e85810e3608641208547136e04ac1bb942d10ee13d47f788d489eb16040f8899b2b9616221bbc0710df21914a0f8ee6843358c40b9420b82e6050c300807300de1c9c1bb86f5061e1ce411e8e4f21c6160438d8877041621dc11e8601043217140a48365047a1b6c039807100de01b47bf8de51ea60c947c184f50f6a4be442586451ec217fc12f88dc90ef03340608f328e731804393852d02921ce2439d011063a41ba39cc37700de0cc47b746f586ee1c9c0b9860100e201bc29681491ea63dbc1988e4f0c8a3b0a1bbc7270db605cc0a18601019e033437a823d0b02160c38d81490e7224c42a3892706ee0e2443987b50fea3d8c49e43778286572c1bb47398292050c11e85810e360d9430085830db60c3c19287b50fea50042a389808deb152c39c86f490e71c6cae5836512260c4c19246f58c02034406680c10ada15ec27385b51262080c2c186f490cb039c03e47398e4e152c39c81490af6274a39cc727061e) (ReplayFast.packedGroup 6 0x39dc73783ad1cd6497c8758e63006e108410782591cea11cc0778739230a1f443eb8e5f234a1e048bd8245063a39b4115839b262e399ab15d2511cfa0b543068251003e43aa928d16b1cba4944b158e68a4a3106c737848124a24adc3eb917b01f249748748e63003e58ec16382510c86593e8708e6aac7739941608603041e0934735831d073e39b4b17c1d328f958ae07c90e901f2106c7379251090201b40288e632c5639942118e7708424adc73a87d123521a5407791a50fd612842518f1f0b8239e40ea848f0dea4cf4733562b84b2467c30187d722f64fdaac7c39f1cd556261d68e6eaa1b17fc928c4ed2a1a39740e89250aa1b13cc44c532989de22662118e768c670eb423993a50c66580c73480ef0d2e54342fe8e6505aa56241f2958f092239cc4cf93291131563e07c806d0f32036472e81d52b1d562602583ad0fa21f2c44c8e730fb21d143eb882d2c4a36b43199603092239a434b95890c695896074807cab1317e473e85fd1cca0b5403887d90e8a46a49d2847300d603bc97e95891b5a03e406c81b903a61d5c15a8e6caa1b54341f356039cd6574c73b84191cde4974731804b0c6601b49d291611cf20eb4239806b073e51f40e781d11cbe3974043810d09f20f943e887cb0e4a226410895fd9ce647c63278e668c67574c73b84191cde0eb473e92f30bf24cdc3488e690fae20b431986eb23e239aaae9c62907c21264291842500a643aaae1c0ef0d2e128aad8c4231cf5569673b84191cdd56260458e730112399c979956d8c9e39f2998c28d04b20bba3edd48b1cca086c07787db0fce20cc8d48481094648642fa8252a4331204422922907d64cc4739858d243239e2a86d5890c69540ea508e628f3f0af413a879f0cd553ce1d883af1ce2100c73754db80d21d7490a87e1002a10f2a23c089288d53662108e7b0d260b042408603295e5224419866aa95f098412c825f1cf6398c6d6948b295b108473a548b8582180c24080ef0d2a4bcc73d945d1b5a108c92f8e771cc2478ca37d46f0fdd52263018481235246cc1f3801527e9517607782c104be3fba958c1d51cf14a9e07581c1255d1c9e23c84731ce639d40498726a36f46dc73392b10fa546de24981e100da4d1407c8e61037a5172334c0b30bf609843e987910f8a19a2884c4091ce119a634985fb04c24e9415992a70cd211dc24187051cea39e40f09109000e085473382cf0e4e36b403e87430f5246dc1c751098d2617ec13082b32212091c8d987a706b60bca957c6930bf609841599483001a4abaa41c2b300d210d2a37c81b0cd54f8e2fd800327c5245e05c8e7525e639c4a379483122e39b2a41c1cd038a39e42b28e5ea8df1a4c28f844b09424a9c40d87ee922f39d49798e710372245c72f81c3038e397473c851102a9245e2b28e79039651fc72e450f9cea17d415980030ea611cc23b84751ce239f473c917d1cc2057c72e81df0a1d000e001800d122d45f62fa81d5092601cc30c860b1cca39ec1598261274a1a0c98180d91cea03e46d6946122fa39caa30c08b08e21d4a8bec60b1cf603e46d686191cca09842fa81d528c239b42878e5d281a0c74737902322fa4bf2287c3f90a1d51861fc80f90c16124c38a937d281a10baa2ece5d0a224c8a287c1510a1e0464972521988e6518441987db23521f9c1f39219075a112ca2e8e6ea8c30adc34a84730cd5517e38285baa8bb3cec2b28e5f0386517472e52af8cd64abc123545d856e11cca2dc5a11cd54cc61d68e6f001e4bcc73d82b70d2a03bc239806b0eba1d6c3e2879d0cd617d43018e650bd2398c99e82571ccd4bce15b80ef08e601aca2d945d266209ac13082671b5a3994731925f22e2398473681bf28be4cdc007875d0f8a4bcaa2fc2b70fae206c979545da8ba09ac13082671b5a3994731925f22e239841ca8e6ca8bb516c15b869501de5172a2dc2b70f461f6c97945a18372516c73091810062046408b945f02aa397c73484ed038e071473c8e6d222e0e6c9a88e7124ea031c194967b1cfa1a5438285a10b4e08142be84491ce617fc94b87d6a8b706ec9778e5e80ef1204301821501120b04034922707ce097c3e891a91cd201dca2f875680ef039403b8e6128b6041c8c0545fa5de397c0dc81bb038a05547308e6d01fe4d427e3cfc71cf6512e12e925d1cc53f1e2078e71083639bc04482c100d2180c24083ad22d63984a578e6d08420f9c7e38e74a89343a400e814ea87719bc9b78817106947369d286910d2639d473482c91091467e30183ad09020fb2115c211051a08aa304c6090d893eee133919e99a32e041aa835b17f133066688d1706ce33027a2ccd106d60da46394df19f7637c40b18f30999f320c1b78cce9d7f2f845ea853117713a0e0b1816902d63afa73fc273239a4f7a149ce7f05260a347414e7f9cfe0a447a24959929e2562a17c5150d8928f6a178a3d025628caa17c12702522d6a5c0c35906be0d4c5c04f1fa85e3c7c2288e74a85f114c2268e72a51303a4944899ea8570eb499b51e388e6522a115d1e306a608aa7d3c6431f4d04ee02a813aa85311344cf94278fd21f7421c542580ba04ea4cfc44d133d508e574835316194f8e16082630ea53e9e12b938905553a9e15e866c8c3f1b7c339861e9d433a647f6901504b638ea74cce9904c609747024e999fae))))) (q (q (q (ReplayFast.packedGroup 6 0x39ecb8e92510cdd4bd697a8e66ae3b034c34790e11cd21a5420e8e74a1bf074c73682c303aa39e438384830186034cb8c866f0d1e1a4c86f8e68ae33034c928570d81861834961962b84ae0aaa9fcce070112399a93cc29d060d19a603993a501b24d1416982c91cce39947348089042a49e4073866927f1580e160826308de124c243848d0cde39e473a8e7301d251842c884a2aba703a445455a5a1d236b2a1dc49507f54ff6158970d1cd14fee0ee8150a79b0ac49a1ce071ccd4b9e2478e78a4a317d412a5133a31a00bc0a950ebac4a09a4753c8431cc52d0e07f8798940311c41d784389033103c73d466d8456398407683e10846106c73b8e6f1f6e08448f186951031084602583ad08e601ac3f591a90e724adc1f38e5d09da13bc2fa8e7904ae077c73380890422005c08381508c670ec41f3422b845639ec3368e71140218cc73b95d31cea105492f85ee940309641158a011cf519b612c822b1cf619b4500d25f1cc6099c40cd3fd1cd119b68b5822b1cf6096403680f90cda39e40ea93a50926036416a8e7d246a39a434986f51cce497c73182a508120a343578ad28cdb397492891330bea09648758e6d1cfa1c1c2c081c90c6639dc2788a010cda20645a1466d84b2095c73392511cfa120c8758e6d0e0e08ac73d881b0cda121c73a86911d4d19b640d825924a239f424190eb1cda1c1c161822b1cf64e9407c92351cd21a4c336525184b2598ca5951339cfa120c12c90eb1cda1c1c16185811cba07241158e7b0c6639dc2788a012266121c73a8691287544ce241825921d639b438382c3045639ec9d280f9246a39a4349866f106a205c5a1d36f1cfd280612c90eb01a6598c128861b0e3e0fe45a14637863a49043c887d909e64f9212cce65045639ec07c82591cfa18dc734925d21d2398c029825d14021a447db8e7f881239d231bc22b1cf61a4c130925f1402398a12cce650456096473486371ce2497cb154637845639ec13086331cee574c73a84151cde0eb42fe82b301f243a492f80371cc6083c31b4633845639ec20f925f1cea103473186331ce109661158e7b04b2107c73a840d2c0639c212cce651cee01b41158e7b274a458473c82cb01f245ac72e84f12b1e0c2489986a5051639d4b018e71092a09649b596e91cce39b40e78215063a39fc72f422b881e39c49288e7d045639a48fe8e6a845708ac8b58e5c8c6718ccae995a4a1d70b4c9fd90ea84b3125407c806d01224f341688e6d01b21e6415f81d5039e397473c831d26864b9c3b2917b2e32083c122825904ba39ac73491fd1cf54b9e973971b881a39da93cd3a50bfa17ec73892791cf95c6692f8e62a15317d421a8e75059a399c1638e6905aa39f403382af27065aa440d91a9215219bc3498e7b0c265bb61f58e70a153035c06987050e0e39e42dd85db0bae5bb47304435859a399c04482c71cd20b5473e8067055e03bc23b8695086900460e48067063a002c3ab919923660044126400b8016003485453318d2a03bc15782d3059e3994733948b295e398c3e9910726615c5e27685f507f239c4035921aae2b0abc16382c91cca39b410a831d27bf09343b193dea9ef1a54a7b571382be3972b88c1512d430464b50570f82be36b2b86c0fb2e1736b4b84c0ff2e0f057c7305705873249d2b81c15f2e03053c72e56ff89da13e4b4552f78396071c0e08e5d1cbe4bdc73056fd9cf61a5c16c80db0932078c08296f31cba51fc70381551cbe399404381bb00d20acc86c96fb8a2239e286cc47521b151be0b58e76a1a34344a3796f988ee39d2a37c2b70b7e434473a869528de128ab7bc1e10e2a5bd69d985bcade703e4b78ce612ddf1034b76c1611ced5bae2fa85fd0d1a1a8c73d56e980da03ec06c56e78aee1622b72c1bf056a209ab54c08905761d5a8bec0b5017211cc238847508ee39c47398e791cfa024c504916122fa39a291fc2b3057239a491f8e66aa1b122c38a85d70b754ca605a80b9065203fc239847108ea11dc7348e711ce639e473e917d14113cce07683b100d611c404593291cd23ccca8687df0fd61d5c0df81c1037a06ec7368e791cba397c08b96a923c65b569008e76ad5311c434a8e7d087a1534a8d94918aee5242994d3291cf2106c9ac8e6f01f603b4238842321d239dc00e92b90fd646a42ff873909da3974b4cc1df02a14ca620d935901da11c42e2849f0fd646a499485feaa1b46a42ff84ed2a1a06f40dd9698aa1b3ccc035808b08e203b441387e7084603b42388e772a1a4ae2799c2af05620acc15b8e671cca3ccc73e537584b2083c159847300d603bc24b84911cf239cc04593751cc207042e293f9104e17f43f38e7b08e6127ca86c41b26b14dd6045847300d64dd48d487570396071c72e92f71cbd4dd61d8950d07ce17f473d525780d639a40778265007a01f439d87cf24ae3994159945d1cfa125c2488e791ce64dd42ff81cb038e13b4b4cce5d2646397a92bce6901de099401e807d0e8a1fc43a187a90e761f3cb4c85f505de39f424b84911cf239cc2ff84f924ae3972177ce6904ca03bc15b869504ae0bbc1468e66ad3311bc07792291ce6124473e8695243348642515697807a5892b4ac3991cd55a2e0a88e5cacc7086cb2dce632c7708a4207962b880617ba393c47f0e4e39e2115d62b1cca0acc03584230836) (q (ReplayFast.packedGroup 6 0x399416586031cf9092604082af056e5ba473441dfa2f64f6a040c2491cea020423a8e7903be44cc6d641df9fbe39c4b8d82491cea020423a8e7903be39740ea81611cc1020612c8e61010236b486f8e6d03ba16a472e50df810236b412c8e611fbe39c42d48e5d081a077c8b28e788b533f7cb778e70810309647308081010e397c0eb97128103092473a82230b52020473281b921be39ec13195890ea5437e7ef8e710816437a419c4011cdd09661248e75044616a40408e65037209640e781d31b5a397c7368087057e1d4c12f82631cd620cc7348e7b23fa39f2111c0e901da088a2d4c5f51fbe39c41248e750102399490d8dad045639842078403081a39ec7378e770bf6171c73e91091fbe39c41248e750102399403481b92896282427691f1017a209c40b87e7093e112c28f854d0b52165473c51f1810247c4732544b849239d47398f1f075e4bd6a13849ea437486c04095891cc9486e86f8fdf1ce2020473281b908160ffc73d8e6f04c64f8c01f8e7d11524426044808b2bf93f7e1248e750102399403481b901aa034c23991091cba07740eb81df03a239b472f8e791cc20afc04385c501da1d5c05e882723521f043f3944b1b5a436424f868f243613bc73b8fdf1cfa5c8c2fa85fd0d1a39ec38284171cde00fc78f88a90c9e08fc97a57238a1a0f9c13183ad1cf6105c7374fdfa8963f7ab90c03f1cdd486e0408e65221239740ee8e6d057e06e40eb8e5f010e092473a81d11cc203b40ef8e7900d243643478473017a205c3ab91a90b8a0354069921b0b31512e1248e7508e6442472e81d71cbe021c0dc80811cca01a40e88e6101da077473682bf017a205c3ab91a903be39e406a80d321b21a3c9428e7709de4dbc90dc3eb26ee1c142fa868d1cf944261248e7508e6020473280690372442473b944b1cc203b490d84f91cf207840ed8e6d1cbe0afc04387572352057cb8ccdad250b108c20c8e7b250a39ba90dc2491cea512c73080ed08e60204732806903725c6473681d91cbe021cb90921b2e42092473a944b1cc25c6473681e11cf2171423980ed02be36b48848e770102399416082b91cfa399c20c83eb1cde46a43f5849f0c9e3c7ab90d44b1cc2057c6d691091cee0204ad88e64ae33092473a944b1cc211cc076815f1b5a442473b80811cca0afc00895b18bfa56c2a25c2491cea11cc0408e6504b2073c0ea81d31b5a397c73c8e6d01d213e442f5109849239d423980811cca13cc0b08e6104b2073c0e98dad1cbe39b4074885e8493020473282491b5a5c8473d97191cd2512c1248dad04563984b928e772212058472e5109ae3239a41248dad2e465c8473d80811cca077492e8e6d1cc60afc1079109048d5c96124841f1b595c8e3c887d92e4239ec1248dad0102399420f8409082a39dc7388e6f0bfa4f9427784f32e4639e2b8cd7211cf609246d6822b1cc2020473281b904c20acc075841f0812105473b8e711cde17f41d689fd2e3211fc3c88e790fb2077c1f484f31cb944262fe9108ae47077c72e5721849210846d6571f880e39c2902c41d1ced09261248e7b083a437a810c29d240909260408e652e465c7c0728e6103a239740ea8e7903a639b4b90831d04c617f427c9021002a0922b8fd7230102399413181b92e3e39c42fe89fd2b130afcac48e6ca3e30ae48f853e384c60b049f15723a26639e423f97219ce25c7e20290deae3302ec0408e650bfa11fc1258e7903be078472e831d1cd95c3e3278e72a267077c0ea9132ab13074c0ee9133ae263982891c0eb01ce088e730822b1b59020611180811b59088e11180d31066437c73e82552266185c89142238102088a958c61304a1088e1118e7d1fbf20cc6d6422381a64634061801f21d236b47ef8e6104464ac27efd70f1cb9088e10d8e63007a08847338089044656240dc80c31cc2073c0e98e5f069e39b4735833b05765c647ef8e7501d211d445457199cce398c73482a5051a2b0ab86c47f2e390206069918d01860202ac4c0c301a6463400f821b21d236b44198e7d1cc609a41328e7b2e1a39a28b2c0c301a6437c6d690e9003e4594aa9d18d1cc9459673b90df1b5a08ac73081611cba075c72f80c321d2014402982bf22ca17baa26c4ef1106166440b87d4a2cb05ac6d6841b1cde103c2108e711cea03b49f648339066437e73b935302d607447304833a1be20cc73050dfa1be39ec069815f1cba5134732825522664634308850122c95136aa990df1cf6057c72e840b1ce203940dc806503ba39b416181d71cbe021c3ab91a9289a105cac483e6a89b180cb8c4833aaa6437c73d80d303a2073c0ea81d31cba397c73c8e6d106639ac732971f01ce03a4734944d1ce95c7e42f84f92e33102c73850dfae3239840e890df26a55c660b590df1ced554e24192511cf2077c9a950dfa4a218a432c80d321be39944198e5d04aa44cc2849552a4a3120423b8e71240f101473a50df8bf6098c16081b921be39740e88e6101ca4f8a86fc2c10372057c73081cf03aa074c72f8e791cda021c18e824b232e1e343c880e70f821f149038e689067057c73081d51cf2120c735813f26a6019c069925101ce03a47348e75073e484c73d971921be20cc8d4971d080a39c2b8ec4f907d549460e98e6d0586075473c87070906073c72f80870372034c3ae87c521be) (ReplayFast.packedGroup 6 0x3506a578e6910c64b246d6486384c639ac97c8e7a8c6711bc05d945b08de031c0f58e6d248a399403481171cbe021c05d875b0eae1d748bd881b23521f8425c8e7d0c661234738860310c600549fa94af1cd219ac34796950611218e23783e68c67045c72f8087017611bc9228e6500d21d743f084b903d639b47398e7d08de021c05d80690eba1f843ab91a910c6153c73c84931ce2180c319486388de10f41d883af1ce239bc24984871cf239d420183ff26a236b225cc46f092a125c2488e711cf2218c73941eba48a399403481171cbe021c05d81c503d620d425c846f092a125c248875d1ce239e473987e110c7153c43144b983d620d408b8e5f038a491473280870236046405d8029010212e42fa92e50c1239c473d936f285e399c6a0864f1cf239cc23f854f29b550be05d821506761f4c3c493b3a34a09da9b7c08104c2098c73496e91b59350633f86c50dce4ecca1744b98052008c04080d903d620d408b8e5f248a399408d8119006212e49b78d411ce54dbe01881eb26de275c7388835022e397c04380bb038a491473280690232046c01480230102036425c875d0fc20ec4040843d0a9a1b14a17c70f0a2616f29b7c1eb106a045c72f8087017607149228e6500d200c408c811b0052008c04080d909721d743f08e7926de39cc2a786c5087a0ec4738851528754dbe72f8d4180d2193c6a08e66897312e473c847f10c339c4a17943a897302044eb8e7108e639d443084b90cea1b1428985ba93af1444a1d48618d1a1c3c3624835804600a404080db044603642458e7483d7045c72f81c5248a399405d8107004600a40408e7d10c2036c11180d91cea121c2448e711cf2180c38381eb106a275a0f5c2231cea122473c84851ce6153c05a8775102e05e42cb81930b7e07ac8828e6090c339f408b8e5f038a49147328069010e02ecab696a1017a1d5c40b91a92d9a13b443093771ce1218627681171cbe07140118029010214442848e791cee1c1c430936f0a9a153c73a8e730962147ab66c1171cbe021c05d81c5248a399403496a10eba1f843ad881b1d9a39e4b6686030bf639c473d8a09080e39cc2008e750a9e521c73756cd8e0e02ec4eb56a18232045c241848108fa39e47388e73222e2822ab6c0812d421b9c0aa461b8c361b12a37d6cd1cfa12042fa808728b61ca205dc2af005e463405d5245805e463221dd3e11ce502ee73282b91cce0afc736956d068600c40148023003a576492282c11cfa00bc05d8e792dee134ca7f8513024102ee73282b91cce0b0473e864f1ce60afc736956d0686397c19b82b31cd2020401482af248a5ba46d6802326d6398491f8e750176041c2a793e10ef21f8421e843b07624d6473883ff28dd55b673282b31cd2020401482af248a0afc736802301b20ae4733802f224e0bec1c452459cca0afc73682af010255b41c882c11cfa124473984951ce20ec424b8e790572399c15f8e6d0176041c19b83431cbe153c92293e0aadb0b043428e7ca47f0b0473e8081091648faa3fd57706654d4603284750446020473b935302d651fc7358e611cbe0e6c8de808702aa041c2769351018a03fcb3d83891cd21c1419b936f1026205c3b880bd22924f8415b8e672ada39ca2d0c0b70b415bbe0408150a89701942e0852308ea088c04088270fce4674a2593530896147c2a690df2b29509e11086529e3f11dc24c8e731e3e512c1d79426abfb00cc1fd8a09287639cc73e95fd1cca088432b55fd8116124c73c846f0446083403482c12bfa39ec34896031b5a08ac730964f83824362b01c5fb0582098c12387910fe21f14b0155fd8816103c2008e771b5a39bc9ac85c1075e509c8ce53df858213e430193dea89b11dc240847d1cea39c4739809310914fb623b82c30ead408673681c90b4239727efc16b1cc1219616290208fab097c43242118b8a070473884730faa17d42fc86031cf6399421193891cee398ca2682110cb644423eac5c50382078c2c08e71075a11cc111849901020f9c3ea91a9102e1fac88886911cf6108c73b85e309de51342ca86630e0e15347ef93ed1cda02244ea8e5f1cce14641a18190885339bc73883ad08e601ac04982230102123c2148e7d2bfa3984b27806d01f65ba491a923b059239947338e6d0c0606fcb6e96a8ac9f57f473084991b5a562421355fd8932020411580ff084e1764ac782088853123c24c808105965ba421484270d4657f4b278e60abfb020424782cb2dd236b4ac4c15f1cba51f62838ecca54b1f6473792a51ce211cc39c92b71cba13b42778ecd1cf14a9695285eaa897088c24c8e731e3e11c424f52a5881e486e0b58daca3e3125404082cb274a5ba28e1c2d700da020407d8399274a0c241c7867d01b146b616591c2a2cb177c10451338cb20f8431086a71cd643841628652857b0af40e681c11cda3984b4a808128f90af624082bd0112459489986030b5144ce04482bd090201ac111875d0fb20204899516580d6088c3ae87d9010217d4899d71d07d6397486fc4ed02a93f7e111806b0456106c7308e6f038246b23acc2bd04e909662fa82590b535264732425984b236b42fa8473044601ac04086031cfa125c16592a51cda16a491d80d91cce023c10a87591cbd16a60378e5d1cd647f4b834259810208ac73093a51e6639cc24792352dd2))) (q (ReplayFast.packedGroup 6 0x9141719272823700c408c811b096239f4ab68861010207ac0aa4513841239820f5c1eb096239f416a8e6505a2399c05d82cb1cd201a408b8e5f05ae39b419d912302321454043811b020e183c0bd8775017a11fc73c85130d89183e00e81eb018a12c473e82d51cca0b2c73480bb21d236b403491230a2a045c72f80870a9a183c39e91f308f211cc7398e750faa1174b90460f83d612c473e82d7022e0b4472f8e6d1cce0cec16a860e8d43097cad244b18a2a07ac08b8e5f010e046c08c80bb096239a416282c71cce399435087890e0e17d43e98fc71b5a098c73d87a521fe39c23d2ce6500d212048f9822301ca39d48998e608e0f1a843c481eb096239a41638e6500d2045c72f82c51cce085428a808701765a848f987071ce24fd47e3807b1b591c1e0f584b11cd20b1c73280690a2a045c72f808701761a84b5091f3044639d41648e6d058a399c19d8119069e196406b803107f6445c98784071cf239ec38385fb1a2d1a8608b8e5f03d612c473482c91cda0b14733833b058e183e732821501764eca258c11b023200bc2588e650c1e39c4308c61b04a5183e2588e652246183c6d6802f0232046c30881171cbe046408d80bb005e51bc129461184d639ec12986110d89183e0f580c5258d12c6258825f295e09846d688191ce112c6891851503d6045c72f8087017612c473c84830c1e36b43198e710d4217ec40c46a18c6639c41158e6100d2448c3ad87a9288e399c1678e6d10ce1a4c40c4633a246180ca218e632916536473a460f8a2a01a408b8e5f010e02ec3ab91a90eb645ec040860f1ce2180c9fa801521be0fb2307c515022e397c04380bb11524f8c01f88331cf512c6258847709025a8473a8e710bea0ff420484071cde36b473d869325fa1d0c4168634896301a4891851503d6045c72f80870236046405d80310eb61ea48bd84b11cda183c6d6822b1cc2219c3498695295a39ea307c51500d2045c72f808701761d5c0f580d70062183ca448e708c1f14441fd85f50ea512c606b80c501020b3c733821528924fd46d684b11ce114560f580d7018a045c72f811b023202ec0188023005202cc05c81c70376071473c8e611cda43d4115936b05a639f46d68e691cca097c2588fef1ce112c604086690a2239ec87f83fa83d7045c72f811b023200c4011802901024914732863301b2036c3d28e7d168e39cc3508e7103d639840808b431cd212c40e38e790a220fec48b90ff1cf512c60148023010218cc06c81eb1cc20ca43d28e7d168639a434a847701b6491473281171cbe021c28a948283d71a8473887a51cfa00a401180810c66036406d9245022e397c0dd851503d6120c23b944d2d4239e473a8e690a22101c8688fdd096212dc9bf41eb822e397c0dd85150f4a39f40148023010218cc06c80db248a3994034808701761d6c40d81eb0ce114563508e71168e39cc3d28e7d248a399408b8e5f010e046405d85f50bf6282473d8509222e1004203840f1cee39e47378e75289636b20f5c1171cbe06ec04380bb0052008c040863301b2036c9228e6500d21d743f886a11ce22d1c73987a51cfa04640f585f50bf6196c5048e7b222e101c73c91111ce907ae9228e6500d2045c72f8087017600a401180810c66036406d875b10361a8473887a51cfa07ac736811b023200c433586c5239a145473d860f07f51a863d28e7d0d4200a401180810c66036406d92451cca045c72f80bb0c0612048c44b478f4a39f435080290046020431980d901b6491473281171cbe02ec23e8b471ce2180c8c4d1891cc206ec4fe518981b608ac7f78dac968f2d1c319811b023200c48c483fb0dc61b128c4cb470e0a1e9473e847d0052008c040863301b2036c9228e6500d2045c72f8087023202ec27691171cf2071c2a780bd102e166a5a3c7a51cfa11f40148023010218cc06c80db03d639b49228e6500d2045c72f8087023202ec0838b471ce24b2488b83911cf20cdc0e3918927c14b263d28e7d08fa00a401180810c66036406d81eb1cda491473281171cbe02ec08392e92dea39e25a3c7a51cfa4914732860325f11e9608d81190d8a4b2431993510d1a1a3c04081170232046c0f58e6d168e39cc35080290046036406d8e5f0176041c1c8838f066e0e4c8968e6905e61e943b893e11cf2144cb7b53518102045c08c811b03d639b45a38e730bea4b9497c8e70968f193c5a352f98d4200a401180810c66036406d92451cca045c72f80bb08f227f40dd8e61045614346d652e980d2021c0e380bd0eea0e4419b93e0a59307ac9648e6c8d4300a4011863303d639b49228e6526de39ec3508e71081e102c6d68e7704be39a49b58fde8d4300a401180810c66036406d81eb1cda49147328069022e397c04380bb0d4239f430194af090239a49b58e61037639ac3ad8399103659ec6a0c7050ce11a8601492451cca18cc9b78e7b03d639b408d81190c12350473392c90d1a1a8c350864f1cd239d4739825f1b5a08ac7998e60a593046408d90ba9a83045c08c811b010207ac7368271168f1b1438894848c6718cc06381eb1cda491473281170236088c41a8e751cfa121c24484851ce215a46a08b471b5a039c0728e691cc212a49744b479cbe088c73a84851ce6122473c854f090e39f45a384210c412d1e73282231cea121c7388603168d) (q (ReplayFast.packedGroup 6 0x7ac06c44b99cd20b8c73691230c2a39f40fd8e65023639740e18087016a39c403380bb020e008c01480810eba46643ec84ed09f213cc73c8e77092e43d438a950d26fa4a1408242e382f6448c30a8e7d03f6399408d8e5d0386021c05a8e7100ce02ec0118029010218cc8f9875b10be0b8c3ee87c309da13e42798e671cf239dc25c80d90c9e39cc1d8843d0a9a59ac2da87050bb20de41ca8e608c6702d4738811b1cba008c014808108de11cc06c8e7501fa07ae194860e82f7448c30a8e7d03f6399408d81752d9e39740e180b51ce202ec083808101ae0b5c1688e6d1cce0c7419d81eb05c605ec23f84730a9a39e473a86870b7a470426991b88c2b07ec732811b1cba070c04380b51ce202ec30184810f7e206473491230c661ddc6d6831d0c2a39b240cc7bf01ae02d473881fb1cca180c08d8e5d0386041c04082c50592399c73682152e2a0cec18e93df09da13cc42b87771cf239dc3c482230ee239d4a35817a8f7f02d473881fb1cca180c08d8e5d020e008c01480810f7e036c11191230ea6036473a8e69063a12242428e6d1cd639e47398399251e38023dfc0b51ce212040fd8e650c06046c72e81c3010e019c05d875b0eba45ec3ec87770f7e39a4a5793f5002a05241f647bf823639740fd8e650eee39ac18e8e6d016a39c424081c30176021c033875b1036180c04083991a820e3a3cdd2291ce51dde05a8e710902046c72e81c30176021c033875d0fb21d6c8bd81fb1cca180c3b047678eb61d748bd87d90ec34aa41264753816a39c408d8e5d020e008c014808101b6088c06c8e750912121473c91031ce507ee0fd84b0886b1c54b3541fb83f639ec306827285c702d4738811b1cba021c0e18107017646642798e7709f239e4033875b0f8647cc3b892bf067649cc0c992fb0726483c73042739c0e194a0fdc11b016a05d431481fb05aa49120fdd6cf0c3902d605a811b1cba051408d8e5d016a0b8c7328e6b063a39b41398dad086a07ec2fa8067017600c400e80230052020430a87531cd221241cc8e75071e0e2411187050dc657643b082631cf6182c3628e7d023e397c043875b103619c23b0c0290236397405a831d1cda02ec0fd85f5086a09cc6d68615010239ac3a98e690732212473a8223288e1d84733475384e636b421a81fb0bea02ec891825f00061d4a3b0d3171cbe021c3a9461585920b3c7348e672246097ca2342e384e636b421a81fb016a046c72e8067005e1864309824f1c0e463473e8e7b1cd2399c1698693224609ac73681c905c64e0c1b387a91c9510d621a87611cd910d630a8dad017207ec2fa80b502363974017831d1cca463421a8e7e8ec318546d6846f02363974011802901025bcc06c82d71cfa1c1e20496f88c2b11bc0fd80b502363974018801d004600a4017808126a6057c9288e6b1cc239f4a5986151cca0c7473682d7073603641c494ff2651145608d8e5d004600a404092bb020639b491a831d1cc909ce08d87611cb907ee08d8e5d03f61d846d641fb816a046c72e815f1cd639842588e65063a49fc73640b58236397403380bb020e02d42378493091a121c24a8e791ce639d473e81cb0116088c3ae91990fe213c473b83ff081639bc73d8691133d02d608d81fb22021d043b38dad016a399428a8e6926a60ffc20582731cdd145601780810a2a0b1c38340b58ece36b40fd91010e821d948bd80bb0cde1ddc73480b50a291d9e0fd876704561024201840d1cc239d49528e768eef046c05d866904c639ec20593528cd319a403e466f84be1f54334c007048907ee08d8e5d006202043cd8e6d0eee02cc05c81cb037a070c28a8e791cc2397c734822b023a047c6d681fb1cca097c3df83fb0cde4b9473a83291cfa101c3348e7a8f7f046c3d2c50326a519be28a8e69017600c404083fb0bea4b941258e7d0f221a543f887c5094619bc2df945e83f70b4c0fd47778f3639b408d8e5d0176041c01880230052052c276876107f636b42fa935302be0ffc202840b1cc239bc73a8e7b26d600fc111917d0eed1e6e08d8e5d0176041c018802303924f6427683fb0bea1d846d6935302be0ffc202840b1cc239bc73a8e7b22fa00fc11185150eef1ddc7348e650d2e09ac30c88a90d5e23923bbc2630006465a3b0c22b2de1145608d8e5d00ce02ec08380310ec20b1c16482c51cca39b473381c9011214543ab82231cea101420493531b591d8e3b193da8ec3046c72e80230052020430dc0d92dd25c2a307d7071b5907ee01480230102036408d8e5d005e072c0de81c31cf2398472f81fb023a186c12842e385c639a430786111cc91c1ea2693491cf9184616392448c1f046c72e81c90112019c05d831d0c1e11bc2498495017a39e473e87c124410b8e08d8e5d0392022403380bb020e00c41718e5f0c2239cc3838e65063a1d8428a87bf0eae0dd41bd92ff08e211ec1c987051cc239d473c92c10302435a3b0c46f092612549c18e791cfa1f0c910470785c6397c08e811f0c3612c2308c2e31cbe047c08e802f0e0e18447324707891a183e08d8e5d039202ec0838031042a0c7428a879b04ed14563b091b302964a349ed42e382360d94138817505c63994761825f04c220646d642e384e20b8a258c02f04a50b8e01794b30ca509ce97e8e7a83d71ddc3e1879d0ee646cc10a831d04e6) (ReplayFast.packedGroup 6 0x5ec72f80310bfe0f9473983ad0aca11242318e6e83bf004473e83791cca002c73c80230052052c730822b22c236b412f8e68829702cc0088e7d2212002c73c82e306f2399405a8e710236397403380bb037a057c3ab8dad02c246a422f40118236397400e814b1cd20044730815f222a36b2008c0b3001639e40a58e690302046c72e83791cca0b8c05d80b51ce2180c0088e6d073a03fc18493770d1e279a0a5c0b51ce20de47328603001639e405982e30302046c72e80bb004600a4a5781fb037a398411593031b5a517473a40b383020de473280b51ce2046c72e80bb040e02cc11c8e7d0c06004473682c9059e39a473394af26621f4c73a87910fb24de48cf8e7308ba39ba059c0d703020de4732800b1cf202d4738811b1cba041c0598223224639d4734851505960b140a58e7d1cce1d9430181de847306041bc8e650236397405d810705ae0b447368e6703920c74925420783020de4732800b1cf205ec72f811b1cba02ec08385651ce6022c10382391cfa0b5c73681c9246108e60bd8e5f001639e42b28e730a9a06041bc8e65016a39c4301923c840f035c0c0800b1cf2046c72e81070166088c8918e751cd214540a5875f0fba12e20c0c3791cca002c73c80b51ce2046c72e808109da13cc73b81810446448c1718e751cd2035c2eb851505960b142da8e7d1cce180c9ed941b0971060605a8e71023639742798e7709da0de4732800b1cf205ec72f8023005208e40de81c91cc239b411585d9087636b473e8181260639d4a2e8e6926ce0e749f541818bb2031406b937d21de0e0c0c082068473046c72e8149047239b405a8e71023639742798e7709da0de4732800b1cf2008c0148081096213d473e9109092e543421d871521ea1844b7595b1020908e605a8e71023639742798e7709da0de4732806701760c7427a8e7d22121d5c8f991a90e7e46cc30885fd07c639ec11c86690b3508e61bc8e65016a39c408d8e5d00ce041c11c872500f25c62308c11b1cba02ec0338757236646a41bc8e65016a1d84738459b884636b227ac4b106f2399405a8e710236397403380bb0c061d9c05a8e7106f239943018659001639e40bd8e5f004600a4040808b08b239cc247856501b2549cb3544b186f239940058e7902f6397c05a8e710102035c25880890116399c73982d10aca39f42de86032a4e1162258c4b11cd203141bc8e650236397403380bb003a1d5c8d984f51cfa0b4473386a1248113d605a8e710176180ca57824a89630de473280b51ce2046c72e806701760b2c1628e7d1cce180c044917927b50de60058e79016a39c408d8e5d00ce02ec040924501ae0b3416982c71cce39b473480890392448c3ae87e109720de473084b109da13cc2da85d91ced12c625885f5023639740339245058e39a489180bb059a399c04482d31cda07243ab91a9016a5bb21bcd2450962002c73c82cd1cce022405d82c71cd2448c08d8e5d00ce0b4c73681c90eba1f8425c875b0f86035c040839506f25c5c8544379839213b42de870502920de225cc17b1cbe02d4738854d0aca52ec739443b892e1c549be42e3804600a404080db044603642448e74801700bc0058e65231e39b40058e650c2239a4891811b1cba072c05a8e7109f216040bd8e5f023e00bc129918d28ae42a2005c11b1cba002c18e84f51cd9002e1718e69016a39c421d8e7d0c0612e408d8e5d039613e405d81070ea6002c8cc44f585c639a405a8e71087639f430184b90b020204735839928fe0e3a25cc0b51ce2046c72e8107058a0b247338e6d063a1d8c27a443b85c639a408d8e5d039602d473884f902f6397c05d810701020b2c41a9109233210ec18e8e611cda0e7407f838902fe080221dc2e31cd20b2c41a811b1cba072c05a8e7109f202ec083919902be3ae418e8dad238639b2171c11b1cba072c05a8e7100ce02ec89182e31b5a08ac730843b1cfa44243ae81610fb2117e9428e768877448c08d8e5d039602d473884f901760fb630194af03f50b8e891811b1cba072c05a8e7109f202ec12f81fb0c0617f473e8e7b2212046c72e80bb039639ac05a8e7109f2041c8cc815f26a60c747308e6d073647620fdd30d13ee0fb20bdc17b0c2a39f408d8e5d004600a404082cb106a186c30a8e7d023639740e18087016a39c403380bb08de124424b875d1ce639e43ec81fa82f7185473e811b1cba070c04380b51ce2019c05d8e69224618cc3ae87d902f6124424b8e731cf207ee1d884f907c905ee7349123023639740e180bb010e019c319875d103a47cc8d281fb1cca0b8c735831d1cda05ec30a8e7d02ea5b3c018801d004600a404087271cf210ec73384b903f6399410a80b51ce2046c72e84f9038602ec01880810e0a166c2cc854d0a9e39cc2248277066e0e241cd8e610b8a117c73a443b816a39c408d8e5d010205d4b6786151cfa39a40bd82e303f6399418e8e6d0e4e39e427c9123038602ec04380670c661d7440e91f30ee2041c21d87050b36153cb87443b81020e44327833708751c9e0148023006200740178715072253fcb7b4633823639740fd8e6505c60c747368e6902f6185473e8175016a39c4018801d004600a4040847f08f239e473987150c9e12e61c895d929090b8e734817b016a39c408d8e5d004600a404082e31cda12e423784730e4e)))) (q (q (ReplayFast.packedGroup 6 0x91eb2d82470a1e39ec1088e7d23e239a412480fd1cea1a5c06293811cca098414687ef0f52092a146c2470a1e39ec1088e7d23e239a412480fd1cea1a5c891822b1cc20a34a1d96f322220936b7d8e5c848f143c73d82111cfa47c4734824901fa39d434b9123274a01b400585f50c3239941598261049a1e9c3d591b30fe2091c106820f1cc6014401a828d876a0eec1ba8e6e849b093473382111cfa47c4734850f1cf618647328261049203f473a86970456398404088672dfa39b2126c2111cfa47c4734850f1cf6186473282610bea092407e8e750d2e1f4c8d987a70497166cb798e5c8493084473e91f11cd212542878e7b274a08ac730806d0102036415782d505a20b5c7328e671cda098410a82490bea091c8d987a710ce1a5c73f4249845639841088e7d05ae39b40df82d11cce02248f88e690a1e39ec16a8e6504c201a41579123081239d434b88670f4e1e8c8d98827248211c423a831d1ce639e472e83bb13ad08462878e7b274a01b400582110bf617e47328e71081239d411184770d2209247318051043600d41d583b5077639bca148e728493143c73d82110bf258ec73842118a1e39ec12682111cea10541248e650496398c12e8fb68497084473a824d1ce2120420a8e6f075a0f9c3eb917b04923994160824b01fa4e94036808129b239a41468e670fa63f1c7358e5d063a39b4164839901b212aca46424b81fa143c73d806d0102092c9ed826104ba399c7348e63051b48ec162829d09560c1a124c24904ae399c2878e7b2932525c73482a51cc6099c1468ad08493093473884810a1e084473a84151cde0eb41f391a900d619641158e6100160204310824928f639744218e0722e206f47348e671cda448cb5442498a1e084473a84150bdd08461248e77049a39c42878e7b25e639a434882230456398420c8e6f08be08448d48e790fd610a41ba424986f611641268e710a1e39ec3488223090201ac9d2822b1cc2478c3f587f123520f9c1f583b109da13bc2798e731cf23974258848f04921d721bdc24d1ce2143c73d92f31cd203ec3488223090219649d2822b1cc20204310923506f639bc20c8e7723c61fac8d483e707d60ec4277843da5ce39ca1bdc24d1ce2196428786211cf64e9404092f31cd203ec91a8691044608ac730845f042246a473c87eb091e0dd64cf8e72849b09341fb824d0a1e39ec2438e750d2208ac73084931cf217141ba8d9f081a178a1bac24d0a1e121cab9424d8a1e39ec9d2806d00160dd41268e6904c2099c7328e6300a2086c01a83b50bd509361ba93a5049208ac730806d010203ec91d96e9246a399c1648e65011208547e38e6d00d239740df8409063a39d4126822323664fb21bad3a501020dd4732837b1cd203ec91a437b86ea3994b31822b1cc2463c73681bf072a102473a84770a1e39ec34982d90cb239d435788e511c23b1a1bac50f1cf64e94124822b1cc20dd473c81c1087a39b42eb8e6922461a4c1bd88668baf0dd473c822b1cc2070424193a5049201b404080fb2476399ca2382231cfd10f6241850f1cf64e941158e6101024a9c73482c92dd10dd62878e7b274a09241158e6101020dd405c81bf037639b472f91cd236d0dd62878e7b06ea39a48918707255d0dee03493a500da002c3d387a323664c2c12393f71ce6083473183bb00a200d21bad3a5049201b404080fb24765ba473382c91cda0dd418e80b51cb90dd63e9878d0f821e243ee800b01020dd42eb91a3087a0dea2ebc7d30f12469410a836904ed0dd600580810f160dd421ece5f066e45a42a685651ce611f4a79843c8b3708ac730800b10ce46f47364515856611cc2fe95c30fd646a48d992aa8a1f08ac73080b51cba058444c44f589220b2cb7444b980165bba258ce61010207040dd8e791cbe123cb7385650b6912b61158e61001617142e396d51cf1117e239928288bb08ac73084730922125c7398e791e661714ae18e7a87c739c4732845d1cc60f8c73e945d25e636b43368e7a88bb0acc035822308de002c040948b1cfa124424b8e731cf2022c1d892f70eae46a4b7f83e487c70b6406b808126ea495c6d642219cfa124473984971cf2022c035822308de086c1108e631cce0ac497b875b0f3a4cf21bcce690d2e448c128821b0442398c7dd8e6685c7509c9584239801646f49a94207801602040a7935283bf126412f91230a1d05ee73381bf2d51052e73d92051cf639ac0a58e69084236b47ef848b010208ac0808dad02f6097c732818185aa1834015417b8202448c2458181040e399c39d879703be399416a817a840f08ac6d6807d007e104c73741df801602048c592412302397418e8e6d05ae0e6c9484181845636b4080848b01220b443cc841d26a505ee04080710c1a1bd49c08e67267a398a0a5ce7b1cd647f4730841d1cee108490d411bab1e398205dcdad016602d60058081029d02ce0728e61224639a41118e75010239ac1cf91b126a5004608191ac801700c405a8e7102f6397c08e811f001611bc240847f08f211cc73e8e791ce639d42b284490d8a1c3c25694808017002c0a58e608017077c05980111cfa44240058e7905c606041bc8e65016a39c408d8e5d00ce02ec0118029045645846d68e69253e081c3eb87d922f61d140a2866e840f02d473880111cfa002c73c8181092e) (q (ReplayFast.packedGroup 6 0x399403b811b06ea399c15c8309049239ac1648e7d1cda4084b5491a923660fac42b84ed06f70c74b454375810236f491d42bd88e608446d6822300ca0ae473583991cda408418e96a923664f6a08dc211023636b2152c2c524f101de1158081012648d47328e751ce202cc73d82111b5a1a8c73e82c105e6096c731807705fa4a4c8964077816639ec3518e7d1cea08446d682c105e6096c731828d1cce0af473c8e6b0102503473783ad00ee4d4c2e895890a250a36162897a845739c401680b31cf6035c115828d0492484c1848e7d1cea1a3c1528fa71cc90a96145846f042236b416082f304b6398c14e8e67042a1e7a146c22b08de00b405982111b5a0a34732958f1cc203941ba8e7506f639f424b8491054a39e473991a901164dc4214d6951cd90dee23782111b5a0b04179825b1cc639ac14e83991cce408415e920908790dd61088dad2b1e3984072846f01ae03440658065001602040a59259090a48fc73e8e791ce60704045875723524de442784ed2d150bce1088dad04463fba152c2111b5a052c248879b1ce90a361158e0710860aaa115c2111b5a5ab408dc00b010239ac1cf8258817708ac736402d817639940598e7b005a092473e8603023639c212cd7031cc1091e2e092d12c49046e05d8e65016639ec01682491cfa0b040408073080e102c2008e751cde091c91d811b1cce39e4044825884931a8c6cd411b842236b473b85f5023628242889352823739d40408f1f0b7e171c289402d817639940598e7b005a1a8c08d42478926123473c8e7301160962016c0bb1cca02cc73d802d2586046e73e86031ce202cc73d82111b5a102c030ce7702d6046a016c0bb1cca17d40598e7b042236b4032808105ea092473a8223048e39c403984011cde00fc0308e6701120ae410a82591cf2124c06c808f005a024c72f83fb1ce6144423883af230a397212cc4011cde102c73b82111b5a4bdca254061816639ec20080730422002c040829d247601841f783f52bfa43f2123c0b3017639941248e7504460a2c73d82111b5a002c040860308e6096473e8e79051a399c327829d1ce6398c12d803d00fa091c39d428d9cf2088c1088dad00ca022415c82152d2a39b40e691ba8497096c107803d2c4a08b43c28742849339ec0a58e7d0c065c7a05dc5f5293102ce05985f5017616a2123c7cf2dfe17fa05dc0b3274a02042fd85fd1cfa39c41659276816708446d680bb00e2399413188dd1cd602ec059807300e218a431080cf01025c141cc838f27a60c22059c2111b5a01c4732826300e639c403780b30016020473682bf26a6143423997031cd639d4730839f236102ee1088dad0176098c1348ea71cc902ee1238e7d042236b4040824901763992124c24b274a08446d6800b010248d41fb8e711086398c124828c8497092c2d4428d842236b401e846f001602042b1807d1ce61cec24787cf1cf25bfc1f5424b848e39f41088dad010202ee160824b2476399c05d87d323161cec1468e7109021432146c2111b5a01f401f80b51cde0ffc9a9424b85824e941088dad0102035c237824b0a1a39c44248493091a39d473c8e730d225184b0181c7039a085472f8e6d1cce0d0c9b1820f1cc5092e10880ba8493053c0594247a74a08446d6808100220b2c73a80d9044611bc24a8491092e39c47398e792452022c8d482490496158c01e8e63271239943428246849708446d6826304d239949c48e62849302049d280111cea08446d684911ce6125473892290fb21d148d4808b092e39e4237822305961a241238e6521d608446d6803d1d4d091e1088dad001602049b88e6d2e060e3c115c39d1cc1084612485f5045608441258e68842308ac12485f5048e39c41088e7d0a1e39ec9d2806d001602041468e750916105406c8e6f05aa0b4416b83ad1cca399c736841f04c21f4c73b87910c6e1f6472e92b307d10a3611582490bea091c73882111cfa143c73d93a500da02042398697054a0b5406c849108ba39cc3f583b12db908ae2878e7b018a03ec734828d1cca08ac1339502845709241088e7d051a399430b850f1cf603ec73480fd1cea091c73884730bea02041158e5d095a570c3f591a907d613b4b88422b84920a3473280fd1cea03ec73480db0bea091c738850f1cf608ac73093cd037a11cc03582f30f9e209c00783e685e71a5c3d1839705e50a361238e710a1e39ec07e8e7508e603ec73480db018e031412485f5274a08ac730936f05660dd428a4249848e39c42878e7b274a08ac73082491cca17f414680c5018e036c07d80fd26de39a473a8515056611cc1bac4ad22a627f2146c2471ce2143c73d82491cca17f41088e7d274a08ac730806d01020a341528e6900220b2c27a8e7501b239cc2398497076239e41f390db22210a967328247042239f42878e7b274a01b40408261054a036424583e31ce90a962878e7b04c2091c73885fd042239f41158e6105a20b5c7338e6d0fa6441c433428d848e39c42878e7b049239942fe82111cfa4e94036800b0102092c734869704c239d4245841501b239bc16882d71cce39b420f87d31cee1e4431b87d91cba4acc9f2424b848e39c41088e7d274a08ac730806d0102004416584f51cea0364739822308e6125c1d88e7907ce17148d487eb093e4d64029c05321d1092610889cf1cf9) (ReplayFast.packedGroup 6 0xfc05c88a90e76022c006918b1ce6091424693450235000e0bd8e670122001c0028e7100e600b40158e65056608446d6825f22460194040814b0eae022c739848d01b20b4473e81810bea000a0c0c0051ce200ac732840108b217ec73d417b800e00b40158e65056608446d6912300ca02243ab814b842236b4016802b1cca097c0598e750e7e02e473780051ce20ffc10340b9807e5892059c0051ce208446d68405040d001e1088dad016a4d4c0028e71000e39e423a9206800f00147388503240e08446d680b9000a39c4016802b1cca11c473981df141100160058081000e02e40024077801602040a29700800f001c73a82111b5a00b4891802b1cca0acc12f80b30a19001600292b300ed02ce30180b280ef0014037814b08f201dc739414b800e39d4016802b1cca0acc1088dad04be448c0fd83ed016717f40a58e7c80ef001c73a80812336001c73a802d0056399415982111b5a097c8918fef1cfa052c16885fd1cce1f4c3c8918b0fb21cec1f480090fa900160038e75005a00ac73282b3042236b412f91231cba39ac03b85f5016639f40a593a50a1a482c23f8e731cf2183c2ed817b000a39b443b90f4800b097c18e90230f1a462c880873b27b200143ea417b800e39d4276855921e502ce1088dad005a00ac73282b304be448c7f740779cba00b40158e65056608446d6825f224601dc73e860309020fb422c8149232d01de0038e75005a00ac73282b3042236b412f814b0bfa482c739864f1cce1f4c8c5873b25fa4d4c2088e6e800f0f84016802b1cca0acc1088dad04be448c040945d07c611cc73e80771cce024416880d900de39740bd887100ca1d5c454929f2366001c0a4824480ef00ac73282111b5a00b412f945d1cfa0f841f1800b00ee39b416b80b302f6397496b808f1cbe071c73c9201040d05ee00580810386072c0de8e5f1cf239840d4855b031902ce0158e65042a022423982111b5a00b4159825f2246019400580810eae4a7c8d984ed048a0524b4540778056399410a808908e608446d6802d0566097c89180650016020403b8757253e46cc276837b048901de23981c91cba00b40158e650566516a015c02b05aa0b34329402b80e200b41088dad010200ac73a919b1ce602cc738807704ca540a059c02b1cea01c4040848702f501de0158e7500e2020403b8e79091205ea03bc479011600ac73a8071005a448c1088dad00ee052c73e82b725ee1ca445485f5007a4e04731407788f200b41088dad01024e9406c848b1cfa17e415b920b00c30604735402b80e200b416c8081005639ec9d280d906f239ec03083f71ce1018601692f30d0239f2015c02d042236b40308e7108e600ac2fa860d1cfa0adc34a80770166099473187db0cd502ce1088dad2c4a00fc01e8e6f0bd2398a03bc69508e608446d691230e761d143e787f1243100ae0308e71005a0b641088dad01024e04731803d04ca58943a187a905de0944110802a80c30b8c3098081092a00aa016ce69016639ec030802d1cca184ca4c402d80ee39d4734806100e60204115802d08ee11c473e8e730596024c06c402d845639a40308073010200b473e82cb02f74e9406c411b9cda0c74b80402d9cd200b408d8e67057201dc73a8223042236b4032824901121d5c8d993db0eb61e743ae87c5042a05ec164867104ee0dbc73642498236399c10a82b91cd639a401680b31cf602e481082c90732092418483031cfa1a3c145879e8457046c7338215057208446d68e6b00ee39d41118e6900c200b403280d708de124c24a8e791cfa05ec0c0c5a1039639720bdc0890eba1d6c3e2879d0cd61d64347828b060d046e1088dad023639ac12d8e6300ee39d41118e6900c201cc032808124760a941468493091a1254347839f073239e47398e7d1cc239b404582c1037e436208dc0771cea088c734806100e600b40408e6b02f648ec08d846f0926123424a8e631cf239cc73e820f01164fdc160917b045648520bdce6b00ee39d41118e6900c201cc01680b31cf608446d680650102399c04482b90fa646cc8bd818102f6036423784930eb639e4115c5a127ba39720bdc09302f6237a0c0ce670112088c1088dad00ca0b2c1648e7d1cda11dc81093ec82f7182c32b411b80ee39d4734806100e602cc73d82111b5a020491d82a50bd212343478e6f1ce602ee01f928880ef39a40598e7b080e01860598e7b00ee02ec1088dad083a018205dc0b31cf601dc35380bb1566399205dce71016639ec03b86a7082639bc1d6814b1cfa120401682111b5a01941f380bb2352218c08d83091cda398416280e502f5046e03b808122c902ee24092270c0e085473188651ccd01de1158e71005a02cc73d82111b5a020473a822308e601dc739922923521fac08d8e67012248ec91a8e6501760dd434786a3094239f49ac82c105e617a412d8e62817701bc72e82111b5a02ec90482bf085102ee0de81c90175046e738802d042236b473a80771ce611cc08d81811cca0ae415e920928b639720c0c27100ee08ac0598e7b0102060432b411b80ee39cc7388e75045602cc73d80810236399416392630055046e01682111b5a48a43e891a508e602cc73d8215057248241248e6b1cfa40843ac82c9240501de7388e7508e608446d68223045600b40598e7b00ca002c0408093246a))) (q (ReplayFast.packedGroup 6 0x31fe31f85ec953b038c54e4b8f89221122551cf211546049c61d4b478d061942587d6cb2aad101e2039408956701cc2164aa197c629940978c6a953f302c543812f19e52a669298a7594ea2a641b78a66953b113c238921c95132a840948127187129d61b4836714e92a0e32d851294233b7c49b8f3c93fb27f47d686931f9527f634b86911f6527de66c853119bd279e29a8d4493af0d8454449858be210042f642bb857e0aec7f9497b828650c248bd4cd06a60d8454148e582324fea46fc8df11c32ffc1ab8a5691bf0d8444cc35314f5220e1a98ce290ef1b3c3648cae8f0b04043c2486f81da478a433c6d32b09219604491488f77075496a467b8cf61eea424c0d31091218e12f937288f311e46fd4861889a280242fc473256d13d604984f490af0a2c668461f8c82187a427c0391f99174627788828b5314ec9a041af835e16a2233c1a50ba106460eb819081ef03dc233438d8dbe0e32425c6d3225119ee724867a90930e0cb14483582ba37e2146c565051920ce02d914c90330a447c047e185a60952390c53729ca45621cbc39729cd179e2f387208fb707e41d447d386de45ba3e2c6d91c551f0e1a2954d2bb11f0618087bf8c9248ca18fc149063d1eae8e994508c471b7ca83862305ab17b416a94a08333479c0cc89b28f4b12fc36685311bdd1e8e217929508591e7e7e486f91f7109660ea8258863f0dbc189831e8f37196442a479783e214cc2e6479186264e823c6d3570ddd1e2e32d90ce8f1304a44c24785891602023bbc52f2ced1dc67e08f7502be38f23b3c67f0ca11d9608c83188ec70f5499747618caa19443afc2d10d1918ce04491ba852718cc1498e808eb703fc10447598a3a043c28b4753847e1cb60a483268e5309541698346844f0a1c11347279f463d340af8e108caf195c38d47258702195cae5472386a62e3a383c31310951bd632585bf12b11a9e23984a08ab701ac2ad46a18a565142344c507264519c61a98b0e8cdf364c630466d897e1b344c246698ae25242306c60d139d168e37185a30d121c5a32bc3a50746458438c46379c8a113c7214633812a0a4c7a182971eb1186e54e8129024e30d230cc6472a45185e28f84270c2b1214224461188f64d32307d62508e63c72303c28126b606b4aa745d7822206322e8c111039e06322d4c0f30b430154056459b8cea4bc22ccd69118fd158e32a82ab09224fa22add42b09021cb22a9c6d32b0a59c4508886f02b21c8a28ac2810555144e24e86988a1f191cb578a068a1b19d438c44b98c624e9c17491de896319cc4c544ad85fa1ac2246c67925691176839903f06763e7221ec031004204ca214c1290256296a1f6c3ed025204ac52f43ed953e049c61b43e9825204ac52c43e397ba2f4c24e8ba8865335bc19485350a6e356a1bdc5351ad50de6049848f26c90dd62c19384865335bc6c18d6f0a663582181c20301fe0e8a179cf6d1e12056c71a42ef8b06362a171cd7b0b16363a166cd912c7e367215ec1cf22c50a360ed963684ef5b4413b8ec502d2377a13bc16302ba372212cd1050b7509367c78e5902b63ca2124c2fd0745088e7c38df084431964329414b8af615c431f82230442052c37386c10bd60f0c46a8d591aca131429791511c7e154c6754245886219643284239850e555a111c6e7044633dc61f835f035a2ef2111c6e7044508ae32189fa84470d4c61f422183f61b9c653852f02961b045f7835318e2262c1408659068e0d94866421198e20d4c5f74207878623520fdcb7706be2fba0f5c3551805052e37186e71b0a052c29788530fea15ec6b881dfaa32446a0c0c41524ba1ac20bdc1f503520554b67414b8dce1b8c8638d8482370a0432a40b588821952059c475039a209a040c2d726d101de09b93be80c33cac0cb8e84805b11d4071844f0a9e05e43bc87750fc21d3421b8009013500ae0ec96c6801b03b496c400b8d1a124432a4003801a399405a8e5d0016000c9fe9342801b39ac00582bf1cda0acc73483990655002e05a8003018208446d6800b001a39c4015832922fa11d40a5402b842202d43078e5c801b02d472e8003042211cc0f5400b801602d472e82111b5a057c735927f1cc1002e05a8e5d000608446d6800b2e1239a2005c00301b608446d68065016a397473681c900161d5c8d988270e760034732831d0cdd00361088dad001a00f4731821b000603148c6400d816a397473681c9042236b4032800301b6002c413873b018a52840158e62801739b405a8e5d00060314060800b0112022c0068e671ce600b4731821d11fa39bc03b80610e76462c04094a11cc9020618e824480ef000c06282111b5a097caa94061800608446d6800b010202e41948258805b02d472e8e6d042236b413293f91cca0c74462402b842236b4132800301b601f2003c543066900162e28598800700147388007000600ac24980611cf100ae00180b31cea001473880730056399401682111b5a020408d8e5d0392070c0e581bd1cda397c73c8e61268a023c87a8e671cfa1a5403b9353236a1764926411b8972000c0028e71042236b408d8e5d0396052e3d28e788237046c73680051ce208446d685090471046e00180051ce207240e6824c800702cc73a8007000a39c4039802d0056399415982111b5a097c891800b010205ec73380031cde) (q (ReplayFast.packedGroup 6 0x1b40918129277e07f444e44c38b7e001c037806d004600642618f0d0c4a0792190c00728220c841ce904290e701cc038806f00da3d348058e11202605140ad84c388fe130a302c007003201bc036827700461814111462583fa04d2302c1fd0265179e294911a8b9726ac4d68e69112916e6b218efc8a7337f40cf8db0800f0cac003452f821a14ba270c54d0891130e8a08595102a46a495b83e509861382297c54d02f102be05781b6841325ec10542018a561eaa0b9c53b12f5001e0118019000e135c09c862500de01b400c802309ae04e413b85dd277d001e003943f040205cc003806f040e37d42dc85e70eee24aa103c53b0a8a082a100c007040e18120b9c207000e1814003806f00da50fc10082230a7615140b94201819e0334060807100de08242a285cb071e08044398f6e8403033c06685cb071e0304100806f00da08242a28277034a001c03980710a5e229429c86c122ce22440b18e2f063a3842452c06f00da278470f836b02c63d92448c06f06a23d941b589928e0313a4b4445e786b2001a190c07300e201bc1904207840e438c175c5430a92082a103c0cf040e193406083090c8a001c066807100de0e3c38085e7000e081c322864d019e03341c7870101a21a34060830905d62594461865b287a412a175c007040e191432680cf019a0e3c38080d10d1a0304184836b05d51c060388969142a2814471836b1385179e4b788e905d223ca175c07300e201b4820907520d238bc80382e905c20bac7f74321955a3dda103d0e50641001e1038007019e0304038806d0032009446583091c4208cc48d835312e606b444843218e0250b40b942078bce268445289a906425b8c85395ab1332081c4cd45e792a60c840038071119619249de4321934e001c32690e506421bf2003c997000e179c4d2814322620cb24cbc0070bce269403684b30c922aca003c5e7134a001c73e8600914b190c7244007800e16fc10540078a46179c4d280071352591429f853b134e18044cc88a50ff6216c37886f30d9618a472489a0914b001c4d489b1133a4e8c48d45e7866a001c4d485e7047a1e6e2a496308bcf179c4d088cb0c5a033c34780c123d6269c00389a90dba16044528309119603444cd807300e201bc03680232c6239b4186864b0a924b344cb84bb0bda38a46fe8601093a4d2c76445e78b0247ac4d388a52cda082a2f2c67f2a4d0cbe2f285e6800f0cbc73f879b1cf6001c4cd479b8e0a05cc382934f0b0250743cd83209d03099470c4e7f8aee22423cdc79b2a3e26823cdc07300e240e4aa186290f350cbe4d28e7f133659141974e7f934a39ec73ec32d096601b43268549156539ee38284ed02e50d36143834c9cf3291c1b08b649cef1b141a28f4e8e4b0e04af087249ceb10c485e4e7386260c445f74e71a8fa39be4e694ca9cdb192c7ea4e6b8c9617ba734c1291da5399e5ea885d16ed399610d85ec975b2eb45de85271761398e5b0853116b53986227883a9cbf1a4434b90609cbb023ca6b4d9babde366c6244e599cb23ac40778ea29cb303840719044970b0d4c5c24e4b9fa2171c8584e458e2e0e42721c453008a0eb422f9217079538fe042808b1d1d38ae3628e018ac2123c1df4dfb89020faa43bc6cd10ed2d1e238844f093e475c04e406180d612048d5402d9e623cac7b58e851ee201840dd802c910f1c642de486b8a4e14c459d4679817e43a2232c4770d2a128a1a0c10f23aa0542186c64b24d106365a38760823f047c51c8a5129820a044c582190cfe0d0208fca3914a2530414094dd149a0dac36a898b0cb21c2c43587b7031a36d4186811f096229748278a1c823f2944a608a39050206346da8315062e046c4488465023e23f4adc418d94a2530451c898b0cf2046c140838f068e0d2c18b855f031919e6341867906830d04a6f4541823612444c5434194ba1a3c1a0862d14390d0652894c11472046c08fca3914a25304a6f898b0cb22874174869b107a047c864867f29ba54b4526411f94a2537c51c94c108ca2874174898b09221964049889114ba047c22383412a221b2c3c64465a8ee14542f880f508c9047e4c58281046208bcaec95f9006a4cec94d811f21750d0651c94c11bf61b0418686c306ba0d64526898b0cb2046c140834106960d9493a82d70a82455c10c8a5d29be1b6444383b72b72287411f82e906461a6c39987b8910f0d741ac94c11472262c08d8491110e224422483dd2bb115061ae835914b2293421894dd28f254b4434880b0a82296ca8090bd1516295c29e851a8a830d741ac8a59086215d42b9851f15161484260954114ad0d061ae835914b2530418b86c10d8610c40ba8341296e546ca6594dd2a5a473c4348a571016146c999854114b537ee4c5811b05024cec1a38db505ae0e3c2af86dd218a1b124ebd55906b2275a6fcc35706a629826f8c4e9026d37be9e08e2e9b7b0a0415441898312048626a81209b5b217c92492ea9b3b021c92a4a9983b20d047014a75953229d45434d9b98b2164c61f4d939b263f242e095fa9b27170cafd4d8386c20d7c8df4d6f9ade14a429a8cac9adf32642978ca29ad711dca7b4d659dc6000a6b0d0af0d2641626adc08905621d5a6acc649161d351624893e68e1b1b442c3870c9a83127434f467b8c8619ea68bc53122813346365862f0ddd) (ReplayFast.packedGroup 6 0x4dc0014aada3ca31324eece7913ba0d8c52f4a2b86c2288a50ac6a907fa1882502c10f2d3127be32986550d0a112209ad683026926ae4d589b49387270c3178d7293c3130c9e549b5abce26d24d5c359135618c43178d3a93bb0d7c73c49c98a6a14dc6b649c58de2214c3fa87af2a2a0c6a4e1cb330c562cd24dfc3531609045608a9688936f0d7c56849b595d218ac57549978066265a4d5c9ab163d26c63149334935b034c0618306935718ac58e49a98c56508a4d3cab506c2316a338c67115d5265e0188996934b58f462d49a186c228b24cec0c501ae12ea47cc51f0ca121ae43588f893374dec89c84ba9333031c3d14789a6461e224cbd3a50c52082c2f5496992d2554233bc67727cd264e1a98cf493232a041a98a5c92f718a42f6497384a25a349e4496f99ce14ac675496d9ae214ac6b14969a8761aa24b3c1e7152525961b08a2a92bb558c1544955ad5617b24a9c5831b45250e4fd84ad0f0a0922498c3592b4124ae24586a5096e001c1d3492786021ac2490c92106a60d7c561492195b60d5455f491b818658ca487c4ab096e036247ec187069123e6596852b166123ce5778359164123be7b6815f1c6923a636485872241239e2c587a491c70ad40594789821e3a42398c5350f11166e0a485930e611436340868301b101c633a859b0a1a45dc3608071069123764d186750b3645dc8799320819b14ac06648d18cea1aa2467c49d1ed9232e0e88154918705f426148bd8b5e036245cc8b9117a113c2268eaa917b41dc2298eae803300644c8844d08a636ea45cceb12112114483c48a591de10ca44ec71b2bbe1c6244ac331075122467c18fae91130e04ae795ca8e6b500439a86a090f319649064007800e3972439c0072dad1c9600387249067001c4194871800e3562414c007161d1e1600387848caf001c32b47c3800e1f0a11cc00704710de60038378891b001c24647db800e466a3d5c00711f9004600380108103001c040476b800e4a7213ec00704f918de00393868c4b001c7e24605800e4472300c0071ea9172e00395f88987001cb6f4433800e5b4a1e4c0072db10efe00396da85ff001c8b042eb800e5b0a121c007257908f600395d88477001caf2420b800e4f12104c0072475081e003936682e7001c9b54145800e0bfa0a1c0072611050600392608273001c89640d9800e036201ac007006904ce00390be81a319d44c540cd8b061eaa060c0070cae0e14b6b96df0fb502c635f83bf1c024b2a03dc0b12786015c2f84079862e04ca039c67f131501c6146865080df169c28d406d8cfe4f42031c343031d012e1ce962e804713e46d640198c6e36e2003c0070032589c1054019800e3f6400c807100da15dc2b98f2727aa008c46e82eb0c96018c6ff4023800e15cc2bb93d51e4e0064039807105d6192c78c8eeb0bfa3c9200cc0070a46006411e8581269e082a00cc023003215dc2b98133000e3f64a1a90b90a52589ca0f4025875a0f22003c025041600940038023003205cc09c4025804a012c2b988d08097001c011801909ae04e2003c00700960cc4a0281fd00f5012e1988601004a239c105804b0a6e018c29d88d100e601bca0281e311861b3c86a824310a616043fa8143117a148425e959e80c7001c037806d04ee0e7c6e9404b80961264012800700de01b401180190662018c03c8277044604cc09c81fd041101e645e8007004600642918207027201e44689405232604ac0f1955f0c0101ee012807980f622f2025c025117a012c01288c28097018c012807300da1b3c03c88530fc601ec0258427085a0f0c1ea85e90c92233c47180c106be22e2060c2ad0aee025497186008097081c01280630d9e01e442987f50f5e01cc038806f00da008c00c887111a2030409c833102560bcc7828ec51e063bcc6e48ee72a5e11cc0a2804b01de0acc45440c18a460f0ca20407b86c221e203cc07300da1bbc37886292b21018e01288e6804f52ac28985812c19009619880250286180406880cd018201c4037806d00c6009c0118019041626fc09c9405040606a40d9857d0ae21124261896d128627244da89ef025637247738ec51e0e01ec03c823b046e05040a284328987034401384490032008c4df8139280a078c2e58927121e248426189308b970344013844900de01b400c8023137e04e413b8523280a078c00380730b964304429885b0fea20941af85cd0b9e160424c8521097a567c4d588f927fe259c4e245cb80de01b413b8523280a078c4aa895d02564c947838ed10a9e1732261c5312182214c42d87f5104a47949d785ce86db14ac8864321847e18b441440cf862608ec1b68322804b033c01284b312ce001a012c0cf003200941199564819f033c190857711110c860678361121d033e19880cf018201c4037806d0c0a14fc2a285cb064227740a48f4d1bbe097c12d82631eb63d1c7b983070546107420b85751d0a3db47b3845313690c862a2853f0a4601c4037806d21820c8426181491e9a098c6ef45cb804600642ec81392809130e29190c110a61fd42a2853f019e0304038806f00da0c840a48f4d1bbe3dcc12f825b083a105c7ad8f470aee3db47b38307054615d474284530b950c8642d876b10a61fd42df807300de26dc43986251122130c7b4831d064122460a28f71038205b2312c00700de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ffe7ff8a52a0430d8c1b08b609fff0d8c1b08b589feb3f043284e378232551a2b1c2810ac5134e2698ccc80b34d5402c85148497092c71b4ccd8dca3334aa34227862a089a592cb2323ca2c9222ac455048a144a523c361148d23e630588f8844f17b4793822697af21745eb4fef8b0e1c827f0c5ed0be2559420d83051c413f7e29695ba9fb719cc321956a9fb321745b74fd58ce65aec8498e070a3e18827e8c6530ca20a2406b93e68be719242f94fcf84c63ffa7e6c0c32c393f2e13f85629f8f192493d4fc58cfe194a7e0d3a51aa93eee026925d05513ede06195da9f67355438e4faf945e2ca404b8ad49f5b0b9414d48d78862235a7d3cd0f19e2149467e4d558d0e1a1406c4d49a9320e9a30ec821107e009a1fbc6e327a2581c38c861d03c20fda345c3830d152a6e6aa85331a911ab629b8a9a88d31b3c189939685ef08fc68142cf818a0bdc167895d055211a435645598dc619fc2ac87668b6b1b8c33f876700da1c6424783850b693e7624787669f1f27340aa81d113453e3633a904d22ed3e1e2c187a491bb23747c0c67507060e1448793209ccb094c7938e649eef0f5c2f84b4f88921942435c86b169e2d042928b369ed70b943c64f679e1e3dcc0ad8e3a9ecb21249b043898cfe194c036961f04f60e227adc4cf2a8d04860c281209eb359f43d14f5589221c5a770c6550ca21a1c9b04ec993de0edc32a4e0f9d923e32667d005199e08621c4c5a50711221e4c087168e3f0a2489380d301ae1a1c443871e99bf337c66e4daf8886368e34286509a73359477047598a961d622acc5590e2d25be4b785270a6233da667c67504821aa4b5880330c290d9e1b38e0f199d2846339960683cf079c50881f115612a5e8f28ba49423079c54b438f868e36d41c745bd892e16f2149c29302b636ba49bca11126e375a69bc0d72a7d34a69f5937c86cf344469c8367197d166606280c70d190fbe694859906de5a4466542e385c6368a1ddc3bb07de1d82153d32d054d3486690968706d20dac63541e783d2079c69b4f4f8b7a178a7a2c2891e313d0e30a851f08490a3e1478ff49b3335d42998da085c70b8c6cc85831b11368e1718da29e7b57d4378451b8a36102c2904f33abea1bba6f7cdef1ec93cae21f8654863b3db4836831d201d132679284c91ca92846508816502be3b3a29cc5391bfd3ca69f387608f0b1aac1d48785074524de49b8de8849f09ac131905d049e40b24a1c94328313c9e703860d0ca53c8680881631e993c7eae988a901ba3ac22fcc5f90bf617f484345f9a01617e480b4f1da11e41f42298eb49e33002c3294f0785a20a22740cfcf1caa057c7c44e099d025084704825f1fc13a067ff8e811fb516e6783825f0b713c1e775815b1ea53bf62ef925a92874eac4a14ee3a0e23dc418e90129dab031406982029da3080c0698306807700ec01c800297372e6c85b905f0d2a42b2177c4f9210d0b3617782cc9d9b2734766871a9b4f2bdc0a48b2c859b36046d3859305990bbeb1f82ef0599211e06b91ae8d3f211c34f4ec7a10e405c2fe909a99bf336c2c18cde81d311d40744c7dad8231f2037c4cf0dca01ba547cc1306c22a3a714c63f1c51331e1a98cc69d8754d46094df59bea30bc2958c329d73082c2f84eaf86b22faa755c35d2ac12db6af98b6d17c93a9e0f38e789ae718fc6b94ea382562a2a748c3591d1f0d7450e4e7f847e305a73ec25f208122f62d888bc815f055499189d3018607440574e7b98220d845464e79952a07c455748a587022292232c0ef08c9206606e8818800b11d40024e6981da39a2731c0ed1cc5139631f960683b318fcaf1411589ca0452031c1d900c538fe32593348f7704043dd4d6b810e38fa395c1b109ce04da2b1c5630ca505ee0d8817a848f01a439540e981d2091a31ec2b71ad5051e07181468c4718f43114239812208e2736c0eb2dc900360e0800c800b07040024637abc218da160c2c11fdd39a623992b89cc707048a748b5abc222d213ed5e104f918069d286008b9757842e54b6d86be2db23acc329212913260ad8f8887f30fe437384c90eb24cfa587c9210c622c3a72fc35506be301a72ed25f264d2b1656295ea9ac34bc42d784329737397c6b04b85970a2d6c1aa8bfc970b0d7c5c2493192622e6cad04cd3a28227e49379390983339746698c189cbb0d449eb4e29abc65824b034b3582aa27340e883a494672cd47148a329ab32b9c2988ae0993b39746ac8c9c9cbb14c42958c989c9332ec2988ca09c8b398c1b18a550a62296a714c355149d387e1b095689beb14c42938c3e96430d845908a349bbf0d8455349a7936a269c315863112c9269e4d3862f13411226244848b1c8935c66b88d269b7731542988c369b5b54841b0955c9ae70fe4b65960b2bc535c61ac8c429adb14ec99f4d598a4e329a4b6c96d0a625992660cf451981249e25b892699cf146c1ff852099531b3cac04b1f8d962c7a171c2e30b0e53f20c4c31703112e0655f8a1b94360d7c50e4abf86c20d8c55f4b5796ae0d541a98b5296af2dac1af8be296ab32fc2988ca490af2e0442b940716ad2a6e29a8a9a966b0d8c1ab8b5487ef0fdc2da4b2186be561a58fc6cd0d9e32a24aec95d054d2c7607982a8961f2b0c1af8ed495a32fcc1a98c7495872d941aa8c06956b2dec1aa8c749567) (ReplayFast.packedGroup 6 0x186a1ddc9fd1f923f4c34a8fb0857318fc5048649077650ec3284215842a0ae4319430386060e9283bc39d163941d611785f0a0c30f7c0994b1d963a2572827c587228e4502826c9f9228a4502272c65909c9410e8979140a07f161c45550238b1622ae2e488ab2a11406e2b88d9a9fbf12343544ef1927a45147ef4d658006359414b8ef0950b37e4604836115091c8e3918b6706aa3022391c35f0e4534f669e835918b93fae62b94c318713f860ca91e69eab194c32a8491010110fe21f803487a304ac4e243c1887e0f441e043f3a28230f21ddc3f3077536f61bc8f549187230c6de45578aae37d2675c5370a6a33aa7e5cd5513150bae7e582ea9fab4bbc0a7831706910e3e140838e9f970a1c2e543f78cfe0fda519ca471466298a0cccc430a5606627cac7c72421392619882489c8b3ff412293c69c13110408d4d93a0860d84ace90429b070a044838541014a090a680cd17272206544fc46838502262c341838e999f162ca55422b8ce608aa666c6431fa9047e1ae811e871301cc1c44b698c520502222c4450ca1253e4a78b6899432d741b18a5697c7190c50849e1817e27825bdc0ed2c9d259e1c98966831b035c0c64b5b8b02364a3e1c08f0f852d5619880c096a71b94b2b4141a00a090433a82fd05f20c0435487db070a1c648bb86c1028216b488c8cce968f14c40134b2586ae2932590c281213a529a556c35714392a5e1b0835314410c46187831115e1291e1b08353150d1456a3b851529da023446185410485290608d8541089128ce1ab8c0a91870a0408d834b1316124446149f79ffa55c447449c9980a25be1ab8a5c929f0d7c1b08a4a92970b946a0493b86be2b22489c331074523e63f083a691c3095416983a28fa70b5c1d346f5a71e55ba35dd575186919deb35948e8c6f038c5a344e386a2303222ac6550cee194a113c5f1083617b2108cd83146507aeae88725035255520c4c1890af607ac0c4897b0bda4e942f883c308aa138c11381ad1f96559410886370d76148c3e98c9c8d771bcc35d89128c6f3284724944f19690846568863723a2214c3fa86f50826084237acc8b191e324429891e4844f07ac5ab82270bda1bac1968f271fc22b12113c5f109c6089c764828703124e941c083d907a60baa2f2c8f90bc9089e0f585f107861154ab286f512f618dc4bd91d110a243240f585f108aa138c0c495650dea4e941138c7f07b20f4c175836526da511465c858719651bd65f9835f16f518de5aa8cbf192e104c37941eb8be20f0c0c486f5035a11540f586cf12f61bbcab288e10ce20d4c31b491390a61fd4b5f904f0826116a37ac4e312f61b3c0c4956508aa1bbc2f883c303d615ec37a894f06be23865758adf08262b9a37ac8530fea2c9437a966f06be104c56746f590a61fd4b5f841315d518de5858413160512f688d8cfa83d73ddc27184bd031255940f585770c6e06b437a89c88fa7082c20084d28deb0d4c36793a70be20f0c4bd89f7082634048ae8cea8c6f25ec36786ed09c60624ab284bd0aee17c41e181ad03d618dc35dc35310a61fd435d841319ba479466c46bb9a02479467546378d9e1bb442987f507860d4c68291e519dd155e1a9896e89c715c40c444bd831255942bb85f1078607ac4bd84e30ae212f2271c35f129d12f636786ed06be214c3fa84bd09c6104c54b8ba089c72ed48f28bca897b406c5d8445b955a30da22ac577031107ae2f883c30d9e06244bd857703d655942bd8c37183e30cc20993a683d706242bb85f1274a17b44bd956508aa148c298852718aa30fc63f840118a6116c62c8f9509a6082c7e5822703d62d8222dc5770d9e064c4a5865b18063dac0d6891288ab062426b95650aee17c41e186cf12f61bb442987f523ca15c4626904f1892104e42c873310a61f8c22a4189aaca0622153c5a70aad092e198893a8313092c0c48b210be1092e0c485f1149a0d5c5f1805906c62d4a0c4c6cf0be20f0c7bb897b0dde214c3fa824b0312104c62a8a5f186e04a4a7741899eee092c4bd86cf0dde214c3fa85f107860624153805914f253242989440854f1b3c4bd86ef03123ddc12588530fea17c41e185ed1c3e0d841af8a430dea51020c4cf77049625ec36786ef10b21ccc42987f50be217b420084170c7e106c1ec83c31e4e4e940c48059054e09fc10594c5299214c4830911b09ba382447084bd05b233346a087d283133ddc125897b0d9e1bbc42887b310a61fd43f185f107a60f641e193a508b6391451984dd23ca138c11386bb0246082c8218189207e18da22dcb5b1866307c52a849d08b5104e1af8413148d092e12585f113ba104e02c891684971b3c2f88f770496104c02c856b14f225861b0835322ba29f2209c24b12f617c41e18f7708261b3c3778a4110a5092e36785f11eee092c4b080590a6a53124b0c24b08273ddc811424b9eee25ec2f685f1082e106c20983d907863c9c826828b00b20a9c2b5827b20c2382416c878d12c2196432893e7091e178c870901104963faa826c6ef10a61fd48264b21964201641b0835314c9418650e905986ae2b6a520c35f0ad61fd470f836123ca2902827cc1f23ca308a826c56b1c3e4794821cb5f06c6296281fc36527312abe1b08aaea0730e0403847d3985a2f9c5fd87d3184d40868108a5aa04714d470fce1f2b19)) (q (ReplayFast.packedGroup 6 0x47b47734b439b42403c06d849f089e113474d900901ea3dd47fb481d9b42403c80984750eba3a6c07880f501e638447fb8b432b86207480a900d0802389c8044b439c2201947d18da1201e11d406d87e71b3a05ac3938f972656404240ecda1201e036c24f844b0a3e368480780db09461194ae1868f202e40543058a091eb616623aecda1201e404c23a80db010a2d0c7a680670396209c3ae87e7103a127c2258453089e4024806851f0a9a16542788e9587fe40425a1cda1201e404c23a80db018e031405f8e951f4603e45a18e111fee01947958d9d25de3e5a7bad5c3080240527b5c1691dcd3cae01c8da1201e036c39d87e700fa127c43184530802402278ace11007201947fb80851b42403c23a80db018a113c31b849f27e20a2c14887e71c423fcc6ce80b326c23e5c1a190069d2b02146d0900f202611d474a84ed1e2a00340328dd91c213c566d0900f01b61f9c24f845320120ffc808840302d6384274ad013038202146d0900f08ea036c78a88272b2a1f9c2a6849f0896113c74a4f1580ca38442068ed9a022059c6f38ee69d4f019c7a64e979dce3a0c8064e958a3e4032741c193032e3e5c08894649cf30a44724c64f1fe5384e9568f4c9b57193c8064da181fa04040618d74940b1c9c0b28507140a3b9a1f5ce111f461c9c0b28ee7255a13b428483eb201536669568ee69b2f51647734d759f463844393816522fe3b9a69eca25024e2b8268acaed18bb0d845174bd99f821a3255bd6b712b91156324876308aa17aa506cd3d18ba2adc5ec8e131a2a28342bd8d751c920e046d582fd066248aca0c919303c636846cc904d0ae2365a724cbd91c92283662e8a0d156d1f0e48382811316046c84e8f2b0d820d2c05284910c4a16dc3e14e4d8502262c08d909d29a612442cc85b712b928367268e131a2a2f64506827905ea0d2c73c81a7055139e67268bd9141a0bd41d34a0d9c2634545ec8e411c9a384c68a8bd9141a39e43b580c71f9539e60be8281069539367098d1517b20df41c08e4185023c6271cc649121e12b25eccc5d06be2f62709c35318b90bbe84c82ef1ee917ce539812f19450ed670985f3076a031c24a86492aa10ed67e385e30aee15cc09b86a30596523caa883b5080643dc71c93a501b138e60fb81d1066a09da709c56b0aea178c7e386a3291e384c02f8d4524ba10b41da82cb092a001c025823b1c4b4d8c32a4e139f8e1a8c92e842e9acb162c92388668acb15944c04d39875e1144308965901350a4e1498d651a7137ce34884a09b0715342d943eba56e0fac83f860320111a7608195648d07282415c90508c4f56b474b45cb8ca6194428f86268ac71274110869c816b0f74140898b02363cac2e5823d263e360c3414059835a0a042f88563016a0162690d50b16430ffc3114a75870206b459048438c8e15c4503857d0bd6040c22a48378c623daa1a7c649027b024c09e9525069e112406380d51fbd1d96118822f00690d3e2af834f0bd9180631c86c487fb38bc803826320e50d3e1a7813d2a4a15c42f5805f095a08ec108434faa4a15c42f5805f047629da0a6c23d069d04f62f5841107fa12149f38601027a55e404985eb076e04f40a685eb0bda017c3b2823d0c711d96b1186c48c73087c3b2414d8bd6104409e913110fe10540a64185a6c61aaa0a6c5ed1d060cc413b413d90fe17ac2f6848527ce123c421813d045e157c2b894fb042104f61fe9467096e104420a848527ce024c3d5857101ee0614a7d9413121e20dc3cc814d0dd21bac09e86a52d6504f6087868f074e384c09e8d2107de29d42948788827b04f47e18df30c723a52709ced90b5920de41b96ce830b061470948439086086c9d882529c2b389471c8e4d04c2385271cc26b04be4092712d0571c4a098c7fd4e238d8a43ec08e87aa9c27504c4874601a81a17aa2d6ce410b5a09ac1318ff88b5b388c1308e12891f45dc33a848f0c9217ac35486ab27ce16b43004b1d963a268a549c0f32ac5259e549896703d234ca6e5c5431bb104f66e5813d1e29372e0b3816b1b9538ce73c81e91d4e34d26f5c50902a532de0ee92ac969738cc71c854f1bd50e1e6cb8cb7047e2d2a120c4ab1fbd040e10e86492c6901c6802824111a2040c242807104320b1410485ad22ee0e1c9b0818880e3401446884850482040c33a86150ca600cc162820905120e1c0384db58a565512461c38111862c82253c36114e502ae32a818d26c1015e1ea85f10ec654743b08655018e129c2be846d00ae02aa2a9c5250b1612fc2a9438f9c12262c14083dd1e56172c11e82d7267636d41c790c521752df65be835f17e93f2622990dd08bd391642988511016432472240e181c2356a79ac1371dad3a0eb41934a9c4f11c4226919c9bbb02249db4dd982a6055400e80c321d1374e0e981d52995370e9f5859929d21a32184c0d3061120d66e98e831b8620d40b38dd89b873a0c79a8dc2966314a42968b308613030c184475b81ae48ba2dcc75b01a63cda264cdff099216e40ae81691bba09846ed45b98b7238646f4c2611c4d1326264815d02d237a27d8d56f08912cee57e814916753cde07f83089db314e453a4133826613aa58bc7e1139e44ea579caf302922c5a6fbced91bee056c79b49fd89161a32426c84d075111fe805847f202518ce1f68aa30cb6) (q (ReplayFast.packedGroup 6 0x368480780db1076026c145829105ca064c7f986a7040a4d843f590a123524df4276885e852b1cf43a48299107509d67fb8fd7168647a4a2a400b817e031c00780c5020a08347d182071fee384474d8da1201e114c804800b0e7e105c7ba400b8896003c0828e9b1b42403c227900d08a6402470080bf018e03141068fa3040e3fdc2c087eb0016127413a937d2716105c7d0942d167e08045a842758a0a1b12005c44b020a3a6c6d0900f001e113c8068e01012a402c23980db018a570c2518465202a1a3c80b864f0c121b14387800a841b078c07041a181b6030ca2c809b08f23a5a082c00f01e203cc070cfa3140a384204ac00f1b42403c1ff85032012102c80a80951d3603c407a8e111f423fdc97e86970e8602ec416900d141217d431a4095818e003c205901507fe40242818da1201e036c22980951fee03fc07d8e11020a068480b80e114120ef4806870f133e1a3c2db41a188ee37ca070d0091b42403c229800f01b64b94070900d08e2127c2df867f123504167d187e90e9210046cb40e18ac238042ba8fb6812b003c1ff90091b42403c2298095018e102c80a850305b21a5c2068e11020a3e840c885d921de02ec23b900d202e28242b092e4801f368480780c7018603148098475001e17142e08fa3202203e40a180ff1c223a6c7fb80632016038420581919b42403c06d90151eea1a5c90f40e1801e018c80580c3018a031c6d0900f202617147d181431d361704808845307fe4022031c0c3018a031c6d0900f202617147d181431d3603e4708803901fe3fdc2e0901100c640340c8844b093a114c0709009202e4f9c15b81a11376105c43141a1a01e114c8048ff7052e025c7eb85710bd23e843578a2c8323018c80680c3018a031c6d0900f0b8a3e8c0a18e9b010a03e4708806501fe3fdc23a819105223fcc3279017056e1a5431e94bd0b224a5c3f74191818603140638da1201e17147d181431d3603e4708803900ca03fc7fb85c1202211d406d883b0e961d448d4873f0fe23dd442784a105be48742c6885f022f105c80440639b42403c2e28fa301fe3fdc06180c5018e050c74d80f91c2211d41d8844f00c639843a5874723521f1c2ff8583086d018e6d0900f089e036c21c87df0f8e1cfc3f3884f05ca1282007cda1201e404c23a80632016003c74d81911f4603e407f8e111fee00e4002900d089e3c5431b82db27e1001607c8e1101fe3fdc0028da1201e11d406d80e1093e1fa43a48e791075038607f8ff701f23844042806b1b42403c23a80db0186114c32790091fe60ac407091a50f3a47cc9ee81c709dd038614882b100d609d499e820d1fae1eac0d080e1038e072c7cb81171e99068639f85e91ee90646042806b1b42403c23a80db038206445bd800d0eae1f9c2cb849f1c22114c07d90091fee1a5c20d9014832300146d0900f08ea068470880fb1fee0ad415890071fe60a543f587e923521f74327900d0762113c2ff8611086e13e47cb854d1e9a0d0c0c842959b42403c06d849f089e36aa0d0c0051b42403c23a80db0072165c3a587eb093e113c806864f1fe60a540d080988b2f01d40f18da1201e030c8d4816b0e4e05948088ee7021e4ab4276885f07d71c0480440059b42403c23a80db000a40341d8844f25e9001680b88451fee03ec70880ff1f4601ac6d0900f01860fac2cb91110fd61f9c43288110cce0014393816509da36622cbc8451fee03fc7d181c101f638446d0900f08ea036c063865f0cc63f2480488650fd6205424f8597089615349f34865818646a46fd970d09da3d340b28d9887d738447d181c1202e02146d0900f08ea036c0618b7b0eae1a448d4901502d6404420b83ea908b02140358da1201e11d406d80c3056e11943f388271b3a072c277cf971e9a045c0a7400f80c6402c03590131b42403c07a80f31fee3e8c007900d011613bc80b82b70d2a2dea277d00d01e238446d0900f202621142779008908b389c3f487dd10c113be80683b1011603cc7d181c101ea3fdc0358da1201e11d406d88651fe60ac46ad8b7b23521a5c1f2901509de2112432d00d01e63e8c07a8ff701e238446d0900f10ca2d0c15085e920a12d0e7088e212d2e3f5a432c3b1011601ac6d0900f08ea036c061873b0e8a1f3c73687f124520f9480384a30bea13b427c868f0b323d343889710903b193c80b400f81e63e8c0e080f51fee01ac6d0900f08ea036c00795c308ca405480b864f1fe6356c43291a9103921960798fa301e238441d6816b2012211620b9010903b368480780f51fee119480b847501b6127c22584a30d1e03cc7d181c101e2384406380c307ca211427684f90bea3d3432785991fe61c1443288170b2e15349168448801f03cc7d180f100d63684807847501b61fac3f391a9103a00346ce800f0e4e3e5c1f284ed2645207607a8b4280c7404c40e8063201a392470880fb16872d0c7fb4e4980c640345a18ff701fe3e8c20081651dcd2d0e15b82b11c92405a200cfa300ea030c20040639b42403c23a80c316861fac3f4873f0fba1d240318ff701ea03fc07d8e9b1f46384422794591dce10060b587272022142495640639b42403c15a82b1200e3fcc7958e9b00c640242008f751f87100c7084063a90e4a8c2a6854f0326018c7cb4f7590c6213a795c0f101e638447d181650e4e) (ReplayFast.packedGroup 6 0x4024427829723d24baa005cda1201e1534005800f1f2e15bc03c8e9b032e066c7d18ee701f203fc7fb80b700b601747108fd7055a402414b8453158d02de004854d0016003c7cb80791d36066c77381130ada4a6203cc0090a9a003c2b68f970016064c0798fa3032a3b9c089813a801f030c0078e9b01e203cc6ba400f8012002c0c98a99200e0474061818b068a0aec7f9803f202607346d0900f08ea036c0078ff701fe03ec7d18e110b8a01943ae96a90b2e402a007c0090016064c08e80c303160d147f980891532401c15d803f2026073416c8291001e384407c8fa3033e01e4773400f9b42403c01f901308ea002436086c301b601d403280392ba62a7490e8e21201a114c711900880173684807803f202611d400480db020a3a6c042800b1f4603e407f8e111fee019401c800f0b82018c808900b016e045c7a681911eba3e5c08681570132401c4718746832300e403280850ee61dd439f874d017a213c16d809882af03e47088009153206940ad8ee6822f046428494b4816f00fc031900b2026368480785c12022071c0e58f9726563d32007c00b1f4603fc07c81051d3600fc809800f016e1d7478a900b000b0014806400f81b63684807803f202611d40828e9b00163e8c07c8e1101fe3fdc08b8147201200242ca84ed02ae3d344729007056a003a08bc039102a204c40b873f0e921fb4427809905ca128a005c1051d363684807803f202611d400480db0186078c2e281171e9a051c804872702c2002a0abc03f202613e42788e952015051e229965d2545041600480c3020a045e08c814e820b03cc0788726807f045c0ab81051f46002406180f11d3600fc0cb819f1f2e3b9c7018079809e01e201fc1472012368480780f11d36114c07d8ff702ae002401f81051f46064495187470ea21dbc3f894bd202e06844728a99086a3d342978f96834303ec7fb8157001200fc0828fa30d82030c80383a1072a2a34b888f4d0292299a0abc1472012002401f81051f4606446d0900f01b6064c0ab8f97022e03ec0788ff71d36011422992a30afa1d343a8877f0fe252f480b8669200e0e841ca82b5132a07cc3c385c708e64044206900a82af045c0c981472012002401f81051f4606443608da1201e036c06180fb01e23fdc74d804508a64a8c086874d0e9e1d443bf87a90fe252f480b8669200e0e5415a81f305e2126cb888ea72439051e0a38e1102ae002a0c8c1bf037a401c4728f4c82af04147d1803f00121b0406181612e223d320a3c075022f041401f80090d82030cb888726820b00fc00486c1018e030c07c8e11020a4024b888f4d1e42056c9be85d91dce13a42a58417285904160828f970186031406381431d3636848078453010a03e47088065017e081c7fb803f00121b04b888f4d1e42056c0e185d91dce18f47db90170876401c15a8117052e3f5c2b8910e822f36848078453010a019431e901700121b0406197111e9a00e441d8147153a1d2c805900d0e7e28243058f74820b030c06280c702863a6c6d0900f08a602fc1038ff701f2384401f810d10761d1c08b87c70bb23edc146854d0209045e9778f20821b002436086c3018a0a2c1488156820b521c806403f807e03e47d181052016140c288901102c23d32082c117201203c474d80451b42403c22984ed10be1f443ee8749020900fe004810d09da045c8048da1201e38440bc900b10be1f443a4803f075a183c00486c10d86031c06180c5017e14743938143040e3a6c7108453053105e628185111e41055e73b8ff2822f045c80885071e9a10640048e1102b63b9c0898700822f148c08b8e1102d63c840b48fa324e23b9a08bc52300121b0436181170806147208bc0090d821b0c08c85110a2d043608c92ce804b07140e48f9725de3d32007ce1100723fdc04280db1152218c2f48e208017106480840098012384400590111e4205a477380c322fd00260059011001e368480780db018603c407c8e9b1f46171c012900908a600240c9819f032e3b9c7cb8e830bae40342a684711f2a521a004c0f11d36368480780252012114c004900b0016404407c8fa30b8e03ec7fb80db25461d443f884a50d2e103c80a40258012100c805400981e23a6c04280f91f4603ec7fb800b2022003c6d0900f01b6009480480090896113c80683b71c023cec2b2854d1f2e065c0dd811702f2041c08686c502ae3d3208bc47300d6171c3bc87750ede1fc405e877d10de0b840f940099b42403c23980f91f4603c474d800b2022003c0618e690fd61fa48d487dd0e925164773810500120f9427684f31c2504160788e9b01f23e8ca2c8ee701b6030c04d81a10326065c2a680958bae3e5a012c0f91f4603c474d8da1201e036c22980451cd21fac3f491a90f9a1d2439c802506ee026c7a684d71dce064c873400b801e368480780db012a402c0358473020a3a6c00580fb01f23fdc7d181172012114c0228191200e108c80a86970d4e1fac3f491a90fba1d2442f845f034213b42fc854d0869064607c8fa301f63fdc0428da1201e036c15a81bf244a1a5c2119014822f1064005c1051d3636848078095201611cc00780c7018a02fc708820d1f46081c7fb800b032209d408b80bf018e03147d182071fee00e41d68295109e0a6416fc7130e950a6605f80c7018a081c7fb85d90072)))) (q (q (ReplayFast.packedGroup 6 0x6cc7d1400fa8fa404a006c05523f500260028fa3001e00247a6800d20123844790815b1dce13a40d88136801f0034804800100a5002ea65871b0dca152a004c0051f46232c0028fa303a20034804917f1dce0024284901102d23f0a004ce9b000a3e8c0e8917f1dce01049778f970336003c0a78029001613b4071900b00d6002443a900c801300147d181d122fe3b9c02092ef1f2e066c0a78107006200740178001002a401c0e291871fe60b1411d8008802b07440a7802905920e740b98d370dca36f2007c0051f460004006900900a638440078013a02205a477392711e41003e00781931d360004006900900a6384401c8ff700263f5c710878f23d25892009c00f03263a6c000800d2012014c70880391fee038c02f84171eea1cf43a4881901323fcc14591f4801f00348048ff7001e1a5c80a84170002014c0098e10801f0004006900900a638440079015082e004e8088f2102d242ac773400f8002003480480530c523fdc00690091d36021424c80051f4600047088d5300725894007874524d60ffc3f8847f2b8616fc10181b903a63c7c15a9006801f384424c80051f464044790842d02d203a4773901302f25b82006ce9b08a60f0c24c80051f46003400780150096004a00ac0051f46002c708806508a6038c025801505164bac3a887f1233a12842df868f0b72009491c81d11e9a3c840ad801a804b00147d1828b25d61d1c803800b03ea130c01282c3202e456c17f849103523b9c809900d24ca3e5a012d00701c602140124015800a3e8c025900700163844032845301c60214000801503264a8c3a387510fe212843478307055e00960128826802b00147d1804b200e002c708806508a6038c04280012afa00543f487e70fba1d24951803f00860c1c1578827016607240e2901310c23d347cb85892019010e0fb800b01c6021424c81390086405c1618827016607240e290131e9a3e5c2cf951a80870bfc2ee83b4807f00147d18e11247247240e88f971e42066c00dc72b1dcd00568ce84a10b7e1a3c7684013a00e023c04880932bc23e5c7f9846d067625e2007c00d1c223a6c7fb80130f9a00347088ff71d36003c009c4530e961f7c3f5883b297a0a4480b8ff30c9e2804806400f9fee384422980450e7e213c7ba8e2100263b9c02d93f31dce043c0078f20802705a4808800f801e102c805400f875a0f2a006ce9b08a60114006801b003a01440278fd71dce003c80a80131fee2024a2a87830e960054389401388a601140028fa30016004c01f900b0f9a10341e784db202100fe22980e3000a3e8c3a587eb2546127c0c9819b0b7e0af47cb401388a601140028fa307c20eb472183cb0bf21f2417f87cf2026217c27c84ed296a3d32007c423081e4044a3a900a801711dc23a901705fe404a002c001000a38440058f4d02b2493c773400d800243a2005c0051c22000400590150846003a005c00b000a3844009800d083e403a009c0051db23842007d01102ce20c4773400d81da4c8c27681d726561064344900b2012404c23f885f0b8a46a43f595c32222127c7fb8691089a405c27a900c80170014708800100163b9c0b39011258e10648048f971dce06549009013083e1034807847f01da17140a3804d1d35002e0028e11000220c2002c00500ea078c0b5901102ca3b9c393810f02a6140428586c480130214144864f0516405c04c82c30e5d00160048e9b00ea078c0b5901101c2404c0e081651dce1c9c08780e523da4bbc4e98deb1f2e13b4805847f032e0fac7cb90070072021480980651a724adc002900c80131b0403a81e302d640440709013038205947738727021e039403280551aea07740eb8f9713a637ac004853b0269002623f900b09da021c8038055011a064c0048225006a0eac1f291a90eae0ad47fb83c1053d00268058ff3230e5aa40099470800b46a4b5487571fe60b0c40e4001818600140008e9b01e235d2000c03f202600147d18da1201e171423a80db010a002424f87e90fce1fb43a4877f0016398c04d8001008600e40068fd71c2249747fb82dd013d002e0078ee7000a3e8c00580c30326065c04a40099b42403c22980092011003e6d0900f007e404c0028fa30b8a11d406d8041033e051c80480092cba026a004c00b1b42403c063844b089e4f9c8064005807e404c00480c7018603140a180ff1d363fdc0078ee7000a1dcc02e828b052204347f98f97038e0894144819b02164a2a02ec0050e96030c06280c702863a6c07c8e110072002c6d0900f01b64bac730809d2012403422593e6800b003c77380c3018a031c0a18e9b01f2384401f9013001246a40ad81691e9a404408c94b5022e13b480580630bfe0012007c0c3018a031c0a18e9b01f2384401c80ff001600fc80980090d821b0c6d0900f017e044c2338f97038e003c02e821f10660eac03c8fa1046617a4145900908a60b7c97540798012017410f80c3018a031c0a18e9b010a03e4708803901fe3fdc6d0900f007e404c23a884f1e3e1cf415a82b705621d2480390171fe60cfc144864f05163984806405d8186031406381431d36021407c8e11007203fc7fb8da1201e00fc80984751c423f5c4278f1f052e1cf415b82b10e92405c7f98e611b55003e07f8ff70186031406381431d3603e47088da1201e016c02e8e211fae) (q (ReplayFast.packedGroup 6 0x35c22442718d3a15c422a4269a71e134211dc0bf00b10896b138d7e843f300c638821f1a1a08ec58582691a1e38fcb13806b19ee089436d84bf02922704685880109fe0f84311423b980608ecb718270847708ec687806b2c4e14a467b423b843e343413c8c02843f0a3411d828d043e343cad583c3130e19ec688828911aa284467b421f843e0a365858c03044a342a144cc030c8609c61388d0a84f309a458542758afa5322138c225161509a63758c711a1e427c42987af044a342c1b08a7f0afa0624114952f025608eeb71806a844b31c411f85f5044a0cc47328000844b589c638823f0db257fc67b8149064e1ed44e08e3f00d5087e32086730c3e36fc355420d966a3b120f9c23f0002075ea4c88e0804700ec0eb80031b9a37546e08dd10046373a0ebc041009236e20e8cea314a104367108faf021903c65068bf515da1f8407841cfa75623720dfc3f12c2506f61ed81888377124c35a41b99e0e3f420d7c64b2859068620885ea833f232c4e683a683335abc2f641978be62fd20c8c57503223f1a0cad16d23ea52520c8c1910c9255ac997856b1a89064632886a30bda195414e905083170dfc1d34185a60e55920bcd16d089105ce73e8e2e82af06143294147ad6a4ec20a2c243068d04ee1948f0a826b14344c5411da7fe4514a4e4117992e12746624113a7725272086ca8915650416094812717d103de5f9823f15d502762d394ca810319fc34586e30101026e0748ac301d2026c2bb8916813703a404d857d122d026e04e8dbb016e1bac0c4822f15d6026c42987f508b60f0c2f5863f18b6094c5f980f186620252074c0b7189a027461b80e9035a297c0788c630d9253d2078c0e900b22bac11786eb00e6316c1298bf3047e000453a832c81d3027461b80b7189a13043758b6513ba03a42bb8dbb0136214c3d087f51016116c1e185f1045215f46148b9d0702154421884510caa09c448982d9053503a64ee8c630aee02dc626809d186e31546dd809f22a10386a708188816f25042b78189016e02fc2b889dc817f046c117823126b6111c01a40b78ae2245a059c27906fa0d2a04fc4c11c89027604e856d189902762bd8aeb0ae65b8c62d8cd110b62094429880b14be31540cc85790af606242d4809f013a318a04fc57b0ae626c452f8fef18a9027688795dc813743045f94095847e0002047cb210bd502368a294aa81033f148699361130901e646c8e3c80d730ccb2a8bb12d4606b4a5f4065921e0514358406385ce0b9456e40618aea062202ecf471c0a057c7cf405595aa012e1af8aec805300a40258e5b04ca3fc2025c26b04ce3832014d0651c5a09a47f240138bda014433c802900a2004c3e090e8808f2d6c72595fa802700a400980fb0f7d004e01480130bd610544148047258a1ac2023c0290bd6105435440439ac249f201fc49509161092014c5eb0026014487480bf018a2d240ec83d507a6082c10f821d1e323d6c4f7401396920764028926d0bd6100c1ea83d70832134c0098029007e43a41998599002900fe201841909a61054506805121d2497492f8333018e1664b3d8f29007e0dec2ce85e2807f2e6cb478d3a805349b492e8025a4be225200ac0150001006e1a98c72802b22bc7634013830217aa008d05520e5003e70c8de91ca9003658c835915c900266fa8fea800b125c06c4001800a3e8c00a8e110026003474d80151c22037403280850012403c0028fa300021784007820324d606e40e981d12026401c7a6841d080a104480a900b08fe402427c83ad07ca46a43ec87570e8a0b0c15a82bb109e405c7fb8e990d4a0a92007c00d1d36005470880390012403c0028fa3000210742028411274a003c34784ab00221a940408ff71f42401c15a89bb05160a4414b8ff302063f5a008c68f2012402c80a8193001a3a6c00a8e11007203740028fa3202e17e4240942b0fa21f5c3ec874910361d1404c8f75109e0a2c7fb8e9925b6040c80382bb0cd5003e004900f08224024202900b075a107480a93a5032600147d185e1001a3a6c00a8e1101ba021400080251eea213c7fb8e990b72012c00d82a503ea401c7cb82bb0022069480b8ee70ab6056c0e6800f1e9900960068e9b002a384401c80dd0012403c000873b0e7a1f3c3a493370136405c225848b0975006e9d2900b001a3a6c00a8e1101ba0214004900f000a3e8c2dc804b03ea401c00881c5202e17e41618060802b0024807841f0012403c0028fa3002a176c8099011082a4024204900b0ba21f443e591dd24be3b9c0238fd6802b00147d1801523ba3b9a00ad0110012403c20a9009000a3e8c000815d09b63d340e890ed1c6215ec2be857103523e5c00a900d01261f6c2428421133a04e43c24015a022003474d84511a86279c2a78a9b202643e437f400d800a3e8c0d98009201e00147d18001009a384400a82030bc240447908169001a3b9a00ac04d1c220194004900f01ee40240028fa30372073c0ea81d303a23e5c80990071e9a021c0ad8ee725c206bc7fb844b08c2039c15a900d075e11ec3aa86108013002400a804d1c21005600a8009000a3e8c000801b040617742ba90110b423daa00dc015001200147d181d303a2006c7a6820502b60e8c9708ee68037002402680051f4607447a680151c223c840ad8ee70a8a04da00ac009000a) (ReplayFast.packedGroup 6 0x7e492f82dc805310dc01f926d0bea00a41dd8471073e39946d94029886e11ec72785f508fe0e7c46584c9139e095ca4b802905262f0432d8bc488ff06dc991883488e30e5401f85f5077611c42bb847b0bea00fcaea926d0f4615f49bd447191f236ca1ddd307266a4d2a1cace4f08f617d41ca924f018e15f42b893352a5611243b043959c9e11ec2fa81b7072a03ec2cc83a72622194a1cad28705bb014c2f740479e4a3b3c0b08ede807f11ec2fa8437008e0134b13864b1c9e15f416e839507760e7c07d925d0ae206dc02990e92b4e00847a18651007e1d7a1ddd5c508e10e561cd8399036e4c4415442dd9c9e37642fa804d072a11ec92791dd2226031c07e85990aee246c2b8857b05ba54ac1fd9033059a18b41dd8b9b0cb605847c8447986ca0c82023c64b008d06d6299849d209d011e37d857d24da393c23d85f5086e15c42bd857721f206d41cf839929320bd416e804719560b346af8d81047e14cc81640478c5a196c0238ca7047e3ea470e816b205d011e2fa804726f627f424390331fa6170c80042dd9b1632bc6b18d850c5a08fc299902e836b1bec2bb857121f215ec9368e4f08f605fc2fa819f275a06d41ca882902f60e9c6fe836505ba362c6c2862d08f10b7623f8cab1afa357c16e8d8088ff18b41908479194d06d60da81b3106911ee2fa91310c9a59142b8857723f243e4493884305fa3e3c238847b036a132223dc2fd086e17d48fc847113f63e3c9d585770af60aa4327811b091a07d41d38dfd005654aca1d82bd1c2a11e42fe829704d63e0a23cce810b8605ac72b4471809a4a1c156417f82fe060e370943682ff17d43258183188647e421b81831886192c72786fb17d608fc0bf839b07322734238902f1eae05847d44471832217ac2f6822b030215c4af790f91c3505fe0c18c430c96393c6238beb047e05fc5ff836f2032064499a822b0a6630ba0bfc1831886192c37d86c1125e0d1c1a4817f0bd6186410541838c96393c62386fb0d822fac11f85f50c5a196c190836506de2ffc1a383490306095c0be90350b7a15dc6cd903088db0d84513446786be2b02232c3a3053a0d1a230c5710875117e1b083531501116e26283f8889f15ec21dc361154910e61b08ae0886f192c3814435899a132c3b281bc880737947a984030bfa3dfa212c49d07f1106e0f18eeb02b205947a98e1925de4b7a20ac35f04cd102636f85ca8803194c78c8599156d0fe6296962087e3031c065868500850fae2a4864b2d350f967f089b287c318a493443db85d23502147c0b514ea0a3a1e7c36f2c090f2e69e8129025628721e0c58b0c8e2b645708553097e19648a19620877b2bac4d08aeb06be19c40d68ad284774e9411d4145ad7205121dac6cf106d0b5630682d4876301a46ee43af8d9a36d21cad4972c550bfe06a82fe86f704640a9437783863d721a2c09b18c10b3e16b82ce867f149c336418188360602199c5e51fb90bfe06b848885e314ec1fc42df8186278216ed5a927450b6e03991f51f890aeeb6582ba82af055c2f642bd8532099a15dd3a5023606b43d5838f26b50a6e66b8cbc85330d4c10f426781020a5413a8c5504562b9c5f78331128618ec629823f04cd0a5e1cd87e11bda38640b381611b8a47b46ed426784921f84000422b81020a5413a8c552c8a19345f78f8f187e12b40a484b704ce08ac629426797de2b9c040829504ea315417e85f5047e47e47ab8f4b04ce09ac7a08ddb046243a213ac295052e314c14d82750ab20a6213ac29718a60a6c13a87b918b22fbc36a82bb043e39cc1b79647227a30fa15dcc5917de1b54040829718a60a6c13a886d101e262c140811b0cb210c4385870906ca1604483834b02ea157c6248d9b262601ac977853d12fd0a5e15d829718ad0aee13a88590d96528a13ac2950f2a0a5c62b8bef0536314c31582bb043e09d40c4822915ce08fc668826d10a20b643d987c506ca244a13ac27505770a5c62b829b18a618ac14a8bef0d9e20ac34780811272262c0d6865915ce08fc668920d10a21ae43d9832306ca0ac63e18e4c8537315c040868f12722b9c318829b055f01cc4c58059023602d414fc0bf1a8a3a2214dc29b18b21b8c33f855904ea172a14dc21f17de4ea432c94c90afa052c2b885ca852f0a5c14d868f010215f449c80b529910a6e14a8081052e15f453a94c88533591c2da429781022b9c49c8e3f2c4e192c0358c3f0bd620a45f786db097e0f0c9ad852909ba087c0a487f31ce61ecc3ff832709fe13f4a64823f07c2406c8b98c52828f12c40a34295982a3aac04081ad2a790a462be94d4851f15f41c741858c965922040cae7030a31541478c530c5a020462b8bef047e192cb138e650bda30fc983814902a63d5a0c2c08118ae19345cc8ae70102315c1478c5312722fbc8fc823f000217ac2f6850f0ec641441a78e3f0f8206144218181260a50948fa8f55073214e452d428f851e0204b408c56851f020462b86df22be020462b86f9011d0206810808104e23152040c57d031208a40408c530d9618ac37788590f2a2d845f7961115cd0206040828f1d1102065cc867f0dc6526c040428f851e0f54612428f8896062402f85e9078631641eb806b04522d845f78ae7046647d410d88d5187e578c629823f0c5e0a3c8f0428d8eca0a261e98e8884f3))) (q (ReplayFast.packedGroup 6 0xd74442414f9c1e37da087d1ff055903f61eb80fd1ada17c402d853b0ada15ec2bc843d27e6043c0a7816f0a3e06aa0b7cd6d0af6443c178853b0302109c21783f50c9205ba0c0c2f11ada15ec8879287018e1efc0b7d5dd0ec1053e2bd8d6d087a15b42bc861501fa35b495082a90af617c488782f110fe194413d95dd13f903f62bd8d6d0a7615b42f8829d24ba15e421e86170ca902be019827f0121025e17e8b1c8127024c21f40918ca62e3c32a408d95123b5a021c3f10dca18940218687117901be37284cf0b4e01bc38d81dd1c6e053a03fc1b3075100160ea8004807f0cc4014d4332c6205bc01480fb015d00a60b780af005200fc0c0816f1c7e023411284ed018a03f403f80f91236166412a8097045a192c37d809123ea194a116c1370ae2192c5cd82cd216a40b4130905c844b05bc32385ed124e4a1a0b7c64b02dd060e36d830f0ea505be1128181061a00a4276818302de09544ce842c830700a4276830d030208940c1822d1c9e00fc6d9916d27364c1c940820b043a093c4ce8f18849f13b4341842c845b575411641838bda5b2ca4b8183044a0604186802909da05540cf80d5045b4dec3d141838052060471f808d1c9e089401f84ed030604dc0d885710b663a04116824f1ca508b6166862d05c5089621b8029007e060471f86470bda13b4046822523f2060c09b83bb03620bf44d18e81112209841358296844b054c7c793068427391c80e825f20a5060e01f8437106a0e7c264416f82de1b7c30986fa8303025c0c0856b005213b492f92870186031c25a879b1e9d0606b188097086e15cc2bb81372cda00fc01484ed292e06041cf81ff0bbe192c21795510d6237fc1e9943b020a186c319839507d9060601484ed042606040c183a6842759b42e9864b1eb1060e2b584ed0cee59b42f184b309520a942db8652830315cc2bb8137005213b44e6883482df095406b888c82430d8453e40afa50e02ba072d62306f61b12057c0531cd5025e32585ec811b14a4296806a807f38fc01f802909da04dc1e5808d1662025c50f8a1d145228940a494032bee3b2c2c08e6f1461025e0468029166200fc1e5813706c213b456c8267029207a476588cb1db5023601f83cb026e00a42768097011a2b6450e81491d96054c0aa88cb015d023601484ed007e025c04683cb026e52741a987f30f660d8450f8a2102920c3c9d08ecb06ca05ba057c789003a030c2ba80ac812f00fc0148529011b10e4512403f805200fc2bd8577166100fe71f94330afa00a40468ad915d2052404b803f0c9602bc7c480e51ea63b2c2fe85fb2a563dfc7c5849521ed03967c48f3902ca100c2f540af805213b40a98155033e02bc01880c301aa15dc1fd937b2aa1025e21b808d00522b640a484ed073e232c0fe8f6104562b640a48ae12c62192c5778f890aa60f0434983bc811b02344df9433036a048409180970302039420d8fa4830315c40468b2f15ee0c3c01484ed1b4e06041b283810b362ce20c0c02909da50e40b7d32306f60d2204bc437011a00a42768da707260e6c1cf88cb012e24ea072c08d15ee0c3ca198b33005213b46d380e502dd0486a1981b5011a2bdc1878b33005213b46d380e50c9604840c0816f82de13142b88b2e83033d4c4e98eea82df17f42fb880482433e244e98f24811b00a4090943301ca02341878311035a119a072c6d70db62bfa046c12b293a1ff43d8831b04521fec25f86bd0426281c1de80e502920232072c35f025652743fe87b106361db40b6816f01ca00f411687810e7a01f2090c57d00522b7c57a8b23061e1b6c0a484bf025627043b487b5100205b40b7832709fe58c407282c1165615dc2a98b26815f054c7c780ae811b15c42bd857715f62bdc57e8583011a4e8a057c01d015d025e14581931ef23d8415a80971e92497c6f281b323423a2a04bc2b5032648dc0d98e8a80cb3b5412a40298052060c023cae308da0d4c1af8b07035a2b2a014d4330c9617b40148e3f026e192c18683212c4e019498381530302048492f8ca1008e2a941b18bbe808f56cc0938097008e18b46a74097824e000c02380970c5a2f02090c4372c4e01949838153292e00a471f81370c9604820c0c4372c4e01949838153292e192c0148e3f026e17ac0c08121844a04dc26440658c961bec36080291c7e04dc18683212c4e10ac17e86b11f1e4eac0c8887113f60aa4255857f05a20484032442b886e525c0148e3f026e192cb13842b073e232c92f84c88857192c37d8e3f061a00a409b96312c4e024441a8155033e030c1528400872b18b411f9034812337647dd925d01220e9c41493112d9d0c86b138029009a192c21592690bda101c4cc956285bb01a476e42938aaa301207bc0f718b508961cf8834836b095ca5c872882ff0dbc1904105820a29a40958a4c805305fc89a8029036a3104898864d0dba249c6c4857b1aba04ac0c885eb044a15c41e985331af625a424c904e836b59140bf41ab930214620c5c9ad031505feb13802902fe50cc620417f8c9600a437d8e4f0dbe36240bf8d86834f0d4c67c417f8afa353471f85770ae235746bf8d7b025606d20bec35f177d00fe3f08d488053192c01f847b02fe1bec727926d0d8200a4026835f17822f145b9862d06420d941b78b87069205f47ea81a7035624da014c029072a) (q (ReplayFast.packedGroup 6 0x152c0aa827724be089a046c6dd05ea03fc9d2808d013a0a7488280070f3243bc7719071207a3e6c19d8c768147425c2fe9082813b17c41eb94e10afd023636091c90691022e0358d43093a35a2043c361156102161c088c30502529c4c580a30696076c6aa4083866a04dc10281e7011901ee2c7866510a901c60438853013a022c03880850d9e1bbc314862b08b225ec0cc82db00f6020c475407b80f6021404382970106022c434952d0cb2262c45d408581062312038c083118a020c045808710d201ec038952d0cb2262c13d4071810a027403d808710a61b3c37786290106022c1c9897b2b720aec0c8809d010e214c36786ef0c52027447588d1095e01c2042c3bd0107021c429809d19a2116404180b7010a43040748a1717c60644b71896c81d3027403d808710a6021486080b719a2116404588692a5a0d6c32c898b0ca624247038fdb03b25b8c5d64085816e0274043885319a211644b580851fb6256c3508962816f020c04e808710a618c484f91d112e1020e04e808710a6334422c808b00e6020c84f827e8107020c04e808710a6334422c808b00e6527c0744083813a021c4298cd108b2020c33d4087816e022c1278087101601ec1c98573052a05bc07e8571125a06ac49940898476181a043c28d053e0abc405807b010e0224704808b849e08b2043c08b010e202c98989af12460d842b88896845b08b403d42af80f60d6c19088f6853f02dc225829f0312027214fc44b00f60d64405807b01060a7c1a880bf12290a5e1ad807a851b01ec1ac8928849f0d6403d40b780f60d6c1ac88ec81130d6414f4085813a33445f1845880f701ec04e80890322021446d90d511890216042807b013a334422c951d19990226044893f06a6263c1608089127e0ef405b8a17010a01ec04e8cd1218e11644ed863f2ce60fda05bc085011227ac03d809d0d9247448ae95b907ae271a044c09d00f602249d386ef0c56116445f808506a618a40cc85ed132e2324a8e8091148247d2044c09d0d9e244404e86cb08b21b2436686cf05820d4c4ad897112a20e0433f92f0810b0b0404e80850d9e1b34364891112b625c4153835312a1021604e808500f64e9c37886ef1362234c298856b11b5021604e808500f602dc4b586cf0dde56e41ea8353049e527a042c56f010a15c417888be810b0b0404e8089031202142b88b69052d0216043808b010a1f0432485712ac63aec2af8e928113027403d91d119a218a422c96bb0ce6381c50a932e80f70b0414682af10a60b3403d809d05fa1bac041891306fa0dfc71c407b901609c403d856f0af2529414f407b84e2021c042808900f60b8ca3183110122157c746431185c602740c48287260e1eac99742e3813a1bac138807b05c6194432a8d6b26224144351891285e30d8443d42e3832240e2166c93f293e0d840d688ac855f214caa4880b010e022c2bd8571053e0d4c4be931313050a7e043808b05e10a36429880b0fc60b04043808b059a0a3453a954905c615ec2b8835305e10a36166868f10a2432404183110cb20a7c488894d079e24540d682af0679016602c935b05190a7e18882cd10a61f8c1a9829f035a0b8a14fc68f0106552c19e954b0d1e020c1478059053e046a19ec281051e1002188c2cd10a61ef41888087011224444a6898b067a2452188c8530fc60d4c1ba836106210dd64c582e28623262c44742cd859a0c42190c8ed06c215f4440431190a6202c043808b0622240498988fb064215e447b43218116021c429880b262623ec3f1931d0ae62412188c8530fc615bc47b931d0ad62412166c35f10a6244445f880b0f420274043808b076a0b3432c82290ca206240de844105e324a4989893285c715f42bb8977263a087a166c08501123eb2160c91d11ea0b041b08892858306b44ba4297916e0d844a6424f8476263a04ec24f013a0a5c449836112390a5e127835902dd093e04e824e84ff23c41af891084f70d6c45d424f849e09ec1ad88f511d909ee12788f51239093e0d694a9123a08b61a8891483473a7c75e86031d6d027604e81a3044b152401441a38346093c45841a38aee02760d1809d044a27c44a2827b139608b40f4857b116108b604e81a3044a27c44a2827b1396022c116837513bd08b60d1809d044a251407e822c844b089413f80290116151c2a189b9037e255a13fc27b0052022c2a1892d037e244213dc08b010e4c4c40687f72745089601482250a862742112c933044a26f41b0857b11410896014852301160214095949d0ff21ff43f2876d06c2257c4508149280615f40b6962d135d068e04e89ff13c608944ea80290a46021c1158353043e068c4b186dd2b961604ac542258052148c29e82250455068e50180290a46258c11581a313aa14f4112c06b0256452a0d1c0290a46021c2c9958a813b027413d802904fe15c41128543034622dc442889f2bee222a0d1c087010a07a409481a30ef61fdc49e836112590896112822a84ff15b449483610ae2226a116c35f12150276116809d04f7093c2b888b0849f0d844a2409d849e15c44428357122a15c444286dd0702572c2b68911013a1604494939d1259093e2b883610ada222c44d954b0dba0e04ae5809d0b02500c44f422d93fe08ac2b8822586c2229a0eec571184506ae85e8431023506061ac8c3482df) (ReplayFast.packedGroup 6 0x18c429b86f310b220ac42987f52a3a15f46258a590d961cc43908f7b0d6e160461e927d10f22fb2089cc4f15ca18c4611811304ce14dc379885910b61ccc41280270dc605bc5f68331012a312a089c5730225061642d882510b21ccc5a341139862308c6278ae50c6214d4379885910b61ccc4128bed0662044c09f8b350dca06140138266830b4b4cb39836508d23002089cc4f15ca18c461885350de6216c41288590e660cc40898c3d0dca009c3928267180215dca94411389da0cfc3bb83e90aee152a047c6dd0402044c49a8ae51862061460980290a8615247668c3d04562fb425f814903160c34611849d07f21604abb81db0c5a023c62541db893a148c347861d1f0a1fd420f899d1f9a24f409183bf126d062e5f68ae50c8a1be41018c4a830b2b9436e83932cea2fb43228c4b162e08fc195800083070d7452c411386b208043cd86dd030634ac03580290a46150c6bc83531962087c36d81492b9616040894183ac4e060c691835f177629d44c941838dba060c5978ecd193605243258185162e359c316964c830b192c1fb41838dba52741a987f30fea1ecc4108185040e0fdc296868f0306572c44483810b02076c0ea83a7280645641a5818b053a1454535418398de2c240c18d02840f00a436e86450df22c5c392800118de0bdc5844203962e0252100c54700520804609835d0af62962100c54700520d642bd8a8e83f731445e783531a120d840d68aaa83cf1bd422441d785ca477c84f41d38a02588a0e5c1cb04be09ac81741cb9f9e417a09dc54b0275056e0ad81d30751056e0ad8029276a50b44a181cb03ae074c7d083a3077a17ac0f38411033d074e17d85ed276a50b417a8943054a3c620e5d25f0bd9067e0cf904b0d2e42420cfc6910d2641120adc0710dfa1b8401493b505160e4c59a8f7300ce067c0fd81d70002056c079820124d6425c10381cb073a074c7d0904904060acc47f85e1211d081e0ad81fb033e1bf43708b3507464b847b3420182b606cc0cf415b80e24ed40fd81d70002056c71d819f0dfa1b8459a8f7300ce00a4a16894305160e4c75a803901ba080417d82f5073a41cc9d282bf03924394103819303ea02643b5874708de0b72103ceb524d6441484b868d002a426c1ff840509063c7490e42019c76037401c80011f42412415982ed0f4e1cfc3ea41fb80e200a40cf841920fa1bf43708b351ee6019c9da828b03ae497c8ee804d083e00047f68f0f26ba3ad4206908f041e042484292eb075a488a0cfc6fd0dc22cd47b983a91f7e0bec0cf90e9009e0564787419f8dfa1b8459a969282b7067c17d8e3b276a075c37e86c10dc2250c59a8f7302b65a4c787839d23962bfc75082a508ca4bb422e8c72833f4ed40eb86fd0dc23e8457f8b3d0292067c7b941e7a5360b5c7208846832f0e1417d93a51aaa194a0b7c6e30fc2038a074c5e9084d038e36e86e50119033637186dd141a0cb47328094813b1b74313408d8662001a011c6dd1509001e9d286bf074a0e8c07f8023013a0be42b7848f011a1c742b4867d000d027601186e303ae00041d283a30ad603fc16c81e30dba1b8c36386c10ade15b42b8809d019a038c0c48c9d054a1194378885310b21fd4399891701d22a841a982670ac62f9a074c2bd0ac6323449e8c8a81c70a6c6568c951986065c651849d127a1494a3640cd81fe1b04066409d8ae203fc16c86c1013a033618382c5068e084204ec5710dba1b8c360809d0c5217b423280cd077a26a454240cd847e269c506409d8ae215bc36e86e30d82027411f8a0d0312119422f86e30ae225bc149409d8ae215b42b7856b0dba1b041de886b013a119454286f310b21ccc54b82671a822b7a04ec6dd0ae215bc2f8818907b20f4c576827d152d02362d5820680ab015404a8d148047008c1d193a5074a07dc07f85d51f6501560fe85dd0ae635bc09b81051e15008e37181d700020e8c16c86dd0d8e01542c0871d0cb2023404e8249004603346d2878d197503360668b4d1b3e18c43c640cd812a0ef4315878c8047027437181d700aa0e941d186e30dba0004046802312f656e414e80b787aa3b22011c8cb051616040f186dd0d8e1bbc42d8825016e038414e82a324be17a40668523083a102c39585cf1bde008c23a81cd057e038c0018e8502b636da071c06901c6487410a8453206d0336465828b03c614dc7b785cf20f63acc837903b039211d497580e307621d1a05bc5eb07ae1d6204ec0550746160438e82cb074a03fc33a8306811b28341c3829b0b06027202ac6e303ae0e941d186dd011a03a402a86e30dba075c00080e9074a078c1d1808d016e033411f8b7c81d30e940f183a30dc6075c04680b704020e940f183a30dc6075c04680b7019a03a4000823f03f503a637183a503c60e8c0eb808d016e080413383a507461b8c0eb808d03c602dc1009666819b1b743718a0d01d202040668c4a81d31b8c36e8a0d2b6a0334adb40b783ae02dc5df835f188102de00080b715960d7c57140b7847e2dcc1af8bea813b32b404a8b40811b023404e824903c61b8c36380b7167a35fc6c386310a6e447a05bc0010d82038423280b717d608fc57140b786a631b404a8b06813b02340f186e3013a08046588b45012a363a04ec1e3011a033413386c101c2119414c408d8dba02342bd81f522b6))))) (q (q (q (ReplayFast.packedGroup 6 0x50e21a82c481834e9405b80b10dd6010c17d80f9112902de058803f016e030417d8143032f0a940cb4143816202dc04682cb01820e1496e84c305fe06ec0c481430dd6109c2bc854b016e023416580c101620e1496e84c305fe06ec0c4857d028600fc21385230af225ec1ce839905b216bc5a98659026e1bcc42c873304461a6c1f64223a8e60af20a1c3d50311030605880c103120ab423585f081831bac060889482831a146d788871b45030605893ad016e0e141c1808d073605040fc80c11b7a3fd20a0c06f02820f844d8857e828309ec046806f059602dc1cd81e3016208c41c28383220a3d8c77e822302860aa40a0858101fa1c5c2bf864f27dd0506058808d00de0b2c05b8365007e1bac2da8b1f1d9a1bb442c885110b61ccc3d98825122e53240a0802706a65b4466f85790a9509ee058822f275a0234165852304f60b061609061058b1b1418c968307ae13aa160c6eb065109ee16580b101fa33ac1ab86ac816f1bac05b89128447385ca6440b7816e02c417d82f5011a1c64160803f1fc635cc5ec40b7811a01bc375889d29a1023605882cb011a068401f80e105f60a9405b80b101c21b9437583311f762cd411140b7859602340d086eb016e17ac37284230662152c59a84e7277d06869af82c4816f02c401f80e1011a0bec152806f016d023603786eb01624e9413d808d0afa244c16682bb034210ca046c06f0e0a1b9416582cf010a18a4046865108620af41d788de859f02c4070806f011a194411785eb0f56118c16693350afd0b3637286eb02f62252165ca75016302c42be82ce81630b2c0378189059a3b8405886f50a3e43ec36289ef130218e4a29871e859f0844166c2cb23de1c92165c0e3042215dc03780e101c63d94329808d8e221b94375808c81c70e0407142c79da627141f942c58dca0e7c00342c1ab9a1c6a15dc0af1b5e00d2157c2cb0fa50a9e26182fb0b4a18920d0c1f9112901be2b881a10ada15ac375806f0a960a9c2d384cf012e1b942f586c50c72339a04bc6e50c02146a037c56d026e1bac037809706623c2a04bc56d0dd60abc1f6809704220a9c1988381000e1c92157c56d00de15bc2b582af147a387c1b1835f0852294cb0d83ca855f15b4037856f0ad61bac2ac823b0c36531ca64862b279e04ac42c885b055e1ccc4128d4127fe0b640f18894855f294c0948c1e80df15ac375806f065106862b7818882731a7422a40cb8576191c4aa82c103420c040658a07273604e416282af0422090c47e42c58576210a065c6470582068418080cb01aa0902160c6470bd6068415d91830c8e040caf490510c8e0f5409e41a18c8e0684014969a8343191c0d086b085770aec2b782b3007e19242f69649071604f41608e250d610b0601f86490bd61044b4d42bb855e0acc32485ed007e17ac195942d0e061044358936301510ace32485eb274a069c231811a855f064471f87630afd083ea9c826683c3072c56e41cf97ea08fc57640bb817638ba01fc649095a250c2f58411007d025e17e93ab0ae215bc32488710f8227ec26a895d039e025c9888571059e15bc0f0864f0ad107860f0823b0721025e107856f0ae2025c4d193ab0c921f041a784ad13f60b4449580052725083e2b78571012e268c0e793ab03221924438834f095a27ec26a82d11256083c2b441cf839e3e349d58f8082830abc2c18140855f05f45ff8ae30f8a2faa151c361150d0a7e2b7823b0ae2272214dc2910fe5069e9ad882882fb05f414d8c4082fb31042278c4102fa3104230829f188215fc0d681a6853f31042be843a85370d842bb8aa4852b303c1a98cc9052a2e4a14bd4eb052b06b454542918db605243d987ff2742585427e42578b060fe20e5ce7f17c9003e0e5800e84332fac11f8c4080b7016cadf4103852206440819039022719240894103a74a19d4302832d043219ec12b90051412040c50686490029040e10c810301c10a4680294630cea1d8c4c4428da4ce448213fcbfb15b60f6c5fc427d89c62fea13dc23107ba0622038c071065d091e0388246849f01c482d40bd80e202f2124c07123e508b60388826802f01c400b422b80e2465210ac07122e9083e24b967e840f0b4c16383a084035aac1a341eb8b0e164c653416f8e0a02120a0cbed18962b943e28c00810b07ec042808f82de023c3248763028105be047816f189a27b41af8073179505be626812186a63412089c67502ad023e04795372a65023eacc80d12a623132042c1fb022605bc042808f024206b4a824121822654dc047c1eb011e044c100821f024208a41b08185961218c453e857b0afa33a466e85310de6061436383d0824306242be812083d7023c089857706a60482047c68f07025784039408582de07ec089808f010a07aa100c353022502164f9868f1a0e01ce1c0808500e60ac20f5c1fb011e34c20edc5eb24d24f9a0b7c1fb02de0d7c089416f83f605bcad1811282df07ec089808f03f605bc6c98183866207aa0b7c35306be2e22089c08f189e2b940898c1302de308c0ed82670aee060a0edcc13093a524cac985310a5630c407e8c3c82df044c6278ae50c6205bc0ed86f30a6215e461841db989e2b9431888590e66304c17483512b2630041d9869a82df044c2ba82908227313c0b78112831708fc0eb416f95ca15d413385791862) (q (ReplayFast.packedGroup 6 0x4c02d829506b2001c01380130dba016c36386f110b6209414a806b0dc61b946178c3500820d143158061183e15bc618858303da15f452a406190b21ccc1ed8ae080b71b1c003802700c2016c037915d0d8e004c37888530fea47941e195b90dca099c031808c80df1b1c3718007004e004c03086f100b61b94037808704cd023636386e30de221443d98c2717ce30341ad8b5900862b7c4818bfa810f021c03181dd13ad021e34789b480c7216c41294ab27fe070424e88590e66214c3fa87e30a26350432c89e5056e03ac1cb8651123230442188249127a4c6403180de80df016c01386c70dc6001c00980610de2214c3fa86e52b3e062411484bf02fa271431584d91a4a0d642098d1e80c3009c00986e500de018425f80411ae101be020809a80c3001c013806106b2004c37295d70fea137c0978013008234bc2b88a9480c3004c37286dd0d8e01041a286f110a21ffc1ac8d351a4e584c643405b800e009c030806f0982004c37286dd0d8e01041a286f110a621443fa87ff09ba137c1e1812f00b6021c1ac96131a4d021e2be8a7080df15bc04740618d8e001c01386f110a61fd42b7870500c20f0c8f2808480c3018401380130ade112c00386e50d8e56e42f886ed0452214c3fa880b00de021c769911b009205bc1b690bd0936432a043c08706b215f454640878afa295a037c85b104a214c40587f5274a1a3c1b082c702de0f941b18c1116ba0d441478bfe80c3009c2b780070dca1b1c13386f110a61fd4b4f83c306c2016e36e802700261b8c2f58f27065a00042be8a6c80ab000cae840278dba009c02a80410689015636e86e3141a009c0e78aed18721b946228267000e18b402a8b6705ca016c6158061101a210434d86591e7e194473a8c4e80c32bb41728a0d0c5a1e4c7d5826c80b70b94316894b107e21043fa8793223609b41e1951680ab1b740138aed0dc6283413386e5188a2fd4003804318120154615849d00c215c46278583267252ac19c805b1045018636e80431509016e3db87c480ab010c36e857d1509010e36089070e22262a013c6dd0d82009c1af8bd300860d4c044821e80871b742be8086804f010c36e800700aa009c1b08a490e461b742b8959b173e1a3c36e86e517861b0488c817506be0f8c99c40278dba009c02a8043000e016c2b886dd1aee1b7444186dd0dc6283431686e50e0a533c042849d0dba160cae3869f29e210c416c86510e22244a02dc0550d82022202ac0430d1e1b749d280550afa0a3c011405586c215f45244027894e317401380228087010402186dd1986284c1de86e3141a399404a832d00e65722021c6dd0cdd010608980d10205009e07180cc800f1b9436e83288007000c371867f0e320e6cb4080030dc619fc38c839b0702001400381f91509001e371867f105e01b47ce88728007001401380c501f207e407f80f30006194c7328007066200ec03790a126c100ee53a8054800f44ec1cd81ae8007009c08080f301fe07e407c87c101b6030c0038393008629d408782a912e6193c02d83030662192c0148e3f24da39c42f58df107fe000c2d683bd07963c4c78b86971de9000e6f0828b00060fb4082861b079636c411f862d0082400c7ab902b204e0ad40e48a9c80070a2c6ff83bd00063bbc77286971dd1000e00182bf00c2371c77f8efb1df23bdc01d8eed093618da030c2ed0f4e1cfc4278dd10d2e375a02dc39b035e01560028a848087009c07980ff03f203e40638007000a010c1c087e107361c5438881af01e22924093805500de45b4770844900c215b404b805b027501be7bb810c80c31b0c2ae8fb080ab255482886c50aba076a021c0430c96532c36e89551c564142021c02703f200143134027800a009c7e08dd303ea471c5424027800e009c32893a5008629d49e483790e2e1c740d084331b5e44140d9817b0eca0ab2013c007004e11144529414804f194432993a5008621241bc871d29a60e141cd91271eca00bca918f770be2089c0a8857f082e06c413b4007a74a00142bb81ff008639943cd8a0d06620152002c0b10026018411885730aee15d403786eb274a29d401385df0bba07dc0ff8a93000a063c0218331026e2cd400396cf057610ca013c6eb066202c40098061007e0e941d482fb032d00169d28013016229d42ba806f02820a9c0f382a90ca20b44013871b074e0b7c002402787921c542f1401381620b2c05b802700264e94211840f01c209a42698764804f009c0588579031208bc05b808d05964e941eb85eb0846050a013c02704520382013c0c1059606144bd8189004e15f4af886ed298e237c42984bf0fea13741e185f0830b02dc04680b1007e01bc3758b490376009c31493a51fba0f844d3814116a9009e06082cb016200fc03786f310b2214442d87330ffe20941a9821f04460d840139613030a3412013c2cb043e030404680b1007e237c67d857d004e336a111cc6d0e6a31aa0ddc0b1007e02dc5a481bb0c523f744da41bb816200fc06095f10de2216c41288590e66214c40587f504ce026c04682cb00de009c0dd8223149e2ffc5fe8c0107ca0b1a111c06f0162099c01f809b011a0304af886f110b21ccc42d8825004e06ec16594c706ae237c7c38a58837701bc2be8c21183e57b43d240c1811a0b2c0588523274a038411780c10581) (ReplayFast.packedGroup 6 0x514006858723ca334c9c8931511d23ff44fc94e30eea071423e844d058603b446680bc828b2afc2b88a1a81d72afc02c80eb143a2b842b8887f001a0ef42c3951f2dc62ba2075c189260e037c02c8b810ae209c4071800d077a08e42c3863f2a3e26da06fc145152e15f402c857b028a037c29889be81bf15ec07583bd0c9215ec009814500b2055c33995f50de22144864835301be2c4a075c0eb0c5656e41e18013028a0d4c5828b13161a248446a8d73160d03ae0098059028a1bcc42c885b0e6620941a988c716062c4c1af85131a824ffca55858f0b22198c1ac80ea828b05142bc814510fe0ef44d88b01000a2bbc8e888590e66016456f849d2b825b8ca114145a0b2004c02c85bf1ab22bbc50e814515be052c1de849d11d202d20a5c01315de01642df8d5922a221448649059143a037e58080df1241051682c857d143901660a2814b04ce05bc2ba80590aee2e0202cc191000a23042bb805882df2b6c2bb8aac82970d4c0a58a9702a315dc10f414b86c20d7c0a58b810aee2b3a0a5c1ad028a00fc002887d145215d402cc05901190516562814515ba2c041b081ad144505165628e91035a2c020a1c62b0cb6144c7ff41418ada003209dc1291ef614a4abd41398a8600a2097c35d144d039e1b980e70455049e6088e7b06a6332c608835f035a2e52090c6db0e59047e142814482271a8489b81aa820354bcab340ff834e29da079cd4d0292324a06fc2fd13ee02d62b8800c8117382411d408585aa09ca006c00d2c4e02140068e3f01e60c340148549011630f400680851c7e03cc05a830d00521524045835f06a62eec0d68cf48117003401485230196037c07f85530116359207fc0b504ce0a641af81ad178d037e00680cb0cb2037c6c8865b0812363a06fc00d0052148c065858b01be200440187f510461724045949d189a52ac61140df8b16003406580ff0202196c06f8d692cf244aa080ccb3227e359a07fc65908120032079c00d1c7e02140798d23052a03fc6958553001a032c0798d2f010a196432d8d2d2a3a102207fc577016903ce006962706b2003471f8c3117da02141b580cb189a0e4c61e814921e20fac13a401b8c9617aa006c08501e6006c00681010e0a02d432481ad0152548c196814718de2c2412982f7000103ce00d835101fe04040068c811632051c42e8d2c803704e4006c101001a006c08080b518260d7c5cb81ad0225006e08f80ff016a03cc0fd801b037a08a4b6286cf06b212e411a823f0afa0ccc62540f386a21c141ac835b16be03cc600411f820234bcb208101016a06b460c41139d86040608f80b50aee040407f800503f604848e8811310b22dd457d8cb10e663d7c4a5865b191e54746594121823e03fc31881268227044c090812f18965b8c618412f8242047c08980ff01c208a405a8577020200140fd8127025e239c61e8b5f1896075c11a81d8825f02d45e38d8f02960ed4a8e86590b95049e0898ae48243044c57280ff023e00140fd865b02260404364883716bd047e08980b5020209c4626411386be03fc08080b50aee00140fd86c9159a2f1c1388bcb274e18c442c8733023e57040898bc90a625b8c5d7411f816a15dc5e3849d0afa2e92089c0ff0d92583c34c828d09ca2f22086c0910d3a4d8413c80aa820702440dc828326c1040608080ff016a15f400281fb035a15dc08191d110b21ccc086835319ba087c28984130cb60f0c7448d02821f1d24124410d90b21ccc05a857d03f6099c611849d082657041e18e891895040e05a81ad020203fc3188ae506a62c22080c0b5007e31340d6812081d703ac10a40ff979a02d40d696a681c7195404883b7088600840ca85f081bf032c65a40d1800e1c9205ac0e306c20d74609893501be03446c9803f01de313c00280b481e724d405a40e394b2364c06f80d12a0a038c0778aa881e3348401440ef819600a453a8d21011d038e52c95051146037c0688d93000a0acc05ac08f016a0a2452040df86a654a2068ca7d06c23002066c62b0f15030607781ef0b9d02fe1af835306c22b5458881ad145d02de035812b04cd02c6242848b0ca102be06a80c7048102760948ef0812f17d40f9408fa74a06b419e408da74a0cf2043c23f012a1be4777406f8bda4144327820080c3001453b4013800a006c53b8005003628e407093a50036004c002838f017e15fa02dc0051471009e18a834c803715f42b88005003606b4375832d000e009c793800106662db4498823f1589009e2f585ed0332255482891f50ca6159c342857d27cd006e2b880270afa02bc02d918d06660014375832d0002004c020801b052e14c4107401b8dd6006c0358295193e0d6437889b5068a018460f401b831208a4375801b0d9e1bc442c8733041e01bc4da834504fe0d440f0406f8d9e1bc442987af00870c3c095831a8037006c378885915a226ac0218b010e66083c1ed8be500c70d4c633401b8d96006c654405b800e035c34386510afa079a021c27d06b2331a013c00510ad004e2bb8005147200141c48e65002600141c48e650dd60cb4000811f03c1004e1ac801280470a3c04440138dd60cb4a7c83611b5a02545114007800e004c0028023008615dc53b40238026001400385771471004e00380130d8215dc01180890139008e00385770045004e2ba8007804e))) (q (ReplayFast.packedGroup 6 0x2eca021c017001e01641aa8c6b19de062c6764027800a004c2bb800f00323ccc42c87332bea005c02c802706aa087c021894b106e338432d8ce48087001400b82711cbd009e002801304e2005c0078059004e2ad45ef8bd71719009e00285770dd6004c138800f00323ccc42d882510a21ecc42c873310a61f8c00b80e1015610c4afa819300b2009c5d58bd517b62e445bf890d1d7e104c6a094ab2632144c3e280cf078e03040e680990cba043a013c005002615dc00780191e66216c41288510f66432442c87332bea005c02c802516f22e2c5e88ba70626033c1b785310cc2104c6a0832308d20f1c1e280c1046e093a012c0170cb600940818b82804b004c02c81130a26399a00cc00504e2005c58740138026001200bc005002e004e2bd8012802f00142bb80050afa006400680170a46038400281ad274a09c400780e3050e0a148b6930723ea082c11c80510c2e19443b089fd092a03a200cc5710009005e00281ad002e010c07082290032003c79e88530fea450442890c90f5e0014375857b12261aec03583650e1a040461d4019801e00140d68f3d10a61fd400b91410af62e4a00bc027001e00140d682711e7a214c3fa804301c2525c02c801723ca10c41e180490caa19440c6876123ee47d44fe846f00a2432c00c8451089a0092013c12300ae078c0308005004e06b49d280e1260e15ec105806b2b72385c2c3965e80c3015c0d4800480af001402b857d000a153402181ad01c60a1c185857b074e2e4a02bc0e1000a06b40138056802f048c2a68005035a09c407083370326003c8f283c32b723ccc429880b2626469c0ba81c7021605dc3b98775002e15f4071806123ee06da030c1ad0afa45b46e193eb169d005e0028027035a003c1e195b91e662144070801700a208ca00bc00f2bea1d341e185eb0092130402180e1292e00140c980590dd60cc4000904700d2085c20e840b002e01fc72c83c5075a3ab202bd191036d010e0708005035a09c4aea857d0ae2003c0bc8760800b010c04093a5000a00fc32480fe800b010c00780050ae6004c0468057146629e4364856b12c1001604080570086003c05789b101fa047c429880b00c208ec046800d000a0d641b08a9103562a32030c061122d047e58f86ee80c3018402b8353043e291c02b800f1e660d4c42890c906c2003c4c8961714f502be04081890452015c021800f002602340578353043e0a8c29886c907a103b61a9910a815f010c0078013011a531a040d3a500ae010c00792690ec615e4314828f002615bc00685751e660d4c10f82a3013e161c676951f19dd015e04080571466018402bc0570086003c11d8a4102360034218952505660234314800f00ae0624a4b804300b21bac002801301fa0cb42b9800104ce0ebc10c4081801e015c0c49497008601643758705010202bc14980eb86620002057c2b301190206007805912de21745924071950609d202bc071088215e4009805680e315d400685790026003c02c826700e229745318a55013e3342038c267001e010c0068e65274a15e4009844b19520164375808117ee317c4a48c3b047e334426085310002214c19687f5007e345c26e828f024a04b454f80710e0d02060068043028a03b402dc00f00b22fa45fe885d1869010e02189dd00b628e49d286490f8202bc828813d0486084202dc76313ba010e02d811f0086253c007835f06c215d45228a430ade03aca8f4043823e02040c4822900b218c40078f3310a61ebc70f835f06c2010c51a411f80b2253c0078a390c621bac5b1865b049502064a780590c62003c79988590e66047c5b181430ae6020208fc94f00b218c40078f3310b21ccc1af8361148a28ec32d85130ae6290a081c513043d024606b811e811318bc11f91df19a1009674e825f1d49003e63f8085028e0164375951d0c7e0a24744812f029605bc044800f065a306431881572d6e0c24a468f3702aa5a4a007c10302de052c31f82892a3a31fc04280590dd615ac048829d02f60094007417b8bba2252081cc7f2a3a18fc1448e89029602242b58102811306649d2808882df052c31f81990512547463f93a502de022611e808923ea15ac048416f82965b8c63f812f02de149c2bb88de82df15dca63414badc631fc097863f2a3a4e940a5882926b6155c9d2863f029620a4a8e935b2dc6004c0a38c7f025e21dc74483c3010a1bc442987f502f605bc32c86530c420a7420383ff173505be0a38c7f2dc604bc74483c3274a18fc0a588292a3a4d6c00988770de2214c3fa816f02f7026c1a984bd19dd05beb71801318fe04bc43b86eb0de22164399863f1d12021402c86310d360b641988157a12a10647d0414badc6004c0a386eb18fe04bc43b863f03320a24a8e805923ea194c04886590296152c375833100b242542b8863113b9052e86188371759051eaad863b2d7606640a391f4825f38a410d81d882273f645d540eb8b0e003206fc6e90de9016607580df00b2598206fc059000a2b1202cc0df00b24e9404581ad0a82046c006811303b6192431f833d000a004c07e812f024d03ae06f80eb011603ac06f8059028b00342c3898b0a82046c32c88550c52076a076c53122a2216c412885310161fd468040eb81d615f45c040eb81be0cdc02c80eb0a624544429885110b61fd440590c9104a) (q (ReplayFast.packedGroup 6 0x3c0814059825a008e011818300e629d407f40238046010409780a1000e01640a8803a80b3008c02d80a100ae001c04d804100b2087c9d185330fea208430e94ab0b0201b409e862d017d02862bd811e8047008c05a811e80474e94020802302364d6c18a80d90319024e0be859312a500861408347062a0c5c4c5811b09220d2c9d280a1015604d401080a701250086056802109c102ae1408347062e262c08d8491069602ac79185b702862572050c281068e0c5c1a5811b0186028479180d90479033e7588f9903363c22059ce3f01fa15ec0924081866e04b202ac191025d012e0408266806715f4038804b016601c40c58071006601541af80ce806706b49d280b50c5217b40cc8033046501560c18577016a15ec0a384c100e2042c41f883d101643241af8055011a099c9e386d5048a05e2085c07105ca15dc6a08414816706b41384033805e00cc01a408181660d1203fc35f00e100d601a82870ca6195403dc49109c101c62bb81ad04e201c40d6857d021501c60d6818300e202d42bd808100f609c403f89590b0e4c0445583c3031d051e0d6814680f31dc400080790c06503c7b44183835a060c0814195800e0cc43924191835a040a0c2c1852111063e744813c807700ec047818e807715dc01d418f8aee047a0c6c7651d71062e1af8344804f15dc0134189844a15dc2b9810c830f00fc09241599eda05647dc4185a11a153c7cc417b8a8e00a2080c1d528d1018e24284e080c30404030858300c505462d187670dea1382006c5690019050e220800c826b061c00640d9888e0032011d3a5004502ae9d2813481230314048409f82de050a044d69d015500662ac85b4801301cc0128055013605bc08f8345001204f400c817f0119002600496e3011100261a280cf0aee027c3fa8d7309ae038c00481de813f135c13388211ae6038c0048cce804b15f401280d9007e027a06cc57d01d60a3c08f40b3893a033a013c02500e6009a045cd73027901ce0398151068901ce075868f035a03b4039808d00aa006404580a58d1e04f423c82b081170a0434780eb035a03b403980550442023436a808b001a262c340811b0862029443487090e1616042c3859306ca099c071834b0aea1b9c78d951b0a3e1482052c68f01d6029402a8073035a03b2052c80b01160034ade80e3014a03f404495010aee099a052c80b0fc603ac045800d050203b4012817b04ce4ccc0ba819d069602cc98c837f019e150405280d882f703b4405808b001a56f407187e3050215cc2ba8089019e4c4c8d3817b02ea160422b834b093214fc83b85e282f74c4ca80819d04ce15dc01241798e1205de2c380b4813f0d7404f4173826e0f2c7814147828e02020b7c12f007e04b20a8c1510c92055e9d281a682a315f401f80ec809301241ab80c0804f0d5c04d4013802615e4013414b86a60122002c0052a75012e002804a817f001405f4083800a020a0a3c0052ca50516002940a82870014337413d800a2832097c00519a904b60028722824b0014313411f800a2a12089c0051f4d043e0028df8821b0014544410b800a0f8a081c005173d0406002958281ff0014a8940ed800a5442075c005128d03a600288b281cf001467e40e3800a3112070c0051751033e0028c2a819b00146ab40c1800a28ba057c005156102a60028ab8813f001460d409b800a3022046c00517e902260028c38810300145db407f800a2f7203dc00517a501c60028be080d3001468e4063800a3632030c0051b51016e0028ce280b3001468c4057800a33c202ac00518c901260028b108087001455e4027800a2ca2012c00514c100660028aec802f00145394013800a2cda007c33100a9001600b8013004e003c002805b1875003e00780058af60012007c005002e0d4c0a880430026003c0128f3310b21ccc0138017000a15f41a98cd919da00645418cee803300640138017007e53aa012c0270032003c02c862f0c62270c01f80248087009c009801700860d4c679887f1a35010e0138019000a15f4009801706a65a1467280fd19fe054402c8631000a12741b680b4804f001400c8017001e009c1c98577007e010c04d80ed002e006404d800f002657d4002857d031208a414580591e664e5442c879506a6344c68d898d043e31d403d823f2c02022413782b501cd010e002800f0afa0624a4b86eb01d6003c00995f500b24e9c42c87330c6200142bb857d031208a400b804300920d4c10f853107a1012600c80050aee004c0078c5f04ce027c14f800c808708fc021835317ee01c45f3404398f2087c5418c68804f0164012862f0026003c00c80050afa0624a4b86eb065a02a414e8017004e30642bb8649265e0af42988156804f010c02c80250026003c002857d0312525c375832d000208fcafa8229002e009c29a83d105260da45fb4043801e00142be8189292e1bac196800100b2009411f801700c6072a013c019001e00142be8189292e1bac196800100b2009411f801301520a7400b838b208203341748c88804b006400780050afa0624a4b86eb065a000400980a905420a7400b838b00b233040b990411d52098483985e90842103c833906d1c8641a200cc0050afa004c0708017003245b42b6810c8033009c002801304e215dc00780191e66216439980e10452010c5da8bb9004a) (ReplayFast.packedGroup 6 0x3b346148be715be0064895939d1002294c3fa939f0246006c32b963900161c641d386f9055e009449b862d0cfe309a012c04d2d7a5ba200dc00500c2016c0138009183e12fc5f3822504ce006489588070e6e0d941c0879117f50066002801900c2016c004804517ce05240208c290dba3b34001822504ce00a429180270b0217140058f31098e0e6434b8f2e8033001402d80090dba08941338be700c2009c60f84bf00520fe42c085830016572c1b28bfb0f221ed43fa8f7b016a294a004c005008a002436e8ecd003100260028061044a099c00d868f093a009425f803f00122fdc12b80b4807f00140308025044a099c00d80290a46162ca5588210fea018c2f34025800a0894133801b093a018401380290a4630ec6b290230cb230d43298e070719006e002802500c20894133805b0196192c0ab8c6317e60c7c6034019800a006c0028225008a006402d80030082099c0148419082201245f98ad917e21274316803e80930014014841107fe10641e18045044a009400c8b1714ea016c001806104ce0524024849d1ea200fc6f18f7d0bfa098c5744049800a010403080270052148c61b8c07097e179c189829a804b0014030822504ce016c02280290092010436e80031d9a009425f804b17e6052402b80690786105c1ff85e722e61fcc58b80f70ffe3cb42e2912a80d3006c0024057800a00a402b84110035015e00280490052016c00180450dba3b34020804b00c22fcc0a48069044a099c02b804d08323a1c0df80b480af0014014805b0006011436e8ecd00ae053c02188390bd9015e3148423083a00fa025c005044a099c0308025000a192c2f590510786235a012c00500921b740228ecd00b6000c020822504ce009c0148c370096127437c85eb0bda10642088025022a053a024c00500c2089413380270052148c0368049187630dc24e90231a4230d2024c00500920894036806104ce00a4291864b0bd60f0c05a85e70b061fcc98087ff093a584c5f9404980da0124004c00500c212fc112826700e2015c531800914bd01c60028061044a099c0138be900ae2932036c0cb000901a6002822504ce009c09b83ed09ee297a030c0050196001403080638786006a030c045188600140228029044a099c02d8c21093a018c690806080c700142918417083a3652030c005008a05f4571862d044a099c02d8c21093a00a45f5821900be06d458b8bff02fe311a02fd02b0822407a02dc30d000901660028041162e03dc000405783d2027409d8bf6809700140139681186a2fa41018ae08093009c70f404582720012021c0272c3100fe002879f11de1be4728815f1f0900ee27081848067001401486f90dee59a4514402782f60012012c05f2b7d008e00286db02920c3c0148523025627043b487b502da27641924021840a38cc79a4013a76a0012008c005000217d4347864d0022004c50483ff080a10348359067017641b2009d073046a097413083fd1fce497482040079c5e3f9c1329040800b009c00396e30009001e0028007002600fc01d857907ae41d40128021133a27f49d285eb0ca20f7c20e80230af604cc21e8062804b001400383d701660ae42f54021804200140098007007e3ddc2cc85790af6100414e8331109900860038013007e00ec010800507ae41d42bc828b027a02cc26b93a51eee525c4c586530ca20f7c8fb829d004601846c181a3004a04cc2bd84230092084c0228895220a138401883ab296a0f3412687cd0e964bac8148603214900960098005000e262c32880b31eee4e9408f813101be1d92011c1410009004e002887f000a15e4003813d0166008400986591eee194c15c8651292e45b498391f5043a01442b9814109c2035c7a28033220a0cc40a980788027004c0028579000e3ddc8b6814100f601640444013800a004c7bb91f70ca5004e0028f77000e45b400283d70af202cc3288573028213840308d8300c6575485990a31d7a418c229801280434cd40024013800a15e426b801301c20b940664007800a15e4003401781a64552007c6d314164e7a004c58b08490016002812d00660494002c005001200140128006800b001408f800f000a0432007c00f004e008c0028361002e015c05780e900961a3c02182810442016c17d80c1014a262c286837f00420d2c1558175026a08a435987ad2a5d016e011804b000a010c1408221002e1b5434782a928ee008411483652775015e013802300961a3c01d8005023e15d431f815680470494002c023000a01b40d683530256015a002c06d035a052c025806d0aee06b41a98005043e01a40388113028a039c49e87f5104217242be805a80e301b40d6804b0aee0d4c034821f0afa016c045865b0c5a1b440bb912480db01fc096405b843e127402d405980660492025c059004e061c0254059809600cc0b740558a52410c425404b868a027c1b0835f00e202a2013c05501d9003e0038575001e008e2be8006801f047c0ca8082800f003c0878023000e16fc007804106a6012c05a858308b60232003c059001e01cc0078353004e01b400380eb01021c6c1c2800307e2130c44a40818b6203ac01385af0986003c19b8003074e1c5413489890ca101ce1a980e280db003c2bd810e804f003c19b812e80470164011802704cd0166040800e80470d4c007c02300b2)))) (q (q (ReplayFast.packedGroup 6 0x1ffc0018027001602d4b0981391abd002e002802900161be4004812b0095008e01a803d035a008a01ac033007a008a019c0050052002c37c86f7274a17ac2f680b512aa0ee40cc93070069008e00280030012009c677812b273e0122001c0050012009c011800306a60d7c58280ef1591000e002802900161be4019857d00ae000c2f5841900ba17b49d2808500aa008c01386f700120d7c0218ba11a8e03bc316823f1d8238747d487650272057c0b2968300b5015e00280330afa017402a8023004e002402b835f00862e846a38d4b01de05fc66c4043800a008c013804300d600241af805d093a0d4c02f8bb301de33b202fc0050052002c37c85eb0786021402a862d047e017a02bc005006600a405a857d00ba008c013804300d6148c5918b331672127481f40558046009c004931b000a008c013800906be03bc5b840338046009c70f80050046009c00480ef14f1008e004812b000a0024014852306a60d84011803300ae15f405a857722821ff43fa87b11042018402e80632956160c2c38055027205f202ac0050d1e002c01486f70a4618b402a861d011e31e2031c00501de087a030c0050052148c8a087fd0f62018402a8c9080c3001400493a30fe61ff43fa87b1104204e400287ff21921a3c014852300ba018402a8c69191a160cb0b85c914ea045a030c17d2c26324a02ec0f10009015e002802900ba04e4690800914de05f4187805729390176002800b004e04dc01486f92d9617d43168253010e03bc532403380ba018400280290a4600cc05a91410ffa1ec402a40338066002a030c00500ba018405a80ef14410186002800b00521be400493a30ffa1ec4025405d943e06b45784057800a1ff43d8800906361db43f987b30052148c02b405b81ca3b3a02bc1492c96048202ac0050052002c37c8009009755fca974043844a0012011c005044a001409c800906be008c021804b17aa2ef45bb80550169012e0028043004600241af80290a46012ca4e87f30ffa1fd43d9876d0f62208402b8b7f0afa162ca558b6e80af001400480290a460c3cafb8149024254bcb258ad680970014021802300120d7c0148523178a15f45d1849d209e02d2021c0050012002c01486f70df2015c025804280af0014004835f06a6002c01486f70df212fca4e87f3008a2dac025c38100de526a022c005001200a4291830f0521008e002800906c20d7c1a9800b00521bdc51b8a35148628fcafb94032b2e292a00dc09d1955002e016800b004e006c30d83cb0312041401180948037001402284ed0016009c09b802d0012012c11280230002006c78789650bfa17ec7828f11132e50ea00dc005044a008c000804b008a13b40058027026e00b400d80290c9a1074211840b082e3c246e48f0502e611cc02b83ad01721cec3e783e70c063c4434680d5220a055403b404b80b600140058027026e012c7828029044a0114276801b027e13e4786891b04b201dc2118419250e17ba02dc00b004e04dc02284ed0419015e27680d3002e055478684f91d89008e016800b00ca008a025c005005200b40058027026e10342058dc91e1e09ac1318ef329320002022c02700ae01140258b2c80af0024095800906c2001409c800b00ae032c5534057800a04e4005802d02fa009c02b81370c5a192c7874057800a002c004813908d9012e016802702fa025c64c403faa1e0022016d6810009008e1038254803700241b0801b004e0344005800906a6531c0118a648037001409c800b004e034444c8008801f06bc002400b8016003c2be8002801f001401f800b0afa009c0f180090052148c007801b005a012c64b811d194900b6002803f0036003c00581390afa00b401380091ac63544095849d03623c22025c0050036003c0058139119600fc2be802d0012009c0118149119e352a00dc005001e04e400581fd0012009c0358d85004632fa007c0050272002c0fe80090096006c002800b03fa04e4025800f00b6015a007c0050272012c00581fd004e01ac01f968100ba329c65c80b70cb6003a02ec005001607f409c800900ba006e1af801b1779017600581fd00b7009c03580230011015e0f580b480970014b408139007e002c0fe857d005a00a429181771196078c2e6881f21925424025908d1ee21274079404b9b0602d201fc005007e5a0400c80050dfa1b0400581f900da06d41de815b01220c1c7d08e5d1011012609c8cfa807f006400286fd0dc200240ad803f00870d4c1af8b86807f00140ad8027170a00140ad800900462d5a01ec353001100b62be806d001607f4058899a804b0014a16868d09c2005445c80f30059002e00280250016490cb408139044a15f41d283a9059201b40c98009004e0e4c4d695d5060e266cb7480db01ea06dc05a952b008632dca3484e110725a945a581850002079402e825b007a01f439d87410ede1dfc1a98e631e624d1c7c94025800a006e0ad80198c960012005c005074a002c1a1802701a25a041d482c900da3c62005c005035e0e941d482c923890026002800900b608941338027183e01840058c2d013a294c2a9858b097e247c014852317ce052418f83f9225643c423b8801100e200c1b883730fea202c3b6882302e202f43ba8cd30169002e002806100b6009c0048c1f097e24941128267008a00a402086dd0006) (q (ReplayFast.packedGroup 5 0x41c08880b504a615f4012400980d6019c04c802900da006402b81370012004c00b8f0f1dae18b404540078fc25264a4b8006802f01ac03b80570046186c08280b7047e000404087e104aa2a8c04b8fb500ea005a03bc13700ae0f2c03b8ed6813301bc0354097954604141b5809702520172035c01900d5005e00b82d320e100a60148e8f00a5000e00189a4812f000c0e8400585220012048c00303c1023eb288004811b000cb2480048117000c4b34089800616e2043cdcb00090216001875a8107000c1844081962e001203fc00306cd01f600183ee80f739c400240798006330203bc0031c1501d600189f480e7000c4f4407180061eea037c549000901ae381800480d31b7c00240678a8e0012032c64d0009018e0018d3280c3000c63d405f8006049a02ec0030529016e0018b1480af000c10240558006305a029c00315b9012e0018c1c8093000c642404580062f92021c003190d00fe0018304807b000c58d403b8dfa001201cc003190500de0018c88806b000c69f40338006319a015c00317f100a600183591455009e0018d288047150c002401f803e009c71a401f803e3ee4011908b02c2059c7b68de71e11008e0028023003e151c2118543285a00a40ac8f09009e2864a95813721d20444063857d123600ec05a4029800a000c2a185470046013400f8fb906824c8c78481b7019e02dc0f881d0803f001400180f9009a47748b5925f21d2014c7848f6d1fd2007c01b907902ba042484585490846103410296c9141e423c840918d00560eb4000906d063a09741234027800a032c00180331f72008c01a8eb12d9216e48228029004d00d600181b3040900ce002807502d60594477908b1e12150c4e94027800a009c7b688cb24e23c240b485432115009e0018005040a00e406e8075027e058c179908b034a3e642a18026805301d4ad7826529423fa2013c0030b7241140e1820503264fac0338b3b15e60ef417082e701321d1c3b7822d06ee1614080908c804700142a48005271a422c0118f0913a63db40b081631c6a47747dc402382ce05a40ae8fb91c6a45ac7b64021800623ca00dc0030655002e0018c7c8013000c1f68020800701b40048033004600d400180292bee006a001c0270016000c1f68033004600d449e87f3097e00241b080410016000c0228a70806b001409c800b0006377c004401b800a04e40058003003500ce00282250016000c55780088053002c0018abb0011006e00d8a708047009c0058003007d002e00282250afa0014065800500060024005835318ea03bc019400b80461ff43d880270052002c0354029800a008c3fe87b10fe6) (ReplayFast.packedGroup 4 0xdc020857d008652ac030400381320024007801300d6019c0118523000607c42e688210fea001456c8af9293a2bda002c06b0a4607c42e6881f219252c40108041011a0ef420e801f0afa127400b400380d6019c002800700060602003c06b00ce002a002c06b0046009c0be8eaf0007000c0038004804f02640078013004e12fc8ed8796804f02640048003001e004c035802306b21e5c41087f5273e048c9df941700e2009c00f857d00b212745f3400f8132003c009c26706b2099c031803d00720d4c04a81b5043d003e03580230006002400980050042010404683bd083a007c24e800f0afa005e1ac8ade801f15f402d400580d6019c011801700be0174002800f006d0016012806b0a460c3c36d84bf029252744e087f30f6a0014193823f00690096048804b0102000200bc01706b2003c62f809506a206d4605401786b2003c5fb40138b16017c0be80471d5e001e11f836b000e0002001c0090132013403680130006497404480fb010a020c01f81b70412569a001c06b0846000c028806b083217ba001c06d00d6107c00f809921d2008c211840d018a030c063808d04aa16ec346801502fa000c177819f0d2a4122009c06d00d6107c00f804d0832002404c804f23ba008c0338423081a43a450c96192a56023406280c71236))) (q (ReplayFast.packedGroup 3 0x27340aa80c902a600740188007005e023c0698251002203541fd8065002a000405180091196274c033809700e63b5a004c58b0b2601fc006864f0299001e035802300060554002808f02a600c401780d304a200744e6804102fa004445a807c800b01ac01180190006054c08c8031005e055406a80d3119627344e9806b00f64c8c002803b00d2094434683fb0692005403c8e2f1e0205947da40058006021c0354003805a002404c806b0046019c00780130006017c02e8005000e014c02a8025012a0c7c0da802a800f500c002c06b0a46012402286d706a6527401987f30fea06d486487ff1042000427d860310ce) (q (ReplayFast.packedGroup 2 0x22c76b4007800201ac001802302a600c400e81550192232c4e6947d00de0014047804120e23ef403c82eb0115000603580030046054c0178005011e055406982510002001c06a803107f6007406489cd28fa019403780410022028c00482eb016a160c03f4009800a0104035806f00064bbc0e9947d0046) (ReplayFast.packedGroup 0 0x6c03580030046232c4e9806700de001404780410002001c04980b50c36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39257 : (runProg 6 (evenMask 217) (s39257,get4 s39257 0) p39257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h84 h90 h91 h100 h114 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s39257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7585,(R u1 Z3 1)⟩,⟨(R Z805 u76 76),Z4670,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1847 100),(R Z5332 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2630,Z6794,Z2630,Z2630⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4055,(R Z7749 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1058 117),Z4974,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1996 7),(R Z5435 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2863 117),Z6905,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4223,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1228,(R Z5102 u84 84),Z1228,Z1228⟩,⟨Z2219,Z5559,Z2219,Z2219⟩,⟨(R Z3121 u122 122),(R Z7128 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z632,Z4390,Z632,Z632⟩,⟨Z1583,Z5222,Z1583,Z1583⟩,⟨Z2401,Z5799,Z2401,Z2401⟩,⟨Z3489,Z7275,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,Z7614,(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z4907 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1863 100),(R Z5364 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2662 u113 113),(R Z6829 u28 28),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z285,Z4091,Z7808,Z285⟩,⟨Z1108,Z5019,Z1108,Z1108⟩,⟨(R Z2053 u36 36),(R Z5470 u91 91),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2910,Z6969,Z2910,Z2910⟩⟩,⟨⟨Z436,(R Z4270 u90 90),Z436,Z436⟩,⟨(R Z1362 u28 28),(R Z5126 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2241,Z5616,Z2241,Z2241⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z666 30),Z4450,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1653 u94 94),Z5258,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2433,Z5845,Z2433,Z2433⟩,⟨Z3528,Z7412,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨Z932,Z4929,Z932,Z932⟩,⟨(R u117 Z1905 117),(R Z5385 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2697,Z6854,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4128 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5058 u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5502 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4304 u90 90),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1485,(R Z5163 u84 84),Z1485,Z1485⟩,⟨Z2274,Z5652,Z2274,Z2274⟩,⟨Z3355,Z7202,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z4570,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1706 u113 113),Z5282,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2459,Z6731,Z2459,Z2459⟩,⟨Z3610,(R Z7452 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z7729,Z87⟩,⟨Z977,(R Z4950 u90 90),Z977,Z977⟩,⟨Z1954,(R Z5415 u90 90),Z1954,Z1954⟩,⟨Z2833,Z6886,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z337 7),(R Z4177 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1191,(R (R Z5078 u84 84) u90 90),Z1191,Z1191⟩,⟨(R Z2160 u58 58),Z5537,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3047 121),Z7083,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4342 u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5201 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2332,Z5759,Z2332,Z2332⟩,⟨Z3425,Z7244,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4618,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨Z2498,Z6757,Z2498,Z2498⟩,⟨Z3670,Z7518,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R Z7589 u28 28),(R u1 Z7 1)⟩,⟨(R Z809 u76 76),Z4702,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1851 100),(R Z5338 u90 90),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2644,Z6802,Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4062 u91 91),(R Z7754 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z4980,Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z5442 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2868,Z6912,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z389 1),Z4243,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),(R Z5107 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2224,Z5565,Z2224,Z2224⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7132 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z644,Z4402,Z644,Z644⟩,⟨(R Z1600 u91 91),Z5227,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2406,Z5810,Z2406,Z2406⟩,⟨Z3500,Z7288,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7624,(R u65 Z28 65)⟩,⟨Z864,(R Z4914 u84 84),Z864,Z864⟩,⟨(R u100 Z1867 100),(R Z5370 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2666,Z6836,Z2666,Z2666⟩⟩,⟨⟨Z293,Z4102,Z7831,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z5034,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2061 100),(R Z5476 u91 91),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z6992 u28 28),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4275 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1366 u28 28),(R Z5146 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2246 12),Z5624,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3322,Z7171,Z3322,Z3322⟩⟩,⟨⟨(R u110 Z682 110),Z4466,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5266,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2440,Z5852,Z2440,Z2440⟩,⟨Z3550,Z7421,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R Z7695 u28 28),(R u1 Z44 1)⟩,⟨Z941,Z4935,Z941,Z941⟩,⟨Z1919,(R Z5390 u90 90),Z1919,Z1919⟩,⟨(R u114 (R u100 Z2704 100) 114),Z6864,(R u114 (R u100 Z2704 100) 114),(R u114 (R u100 Z2704 100) 114)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4135 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5063 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z5511,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),Z7048,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4309 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5169 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z5715,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3373,Z7211,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4582,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u36 36),Z5287,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3632,Z7481,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z7734 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,(R Z4956 u91 91),Z986,Z986⟩,⟨(R u110 Z1965 110),(R Z5420 u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R Z2847 u53 53),Z6890,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4186 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1200,(R (R Z5083 u84 84) u90 90),Z1200,Z1200⟩,⟨Z2177,Z5543,Z2177,Z2177⟩,⟨(R Z3069 u91 91),Z7102,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4358 u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1557,(R Z5207 u90 90),Z1557,Z1557⟩,⟨(R Z2347 u125 125),Z5765,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3433,(R Z7250 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z771 12),Z4638,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1789 u36 36),(R (R Z5317 u90 90) u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u114 Z2602 114),Z6762,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3690,(R Z7526 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R Z7593 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4707,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1855 100),(R Z5343 u90 90),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2648,(R Z6808 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4070,(R Z7762 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z4984,Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5457 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2884,Z6928,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4255 u90 90) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5113 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z5571,Z2233,Z2233⟩,⟨Z3255,(R Z7136 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z651,Z4414,Z651,Z651⟩,⟨(R Z1605 u91 91),Z5234,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2411,Z5820,Z2411,Z2411⟩,⟨Z3506,Z7292,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,Z7630,(R u65 Z32 65)⟩,⟨(R u114 Z909 114),(R Z4920 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,(R Z5374 u90 90),Z1871,Z1871⟩,⟨Z2684,(R Z6841 u28 28),Z2684,Z2684⟩⟩,⟨⟨Z298,Z4115,Z7846,Z298⟩,⟨(R u7 Z1132 7),Z5040,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2069 100),(R Z5481 u91 91),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6996 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z473,(R Z4282 u90 90),Z473,Z473⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5150 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2254,Z5630,Z2254,Z2254⟩,⟨Z3333,(R Z7192 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u110 Z691 110),Z4526,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u1 Z1672 1),Z5270,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2446,Z6718,Z2446,Z2446⟩,⟨Z3570,Z7442,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7703,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4939 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5396 u90 90),Z1931,Z1931⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6876,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4150 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5068 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5516,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),(R Z7058 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4315 u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5190 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5724,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3380,Z7222,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),Z4591,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1739 100),Z5293,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u110 Z2481 110),Z6743,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3644,Z7486,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3903 u84 84),(R Z7738 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4963 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5424 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u53 53),Z6894,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4195 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1206,(R (R Z5088 u84 84) u91 91),Z1206,Z1206⟩,⟨Z2196,Z5549,Z2196,Z2196⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7107,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4367 u91 91),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1571,(R Z5212 u91 91),Z1571,Z1571⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5773,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3443,(R Z7254 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z777 12),Z4643,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1793 100),(R (R Z5322 u90 90) u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z6783 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3696,Z7566,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,Z7601,(R u65 Z19 65)⟩,⟨(R u1 Z827 1),Z4730,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1859 100),(R Z5349 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2658,Z6814,Z2658,Z2658⟩⟩,⟨⟨Z268,Z4082,(R Z7767 u28 28),Z268⟩,⟨(R u30 Z1090 30),Z4990,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2030,(R Z5464 u91 91),Z2030,Z2030⟩,⟨(R (R Z2899 u54 54) u64 64),Z6960,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4261 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5119 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2237,Z5584,Z2237,Z2237⟩,⟨(R (R Z3259 u125 125) u128 128),Z7154,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z655 30),Z4430,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1637,Z5240,Z1637,Z1637⟩,⟨Z2426,Z5831,Z2426,Z2426⟩,⟨Z3519,(R Z7357 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R Z7647 u28 28),(R u1 Z36 1)⟩,⟨Z921,Z4924,Z921,Z921⟩,⟨(R Z1894 u53 53),(R Z5380 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z2692 u36 36) u50 50),(R Z6845 u28 28),(R (R Z2692 u36 36) u50 50),(R (R Z2692 u36 36) u50 50)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4122 u84 84),Z7852,(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,(R Z5489 u91 91),Z2076,Z2076⟩,⟨(R u57 Z2946 57),Z7024,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4288 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z5156 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2269,Z5637,Z2269,Z2269⟩,⟨Z3341,Z7198,Z3341,Z3341⟩⟩,⟨⟨Z705,Z4555,Z705,Z705⟩,⟨(R u65 Z1694 65),Z5276,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2451,Z6723,Z2451,Z2451⟩,⟨Z3577,(R Z7448 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,Z7723,(R u65 Z68 65)⟩,⟨Z971,(R Z4944 u90 90),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5402 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z6882,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),(R Z4162 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R (R (R Z5073 u84 84) u90 90) u91 91),Z1182,Z1182⟩,⟨Z2145,Z5532,Z2145,Z2145⟩,⟨(R u57 Z3033 57),Z7077,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4334 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5197 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u110 Z2323 110),Z5753,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),Z4603,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z5305,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨Z2487,Z6749,Z2487,Z2487⟩,⟨Z3651,Z7496,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4050 u84 84),(R Z7743 u28 28),(R u12 Z155 12)⟩,⟨Z1051,Z4969,Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z5430 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2855 117),Z6898,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4214,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,(R (R Z5093 u84 84) u91 91),Z1217,Z1217⟩,⟨Z2207,Z5554,Z2207,Z2207⟩,⟨Z3117,Z7122,Z3117,Z3117⟩⟩,⟨⟨Z621,Z4380,Z621,Z621⟩,⟨Z1578,(R Z5217 u91 91),Z1578,Z1578⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5789,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3449,Z7261,Z3449,Z3449⟩⟩,⟨⟨Z798,Z4655,Z798,Z798⟩,⟨(R u100 Z1799 100),(R Z5327 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2619,Z6789,Z2619,Z2619⟩,⟨Z3712,Z7579,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7586,(R u1 Z4 1)⟩,⟨(R Z806 u76 76),Z4671,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1848 100),(R Z5333 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,Z6795,Z2632,Z2632⟩⟩,⟨⟨Z194,(R Z4058 u90 90),(R Z7751 u28 28),Z194⟩,⟨(R u117 Z1062 117),Z4976,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1997 7),(R Z5436 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2864 117),Z6906,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4226,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),(R Z5104 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2220,Z5561,Z2220,Z2220⟩,⟨(R (R Z3123 u122 122) u128 128),(R Z7129 u28 28),(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z635,Z4391,Z635,Z635⟩,⟨Z1588,Z5224,Z1588,Z1588⟩,⟨Z2402,Z5800,Z2402,Z2402⟩,⟨Z3491,Z7283,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,Z7615,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4908 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1864 100),(R Z5365 u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2663 u113 113),Z6830,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z287,Z4092,Z7816,Z287⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨(R Z2055 u36 36),(R Z5471 u91 91),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2911,(R Z6982 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z440,(R Z4271 u90 90),Z440,Z440⟩,⟨(R Z1363 u28 28),(R Z5138 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,Z5617,Z2242,Z2242⟩,⟨Z3318,Z7167,Z3318,Z3318⟩⟩,⟨⟨(R Z674 u46 46),Z4451,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5259,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2435,Z5846,Z2435,Z2435⟩,⟨Z3545,(R Z7413 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7690 u28 28),(R u1 Z41 1)⟩,⟨Z935,Z4930,Z935,Z935⟩,⟨(R u117 Z1909 117),(R Z5387 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u100 Z2698 100),Z6857,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4130 u84 84) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5059 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z5506 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),Z7042,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4306 u90 90),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1487,(R Z5164 u84 84),Z1487,Z1487⟩,⟨(R u100 Z2276 100),Z5709,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3357,Z7203,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),Z4571,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨Z2461,Z6733,Z2461,Z2461⟩,⟨Z3611,Z7459,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7731,Z88⟩,⟨Z980,(R Z4951 u90 90),Z980,Z980⟩,⟨(R u110 Z1955 110),(R Z5416 u90 90),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2834,Z6887,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z338 7),(R Z4178 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R (R Z5079 u84 84) u90 90),Z1193,Z1193⟩,⟨(R (R Z2162 u46 46) u58 58),Z5540,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7084,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4343 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5203 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2334,Z5760,Z2334,Z2334⟩,⟨Z3427,Z7246,Z3427,Z3427⟩⟩,⟨⟨Z758,Z4623,Z758,Z758⟩,⟨Z1779,(R (R Z5313 u90 90) u91 91),Z1779,Z1779⟩,⟨(R Z2505 u128 128),Z6759,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3672,Z7520,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R Z7590 u28 28),(R u1 Z12 1)⟩,⟨(R Z810 u76 76),Z4703,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1852 100),(R Z5339 u90 90),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2645,Z6804,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4063 u91 91),(R Z7759 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z4981,Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R Z5454 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,Z6913,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),(R Z5108 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2225,Z5567,Z2225,Z2225⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7133 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z646,Z4403,Z646,Z646⟩,⟨(R Z1601 u91 91),Z5230,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2407,Z5815,Z2407,Z2407⟩,⟨Z3501,Z7289,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,Z7625,(R u65 Z29 65)⟩,⟨Z885,(R Z4916 u84 84),Z885,Z885⟩,⟨(R u100 Z1868 100),(R Z5371 u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2671,Z6837,Z2671,Z2671⟩⟩,⟨⟨Z294,Z4103,Z7832,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),Z5035,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2062 100),(R Z5478 u91 91),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z6993 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4278 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5147 u84 84),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2248,Z5625,Z2248,Z2248⟩,⟨Z3325,(R Z7178 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z683,Z4514,Z683,Z683⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨Z2441,Z5868,Z2441,Z2441⟩,⟨Z3551,Z7437,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R Z7696 u28 28),(R u1 Z45 1)⟩,⟨Z942,Z4936,Z942,Z942⟩,⟨Z1924,(R Z5392 u90 90),Z1924,Z1924⟩,⟨(R u114 (R u100 Z2706 100) 114),Z6866,(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4138 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5064 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5512,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z7049,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z519,(R Z4310 u90 90),Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5170 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2291 u76 76),Z5716,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4583,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5289,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R Z2476 u46 46),Z6739,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3633,Z7482,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7735 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R Z4958 u91 91),Z989,Z989⟩,⟨(R u110 Z1968 110),(R Z5421 u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2848 u53 53),(R Z6891 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4187 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1202,(R (R Z5085 u84 84) u90 90),Z1202,Z1202⟩,⟨(R Z2186 u122 122),Z5544,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3071,Z7103,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z564 12),(R Z4359 u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1560,(R Z5208 u91 91),Z1560,Z1560⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5769,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3437,(R Z7251 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z773,Z4639,Z773,Z773⟩,⟨(R Z1790 u36 36),(R (R Z5318 u90 90) u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z6769 u28 28),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3691,(R Z7527 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R Z7594 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z821 1),Z4724,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1856 100),(R Z5344 u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2649,Z6809,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4071,(R Z7763 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5459 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2885,Z6930,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z421 65),(R Z4258 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5114 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,Z5578,Z2234,Z2234⟩,⟨Z3256,Z7140,Z3256,Z3256⟩⟩,⟨⟨Z652,Z4418,Z652,Z652⟩,⟨Z1606,Z5237,Z1606,Z1606⟩,⟨Z2413,Z5821,Z2413,Z2413⟩,⟨Z3510,(R Z7297 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,Z7631,(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4921 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,(R Z5375 u90 90),Z1873,Z1873⟩,⟨(R (R Z2687 u36 36) u50 50),(R Z6842 u28 28),(R (R Z2687 u36 36) u50 50),(R (R Z2687 u36 36) u50 50)⟩⟩,⟨⟨(R u7 Z304 7),Z4116,Z7847,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5041,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2073 100),(R Z5483 u91 91),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2940 57),(R Z6997 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4283 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5152 u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2255 12),Z5633,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3335,Z7193,Z3335,Z3335⟩⟩,⟨⟨(R u110 Z693 110),Z4535,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u1 Z1675 1),Z5272,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2448,Z6719,Z2448,Z2448⟩,⟨Z3572,Z7443,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z7709,(R u65 Z65 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4941 u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1937,(R Z5398 u90 90),Z1937,Z1937⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6878,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4151 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5070 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5518,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),Z7064,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4318 u91 91),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5193 u90 90) u91 91),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5730,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3382,Z7223,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),Z4594,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 (R u100 Z1741 100) 114),Z5296,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨(R u110 Z2482 110),Z6744,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3645,Z7488,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3911 u90 90),(R Z7739 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z4964 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5426 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2852 117),Z6895,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4200,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1207,(R (R Z5089 u84 84) u91 91),Z1207,Z1207⟩,⟨Z2198,Z5550,Z2198,Z2198⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7118 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4370,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1572,(R Z5213 u91 91),Z1572,Z1572⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5780,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3445,(R Z7255 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z782,Z4644,Z782,Z782⟩,⟨(R u100 Z1794 100),(R (R Z5324 u90 90) u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6784,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3707,(R Z7568 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7603,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4904 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1860 100),(R Z5350 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2659,Z6815,Z2659,Z2659⟩⟩,⟨⟨Z269,Z4083,(R Z7768 u28 28),Z269⟩,⟨(R Z1099 u54 54),Z5014,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2038,(R Z5465 u91 91),Z2038,Z2038⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6961 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4262 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5120 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2238,Z5585,Z2238,Z2238⟩,⟨(R (R Z3260 u125 125) u128 128),Z7155,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4434,Z657,Z657⟩,⟨Z1638,Z5242,Z1638,Z1638⟩,⟨Z2427,Z5835,Z2427,Z2427⟩,⟨Z3521,(R Z7359 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R Z7648 u28 28),(R u1 Z37 1)⟩,⟨Z922,Z4926,Z922,Z922⟩,⟨(R Z1895 u53 53),(R Z5381 u90 90),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u114 Z2693 114),(R Z6846 u28 28),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4123 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5055,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,(R Z5491 u91 91),Z2080,Z2080⟩,⟨(R u57 Z2947 57),Z7025,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4294 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1461,(R Z5158 u84 84),Z1461,Z1461⟩,⟨(R u100 Z2270 100),Z5644,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3351,Z7199,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),Z4558,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5277,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2452,Z6725,Z2452,Z2452⟩,⟨Z3579,(R Z7449 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,Z7725,(R u65 Z69 65)⟩,⟨Z973,(R Z4945 u90 90),Z973,Z973⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5409 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,Z6883,Z2830,Z2830⟩⟩,⟨⟨Z334,(R Z4163 u84 84),Z334,Z334⟩,⟨Z1183,(R (R Z5074 u84 84) u90 90),Z1183,Z1183⟩,⟨Z2151,Z5533,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z7078,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4335 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5198 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u110 Z2325 110),Z5754,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3388,(R Z7238 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),Z4611,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1755 114),Z5306,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2489,Z6751,Z2489,Z2489⟩,⟨Z3661,Z7497,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4051 u84 84),(R Z7744 u28 28),(R u12 Z158 12)⟩,⟨(R u117 Z1053 117),Z4970,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),(R Z5432 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2856,Z6899,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z366 71),Z4215,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R (R Z5094 u84 84) u91 91),Z1222,Z1222⟩,⟨Z2210,Z5556,Z2210,Z2210⟩,⟨(R (R Z3118 u122 122) u128 128),Z7123,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨Z625,Z4382,Z625,Z625⟩,⟨Z1579,(R Z5219 u91 91),Z1579,Z1579⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5791,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3454,Z7267,Z3454,Z3454⟩⟩,⟨⟨Z799,Z4662,Z799,Z799⟩,⟨Z1817,(R Z5329 u90 90),Z1817,Z1817⟩,⟨Z2620,Z6790,Z2620,Z2620⟩,⟨Z3713,Z7581,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7587,(R u1 Z5 1)⟩,⟨(R Z807 u76 76),Z4698,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1849 100),(R Z5335 u90 90),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2635,(R Z6796 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4059 u90 90),(R Z7752 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),Z4977,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2007 71),(R Z5438 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2865 117),(R Z6907 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z386,Z4227,Z386,Z386⟩,⟨(R Z1230 u84 84),(R Z5105 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2221,Z5563,Z2221,Z2221⟩,⟨Z3211,(R Z7130 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z638,Z4394,Z638,Z638⟩,⟨Z1589,Z5225,Z1589,Z1589⟩,⟨Z2403,Z5801,Z2403,Z2403⟩,⟨Z3495,Z7285,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,Z7616,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4911 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1865 100),(R Z5366 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2664,Z6832,Z2664,Z2664⟩⟩,⟨⟨Z289,Z4094,Z7824,Z289⟩,⟨(R Z1123 u94 94),Z5024,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2056 u36 36),(R Z5472 u91 91),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2914,Z6987,Z2914,Z2914⟩⟩,⟨⟨Z447,(R Z4272 u90 90),Z447,Z447⟩,⟨(R Z1364 u28 28),(R Z5140 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2243,Z5618,Z2243,Z2243⟩,⟨Z3319,Z7168,Z3319,Z3319⟩⟩,⟨⟨Z679,Z4458,Z679,Z679⟩,⟨(R (R Z1655 u94 94) u128 128),Z5260,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2437,Z5850,Z2437,Z2437⟩,⟨Z3546,Z7419,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R Z7692 u28 28),(R u1 Z42 1)⟩,⟨Z938,Z4932,Z938,Z938⟩,⟨(R u117 Z1911 117),(R Z5388 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u100 Z2700 100),Z6858,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4131 u84 84) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5060 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5507 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7043 u28 28),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4307 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1490,(R Z5165 u84 84),Z1490,Z1490⟩,⟨(R u100 Z2279 100),Z5710,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4578,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1717,Z5284,Z1717,Z1717⟩,⟨Z2463,Z6735,Z2463,Z2463⟩,⟨Z3613,Z7470,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z7732,(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z4952 u91 91),Z982,Z982⟩,⟨Z1957,(R Z5417 u90 90),Z1957,Z1957⟩,⟨Z2842,Z6888,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z339 7),(R Z4179 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,(R (R Z5080 u84 84) u90 90),Z1195,Z1195⟩,⟨Z2171,Z5541,Z2171,Z2171⟩,⟨(R u121 Z3056 121),Z7096,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4350 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1553,(R Z5205 u90 90),Z1553,Z1553⟩,⟨Z2336,Z5761,Z2336,Z2336⟩,⟨Z3428,(R Z7248 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u12 Z765 12),Z4630,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1787 u36 36),(R (R Z5314 u90 90) u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2521 57),Z6760,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,Z7521,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R Z7591 u28 28),(R u1 Z13 1)⟩,⟨Z811,Z4704,Z811,Z811⟩,⟨(R u100 Z1853 100),(R Z5341 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2646,Z6805,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4066,(R Z7760 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z4982,Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z5455 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2876,Z6920,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z398 1),Z4249,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5110 u84 84),Z1235,Z1235⟩,⟨Z2226,Z5569,Z2226,Z2226⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7134 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z647,Z4409,Z647,Z647⟩,⟨(R Z1602 u91 91),Z5232,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2408,Z5816,Z2408,Z2408⟩,⟨Z3503,Z7290,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7627,(R u65 Z30 65)⟩,⟨(R Z887 u50 50),(R Z4918 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u100 Z1869 100),(R Z5372 u90 90),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2673,Z6838,Z2673,Z2673⟩⟩,⟨⟨Z295,Z4111,Z7844,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),Z5037,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u100 Z2067 100),(R Z5479 u91 91),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6994 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z458,(R Z4279 u90 90),Z458,Z458⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5148 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2249 12),Z5627,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3326,Z7189,Z3326,Z3326⟩⟩,⟨⟨(R u110 Z687 110),Z4518,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u1 Z1663 1),Z5268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,Z6713,Z2443,Z2443⟩,⟨Z3563,Z7439,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,Z7698,(R u65 Z62 65)⟩,⟨Z943,(R (R Z4937 u90 90) u91 91),Z943,Z943⟩,⟨Z1925,(R Z5394 u90 90),Z1925,Z1925⟩,⟨(R u100 Z2709 100),Z6867,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4145 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5065 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5513,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z7050,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z532,(R Z4311 u90 90),Z532,Z532⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5173 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z5720,Z2295,Z2295⟩,⟨Z3376,(R Z7217 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),Z4586,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1736 u36 36) u50 50),Z5290,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6740,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3635,Z7483,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,(R Z7736 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z992 u28 28),(R Z4959 u91 91),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1973 u118 118),(R Z5422 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2849 u53 53),Z6892,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4191 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1203,(R (R Z5086 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2189,Z5546,Z2189,Z2189⟩,⟨(R (R Z3092 u58 58) u64 64),Z7104,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4362 u91 91),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1564,(R Z5209 u91 91),Z1564,Z1564⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5771,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3439,(R Z7252 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z774,Z4640,Z774,Z774⟩,⟨Z1791,(R (R Z5319 u90 90) u91 91),Z1791,Z1791⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6780,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3692,(R Z7529 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R Z7595 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4726,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),(R Z5345 u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2656,Z6811,Z2656,Z2656⟩⟩,⟨⟨Z247,Z4078,(R Z7764 u28 28),Z247⟩,⟨(R u30 Z1084 30),Z4988,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2022 71),(R Z5462 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,Z6937,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5116 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨Z3257,Z7141,Z3257,Z3257⟩⟩,⟨⟨Z653,Z4425,Z653,Z653⟩,⟨Z1614,Z5238,Z1614,Z1614⟩,⟨Z2423,Z5829,Z2423,Z2423⟩,⟨Z3512,Z7303,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,Z7632,(R u65 Z34 65)⟩,⟨Z917,(R Z4922 u91 91),Z917,Z917⟩,⟨Z1876,(R Z5377 u90 90),Z1876,Z1876⟩,⟨(R (R Z2689 u36 36) u50 50),(R Z6843 u28 28),(R (R Z2689 u36 36) u50 50),(R (R Z2689 u36 36) u50 50)⟩⟩,⟨⟨(R u7 Z306 7),Z4118,Z7849,(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z5048,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2074 100),(R Z5485 u91 91),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2941 57),(R Z6999 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4284 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5154 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2258 12),Z5635,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3337,Z7195,Z3337,Z3337⟩⟩,⟨⟨(R u110 Z696 110),Z4546,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1689 65),Z5274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2449,Z6720,Z2449,Z2449⟩,⟨Z3574,(R Z7444 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7715,(R u65 Z66 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4942 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5400 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6879,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4154 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5071 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5519,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),Z7069,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4330 u91 91),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5194 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5736,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),Z4595,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z5297,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R u110 Z2484 110),Z6745,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3647,Z7490,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R Z3915 u91 91),(R Z7740 u28 28),Z141⟩,⟨(R Z1046 u53 53),(R Z4965 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1986 7),(R Z5428 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2853 117),Z6896,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4203,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5091 u84 84) u91 91),Z1210,Z1210⟩,⟨Z2200,Z5551,Z2200,Z2200⟩,⟨Z3106,Z7119,Z3106,Z3106⟩⟩,⟨⟨Z599,Z4371,Z599,Z599⟩,⟨Z1574,(R Z5214 u91 91),Z1574,Z1574⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5781,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3446,(R Z7256 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z787,Z4646,Z787,Z787⟩,⟨(R u100 Z1796 100),(R (R Z5325 u90 90) u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2613,Z6786,Z2613,Z2613⟩,⟨Z3708,Z7576,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z7609,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4905 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1861 100),(R Z5351 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2660 u113 113),Z6816,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z270,Z4086,Z7778,Z270⟩,⟨Z1103,Z5016,Z1103,Z1103⟩,⟨Z2044,(R Z5466 u91 91),Z2044,Z2044⟩,⟨(R (R Z2902 u54 54) u64 64),Z6966,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4263 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5122 u84 84),Z1358,Z1358⟩,⟨Z2239,Z5586,Z2239,Z2239⟩,⟨(R (R Z3261 u125 125) u128 128),Z7156,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z660 30),Z4438,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1640,Z5244,Z1640,Z1640⟩,⟨Z2428,Z5836,Z2428,Z2428⟩,⟨Z3524,(R Z7360 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7649 u28 28),(R u1 Z38 1)⟩,⟨Z924,Z4927,Z924,Z924⟩,⟨(R Z1897 u53 53),(R Z5382 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u114 Z2694 114),(R Z6847 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4126 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5056,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5492 u91 91),Z2083,Z2083⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7035,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4295 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1473 u61 61),(R Z5160 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2271,Z5645,Z2271,Z2271⟩,⟨Z3352,Z7200,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),Z4559,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5278,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2453,Z6726,Z2453,Z2453⟩,⟨Z3591,(R Z7450 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7727,(R u65 Z70 65)⟩,⟨Z974,(R Z4947 u90 90),Z974,Z974⟩,⟨Z1951,(R Z5410 u90 90),Z1951,Z1951⟩,⟨Z2831,Z6884,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z335 7),(R Z4170 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R (R Z5075 u84 84) u90 90),Z1184,Z1184⟩,⟨(R (R Z2157 u46 46) u58 58),Z5534,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3045 121),Z7079,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4338 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5199 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u110 Z2326 110),Z5756,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3390,Z7239,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),Z4614,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1757 114),Z5310,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u110 Z2493 110),Z6753,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3663,Z7499,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4052 u84 84),(R Z7746 u28 28),(R Z164 u36 36)⟩,⟨Z1054,Z4971,Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R Z5433 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2859,Z6900,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z367 71),Z4218,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1223,(R (R Z5095 u84 84) u91 91),Z1223,Z1223⟩,⟨Z2212,Z5557,Z2212,Z2212⟩,⟨(R (R Z3119 u122 122) u128 128),Z7124,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z628,Z4383,Z628,Z628⟩,⟨Z1581,(R Z5220 u91 91),Z1581,Z1581⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5793,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3469,Z7273,Z3469,Z3469⟩⟩,⟨⟨Z800,Z4666,Z800,Z800⟩,⟨(R u100 Z1845 100),(R Z5330 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2623,Z6791,Z2623,Z2623⟩,⟨Z3715,Z7583,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R Z7588 u28 28),(R u1 Z6 1)⟩,⟨Z808,Z4699,Z808,Z808⟩,⟨(R u100 Z1850 100),(R Z5337 u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2638,Z6801,Z2638,Z2638⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4060 u90 90),(R Z7753 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),Z4978,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2010 71),(R Z5440 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2866 117),Z6909,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨(R Z1231 u84 84),(R Z5106 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2222,Z5564,Z2222,Z2222⟩,⟨Z3231,(R Z7131 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z641,Z4396,Z641,Z641⟩,⟨Z1595,Z5226,Z1595,Z1595⟩,⟨Z2404,Z5808,Z2404,Z2404⟩,⟨Z3498,Z7287,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7621,(R u65 Z27 65)⟩,⟨(R Z859 u113 113),(R Z4912 u84 84),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u100 Z1866 100),(R Z5368 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2665 u113 113),Z6835,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z292,Z4095,Z7830,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),Z5026,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u100 Z2057 100),(R Z5474 u91 91),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2923,Z6990,Z2923,Z2923⟩⟩,⟨⟨(R u12 Z452 12),(R Z4274 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1365 u28 28),(R Z5141 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,Z5622,Z2245,Z2245⟩,⟨Z3321,Z7170,Z3321,Z3321⟩⟩,⟨⟨Z680,Z4462,Z680,Z680⟩,⟨(R (R Z1656 u94 94) u128 128),Z5263,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2439,Z5851,Z2439,Z2439⟩,⟨Z3547,Z7420,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R Z7693 u28 28),(R u1 Z43 1)⟩,⟨Z940,Z4934,Z940,Z940⟩,⟨(R u117 Z1914 117),(R Z5389 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u114 Z2703 114),Z6860,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4133 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5062 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z5510,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z500 12),(R Z4308 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5167 u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u100 Z2282 100),Z5712,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3372,(R Z7205 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z4579,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1730,Z5285,Z1730,Z1730⟩,⟨Z2472,Z6737,Z2472,Z2472⟩,⟨Z3620,Z7471,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7733 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,(R Z4953 u91 91),Z983,Z983⟩,⟨Z1963,(R Z5418 u91 91),Z1963,Z1963⟩,⟨Z2843,Z6889,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),(R Z4182 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R (R Z5081 u84 84) u90 90),Z1197,Z1197⟩,⟨(R u110 Z2175 110),Z5542,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 Z3058 121),(R Z7097 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4351 u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1554,(R Z5206 u90 90),Z1554,Z1554⟩,⟨Z2339,Z5763,Z2339,Z2339⟩,⟨Z3430,(R Z7249 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u12 Z770 12),Z4631,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1788 u36 36),(R (R Z5316 u90 90) u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2522 57),Z6761,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3689,(R Z7522 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R Z7592 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1854 100),(R Z5342 u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2647,Z6807,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4067,(R Z7761 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1078 30),Z4983,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2018 71),(R Z5456 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6926,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4254 u90 90) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z5112 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z5570,Z2230,Z2230⟩,⟨Z3254,(R Z7135 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z649,Z4411,Z649,Z649⟩,⟨(R Z1604 u91 91),Z5233,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2409,Z5818,Z2409,Z2409⟩,⟨Z3505,Z7291,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7628,(R u65 Z31 65)⟩,⟨(R u114 Z897 114),(R Z4919 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u100 Z1870 100),(R Z5373 u90 90),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2675,(R Z6839 u28 28),Z2675,Z2675⟩⟩,⟨⟨Z296,Z4114,Z7845,Z296⟩,⟨Z1129,Z5039,Z1129,Z1129⟩,⟨(R u100 Z2068 100),(R Z5480 u91 91),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z2929 u128 128),(R Z6995 u28 28),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z459,(R Z4280 u90 90),Z459,Z459⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5149 u84 84),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u12 Z2252 12),Z5629,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3328,Z7191,Z3328,Z3328⟩⟩,⟨⟨Z689,Z4523,Z689,Z689⟩,⟨(R u1 Z1666 1),Z5269,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2444,Z6717,Z2444,Z2444⟩,⟨Z3564,Z7440,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7700,(R u65 Z63 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4938 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1928,(R Z5395 u90 90),Z1928,Z1928⟩,⟨(R u117 Z2761 117),Z6869,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4146 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5066 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z5514,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z7051,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4314 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1499 u125 125),(R Z5176 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z5722,Z2310,Z2310⟩,⟨Z3378,Z7220,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),Z4590,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1738 u36 36) u50 50),Z5291,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6741,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3642,Z7484,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R Z7737 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z994 u28 28),(R Z4961 u91 91),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1977,(R Z5423 u91 91),Z1977,Z1977⟩,⟨Z2850,Z6893,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z344 7),(R Z4192 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1205,(R (R Z5087 u84 84) u90 90),Z1205,Z1205⟩,⟨Z2194,Z5548,Z2194,Z2194⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7105,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4366 u91 91),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1566,(R Z5211 u91 91),Z1566,Z1566⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5772,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3441,(R Z7253 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z776 12),Z4642,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u100 Z1792 100),(R (R Z5320 u90 90) u91 91),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6782,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3694,Z7559,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,(R Z7596 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z4727,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1858 100),(R Z5347 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2657,Z6813,Z2657,Z2657⟩⟩,⟨⟨Z267,Z4079,(R Z7766 u28 28),Z267⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5463 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,Z6942,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z424 65),(R Z4260 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5118 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z5580,Z2236,Z2236⟩,⟨(R (R Z3258 u125 125) u128 128),Z7143,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4426,Z654,Z654⟩,⟨(R u30 Z1620 30),Z5239,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2425,Z5830,Z2425,Z2425⟩,⟨Z3517,(R Z7322 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7644 u28 28),Z35⟩,⟨Z919,Z4923,Z919,Z919⟩,⟨Z1893,(R Z5379 u90 90),Z1893,Z1893⟩,⟨(R (R Z2690 u36 36) u50 50),(R Z6844 u28 28),(R (R Z2690 u36 36) u50 50),(R (R Z2690 u36 36) u50 50)⟩⟩,⟨⟨(R u7 Z314 7),Z4119,Z7851,(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2075 100),(R Z5486 u91 91),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2945 57),Z7019,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4286 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1447,(R Z5155 u84 84),Z1447,Z1447⟩,⟨(R u12 Z2261 12),Z5636,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3339,Z7197,Z3339,Z3339⟩⟩,⟨⟨(R Z699 u94 94),Z4554,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z5275,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2450,(R Z6721 u28 28),Z2450,Z2450⟩,⟨Z3575,(R Z7446 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7716,(R u65 Z67 65)⟩,⟨(R Z969 u91 91),(R Z4943 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5401 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z6881,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4158 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5072 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨(R u57 Z3032 57),(R Z7072 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4331 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5195 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5750,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3385,Z7225,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),Z4602,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z5304,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨Z2485,Z6746,Z2485,Z2485⟩,⟨Z3649,(R Z7491 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z153,Z3939,(R Z7742 u28 28),Z153⟩,⟨(R Z1049 u53 53),Z4966,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),(R Z5429 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2854 117),Z6897,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4211,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,(R (R Z5092 u84 84) u91 91),Z1212,Z1212⟩,⟨Z2204,Z5552,Z2204,Z2204⟩,⟨Z3107,Z7121,Z3107,Z3107⟩⟩,⟨⟨Z620,Z4379,Z620,Z620⟩,⟨Z1577,(R Z5215 u91 91),Z1577,Z1577⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5786,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3447,Z7258,Z3447,Z3447⟩⟩,⟨⟨Z794,Z4654,Z794,Z794⟩,⟨(R u100 Z1797 100),(R (R Z5326 u90 90) u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2617,Z6788,Z2617,Z2617⟩,⟨Z3710,(R Z7578 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,Z7610,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4906 u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1862 100),(R Z5363 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2661 u113 113),Z6818,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z271,Z4087,Z7792,Z271⟩,⟨Z1105,Z5018,Z1105,Z1105⟩,⟨(R Z2052 u36 36),(R Z5468 u91 91),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6968,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4269 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R Z5124 u84 84),Z1361,Z1361⟩,⟨Z2240,Z5599,Z2240,Z2240⟩,⟨(R Z3263 u125 125),Z7158,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z663,Z4442,Z663,Z663⟩,⟨Z1649,Z5245,Z1649,Z1649⟩,⟨Z2429,Z5844,Z2429,Z2429⟩,⟨Z3525,(R Z7401 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R Z7650 u28 28),(R u1 Z39 1)⟩,⟨Z926,Z4928,Z926,Z926⟩,⟨(R u117 Z1903 117),(R Z5383 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u114 (R u100 Z2695 100) 114),Z6852,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4127 u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z5493 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z7038,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4303 u90 90),Z493,Z493⟩,⟨Z1484,(R Z5162 u84 84),Z1484,Z1484⟩,⟨(R u100 Z2273 100),Z5646,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3353,Z7201,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),Z4562,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5280,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6729,Z2454,Z2454⟩,⟨Z3609,(R Z7451 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7728,(R u65 Z71 65)⟩,⟨Z976,(R Z4949 u90 90),Z976,Z976⟩,⟨(R u110 Z1952 110),(R Z5411 u90 90),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2832,Z6885,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z336 7),(R Z4172 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1189,(R (R Z5077 u84 84) u90 90),Z1189,Z1189⟩,⟨(R (R Z2159 u46 46) u58 58),Z5535,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7080,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4339 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5200 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u110 Z2330 110),Z5758,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3424,Z7241,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),Z4615,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1758 114),Z5311,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u110 Z2495 110),(R Z6754 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3665,(R Z7512 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4054,(R Z7747 u28 28),(R u100 Z180 100)⟩,⟨(R u117 Z1056 117),Z4972,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),(R Z5434 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2862 117),Z6903,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4222,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1224,(R (R Z5097 u84 84) u91 91),Z1224,Z1224⟩,⟨Z2213,Z5558,Z2213,Z2213⟩,⟨(R (R Z3120 u122 122) u128 128),Z7126,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z631,Z4386,Z631,Z631⟩,⟨Z1582,(R Z5221 u91 91),Z1582,Z1582⟩,⟨(R u110 Z2396 110),Z5797,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3472,Z7274,Z3472,Z3472⟩⟩,⟨⟨Z804,Z4667,Z804,Z804⟩,⟨(R u100 Z1846 100),(R Z5331 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2629,Z6793,Z2629,Z2629⟩,⟨Z3716,Z7584,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39257 ok39257)
