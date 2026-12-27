import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s13166 : Store4 := (node (node (node (node (node (lf 155653) (lf 55531042086981) (lf 3162391) (lf 131949851967552)) (node (lf 7748434236364146507923) (lf 1531272257522516036) (lf 3482023) (lf 1130514567077117972)) (node (lf 1351717) (lf 57731139264581) (lf 8456699944) (lf 138002266177610)) (node (lf 1482805) (lf 2056419) (lf 1080963974181027894) (lf 1482805))) (node (node (lf 1409392645) (lf 98531217821735768159698950) (lf 3178801) (lf 981902374967394390)) (node (lf 10256777031044682629126) (lf 1108007568553951382) (lf 774704905868115996) (lf 1130511268944838682)) (node (lf 10847144904496058220550) (lf 135255501365474) (lf 819754096684089396) (lf 76971719835660)) (node (lf 101167352135830) (lf 8523800631) (lf 963872583295090746) (lf 101167352135830))) (node (node (lf 13422895236) (lf 128657491845314) (lf 3293511) (lf 1035953267077333092)) (node (lf 50031738724379) (lf 15101305037) (lf 1080949680932519964) (lf 138001057775654)) (node (lf 89464347826477860678565896) (lf 199018786078794) (lf 7822257256844736544822) (lf 909828284765159480)) (node (lf 66524816023593) (lf 2007277) (lf 13422805056) (lf 66524816023593))) (node (node (lf 647199) (lf 7449862223) (lf 3473755) (lf 1130491476527284232)) (node (lf 8117414155484147122316) (lf 123709958095008) (lf 116553870213160) (lf 138001057972280)) (node (lf 62126769446957) (lf 1974385) (lf 100063611715638) (lf 62126769446957)) (node (lf 69823216705567) (lf 794689) (lf 117655797940288) (lf 69823216705567)))) (node (node (node (lf 286739) (lf 125907840344261) (lf 3440925) (lf 125357748322404)) (node (lf 12147925139) (lf 1098999269653364932) (lf 3506547) (lf 137998776008726)) (node (lf 125905692565667) (lf 13134550210374361710628) (lf 918828887084367916) (lf 6051162634893771505672)) (node (lf 1387139475112755220) (lf 1859763) (lf 963872580610555962) (lf 1387139475112755220))) (node (node (lf 10000375941) (lf 15570903176) (lf 3424565) (lf 8855446081551400173658)) (node (lf 117659959222418) (lf 52232909840411) (lf 1026906483658850332) (lf 1130525562596212762)) (node (lf 31339370061863) (lf 57731273498665) (lf 1080962874132135988) (lf 76971720032268)) (node (lf 135252279746710) (lf 16577781975) (lf 1026922978078392378) (lf 135252279746710))) (node (node (lf 42334217805837) (lf 1495239061920055308) (lf 3178833) (lf 1053968764695822438)) (node (lf 119859250954395) (lf 14832738461) (lf 98960341893160) (lf 16844980262)) (node (lf 1925283) (lf 15906726117) (lf 8486340043499488362550) (lf 1925283)) (node (lf 1414164371814629402) (lf 1126034063100707004) (lf 112158239719488) (lf 1414164371814629402))) (node (node (lf 2214731785) (lf 5839167571) (lf 3375461) (lf 137997836599304)) (node (lf 4228112411) (lf 6913040483) (lf 8456241192) (lf 16844980286)) (node (lf 11216124835161333661712) (lf 16175169768) (lf 918834387998048310) (lf 11216124835161333661712)) (node (lf 35738356162593) (lf 3383707) (lf 1053965465221333056) (lf 35738356162593)))) (node (node (node (lf 1335443) (lf 8412670172896167502018) (lf 3277089) (lf 1035940072535146572)) (node (lf 14295474325) (lf 1098999269653250196) (lf 3449251) (lf 1130514567211335702)) (node (lf 125905692565637) (lf 9003074085041039229092) (lf 94566456229932) (lf 828737101985349640)) (node (lf 9002857885867424759956) (lf 2007253) (lf 1053944574500143162) (lf 9002857885867424759956))) (node (node (lf 13221798021) (lf 58829979623499) (lf 3408183) (lf 1035947769116541018)) (node (lf 12416376969) (lf 122610379350171) (lf 963856090218020892) (lf 137999447212064)) (node (lf 57728185999399) (lf 66527500738601) (lf 1008905280631341108) (lf 8560118002699601379364)) (node (lf 31339772813353) (lf 8120901689) (lf 1035930177333149754) (lf 31339772813353))) (node (node (lf 95118293049477) (lf 1062970472097415308) (lf 3424597) (lf 1080992561483350122)) (node (lf 15944730714125) (lf 123160269373654) (lf 100059853537320) (lf 16844832816)) (node (lf 164929965760548) (lf 16175177933) (lf 918834384642506806) (lf 164929965760548)) (node (lf 12685107373) (lf 1040505) (lf 1026937269984591936) (lf 12685107373))) (node (node (lf 5436088337) (lf 14698586323) (lf 3506533) (lf 137997836992520)) (node (lf 1318945) (lf 15772459235) (lf 117655797940264) (lf 138001863524420)) (node (lf 3959857203) (lf 811059) (lf 981884782378696758) (lf 3959857203)) (node (lf 1597507) (lf 3293449) (lf 125352782102592) (lf 1597507)))) (node (node (node (lf 872488965) (lf 8412670172896167501956) (lf 3522857) (lf 981901275053113428)) (node (lf 117108525670533) (lf 122060220809366) (lf 3416479) (lf 137999044362266)) (node (lf 1026919682161262724) (lf 108203214782563847118798886) (lf 1080958476622889004) (lf 6789140486433576091660)) (node (lf 34638441930775) (lf 8121147479) (lf 918836586618650682) (lf 34638441930775))) (node (node (lf 9740061023700435124228) (lf 119860459299010) (lf 3506491) (lf 1080983765390327898)) (node (lf 12416458889) (lf 9224362949183415074970) (lf 1035913684658733084) (lf 137999447605280)) (node (lf 57728186064937) (lf 132506789388489) (lf 1053941277307781172) (lf 127550328537126)) (node (lf 66524279136297) (lf 2056379) (lf 1080966173204283450) (lf 66524279136297))) (node (node (lf 112161729912964) (lf 6375989323) (lf 3227993) (lf 1130480481410842632)) (node (lf 88521223397525) (lf 1843297) (lf 100063611633704) (lf 138003608223792)) (node (lf 15906218149) (lf 62129856929895) (lf 1026920777310011446) (lf 15906218149)) (node (lf 35738356244535) (lf 991345) (lf 116556688949312) (lf 35738356244535))) (node (node (lf 1812127763) (lf 14698569923) (lf 3441003) (lf 137998105034764)) (node (lf 15100813469) (lf 15504007363) (lf 126452293746728) (lf 16845226054)) (node (lf 12148170915) (lf 2056439) (lf 1035927977907241014) (lf 12148170915)) (node (lf 15235326147) (lf 3211535) (lf 1080992560946430016) (lf 15235326147))))) (node (node (node (node (lf 286725) (lf 117111478853827) (lf 3227927) (lf 8456699968)) (node (lf 1220629) (lf 1531272257522515988) (lf 3359091) (lf 1130491477466808342)) (node (lf 55528357437477) (lf 57731139018789) (lf 810742495222071340) (lf 138003608223824)) (node (lf 1387139475112869924) (lf 2056403) (lf 1080963974583681078) (lf 1387139475112869924))) (node (node (lf 9463472261) (lf 128106595131529) (lf 3309873) (lf 1026938370838528086)) (node (lf 84023517546408279781031942) (lf 66526426882133) (lf 810733699129049116) (lf 137999044624410)) (node (lf 10847144912192706764806) (lf 16510673122) (lf 837768491032854580) (lf 828739301411323916)) (node (lf 135252279746738) (lf 7986798679) (lf 981886981401952314) (lf 135252279746738))) (node (node (lf 221195) (lf 1679437) (lf 3457357) (lf 1053967665184194660)) (node (lf 50031738740763) (lf 15101304989) (lf 85770363666460) (lf 16844832806)) (node (lf 12550774947) (lf 15772442827) (lf 7896044233139708969014) (lf 12550774947)) (node (lf 12416639157) (lf 1941725) (lf 954875276826345536) (lf 12416639157))) (node (node (lf 9961593097067841011718) (lf 12396644407632502292496) (lf 3490139) (lf 1130493675550572552)) (node (lf 8117414157133615890572) (lf 123709958095008) (lf 117653516058664) (lf 138001058218040)) (node (lf 62126769446953) (lf 62129856716849) (lf 100064014368822) (lf 62126769446953)) (node (lf 35738356228145) (lf 3187075) (lf 117656200593472) (lf 35738356228145)))) (node (node (node (lf 1204357) (lf 125908377215173) (lf 3473693) (lf 13422805112)) (node (lf 14295408787) (lf 1098999269653364884) (lf 3252619) (lf 1130504671606538262)) (node (lf 125906229436579) (lf 1603336999258325028) (lf 954857684640202796) (lf 74770012225544)) (node (lf 103916265447573) (lf 1728691) (lf 981886979388473402) (lf 103916265447573))) (node (node (lf 13221601413) (lf 127556839309448) (lf 3473717) (lf 1026940569861783642)) (node (lf 10805764245) (lf 1558297154224275530) (lf 85769960554524) (lf 137999044952090)) (node (lf 26940786663433) (lf 62129454243881) (lf 98964100087860) (lf 81369766543380)) (node (lf 135252212596886) (lf 16577781943) (lf 8634112156672061128762) (lf 135252212596886))) (node (node (lf 80999653353768227677749252) (lf 121509793800333) (lf 3244369) (lf 1080990362460094566)) (node (lf 981886983818403986) (lf 1826911) (lf 918833285130780712) (lf 138003608223782)) (node (lf 15772115107) (lf 15906726093) (lf 8633913996089433210934) (lf 15772115107)) (node (lf 172627285393434) (lf 8523735135) (lf 112158642372672) (lf 172627285393434))) (node (node (lf 3288473609) (lf 6107603027) (lf 3391845) (lf 1130514566271811592)) (node (lf 6375596059) (lf 7181475939) (lf 112158239719464) (lf 16845045822)) (node (lf 11216124835161333628944) (lf 974931) (lf 954863185017077814) (lf 11216124835161333628944)) (node (lf 4362592305) (lf 3178761) (lf 123153356161088) (lf 4362592305)))) (node (node (node (lf 1597587) (lf 7822338331541218279556) (lf 3162407) (lf 1053954471044661324)) (node (lf 12147925125) (lf 1761367) (lf 3539321) (lf 1130525562327777302)) (node (lf 125906229436549) (lf 9003074083391570215076) (lf 918828890037256236) (lf 1044909887320358920)) (node (lf 9002839869819446395028) (lf 2007221) (lf 1080966172667019322) (lf 9002839869819446395028))) (node (node (lf 73735) (lf 58829979639883) (lf 3359035) (lf 1035947769519194202)) (node (lf 10805747849) (lf 122610245066955) (lf 981870488727535644) (lf 1130514567882424352)) (node (lf 57727112241161) (lf 66528037642281) (lf 1008905281033994292) (lf 882795691482005540)) (node (lf 66524279136309) (lf 13872496543862660726840) (lf 8855491099955487916090) (lf 66524279136309))) (node (node (lf 112711552966797) (lf 5436465227) (lf 3473749) (lf 1080992561886003306)) (node (lf 1279039888305635348) (lf 15034212570) (lf 918834384642424872) (lf 16844898352)) (node (lf 164929764360204) (lf 16175177901) (lf 954863182198341686) (lf 164929764360204)) (node (lf 12685058221) (lf 1040497) (lf 1053958868151468096) (lf 12685058221))) (node (node (lf 5436219409) (lf 14295916739) (lf 3539301) (lf 1130485979237498892)) (node (lf 10625612834976808796176) (lf 15369789635) (lf 119854821228584) (lf 138002265882694)) (node (lf 3959873587) (lf 679987) (lf 981884782781349942) (lf 3959873587)) (node (lf 5033746499) (lf 3178765) (lf 1080990361923141696) (lf 5033746499)))) (node (node (node (lf 1409359877) (lf 12027664488512300269574) (lf 3440941) (lf 1053958869091172436)) (node (lf 117110136348821) (lf 1108007568553951382) (lf 3383707) (lf 137999044444186)) (node (lf 1026919682631049348) (lf 108203214755541699262988326) (lf 94566456688684) (lf 738667308863750156)) (node (lf 31339772698647) (lf 8121147447) (lf 918836587021303866) (lf 31339772698647))) (node (node (lf 1188959098322862084) (lf 128656552321218) (lf 3547567) (lf 1080983765792981082)) (node (lf 101165808402580) (lf 15101305051) (lf 1053928082765594652) (lf 137999715450916)) (node (lf 57727649128457) (lf 131957033582820) (lf 98964503199796) (lf 1044936275599491110)) (node (lf 35737953542185) (lf 2056429) (lf 1080966173606936634) (lf 35737953542185))) (node (node (lf 112161730035853) (lf 7449731147) (lf 3359067) (lf 1130484879457419272)) (node (lf 88521223397517) (lf 53332689952801) (lf 100064014286888) (lf 16845226032)) (node (lf 1062952877763625100) (lf 69826572574827) (lf 1035927976698970166) (lf 1062952877763625100)) (node (lf 69823350956091) (lf 991329) (lf 981902372551442496) (lf 69823350956091))) (node (node (lf 10403094675) (lf 14698569875) (lf 3457387) (lf 137998105427980)) (node (lf 1335331) (lf 15772442819) (lf 128650914381864) (lf 138002265931850)) (node (lf 12148170899) (lf 2023651) (lf 1035927978309894198) (lf 12148170899)) (node (lf 14161633475) (lf 3244303) (lf 128650914381888) (lf 14161633475))))) (node (node (node (node (lf 548869) (lf 125907571876035) (lf 3293463) (lf 112163608789068)) (node (lf 46731190509573) (lf 1531270608053633044) (lf 3391859) (lf 1130493676490096662)) (node (lf 55528894308389) (lf 1603338648727339076) (lf 819749698234925100) (lf 16845226064)) (node (lf 1387139475112869908) (lf 2056371) (lf 100064014827574) (lf 1387139475112869908))) (node (node (lf 11074084997) (lf 15570903236) (lf 3375413) (lf 1035945570093285462)) (node (lf 14429642899) (lf 1549304248956297302) (lf 819740902141902876) (lf 1130514567479771162)) (node (lf 26940786663461) (lf 1908841) (lf 918833285130879028) (lf 7453313345080875483148)) (node (lf 1107986675685277846) (lf 7986798647) (lf 981886981804605498) (lf 1107986675685277846))) (node (node (lf 614411) (lf 44535388921869) (lf 3490125) (lf 1080989263351119972)) (node (lf 102265051635858) (lf 14832804045) (lf 94566053412904) (lf 16844898342)) (node (lf 15772000419) (lf 1126029664987136202) (lf 8043618185729653817398) (lf 15772000419)) (node (lf 12416630964) (lf 1941693) (lf 963882476215304256) (lf 12416630964))) (node (node (lf 1140957193) (lf 12396716473473078771728) (lf 3318163) (lf 137997836402696)) (node (lf 2214846487) (lf 15101313184) (lf 128649974513704) (lf 16844898366)) (node (lf 11215908654132547092496) (lf 16175169768) (lf 109963377573942) (lf 11215908654132547092496)) (node (lf 35738356228129) (lf 3252619) (lf 119854821228608) (lf 35738356228129)))) (node (node (node (lf 1335429) (lf 117111478853765) (lf 3490077) (lf 981896877006602316)) (node (lf 117110136283283) (lf 1098995421161226388) (lf 3375481) (lf 137998776123414)) (node (lf 99517413499013) (lf 1603338648727093284) (lf 1026915279751872556) (lf 828737101985267720)) (node (lf 101716973625493) (lf 9224480056518695862450) (lf 1026922976333267002) (lf 101716973625493))) (node (node (lf 11074183301) (lf 1663051) (lf 3506485) (lf 8634112174264247173210)) (node (lf 10805764233) (lf 1558297154224275482) (lf 85770363207708) (lf 137999447015456)) (node (lf 57727649128487) (lf 66527500754985) (lf 98964502741044) (lf 84668301426714)) (node (lf 1515577) (lf 16577650871) (lf 8855473085556978401338) (lf 1515577))) (node (node (lf 81000833945388945089052676) (lf 1062970472097464516) (lf 3375445) (lf 1080990362862747750)) (node (lf 119859250946194) (lf 69825364451415) (lf 98964099989544) (lf 16845226022)) (node (lf 128655344107682) (lf 15906726061) (lf 8855274924974350483510) (lf 128655344107682)) (node (lf 1126003273486450842) (lf 8523735103) (lf 963886874261880896) (lf 1126003273486450842))) (node (node (lf 5435957257) (lf 6107619411) (lf 3424613) (lf 137997836746760)) (node (lf 4228112407) (lf 7181492323) (lf 112158642372648) (lf 138003608223806)) (node (lf 1466419) (lf 974899) (lf 963870383869182006) (lf 1466419)) (node (lf 35737953509409) (lf 3211529) (lf 123153758814272) (lf 35737953509409)))) (node (node (node (lf 1597603) (lf 8412634141899923931268) (lf 3227943) (lf 112158642733132)) (node (lf 14295408773) (lf 52232775721031) (lf 3187075) (lf 137998776516630)) (node (lf 1026919682631049378) (lf 9003074085041038983332) (lf 981879284820557868) (lf 8560117987306438590472)) (node (lf 9002857884217955877012) (lf 8523817079) (lf 102262634971194) (lf 9002857884217955877012))) (node (node (lf 188423) (lf 129207314784459) (lf 3391803) (lf 8855491117547673960538)) (node (lf 12416458901) (lf 9224371956933029675210) (lf 1026906485001322524) (lf 137999447359520)) (node (lf 26940786647049) (lf 132506789404901) (lf 1026919679140855860) (lf 101158828245030)) (node (lf 35737953558569) (lf 2056427) (lf 1053944575440011322) (lf 35737953558569))) (node (node (lf 94568470126724) (lf 5436465223) (lf 3490133) (lf 128651317149802)) (node (lf 1279039888305635340) (lf 15034212566) (lf 963870381587218472) (lf 138002265882672)) (node (lf 1351106279510409228) (lf 15906676909) (lf 963870381587300406) (lf 1351106279510409228)) (node (lf 12685058205) (lf 1040481) (lf 1080980466318344256) (lf 12685058205))) (node (node (lf 1204243) (lf 14295916691) (lf 3359079) (lf 137998104838156)) (node (lf 10625756950164884652048) (lf 15369789603) (lf 125352379449384) (lf 16844980294)) (node (lf 12282405043) (lf 1666396739890462770) (lf 1026920778652483638) (lf 12282405043)) (node (lf 13624713411) (lf 3195149) (lf 126451891093568) (lf 13624713411)))) (node (node (node (lf 2483101701) (lf 12027736546106338197510) (lf 3457325) (lf 116556689244244)) (node (lf 117110136283269) (lf 135254360342678) (lf 1035945568885194763) (lf 1130504671874973722)) (node (lf 56628540153895) (lf 135255501365474) (lf 819754092523339828) (lf 8560027917512914272268)) (node (lf 34638307581975) (lf 8523800679) (lf 954865384040333370) (lf 34638307581975))) (node (node (lf 9740061023700435124228) (lf 128657491853515) (lf 3162439) (lf 119855224127578)) (node (lf 101165137297544) (lf 14832853205) (lf 1053928083168247836) (lf 137999715713060)) (node (lf 57728185999369) (lf 131957033582792) (lf 837769590544482358) (lf 1044936275599491120)) (node (lf 66524816023605) (lf 2056413) (lf 102263038083130) (lf 66524816023605))) (node (node (lf 918828892453707908) (lf 6375989319) (lf 3391835) (lf 1130485978969063432)) (node (lf 86322065875085) (lf 53332287299617) (lf 102262634922024) (lf 138001057824824)) (node (lf 35737416605737) (lf 69826572574823) (lf 1053942375476887606) (lf 35737416605737)) (node (lf 69823350956087) (lf 991297) (lf 1026938369496236096) (lf 69823350956087))) (node (node (lf 10403111059) (lf 8043744303020015894674) (lf 3506539) (lf 137998641709076)) (node (lf 2617548835) (lf 15772442787) (lf 131949449314344) (lf 138002265997386)) (node (lf 12550856883) (lf 2023635) (lf 1053942376416755766) (lf 12550856883)) (node (lf 15235375299) (lf 3260687) (lf 128651317035072) (lf 15235375299))))) (node (node (node (node (lf 286731) (lf 117111747322053) (lf 3375389) (lf 116561655300180)) (node (lf 46732801187861) (lf 121510330671253) (lf 3424627) (lf 137998775926806)) (node (lf 55528894341157) (lf 1603338648727339044) (lf 837764096744439852) (lf 138003608354910)) (node (lf 1387137825643986964) (lf 1859795) (lf 954865381221597242) (lf 1387137825643986964))) (node (node (lf 13221568645) (lf 13490487432) (lf 3391797) (lf 117656200872022)) (node (lf 14429905047) (lf 1794139) (lf 837755300651417628) (lf 137999044706330)) (node (lf 22542605918217) (lf 66527500755045) (lf 1026919677798383668) (lf 882782497342472204)) (node (lf 1107986675685277846) (lf 7986667575) (lf 1026922977675739194) (lf 1107986675685277846))) (node (node (lf 1155085) (lf 1495237412451287052) (lf 3539277) (lf 125352782266468)) (node (lf 119857237680274) (lf 14832803997) (lf 819754091852234792) (lf 138002265882662)) (node (lf 15772115117) (lf 16175177963) (lf 8412553067204515938358) (lf 15772115117)) (node (lf 172627486793778) (lf 1810621) (lf 1026932871938015296) (lf 172627486793778))) (node (node (lf 3288473613) (lf 1728595) (lf 3514795) (lf 137997836484616)) (node (lf 4228128799) (lf 15101296800) (lf 8053588008) (lf 138002265882686)) (node (lf 11216124826914660876304) (lf 1974508) (lf 918834387595395126) (lf 11216124826914660876304)) (node (lf 4362592313) (lf 3318163) (lf 119855223881792) (lf 4362592313)))) (node (node (node (lf 1597573) (lf 125907571875973) (lf 3178785) (lf 1026932873280389196)) (node (lf 12147990677) (lf 9003002017000365523092) (lf 3408249) (lf 137998776188950)) (node (lf 125906229502117) (lf 9003074085041039229124) (lf 94566053576748) (lf 1044909887320277000)) (node (lf 9002857885867424759972) (lf 2007269) (lf 1035930175722225722) (lf 9002857885867424759972))) (node (node (lf 13221666949) (lf 50033081294923) (lf 3522869) (lf 8855473103149164445786)) (node (lf 12416458903) (lf 1558295504352788506) (lf 918820093944234012) (lf 137999447097376)) (node (lf 31338833174537) (lf 66528037642341) (lf 918833288083767348) (lf 84669777821722)) (node (lf 35737953558581) (lf 135805122822326) (lf 1035930176930496570) (lf 35737953558581))) (node (node (lf 81000834017446539126980612) (lf 1062970472097464460) (lf 3391829) (lf 126452293894246)) (node (lf 1286173) (lf 123710025195735) (lf 98964502642728) (lf 138001057775664)) (node (lf 1417261) (lf 16175177957) (lf 837769594302578742) (lf 1417261)) (node (lf 12685107381) (lf 69826438225983) (lf 981901273039798336) (lf 12685107381))) (node (node (lf 3288604689) (lf 14430150867) (lf 3457381) (lf 1130525561388253192)) (node (lf 6375858207) (lf 15504023779) (lf 116556688949288) (lf 16845226046)) (node (lf 3691421747) (lf 811091) (lf 963870384271835190) (lf 3691421747)) (node (lf 4362477601) (lf 3227913) (lf 125352379449408) (lf 4362477601)))) (node (node (node (lf 106663500726404) (lf 8412670172895966150788) (lf 3309863) (lf 963886876543598676)) (node (lf 14295670933) (lf 52232641372183) (lf 3219847) (lf 1130491477735243802)) (node (lf 1026915284114751620) (lf 61029808136231) (lf 1035922480349102124) (lf 738667307924226060)) (node (lf 34638441930791) (lf 8121147495) (lf 102263037624378) (lf 34638441930791))) (node (node (lf 319495) (lf 1053962173263995074) (lf 3440955) (lf 1053962167626055770)) (node (lf 12416360585) (lf 9224371956933029675162) (lf 1035913684256079900) (lf 1130525562998865952)) (node (lf 31339370061833) (lf 132506789404873) (lf 1053941276905127988) (lf 111055640854566)) (node (lf 66524816023607) (lf 2056411) (lf 1053944575842664506) (lf 66524816023607))) (node (node (lf 112160656171140) (lf 7449747535) (lf 3539285) (lf 131949852033136)) (node (lf 1279039888305586188) (lf 14967062742) (lf 981884780365135912) (lf 16844980272)) (node (lf 11611185293) (lf 15906480301) (lf 981884780365217846) (lf 11611185293)) (node (lf 12684992669) (lf 1040449) (lf 116556286296128) (lf 12684992669))) (node (node (lf 1543675923) (lf 14698602707) (lf 3408231) (lf 137998104920076)) (node (lf 10625756967207516225552) (lf 15772475619) (lf 125352782102568) (lf 138003608223814)) (node (lf 12550840499) (lf 2023669) (lf 1026920779055136822) (lf 12550840499)) (node (lf 14161584323) (lf 3162383) (lf 126452293746752) (lf 14161584323)))) (node (node (node (lf 4630585349) (lf 12027736550504854511622) (lf 3522861) (lf 981902374564741206)) (node (lf 10256632915856606773254) (lf 135254830145686) (lf 85769960357916) (lf 137999044558874)) (node (lf 10846928731713944436742) (lf 135255501365474) (lf 819754096281436212) (lf 76969975005196)) (node (lf 93696104730989123407855654) (lf 8523800663) (lf 963872582892437562) (lf 93696104730989123407855654))) (node (node (lf 1188972292932182022) (lf 1053962173263995074) (lf 3227975) (lf 123153759010912)) (node (lf 1269787) (lf 15101305045) (lf 1080949680529866780) (lf 16844718118)) (node (lf 89464347826477860678582308) (lf 1630363545429098570) (lf 7527109351664846848054) (lf 7382482992)) (node (lf 66524279119913) (lf 2056381) (lf 13422755904) (lf 66524279119913))) (node (node (lf 253969) (lf 7449731143) (lf 3440987) (lf 1130488177992351752)) (node (lf 121506572230805) (lf 15101313244) (lf 112155286831144) (lf 1130514569493037112)) (node (lf 62125695672361) (lf 69826438324327) (lf 1080963973643763766) (lf 62125695672361)) (node (lf 69823216705591) (lf 925761) (lf 1080981565829988416) (lf 69823216705591))) (node (node (lf 14161207443) (lf 1744981) (lf 3285391) (lf 137998641905684)) (node (lf 1351843) (lf 1876069) (lf 131949851967528) (lf 1130525565817438282)) (node (lf 12282388627) (lf 2023603) (lf 1053942376819408950) (lf 12282388627)) (node (lf 1613893) (lf 3293455) (lf 131949449314368) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p13166 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18c07486ef04421b4201fc37907020c8c1dd8367076e0fdc1fd849509160fac21f80eb05260b5c121803f04430d8c110403f806600fc366424386f20e0419183b70da21afc36d86d9079e0c5c319403f825600fa11bc6d9052e1a22110c3b7076a18ec31a835f0c5d087e211806281d700cc075421d8066018c1fb849507d600f400183f081d7086c10f81f103e6098c37987008033006412880eb00321b92075c21d003203ac02180330dde097c110843f09160fec03180c306f20e0419183bb0d920d9c18b8464843b09541db80eb05a60b6416b82930032010c01986ef0486030c031821d046d090e1bc838106460f94121422184be0edc16b8293006608840f881f304c61bcc10f4263876e0ed4120422184be0edc16b829300661014110424384be0f9c10f874d04c908de12f83b7076a0fdc1fd84950916112421f82630436087c12181f1046e1bca10ec3fb091610fc1fb8495089200cc1db81f3043a086c18b82930d7e0b441b183e287cb0c5c1f286be88cb0ee41f385ac80330ffc00c43e385b2099200cc0e901d6010c1f1801908ca121200cc3b705ae0a4c1da824103ea07c4019806307ee0fec24a848b07d610fc25e84c100321b12260c03304350f8e2ab83e30aae03ac26080e900861b14019806300330fdc24a842107d60ed41dc86d30256162c0a7814d01fe006435e458b82ce0d8c37a44c1808603a4019806307f6122c20a83f7092a0fac26086c70de61b540958121000600e2260c0430066018c1fd848b087e0edc0f984c0897307cc019806307f6122c21f83b7062e12e4110455781d61c043bd80e9008600cc03183fb091610fc37c81f300660edc260c21b09730a4c16b40018256067400043e587760ed41dc836306ce16ec1af85b281d703ac38386f704be010c365831709721bb407483e4897303ac25c43e58d961bdc1f2812b0db112e6036870284a301b437440eb84a21bbc12e80eb00861b9436186d1062e01ac09583e484a3155c1db83b5048200541dc814d04a20ffe03583fe84a30de41da83b70aae0e04191824103ea08f412e80eb008600cc03183f7092a0fac25e83cf077a0eec1da83b904a20d9c02984b9018216dc2d883590b7512e61da84b8897b00cc36686db0de204ac00f803c8973130425e83590971155e154825d008603ac37d806d0066018c1fb849508421c0437386c70daa0d8c0958556843b094c01981f3043915ce03580650ced155e0f5816a89331c1c14b8694890b198c37c446584be095438243ef87de112a1f2c03307c9105e1f1877c880b0c5c36443f18ee60482130c79300c5049e24c848506e900761db83b90ae607640ee85a480370edc1dc85570bce077c2c540198066049c00e80388013006400d8675019619f2000c0330002119420b811f0012000c3bb400180660fc4202800084bb098412e44238846048a2b9c3b7077215cc0ed85448f4b1b440ce86888f470f4432247a180f2027a3cfc3bb06c914e60a78768886b126421a45378a6e0f4429c479d81f20b9a3ccc79d0f3e0ed43cc445d893211723cfc79d076a17f23cec3dd076a0f5c32a45918d3e1dbc346444f8932113a2bfc171039115761da83b90b220ed42ae81d903be17f22aec3b50afe076c2ae465387b2194a3cdc17103051da61da83b9029a00443b440fb81f605323ccc3d10bf51e5e1ee865481970edc1dc80ca81bb0edc1dc8019003619e433f80cb80f60374065474b82e6077c0e446bb8e96197a09ac1350d751e5635980e50d211ad603786b48ed71dac28d479384be198e12b86f480cf01ac0338658824b0494095866287df122c1f7477f806e04ac3bf478380de1e4c35640a3806a018c3c180a28f2701ac3c8c0b90cc91e3e1db8293052e0b5c365478d80e6018a219c49b08651e2e2fd83d10bf91bce36383170de51dc63b881668f131a6418b86a28eeb0c1c2d5c3750eea11a2211c423082911061ad86328827008c02a43e787720ed42d8835b0b550f8e12d825f0de50016209841707c60f9c1f5844100090f9603183f707f60f8c1f283eb087e0016002803c8f0f08741fd848b087d1e1606d86ae8bf3097c36940018072000404f416982d2095c33645f3876a18042fc835f0be51e0e201842389160fea1ffc06d0dad05a63c0866d00c60d8c1ff816907ce108a002c00504391e06039806b0cd9036e06d87788eff006c01c477d8e021dee1298704887b125421e40f587c6103c07a477987720edc0644777813e00e4200849507d51dd624d84828ee7105c03183e707fd1dbe1dc83b70ee5046e3b78704822b0454006811a8ee701f4066416582ca1dc60318421092a0fda3b7c07302ca10841f183f700c61db612a86f884bb097437c476b87ba14423b4c3b9076e03323b3c391040e0b141444765814e069a3b1c0c101a5109e24c84268ec30e4c0ba81908ebf0e4413782c701220a2a3aec26b0505121e243837488a31024248845088b70f141b343e987d2116c155443988c6119c21c475b8936116a3acc2ad06ea117c248848688531244214475784d20a023aac1cf02ee063a3a9c2c1049d0a6e1bd838705351d4616082508e9f143c0e885948e9b10f424a8448853f0a7c1be82988e9719ac154866e88d71264235474985820f223a3c231055d1d161398275002d1d0e0b981d9038d04fe08e81b5027d) (ReplayFast.packedGroup 6 0x2e43358669008a1de406c80cf01b61dbc00086670cba019c32c865b006a03b4010853900960fd424b83f9007219b2002c0030ede02fc00d85910dce1b443bc86eb0d62039400280cf0dd201bc022803905ba03d41fb401b80061dbc0028001003619ac36386d50f2a1acc34880b7033a01bc0f48681006e100437e8495081e03dc16e86fa8037000c3b7838506f206ac00d879904661dbc0028045007e03b400e876f000a0edc1dc8779019a033c03a8042803b011400e80630d6a1b5a021c0ed07ee0fec24a848b081e100c04f819d0d7e1ab43c180a2807f1dbc341868901ce01bc0f4806307ee125420780f3019e1de201bc077013d007e01b801a8013007c0044007800e006a00cc33906c9001e1188007003e006201ec0cb017500de1188018803f06640ce86c0803300642a840078d0e1a0c34581e5032e1542002c035006e1a1a001c38506f20eec001869f0d3600143558367000e068c34e81e3009d001e00080b90cbd0016001869f0d361a5c0f486ab0d360e041bc83bb06ce00f4353400380020eec02180030cd21b9c36186d1006e00143748367007e00e400383fb003e1b7201fc6ef0d860e041bc83230dca088418b80c308c9007e2458403015a1a3403c819b013d001e00080b90cd1001600180050dce1bb415486ed0dde1ac436883bd076e0eec1b386e905c60b6c1b18628800b0ef41db80068007010c00080e9003e001433586c70daa1c0437d803704ae01cc03183fb0916100c05680b90d22000c3d040058776007c1b3838506f2001401f804d034607ac027c05f06c6013c364405f8772164c30081df0abd013e2ae836306b61b840cb8562809b007c0008791008603a400f83bb06ce001412d803f00be02e4000838506f20ee43368363015e06ac32e819d0a9a076c2c1403f870a0de435f804d03461b3c0cb81e7009d006600c81db0ad100160748043076a0ee436d86cd0e0a00dc129807300c60fec2458415007e001437181e30252046c07d811e80bf02e400083b5077219943c0866d006e018c1b1816907ee053c24a814d084203fc092816a809b000405c8666807f000405c8670803f03a402183b7003e1b1c36a87010d6600dc0f4806f007e1bfc169804d082211fc1fe8260807f1acc38080e900860edc1dc825d079e018c2f3859707ee030424a840f01e5007e1de83b7007e001c00f404f879a158a01ec3230079013616c80f6803f017c00f804d009e1b2a00fc38506f2007c35b404d809a013c0f4838106f20c8c37b8317079a17da026c38506f21c1c154804c80bf00041db86710cc21aec33781e9079e179a01fc0e900861afc01f86db006e1b5c369801d03e60c5c3c3404f870a0de400f403d86c617ca00fc2a9003e00f400d404d81d6007c01ec0b1035500e6129878c803f0e141bc81a300350076129806300e601c43574019876e0ed41dc854b0a8a08c429f40098d0e065c345400785ce0b4a002c6cd032e1b8a001c6c7032e1b7a000c019076e0ed41dc80010d3e0334009800304821b9a001c0010d86011400c80010b221a7c1db83b9019a01ec33f8779019e01a406e86d10efe0fb424b83f50006039435886e901b619e4122804c8007000436880190b221a7c1db83b9019a01ec33f80690efe0fac24a840107ee011403a803300c6028412c829305ae1bb2000c3b700060064019800100be018407782d704c60ffc14981f103ea1dbc350869b0d461a6400f812b043600f2000c019000a1b4c35186c500d61dbc000400580060ed41db83b9000a03340098240800b006401986ab0d361a643c4825f00d604ac10e8005000e0482001c06505a21dbc00180ed0d1d000e03282d100d21dbc00184050da5000e03282d10ede0e141bc81ab0006096c3bd40038ed2053c02283b70772033403a8779019e01a43b7803300c60fdc1fd849509160fcc1f5840307c607840018009009619d401c81570269000e022803300c60fec245841507ee125421083f3029e1e64095816702ca0d6400e83f1024608c400180fd033a013c34281570ce50786019868904aa1afa051c1e901e501960f0876f07fe07841db83790ede0e0c12881e10ede01a41db83b9019a01d420b8033043e018c1fd848b08060f940f0876f043e0edc1dc80cd00ea01a420b80a30ed2053c032421f87060de415083810646011438086910dfe1bcc14b849c80cb04ac1bc8381064600cc03281650ee20c5c1f381d9043d028e36a87a50d1208dc02280a283c30de41c08323082e00641dd86ab0d361a9434c831708460d9c353846506c607843264423862e011400c869b025601ac25c86a9079e13e2000c0010d1d101636380010d210ffe00c83b706f20e0c12880ee80d301a403587850ae50f96343878f0141094614e82d680cb0edc1dc80cd00ea1dbc00c80ef0d2a1264366819d014601a4032825087c700cc34a82550d990b4600c86a284ab067404f42518d72036c33d421b843610f41f540ef81da03bc349876f0d5100661ff80188037007400d40eb83d2006a01fc5f90db5006600c803f0de9006601f801906f20e0419183b707760ed436483670e0a0c5c075862e807f00fc12b876c81f7053c07d403f84a20eec1b3803f00320e041bc86f906460882128c03f0da5090e093847681d71104316403f87760d9c00c804300660e041bc8323007e)) (q (ReplayFast.packedGroup 6 0x143c1eb851a88ef182c23ac3d70b7d11be1b6846d85861e72233c1030a01119622c815488870e7c1d0856c884309ac136861680ef01dc3a3406b873601aa202c37305590c0e0ff84208513101423441b3888611a2035c16f036601a40358289091a060c18183b288c711ac227821f08c60a0a223c44703c90d0e1a182b887d30fa4234446381060404031428f820e0a3c230c15308b302c42394455820e0952228c077067d1126142834304bd111e3ad846885030804140844586860c32128c20104a1110e3ad843e82cb0d3c0b243e1869e0f82220c34f008510fe1358746887b10f40db81b9099110f626381c10a3910be21d83ed885e06bc1f6443b837a06fc0d984d0886b14b40e084ce885f13640dd856088430b1c210403784de00da211c1f5047d1086048803c883f0d4c08d4199857a066220ec2bf05bd10660de81bf09d1105e0ff8034866b0d3c1778335008910562e580490a2110461ff81e4848b09140c4425184be0944238440f84d2187a1f5c64707ae17ba0b3c20102cd0e160688246847b0fac1c2823c881b0c5c261440584d201a2201c3dd0b9510060b783a500d10ffe121818887fb0cdc1b241fd848e096c18541fb83f607f21fdc049048d0fe605b818687ef00fc033833904250f9e1f3831787ba0c5a1f9c47108e602dc05083f3030d0fd608284e887e70dcc14243f18732178a1f6c1b109cd0c3e1ed830e87d70f3c1b643e789860f5c25543e58b920f5c30a43e3837e137a1f0c2ef066a019a1eac1c109950f3e15d82de879b08043ab4229844a009c114411b8772046a1ddc3bb07ae0f442f243bb8bce0f7431e41cb8872072a180c38f07ae0c021c7c5d907ba18721c2c36d07030b0416f43778f160f5c3cb436d86da0dd61ed83dd07a217b21b6c36d07ae0dbe1f0863e86db180c1ea85ea86d70dac16dc3dd05b50dae29d83d70a550466007811886c702ac14f4345850a0d0e05084708683123c213844f030a0dcc1414319837606bc26d431787a212b218ac37707910c4e1eb83dd0b790bee065847906810b8e17182fa86230c441e983d10ca10c463298654861f0f742f4430187a2175a17ec3d10be10bee29883d10a650b8e1f082dd8a560b6e1e8852c84c30e4413042d386a20da2090c34902410976047825c83e30ca40f842d185e20d2403342c982ee073c03042b9840207920f6c1ed0e590ade15f805e80ab03fc08b402b80560152140c26b05010ad613e838c85530624150c24306190a5e1c3837b053908d611a8020852304143cd428f820e0c32146c2e90609063e0c781cc80a7075c029428b86860c720bec17d03a2018211cc1f5047107f60fe838c80ef01dc2304289884a02dc034849306020eca13bc17301821d6212cc04904b1098613783ad0719097e175830484230dac1b6821084bb070c071425b813e11c2107c17b011a018a102c205041e005a12cc0d708a20a1212bc02b00b909561758307031f063c239425382060c32035c06b04a302841404245860e090e038842a848305bc0c2423787520a72119c2bf02690886081821f85d60c1a10ec2310555086e175821984620d02108c283030a02dc22b41f380e20c120f8c103039907b639580d10e5104be21a8430825304a4389812f0e7104a609c8129026e1c3a0f5c3dd0bed07a60f381e907a60f5c2ff41e98cae0f7c30141e787b20f441ee860083cb0bac18541e38062005a071c17503aa007a029c2c900a6038a0f0c2bf05cd0736174830683530ba43ba41a1857e0f220cec2bf006d013e13b804e833709c43b3419984e200da0cbc34707910656061847883270d3c1b441918422003c10c418f816e060a0b5c2cf05bd05a615e827100bd059e227846b060a0dbc1404165867201120abc20b007904d6137805e824b05d40324123875a1d92090c2f10041047e17a82f3002d046e0e883c881fb026c03140fb888e02c40a940f78866101a07ac2eb068103ce121831880af00ac02b40ef85ee008203ec07d0189012e13b82bb059e012a004c2fd001103b616383c881d70b0412640e984d60aaa073c17500390396174830a81bb09bc3b340db82e2071a067c1f903ee0e3201dc1a106fe06a2019c0330075032e24884868187124423640bb8916116205bc43b085d02c621d841e815b10ec20c40a388ce118a050c46708a9027e233844480f3119c2064077890211ea03ac481088501c6240846e80d3126c034406f893611d2035c48906e901a6241837480cf0e3c18840658726064a031c393032901861dc81cc80bf0e44145404f876e0ada026c3b70571012e1db82b4808b0e3c1874043871e0c5201fc38f062500f61c8829080730e44146403787220a2201ac391051d00861da8344803f0e4c0c8401d8726063a00dc3930ea90006000865e80130bec00b400786960f22002c4810839000e1c2837900061dbc00281a5000e1a4436a86e70dbe078c00e86c6800f0024361800500121b743688129000602fc2c8819b076e001c06d838506f21dbc0d287990036135c11884d28013000c1c283790ede00140d28799000e036c1de83bb0012093c00f400780060014003838506f21dbc0d280bf0b221ac436e86d103da1b0c00ec19b02521342003c003000a00741c283790ede06940038798803b000c002876f007a006e1de83bb049d00160018001000a) (ReplayFast.packedGroup 6 0x9ec0db85e10372138a0dbc1b7036a13c213dc4d50ada07042aa4039811600e213cc26d0b9d09861db838d04f609e400b424f893e06ec255424b897217220b0c4fd098a058427340b381660b9a02bc24b00ad053e1748105029d009e013821682130d6c2bd404386aa0ce40218109040909360ae810308c907261bf8389063d00ae127802b049906be13680c1067d06161e28368829f0ca4184413183760a42097c0c107a904461ea80d3825e067a022c36d03ae074c069804507ba020c119836b07ae187404384c2808b0114069811103b205cc2c881d703a604c424581af030a1094219835d039104c61ee80d282230744088404581a601141eb83dd0b09011605383ad053a0e2c0d5404380860112088c31301a704c408880d300b210ba098c3bf03a2034c088842904c20f1c0eb85910466020c0a78185084a10cc2048439095604c42f24439830a10b403c83d1095a179c3b180f105cd09860b6816f02e2098429e41318c0603042bf8059026110a60698233078e0a5c0d2c0ab05cd04460e982dc81a70f1c06982de8087047c088804281ef0304135842881a70b2c2c881d703a607441e382e701e2069407b813b01a503de0d283c705ce03c42c881d703a6053c1e880f6885310e40e440f78e9e12ac29585e50bae1584060858301ee1d2a0d2c3c705ce03c42c881d10596075c0e9814f034a06b421483d101a712b42cb852d0bce15dc06944298e9e12ac29585e507de034e06080d2834b029c1d681a5053910263a783d10b2d0d761eb835c880f158c1e88560880b09bc0ce40d381a6102420384290eb610140c24591878e05ac1b645498262195a1eac1d9039106f60de83d48a8f151c2a4456f818a013217cc39b072a15ba04ac133074e1612045c08b012a005a0cfc1b5033d019e1a78066821b0ea417c40eb83a6043206cc35101d5031e06c80c681df0d1c077458f866e1e7a0bfc2bf007901fe0bf807e87ef0d3c1fb42b1868e0d9a06fc07b01be0ac20f9c2e9064e0a8c0f94019869e00620f9c1f30ead163604a820d0071162e1ab811a83430e440d041f383e6114a2c3c1ff0669160e04380d286bb18f406084c286b70d6c325835f0ca10d6e1ad835d0c9115ee327865706b219522bbc5d9010e12b214cc27104660b3c14c80ab05c915ce0b88186867f08c403b833e8ad703040e445538692154a2afc173024d13fe1e884fe87a70f4c28042a182e20a820c7c327031d0b4619c82d080cf0ce4033444984021122063c07b018d0916082833104890d2e2218554846b0d2c11a455d8022002c08b446588ca0c1a2adc3510e910a2e1a3828b01dd065e1da81968ab3074c20c8062863b0804182406582ea070c049806485f30be418e455786a60da20d2c37d071606920fcc347024207e401044cb8726132a10ac207042903f60ea80fc879b0a8c1e6410d821a0274031437b87120dec0d144db82ee136a158c2b1018d154e178803e8aa3074c3b041e3819e078a162c2c50b6207642bd45498aee17c40ec85a88a8f151c2ac81df0b19151e0ee81db0a8d125e16281dd03b61522228c131092d0fbe2eb84ab010e14aa096c26d08a104a62e785c3043a1732036c20104d21122018c031042d00ce036826507de00ca070c129025a03822a6c2b10191152e2b5859d03b217622a2c5a10ade07642f14041804e01022a1c1c302490a0e13482a30505055e15f815688a308c422882aa8a7f0d441fe453985be14ce1e183648a630f642ef44958402097a22cc15508b20c2a12dc3d10bc5069e24a81bd034d0926124825b061914be17485218b560c1224ec3d1093913061eb862681db0e440eb80ec836304140d8816f04a900a6014805c80b309bc260402380460162131c26303ea000a1f4c26b05d60804182823107d1071e0ef8173038d0876136821c806b0b1c01a42c58bee163c0ef855a833f0e9408e819e842b0b1401e41f983f2085228fc779000107260b981c88a3b021c12044db839e018a091c1750245038e04d80e289af0f1c02f41238386048a21cc439055904ee09d84d7036206ec2b144d78a5a06d429044d382da01a20cfc17303b2067a268c2c105cd04261aa81088937073c24d44cf88a601c412944cd812e0ada265c1d30791084e021806705e6084a264c5f705da17f2263c26b0509042617a810900cd125e24b860289830eb4053829c801b0bd400644bd87a204aa25cc52f037613aa1f1c3e30a4912761ee85c0801b0d3c006449b82ee007a24cc1f5002d08fe11f82f303ea00fa006c00d002a0fda131c2630005125e2de81d90b09103e0e081b709b50c66210840f0c3104c60988318892b13c40dd85e0834f06fc271407f834e01fc1c6441982f205ec00b43198b2a077c2b0412b8632106428081bb0c05038638a873d02561cea066c0cd01c1124e161836c8887076c0ee8542827b161c0ef8552826307740ed854e825304a409e813902621c2a21ac34d076a0f22099c395088504b6096873502661c4218cc4350a7504ee267831909d104b6096813b0e190fb621d83ed0a3e14ac0da84cc887b0b0c1e4443b887610f2150c2a1030502ce0598226888f111c3a344918ac20f5c2c2448b87ae14ea244c107020a1312243c48f0765121619b822488ab05bc22a448387560c7a240c26b04d2176a23fc2010c0911ee10083e488f3))) (q (q (ReplayFast.packedGroup 6 0x18c40e5861080f708340fd807a848f12ac2b085c90bc216542f2821b0bf509061ef85f4835f0d640d7423d85d2077a067c0cf0569089e100852e83f3165c0b9856283bf08041a2831c81bf037c03041dd8a8a0d2c0ef84430b11076e2fa83d70c9d06c61e88474827b08ac1f5413b80860faa08bc3e707ae143c02485c881f3152c09e81db03ba1502057c097015d001e1da800681670edc08b40af867e007a04fc347004101d624c81f880d302ac14e404f809e13ea02fc3d309f9013e275823109e5012e1e884ec807b0afc059803c80870d941bb81e700860d441b3404383ce0f7402f8375008611b4025843d03260f4404f80190b81012e15d82cf009e0aec16782e1053e0d8c057849a8087079c1ee805f06ea0f5402580430736064c07c81b107a20c0409d852d07760cbc1f385cb02de147413582310856109403a8069048e161c26441b180be0dd402183d50096101412b842307a20eec19785cb027608c411340f987a204ec22a404387ba07a402f83750326090407c81b1008612720d8c1e90326017c1ba824101f20f441cd846f009610ec180852d062e15dc1dd816f0a3a09ac212842d00d202842648587050903e60d881e907a203e423f809f87a20c042f883170b960eec24a820104d608c4234847108921d6c04f8385087d06c61e8852d0be206c421c404b80960b3c11e40f981f20b0c17083010be2172c16582cf07d20eea120c37500be10140f4829906a608e402280030341089e0e2872480bf0f7402f405381f2014a020c2bf064600f4111804080bf079c02f8019093904a6094830080830afc020832280bf017c093c3d1077d017e02f822a80d70b5c1c0405f80be01ac1cd819305d60f6409385d50bbe120c13482a3091e12342af842f082d049e1ea837500d6017c09383d10736064c180824105d611ac182821f063a07fc24e82270b8a0a8c23b412787b20e6c0c981d3024e17542ef84830546118a093c3d10736064c18081270483123c1d981298546178a093c47f0482074c175819308d6049c10f816d020204a4031422786a21d4420982268253020c0e9845d089e0bac0c9847f0482049c0b6801d016a134417282cb025211241414241890209e202fc06b06ea08ac04b82bf007a0f440ff819304be11a43ad85c1012e09b410a82bf00be099c20e82cb0776090420482aa84830eec10e85ca80d70fb412083d500d6149c25485d1082a021c21680a1088101ae120819306d60bac0b78255020a138403584e2882b149c254851d0ba109061f6824086470adc05e82750151090624e83d506ea0afc1cd8193082a090415b803d04ce07fc25c816f06d5090615f8083048212a4286848705ce122c21680f1040e01e406b80490b8d090604182bf095a122c2388473040e01e405b82410946140c29282e700920c8a20ac3d9057e0e6c24b82b7007a099c0ff8415097308ac1758520882b0afc1c8816f082a107c29444978106125c11584ad84be07fc245449788e602dc120836a89170afc05944878482149a241c3b3054614c2141c2830b8911561e8836b04561154288441582de105223fc3b705760c2223bc4770206142c047850888ef138404784de882b05cc291439987a2172a0eac39303a902561cc8094848b0ce420a41bf837e0912232c3d1065d118e247848d082f0bac13484d308c508ee1a981a0841b08ec03d402f819e00bc10b40fd87c207a204dc09b041a03f20c6c101031a105c186427984f21732220c5dd0506174221ec0970465064e0c981e6885f073c2c9406b854609a40354419817e035220ac20b0881103e3ae82830c41010e02181d3021e0eb40448062858b125c16241298252174a1d6c38902f205ec0b2c20502c901f613583ac809f013c03e829e841b0834101841883b315a42e581d90b350f562368374877f103c27481b90ac50d961ee832d87a2158a0c9c193077d0bf6192836883d705cc17d413580f605a2045c08b026906ae0f582fd035507560ea843c83d70f44217832d03d50cbe1ee8415062d0c863a2808b056d064e192819285fb0bbc1d58325064108ae1ee82fc8047095c011822a85f30ee417c432787a217da08bc2bb0791003e00a800f022d0c7e18f832e835706ac19383d1065f13dc1968640864f0f4418fc327066213e203dc271057a15bc03d804c85ab0d1c1b241c987220edc138838c83570c94197846507aa0eac18f81c906f60b540d580af0a660b9a232c32f06da0c9429c443987a210be1ee84e888530f442744409846217121dfc3d107ba13a419885f085a70c94169432f877e0cc419784fe87ab029c1928237070e120a1dfc3d90f450abe24e847685170ea4145426d812e05a20b3c2c102cd086e0b981cb846209b406081cb055d01de03b821a875b03043a3437f812e150a126c2c70f39090e17480490499053e121814e827f040c0f8815d08e602b409f42f987260be2191c0f101ad059e1ab84ca811f059c2434053811e014a088c0c102210bde17b832281b308b406c415182a2087a1aec1f1020605740a8c15108e50d6e303847f0c110d561a887508137026c07e838b00690a36194828c867f0e2c15b431b8576065a184c35309950be60e7855a827f0ca409f4041808200f20a8c0b102a101be037831a8523178430182cd0bc9058e0ae81630a3109ee1cc82f8836f) (ReplayFast.packedGroup 6 0x178c27481d304020f34267851080cb0804142405d80ba0f741cc405d812a00241ee83d10872070c017806503a60174232851102061c6204ac009012a06ac1e8809d07220b6c1ee81e906da0afc20f8511065e0a3c0ff80990939027600481ab07a20b6c1ee83010aee08042748105055102561ee8009012a0b6c0d583d10b2e17f40b883f504a902561ee842907a214b408283d10b2e07a40b8818f012a17da04cc03d06d9002621c800903720d92004c3dd07320f74196843906620f440048181020a05bc0e28731031e12740f483370bed002621c833107a20cb41cd8043076a14b40f4836d068e170402f85f705d2026400481f903a611fc0d085e70196176204cc39302ee073c00d84db032e02d406f82e4812b017c24e408f820e012438e408d85260252014c02904950226100830c80c70aec0b5401187aa0042014c1bd07c500460f48011048a1272008c029002212f2014c02900c6019e1e883dd025100a60f48029014e019c24e40638022064c0314067852e019a03bc5770a59018e1b5830100c60c5a037c13502d206640fa820c80170b1c00580990199018e043821106820eca00ec0a9017900460f38011075a1272008c01103a6007403181e705a21272031c1c3008500be0e180e6802311bc008849d005e019c0f4402f85ea0bcc08885428023004426d80430aa60224049814b09320482008c0090086154c104849c8013002401483dd07a2010c115843908ca0db42e585110022040c21e85d904021184129402987ba0f4402181e905a21702008c325063e0cc4199828b0c890026008802f001200a404f811707ae01bc14185ee801300bc00481e9075a06c2017c01100120e2c26186150a3601240178647013a018c30e820100df114438d82570e65018e04b8603056e0dba017c01100120e2426186150a360124280858508a2180c1ef8657069e0f8401f864f04ae047438f4011802200a4047802e80bf0d1c1fe402f87a209ec18f83bf04560c041ee812900dd00a6004838b012e00ba008c00902f605e40218553040a1272004c0090016017402f845101a60024005802903d2004c00883f705e2053202fc0090112018c02f81e900ee061202fc0290012002c02e83d108720d941ee84650bee0474094872080530024046820f04ea135a004c00900be00a4067845101fa034e069809f022e1c6a069c4c30c2a146c04e80490e35033e047800880bf0024031805f01fa023c22881e9013e033c19b8184819f06441ad8732813f02741eb84e7025e143a04ec64708ce146a047c04303d201ee16a8077866e0aba037c08f0b95017e004826d00be03f4017826706fa0bdc13c824707ce0ddc1dd83e50626030403b405f808600bc1be82f6805f0adc1b6400987260ebc02f83b700de002403d802f013a04ec021819f08a20a2418080c504021ccc1eb81030a35027603783af00be002403d81e9013a027a062c3d70a01027e144839306da034c18d409d824e00a4067809d08ca1c8a04ec39303160a6203dc3af00be01bc004839300f6010c228809f001a024c08f407b875e017c03783930126052408f4009876e0e4c04e81c9001201ea037c05f00c609b403781e9018a0a24069c185064a0f5c26186470c2a146c28082430c9d031602f826d00de033c02d80c4819f151c07c80cf07a208040ec40c5818a0f441ee83e7025207b2067c547058a07740f980f880df0db402f826d00de010c228809f014700340a6409f8146042439f406f80c60f141db83af07260bc41c682f1079e0acc010405f80be05841d78393019e07a4049806f076a002404f40cf812e058202fc161075e0e4c04b80cf0086017c123821b069e08fc0e5801901a5033e1da80ce80df010c09d83010632086c03781ea82c3018c22d81e8813f0e3413e81fb013d028e0518160819f0d2417880ce823f047c13041af8b3208c42d1419f8a261844275835d0b91058e05c82e68147058c2ff81630145057e307862b0462190a097c1030bdd04460448093002d03ce2e485fb04621792065c26b04021482051c15f0a1d01f6051874680df01bc2bc854f094a159c2b88329018206cc24a406f85d60a8c079806f02e601f406585f5086e04ba037c20105d616bc2cf85a3023a0ca4146825107d211a414a806e80fb05cc176855f019610c422f819f0bca01f425540f38b3212bc30885c90222183202fc04305460c6402f81eb04820bb4079856d0a9e12942c08567035e15c2079c2ed053e05cc07980cb06560a72120c2410c9503ce08e82ed01e6032c1ac829d886e0a7202fc04300bd0a8e151856d074615e2151c3a5074e18920b2c08902c90a262f784e70512175a0b2c10b02c907ae021857d0bf607ac25d42898a1e15842fa85e10b2a05cc1d282e9051207c20b2c11f02c9086e27984fb093e13c426c84dd043613aa0f5c2cf0b69072e25984af0962129c25b84a50976108411883a303d5034e151815d056a15940b982cf0e86034c0e542cf8c6e044432442b58b5e153c2d185990b6a0474118873685470a8c26242ab86720612151c5050a2e141c25081110a2907ae17681ea819f033c01f429f8b2a0f7c2dc429d897e16e42a485810ad618e214cc31b06d90a0e23d83008397072c2d7412f8b5e12dc318812f0af109e630786430b4e12d42ba862b0436188a0e5c4b70c4a)) (q (ReplayFast.packedGroup 6 0x24163802700b50056009848f08d606ac033805b05fe040400a830d03fe01bc0a2803880df06ac009848f08d60c340ff8067033a087c187406780820c040d58013091e11ac033810101120f7402e839880cf01741ea800880bb079c02d835706cd016e0208013091e11ac0d5805b07ba0f4428885fd044213a202dc2af0082004c247846b07ba079c02f83d1012901661bd8234805300a41b64057820e062202ac25b0bc1009e013808e800f009c0034051804e065a027c027083d00fe02e836c807b00640f4403183fe00f415740298166009e0f483c106cd008e0ff80d8803b14040818646803700640f3401387a20f741ed85ed03ce06ac006801b07ba01441d982b10025006e0f3801907ba0f442f88059014e1274236801b0bee0ba4091836d03d211b41ee80190be20dac03b81bf09d1006e00c82370a7e12140fb80310011004621c8028801f07a403683930032013c0dc81b5035a0db400885d7001e0ee40e781770936006c01183c9012600fa008c00d035a025c05780110309003e02781b5037201b41b6805500ae019c062859502e60034228846d0956180c1d080190bde09a407b83bb057611fc173850f01e2040c007853f05a606a40ed400f809e06e40da85ef0a1e040c062826904fe12ac00681ad0b92016c100825900921c6c0418727001e1574013801c80cf0b2c1e7829080af013c0dc836d08da06d42ca806d001a11442558603087a018c2eb83bb0192030407b83cb0e5d015602781b90155013e063809e808b03ac3a2403f82b2015201bc4610571005e0ed83dd064e076a005c27504e209cc0a281470016005a010c02103d202f401b4021840609bc2c680dd007e011415e8145002e0294143834d0ebe08e40a380210536153403a404580ce00fe027820304de16340228057028600fa02bc0970ab100fe1b6803f010208ca01fc75f009e09bc11b80dd00de108c004820b03fe016401f40458406022c027875f008a0f0c02b815a809f080c137858d01fe0c841b6403f83b6114403681c506d61d04027815f01e600fc0584067808a0e4421a406582660234313404384021114032401380260f7412d40138086019c1ba809904da025c12e81c306fe0adc0bf849b0202099c0ff83d1093a004c10a83dd06ee0eec1f3822b0b96165c06084468133010c006806706ea064c1e8849d00ba0f741bb81e906d602642e58019049a10740ff822b00120b2c12f810108d210443ad8083043a05a41dd40c7801a0102005c1d70015031600681b681530e5c05440bd87860d9a059c2c10b1502c60d785b4815706d42df40a9873a0e8c313401980320aba051c4030c29027e0068490813b13a41e884e6811f075c21a4081857e069203fc00d031101d61c38389010101b600683ec807f053c098403b820e0392011c2bb01be0b9406382c88027025c0ab400d801a07a4011833504c600341d5802305de004c0ba839303d20f8419a810b035a01fc0f1400d8026008c036800d02260abc0b281e8804b0be41b6400d802606b401180e7007e01b40d680130046009401d801b01ce0f141bf809304260cf400680a2807706b4036836d00761342036c013035a008c0ba801f055e00fe15581e8804b074c08780e68047008c09e4013897a00940f4801901950036178834f001a0fdc01f801300e9009601184f50a6a06ec2f740238046048c012402f86020ddc05483e4804b008c0d6802502ea027a012c02306da00bc0d680250aa2020c04b80ab03d20d4c23f8319013a0bf4047806d07c902761a981d302ea0b0404e81a281570ac40f440258162008c012809305fe0152012c02302ea06b400f845b035a00bc05882ff067600a4070802500a900ee055803a8163008c0d6812501ce0f1c1b681a50075023e30d8649047a184a036c30100da01c2014c0c509cd008e1b5836d08da00a419280230aae07a2014c0cb004600bc127812b06da0f5c273810500520c041f780bd03d2134429f80f103b602c40e64029805e0f5c273810503d20d4c1c882bf007a046c0ff805906d2165418681a7066e05c4239839f03b602dc0d4857304ce020c15b4023805e093c095836d05fe045424480b303d2032c047832505a6008c0148049019a0f5c27340cd82721c5a047c0b30912093c09583d709ce023c18083ef019a02f6014820101790336268853f01e2076c0f880b188e20fcc03c81ff01ae011c1aa408f85fe045401e805d00b607fc014830d0092023c239822301621c2409b8154819706c409540bd87e60c32059c4c50376143a037c19b00dd02a61a1806480e313042f0406b8c2a080430e402f80e200bc25e839306da01ac0f4835106da116c0594051872a0fc2017c1ab005e12f412e800902020f441ee83010b96178c1008445079900be0d68375005e05d404b82b706fa068a017c375005e0bfc12681150011002e028800a805f00bc038c123097900be1ba84bd03ce074c01781ad0aa206ac158847f0202025c04183b100e20f44054407188a601c405ac21f06ed02a620785d9038213ba04fc3ab034502761bc8314802b005408c40958bee13a40f8851080bb081c01e404183d20ac4021401184660102004c011001208aa025c2cd0259002602e800907320704025400987a20174004809506fe04aa04ac3dd07a201740d68009035604ac07381230602) (ReplayFast.packedGroup 6 0x3d20064237800f000a07a400181d300020db411d83830999001600181e906a600a4000836b000a001c020400580060dac0f4835300020014003c36d006204f4008804d05fa0a82002c00300520c4a001c1e900ea0f9c001806f000a03c400081e106d90016024800b027a00041b6808900120afc0098007045a010c05f80d5081600140a9400b800610343b580a300920004016813d06da022415f80310012004c005837705d607940fe845908e208b40f780790832010a005c13d00020db40188089009200b4005801705d211640ae801080170124005400980120db2005c0ef045a03ec1fd40098002008c022841c800f0124000836d006207f417482eb002e0ddc02f81b08007000401f82ae800307a4003800300020dac18083d7001600640958457027a02dc0048313005211bc03a801b00ad002600c813d02620042003c00300020c0416e80070082002c2268457086602dc06d800900b9002e1b6807300e200f40474009803204f4003804100020b74006801d0f35001e180802900460154134803500020b740018019027a11bc083805b07e6008414240038002001c180836d011a000c16e400788de0c04000836b00ca000e00c813d055e080409e801100de01340364001801200a4007836d0602002c1eb8313002a0ddc000803300760c22000c36d000e01bc0e983530006132c236836d07ce1de4060800102c61a72001c36d003204f41de82c307ce03040014015803204f40e9802900a2007c02f80668017003c0048301000e01bc1b68019027a01cc03881d3005200b4005837700a2007c02f80768017006409e835305d6002c265803300960abc1af858f002d002e01d82cd0055001e1b68019027a01cc038826903a600a40b3800700a600cc3bc837707ce0bac005802d00820e7c16680c104ee1a740e1840680171de401983130182147c34e80b909a1002600a802500ea00441eb836d02ba006409e8009004e002c1bb402785a60542005c019027a00dc00b813f0016009a012c063013a00d400a8103004a0ddc01c804706da0d443a8875303fe08b401781e4804b009400a8035013a00b401b801703e20db42348433009e002c2034039806a0274081801502a6106c06181f1002e00de29f82ae804b009400ac01108de006409e830100b200e401a80150206012401b82b106ed01661eb846f00221dac20680a3009200b40ae8019027a0024035845905d20bac00b807b06ed013e0e38040801f003c008403d810e01a2014c1e900520db401d804e8053018405f814706ee07a401e813d03a20ee4014806f00070bac10c836d000611f411d805900f901961eb807e80c307a40e8806102da05f401e813d028e0ddc17583b906da000c014823b00ca0164037823105f501fe00d838e80e7000c0314023807a000c09e401f8926005c0118073010201fc008820104d60ba41e38329051a077c23483e7000601c4041875b018202a41568227059a05b40b9801f0386009a040c36d058201ba03fc36d057e0c02039c03b06d901a6134828480c7006409e401b8036021c206404d827a04141b54045854e0b5a021c04d077500ee15d83ba80670edc1dd402f832a03d2015c3e9064a14ca011c31300810086185845706e20fe2001c2af06da07a404082ff00c60eec010803b0602000c0118017066e0894114810d042d008e0f4803b0602020403183bb0042000c037801100460a4c01582cb017a0b7a015c01104020a3423980ad08d21d6c194828104d6003c16c836107d203a41568377045e0ed41a381d507ce02140688045049202ec019844b028201cc132400386a20b04169853f0702005c16581cd08d21d6c074822d000607540b3802a80470c04135802f05a614fc1c080170596073423484710eb602840748023098d00be180806f005e010c02f8329002d00ee21e802183d2018c1dd808106d60244036808b00421014034807503fe005c01d8473016e06240c3812b06e60f5c03f408b860209ac045406d85a614fc00b81cd00da0ffa048c08304660c04043808f88da0f9a034c23303c209bc1d4806880ff0ba401d846908e6100405b807f080d0236236805a81170c04037820107e600bc185805f05d2005a040c1e9010201d4044c103002102061a98366803b041404e400980120072032c00900c901de00485be80d700240354075801211e2017c009005d01c6004807080df00241f240678012182a02ec00908a1016e00483ee80b30024210404580120a92020c0090b2900e600485c8806b0024287402d8012180a013c0090b09006e004853a802b0024255401384e20eea003c2c1000d002e0e183810246016416b4009803608ac063805b00ba019c00a838b008206ac009848f08d6109c005800902020c3418381ff06e2009c0a280450e8a00b40c1817f05c5009e02081ab0026123c235805d0016002408080b4801700d400a806700b6009c1a9800b062100d60208013091e11ac0d580670606097a013c05b002a0e0c0768066802b010400a80670356004c247846b055e009c02e800902020c340ff819d06e9009e163809b031a038a00ac06700ba00540048091004e01bc033805d002a0024009848f08d606ac01a81ff04be14dc08283dd09c9009e033805d002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13166 : (runProg 5 (evenMask 217) (s13166,get4 s13166 0) p13166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  intro h36 h64 h76 h84 h85 h87 h96 h99 h104 h108 h124 h127
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u23 := (R u87 Z1129 87)
  have u88 := (R u87 (R u85 (R u71 Z1158 71) 85) 87)
  have u83 := (R u87 (R u85 (R u71 Z1167 71) 85) 87)
  have u95 := (R u87 (R u85 (R u71 Z1169 71) 85) 87)
  have u119 := (R u87 (R u85 (R u71 Z1171 71) 85) 87)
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
  have good : Claims4 f s13166 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1729,Z3422,(R (R Z5651 u96 96) u127 127)⟩,⟨Z436,(R (R Z2157 u46 46) u58 58),Z3830,Z6148⟩,⟨Z864,Z2563,(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z6672 u119 119)⟩,⟨Z1288,(R u121 Z2958 121),(R Z5506 u124 124),Z1288⟩⟩,⟨⟨(R u1 Z40 1),Z1791,Z3545,(R Z5795 u127 127)⟩,⟨(R Z515 u12 12),(R Z2241 u99 99),(R Z4935 u124 124),Z6264⟩,⟨(R Z940 u23 23),(R (R Z2663 u83 83) u99 99),(R Z5326 u127 127),(R (R Z6967 u83 83) u108 108)⟩,⟨(R (R Z1388 u83 83) u95 95),(R u57 Z3031 57),(R Z5558 u127 127),(R (R Z1388 u83 83) u95 95)⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z1923 u69 69) u103 103),Z3649,(R Z5856 u127 127)⟩,⟨Z609,(R u126 Z2388 126),(R Z5055 u127 127),(R Z6412 u83 83)⟩,⟨Z996,(R (R (R Z2744 u21 21) u54 54) u61 61),Z5421,(R Z7735 u95 95)⟩,⟨Z1412,(R u126 Z3204 126),(R (R (R Z5597 u36 36) u96 96) u127 127),Z1412⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1997 7),Z3738,Z5972⟩,⟨Z703,(R (R Z2503 u108 108) u128 128),(R (R Z5117 u84 84) u96 96),(R Z6552 u104 104)⟩,⟨Z1197,Z2878,(R (R Z5441 u96 96) u124 124),Z1197⟩,⟨Z1569,(R u64 (R u62 Z3280 62) 64),(R (R Z5623 u96 96) u124 124),Z1569⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1750,Z3454,(R (R Z5696 u36 36) u124 124)⟩,⟨(R u76 Z469 76),(R Z2183 u108 108),Z3840,(R Z6192 u88 88)⟩,⟨Z897,(R Z2584 u58 58),(R Z5236 u96 96),Z6717⟩,⟨(R (R Z1314 u30 30) u58 58),(R u121 Z2962 121),(R Z5512 u96 96),(R (R Z1314 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1869 u99 99) u104 104) u108 108),Z3566,Z5820⟩,⟨(R (R Z545 u67 67) u79 79),Z2310,(R Z4985 u96 96),Z6284⟩,⟨Z975,Z2670,(R Z5349 u96 96),(R (R Z7005 u95 95) u108 108)⟩,⟨(R (R Z1392 u83 83) u95 95),(R u121 Z3058 121),(R Z5576 u127 127),(R (R Z1392 u83 83) u95 95)⟩⟩,⟨⟨Z267,(R (R Z1950 u46 46) u54 54),Z3689,(R Z5864 u124 124)⟩,⟨(R (R Z649 u69 69) u79 79),(R u126 Z2394 126),(R (R Z5075 u84 84) u96 96),(R (R Z6432 u83 83) u104 104)⟩,⟨(R u87 (R u85 Z1062 85) 87),(R u126 Z2803 126),Z5426,(R u87 (R u85 Z1062 85) 87)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R u126 Z3210 126) u128 128),(R (R Z5606 u96 96) u124 124),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z2086 57),Z3775,(R Z5996 u95 95)⟩,⟨(R u7 Z719 7),(R u57 Z2509 57),(R (R (R Z5126 u84 84) u96 96) u127 127),(R (R Z6584 u95 95) u104 104)⟩,⟨(R Z1206 u23 23),(R (R (R Z2930 u88 88) u104 104) u128 128),(R Z5463 u127 127),(R Z1206 u23 23)⟩,⟨Z1614,Z3341,(R Z5634 u96 96),Z1614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1759,Z3472,(R Z5745 u124 124)⟩,⟨(R u76 Z479 76),(R Z2188 u108 108),Z3861,Z6212⟩,⟨Z909,Z2608,(R (R Z5246 u96 96) u127 127),(R Z6829 u88 88)⟩,⟨Z1337,(R u126 (R u121 Z2997 121) 126),(R Z5517 u96 96),Z1337⟩⟩,⟨⟨(R u65 Z71 65),Z1879,Z3574,(R Z5830 u124 124)⟩,⟨(R u76 Z580 76),Z2325,(R Z5027 u124 124),(R Z6316 u95 95)⟩,⟨Z979,Z2681,(R Z5401 u124 124),Z7529⟩,⟨Z1396,(R u64 Z3090 64),(R Z5580 u127 127),Z1396⟩⟩,⟨⟨Z290,(R Z1976 u104 104),Z3710,(R Z5869 u124 124)⟩,⟨Z657,(R (R Z2450 u79 79) u127 127),(R (R Z5089 u84 84) u96 96),(R (R Z6500 u88 88) u95 95)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R u126 Z2812 126),(R Z5432 u96 96),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨(R u126 Z1535 126),(R u64 (R u62 Z3265 62) 64),(R Z5611 u96 96),(R u126 Z1535 126)⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z2115 121),Z3782,(R Z6028 u119 119)⟩,⟨Z758,(R u121 Z2538 121),(R (R Z5163 u84 84) u124 124),(R Z6628 u119 119)⟩,⟨(R u57 Z1242 57),(R u57 Z2946 57),(R Z5486 u124 124),(R u57 Z1242 57)⟩,⟨Z1659,Z3357,(R (R Z5642 u96 96) u127 127),Z1659⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1764,Z3515,(R Z5766 u124 124)⟩,⟨Z484,(R (R Z2237 u99 99) u108 108),Z3875,(R Z6244 u83 83)⟩,⟨(R Z914 u84 84),Z2635,(R Z5310 u124 124),Z6949⟩,⟨Z1347,(R u57 Z3021 57),(R Z5540 u124 124),Z1347⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1919 u69 69) u103 103),Z3595,(R Z5835 u124 124)⟩,⟨(R u76 Z589 76),Z2346,(R Z5050 u127 127),(R Z6348 u119 119)⟩,⟨Z988,Z2704,(R Z5414 u127 127),(R (R Z7586 u83 83) u88 88)⟩,⟨Z1403,(R u126 (R u121 Z3157 121) 126),(R Z5584 u124 124),Z1403⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R u7 Z1992 7),Z3727,Z5956⟩,⟨Z679,Z2454,(R (R Z5100 u84 84) u124 124),(R Z6524 u88 88)⟩,⟨(R u85 Z1109 85),Z2826,(R Z5437 u96 96),(R u85 Z1109 85)⟩,⟨Z1554,(R u64 (R u62 Z3275 62) 64),(R (R Z5616 u96 96) u127 127),Z1554⟩⟩,⟨⟨(R u1 Z398 1),(R u121 Z2126 121),Z3805,(R Z6068 u95 95)⟩,⟨(R u76 Z797 76),(R u121 Z2547 121),(R (R Z5186 u84 84) u127 127),(R (R Z6652 u99 99) u119 119)⟩,⟨(R u121 Z1270 121),(R u121 Z2954 121),(R Z5501 u124 124),(R u121 Z1270 121)⟩,⟨(R u65 Z1695 65),Z3384,(R Z5647 u96 96),(R u65 Z1695 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1740,Z3425,(R (R (R Z5652 u96 96) u124 124) u127 127)⟩,⟨Z440,(R (R Z2159 u46 46) u58 58),Z3833,Z6176⟩,⟨Z877,Z2576,(R Z5195 u96 96),(R Z6680 u104 104)⟩,⟨(R (R Z1310 u30 30) u58 58),(R u121 Z2959 121),(R Z5507 u127 127),(R (R Z1310 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z62 65),Z1860,Z3550,(R Z5805 u124 124)⟩,⟨Z519,Z2245,(R Z4939 u96 96),(R Z6268 u99 99)⟩,⟨(R Z942 u23 23),(R (R (R Z2665 u83 83) u99 99) u119 119),(R Z5327 u96 96),(R Z6992 u95 95)⟩,⟨(R (R Z1389 u83 83) u95 95),(R u57 Z3032 57),(R Z5564 u124 124),(R (R Z1389 u83 83) u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1924,Z3675,(R Z5858 u124 124)⟩,⟨Z615,(R u126 Z2390 126),(R (R Z5056 u124 124) u127 127),(R (R Z6416 u83 83) u95 95)⟩,⟨(R u85 Z1054 85),(R u85 Z2764 85),Z5422,(R u85 Z1054 85)⟩,⟨(R u76 Z1423 76),(R u126 Z3207 126),(R Z5598 u96 96),(R u76 Z1423 76)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z2052 u36 36),Z3739,Z5976⟩,⟨Z704,(R (R Z2504 u104 104) u128 128),(R (R Z5118 u84 84) u96 96),(R Z6568 u119 119)⟩,⟨Z1200,Z2888,(R (R Z5442 u96 96) u127 127),Z1200⟩,⟨Z1611,Z3318,(R (R Z5624 u96 96) u127 127),Z1611⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1752,Z3455,(R (R (R Z5707 u36 36) u124 124) u127 127)⟩,⟨(R u76 Z470 76),(R Z2185 u108 108),Z3854,Z6196⟩,⟨Z899,(R (R Z2585 u54 54) u58 58),(R Z5237 u96 96),(R (R Z6807 u83 83) u88 88)⟩,⟨Z1326,(R u121 Z2963 121),(R Z5513 u96 96),Z1326⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1870 u104 104) u108 108),Z3568,(R Z5826 u124 124)⟩,⟨(R u76 Z573 76),(R (R Z2316 u46 46) u61 61),(R (R Z4989 u96 96) u124 124),(R Z6292 u119 119)⟩,⟨Z976,Z2673,(R (R Z5350 u96 96) u124 124),(R (R Z7141 u95 95) u108 108)⟩,⟨(R (R Z1393 u83 83) u95 95),(R u121 Z3059 121),Z5577,(R (R Z1393 u83 83) u95 95)⟩⟩,⟨⟨Z268,Z1968,Z3691,(R Z5866 u124 124)⟩,⟨(R Z650 u69 69),Z2401,(R Z5077 u84 84),(R Z6440 u83 83)⟩,⟨(R u85 Z1067 85),(R u126 Z2806 126),Z5427,(R u85 Z1067 85)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R u64 Z3219 64),(R (R Z5607 u96 96) u127 127),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z2089 57),Z3776,Z6008⟩,⟨(R u7 Z720 7),(R u57 Z2512 57),(R (R Z5146 u84 84) u124 124),(R (R Z6588 u95 95) u108 108)⟩,⟨(R Z1207 u23 23),(R u57 Z2940 57),(R Z5472 u127 127),(R Z1207 u23 23)⟩,⟨(R u64 Z1615 64),Z3351,(R (R Z5636 u96 96) u124 124),(R u64 Z1615 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1760,Z3498,(R Z5748 u124 124)⟩,⟨(R u76 Z480 76),Z2189,Z3864,Z6224⟩,⟨Z910,Z2611,(R Z5266 u124 124),(R Z6837 u88 88)⟩,⟨Z1338,(R u126 (R u121 Z2998 121) 126),(R Z5518 u96 96),Z1338⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1885,Z3589,(R Z5831 u127 127)⟩,⟨(R u76 Z583 76),Z2332,(R Z5034 u124 124),Z6328⟩,⟨Z980,Z2684,(R Z5402 u127 127),(R Z7531 u95 95)⟩,⟨Z1398,(R Z3095 u58 58),Z5581,Z1398⟩⟩,⟨⟨Z293,(R u7 Z1981 7),Z3712,(R Z5870 u127 127)⟩,⟨(R (R Z675 u30 30) u46 46),(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z5091 u84 84),(R (R Z6508 u88 88) u99 99)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R u126 Z2813 126),(R Z5433 u96 96),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u126 Z1544 126),(R u64 (R u62 Z3266 62) 64),(R Z5613 u96 96),(R u126 Z1544 126)⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z2117 121),Z3783,Z6036⟩,⟨(R Z779 u12 12),(R u121 Z2541 121),(R (R Z5170 u84 84) u124 124),(R Z6632 u99 99)⟩,⟨(R u57 Z1248 57),(R u57 Z2947 57),(R Z5487 u127 127),(R u57 Z1248 57)⟩,⟨(R u1 Z1672 1),Z3372,(R Z5644 u96 96),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1787 u36 36),Z3530,(R Z5784 u124 124)⟩,⟨Z485,(R Z2238 u108 108),Z3881,(R Z6252 u88 88)⟩,⟨(R Z916 u84 84),Z2637,(R (R Z5312 u124 124) u127 127),(R Z6950 u95 95)⟩,⟨Z1349,(R u57 Z3022 57),(R Z5541 u127 127),Z1349⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z1920 u69 69) u103 103),Z3620,(R Z5836 u127 127)⟩,⟨(R (R u76 Z595 76) u108 108),(R u126 Z2377 126),(R Z5052 u124 124),(R Z6352 u83 83)⟩,⟨Z989,(R (R Z2714 u84 84) u124 124),(R (R Z5417 u124 124) u127 127),(R Z7595 u83 83)⟩,⟨Z1405,(R u126 Z3197 126),(R Z5585 u127 127),Z1405⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R u7 Z1993 7),Z3733,Z5960⟩,⟨Z680,Z2463,(R (R Z5101 u84 84) u127 127),(R (R Z6532 u88 88) u119 119)⟩,⟨(R Z1128 u88 88),Z2827,(R Z5438 u96 96),(R Z1128 u88 88)⟩,⟨Z1557,(R u64 (R u62 Z3276 62) 64),(R Z5617 u96 96),Z1557⟩⟩,⟨⟨(R u65 Z418 65),(R u121 Z2128 121),Z3806,(R Z6100 u119 119)⟩,⟨Z811,(R u121 Z2550 121),(R (R Z5188 u84 84) u124 124),(R Z6656 u104 104)⟩,⟨(R u121 Z1271 121),(R u121 Z2955 121),(R Z5502 u127 127),(R u121 Z1271 121)⟩,⟨(R u65 Z1703 65),Z3385,(R (R Z5648 u96 96) u124 124),(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1741,Z3428,(R (R Z5661 u36 36) u124 124)⟩,⟨Z458,(R (R Z2161 u46 46) u58 58),Z3835,Z6180⟩,⟨Z879,(R (R Z2581 u54 54) u58 58),(R Z5220 u124 124),(R (R Z6688 u104 104) u119 119)⟩,⟨(R (R Z1311 u30 30) u58 58),(R u121 Z2960 121),(R (R Z5508 u124 124) u127 127),(R (R Z1311 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1865 u99 99) u104 104) u108 108),Z3563,(R Z5809 u124 124)⟩,⟨(R u76 Z523 76),(R (R Z2267 u12 12) u36 36),(R Z4964 u124 124),Z6272⟩,⟨Z971,Z2666,(R Z5341 u96 96),Z6995⟩,⟨(R Z1390 u95 95),(R u57 Z3033 57),(R Z5565 u127 127),(R Z1390 u95 95)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1928,Z3677,(R Z5861 u127 127)⟩,⟨(R (R Z646 u69 69) u79 79),(R u126 Z2391 126),(R (R Z5071 u84 84) u124 124),(R (R Z6424 u83 83) u99 99)⟩,⟨(R u85 Z1056 85),(R Z2766 u119 119),Z5423,(R u85 Z1056 85)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R u126 Z3208 126),(R Z5599 u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩⟩,⟨⟨(R u7 Z335 7),(R Z2055 u36 36),Z3756,(R Z5980 u83 83)⟩,⟨(R u7 Z710 7),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z5123 u84 84) u96 96),(R (R Z6576 u95 95) u99 99)⟩,⟨(R Z1203 u23 23),(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R Z5452 u36 36) u124 124),(R Z1203 u23 23)⟩,⟨Z1612,Z3322,(R (R Z5630 u96 96) u124 124),Z1612⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1753,Z3456,(R Z5730 u124 124)⟩,⟨Z476,(R Z2186 u108 108),Z3858,(R Z6200 u95 95)⟩,⟨Z907,(R (R Z2586 u54 54) u58 58),(R Z5241 u96 96),(R Z6808 u83 83)⟩,⟨Z1328,(R u121 Z2964 121),(R Z5515 u96 96),Z1328⟩⟩,⟨⟨(R u65 Z69 65),Z1871,Z3569,Z5828⟩,⟨(R u76 Z577 76),(R (R Z2318 u46 46) u61 61),(R (R Z4990 u96 96) u127 127),(R Z6300 u83 83)⟩,⟨Z977,Z2675,(R (R Z5351 u96 96) u127 127),(R (R Z7366 u95 95) u108 108)⟩,⟨Z1394,(R u121 Z3060 121),Z5578,Z1394⟩⟩,⟨⟨Z269,(R Z1971 u104 104),Z3707,(R Z5867 u127 127)⟩,⟨(R (R Z651 u69 69) u79 79),Z2413,(R (R Z5086 u84 84) u124 124),(R (R Z6448 u83 83) u119 119)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R u126 Z2807 126),Z5428,(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z1496 u95 95),(R u64 Z3220 64),(R Z5608 u96 96),(R Z1496 u95 95)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z2095 57),Z3778,(R Z6012 u104 104)⟩,⟨(R u7 Z722 7),(R u57 Z2518 57),(R (R Z5147 u84 84) u127 127),(R Z6592 u95 95)⟩,⟨Z1235,(R u57 Z2941 57),(R Z5479 u124 124),Z1235⟩,⟨Z1623,Z3352,(R (R Z5637 u96 96) u127 127),Z1623⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1761,Z3501,(R (R Z5752 u124 124) u127 127)⟩,⟨(R u76 Z481 76),Z2194,Z3866,(R Z6232 u119 119)⟩,⟨(R Z912 u84 84),Z2612,(R Z5290 u124 124),Z6846⟩,⟨Z1339,(R u57 Z3019 57),(R (R Z5519 u96 96) u124 124),Z1339⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1905,Z3591,Z5832⟩,⟨(R u76 Z584 76),Z2342,(R Z5045 u124 124),(R Z6332 u104 104)⟩,⟨Z982,Z2693,(R Z5406 u124 124),(R (R Z7578 u83 83) u88 88)⟩,⟨Z1399,(R u126 (R u121 Z3155 121) 126),(R Z5582 u124 124),Z1399⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u7 Z1984 7),Z3713,(R (R Z5871 u124 124) u127 127)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5093 u84 84),(R Z6512 u88 88)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u126 Z2816 126),(R Z5434 u96 96),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u126 Z1545 126),(R u64 (R u62 Z3267 62) 64),(R Z5614 u96 96),(R u126 Z1545 126)⟩⟩,⟨⟨Z387,(R u121 Z2119 121),Z3784,(R Z6052 u83 83)⟩,⟨(R Z780 u12 12),(R u121 Z2542 121),(R (R Z5181 u84 84) u124 124),(R (R Z6636 u99 99) u104 104)⟩,⟨(R u121 Z1265 121),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5497 u124 124),(R u121 Z1265 121)⟩,⟨(R u65 Z1692 65),Z3373,(R (R Z5645 u96 96) u124 124),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1788 u36 36),Z3531,(R (R Z5788 u124 124) u127 127)⟩,⟨Z486,(R (R Z2239 u99 99) u108 108),Z4603,Z6256⟩,⟨Z926,(R (R Z2660 u99 99) u119 119),(R Z5314 u96 96),Z6957⟩,⟨Z1358,(R u57 Z3029 57),(R Z5550 u127 127),Z1358⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1921 u69 69) u103 103),Z3642,(R (R Z5837 u124 124) u127 127)⟩,⟨(R (R u76 Z596 76) u108 108),(R u126 Z2380 126),(R Z5053 u127 127),(R Z6376 u99 99)⟩,⟨Z990,(R (R Z2717 u84 84) u124 124),(R Z5418 u96 96),(R Z7695 u88 88)⟩,⟨Z1407,(R u126 Z3198 126),(R (R Z5586 u124 124) u127 127),Z1407⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1995 7),Z3735,Z5964⟩,⟨Z683,Z2472,(R (R Z5113 u84 84) u124 124),(R Z6536 u95 95)⟩,⟨Z1193,Z2830,(R Z5439 u96 96),Z1193⟩,⟨Z1560,(R u64 (R u62 Z3277 62) 64),(R Z5619 u96 96),Z1560⟩⟩,⟨⟨(R u65 Z424 65),Z2131,Z3808,(R Z6120 u83 83)⟩,⟨(R u1 Z814 1),(R u121 Z2551 121),(R (R Z5190 u84 84) u124 124),(R Z6660 u108 108)⟩,⟨(R u121 Z1274 121),(R u121 Z2956 121),(R Z5504 u124 124),(R u121 Z1274 121)⟩,⟨(R u65 Z1704 65),Z3386,(R (R Z5649 u96 96) u127 127),(R u65 Z1704 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z1749,Z3451,(R (R Z5670 u36 36) u124 124)⟩,⟨Z459,Z2180,Z3837,(R Z6184 u83 83)⟩,⟨Z882,(R (R Z2582 u54 54) u58 58),(R Z5233 u124 124),(R Z6708 u119 119)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u121 Z2961 121),(R Z5511 u96 96),(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1866 u99 99) u104 104) u108 108),Z3564,(R (R Z5816 u124 124) u127 127)⟩,⟨(R u76 Z529 76),Z2295,(R Z4977 u124 124),(R Z6276 u104 104)⟩,⟨Z973,Z2668,(R Z5346 u96 96),(R Z7001 u95 95)⟩,⟨(R Z1391 u83 83),(R u57 Z3034 57),(R Z5575 u124 124),(R Z1391 u83 83)⟩⟩,⟨⟨Z247,(R (R Z1949 u46 46) u54 54),Z3679,(R (R Z5862 u124 124) u127 127)⟩,⟨(R (R Z647 u69 69) u79 79),(R u126 Z2393 126),(R Z5073 u84 84),(R Z6428 u83 83)⟩,⟨(R u85 Z1058 85),(R u126 Z2800 126),Z5425,(R u85 Z1058 85)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R u126 Z3209 126),(R Z5602 u96 96),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z2083,Z3763,(R Z5988 u88 88)⟩,⟨(R u7 Z713 7),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z5125 u84 84) u96 96) u124 124),(R Z6580 u95 95)⟩,⟨(R Z1205 u23 23),(R (R (R (R Z2928 u88 88) u104 104) u119 119) u128 128),(R Z5462 u124 124),(R Z1205 u23 23)⟩,⟨(R u64 Z1613 64),Z3326,(R (R Z5631 u96 96) u127 127),(R u64 Z1613 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1754,Z3469,(R Z5741 u124 124)⟩,⟨(R u76 Z478 76),Z2187,Z3859,(R Z6208 u99 99)⟩,⟨Z908,Z2607,(R (R Z5245 u96 96) u124 124),(R Z6816 u83 83)⟩,⟨Z1336,(R u126 (R u121 Z2996 121) 126),(R Z5516 u96 96),Z1336⟩⟩,⟨⟨(R u65 Z70 65),Z1873,Z3570,Z5829⟩,⟨(R u76 Z578 76),(R (R Z2320 u46 46) u61 61),(R Z5010 u124 124),(R Z6308 u88 88)⟩,⟨Z978,Z2677,(R Z5371 u124 124),(R (R Z7369 u95 95) u119 119)⟩,⟨Z1395,(R (R Z3069 u124 124) u127 127),(R Z5579 u124 124),Z1395⟩⟩,⟨⟨Z270,(R Z1974 u104 104),Z3708,(R (R Z5868 u124 124) u127 127)⟩,⟨Z652,Z2428,(R (R Z5087 u84 84) u127 127),(R Z6496 u88 88)⟩,⟨Z1076,(R u126 Z2809 126),(R Z5429 u124 124),Z1076⟩,⟨(R u126 Z1533 126),Z3231,(R Z5609 u96 96),(R u126 Z1533 126)⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z2112 121),Z3780,Z6020⟩,⟨(R u7 Z725 7),(R u121 Z2535 121),(R (R Z5156 u84 84) u127 127),(R (R Z6600 u95 95) u119 119)⟩,⟨(R u57 Z1239 57),(R u57 Z2945 57),(R Z5480 u127 127),(R u57 Z1239 57)⟩,⟨(R u64 Z1626 64),Z3353,(R (R Z5641 u96 96) u124 124),(R u64 Z1626 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1763,Z3505,(R Z5759 u124 124)⟩,⟨(R u76 Z482 76),Z2207,Z3868,Z6236⟩,⟨(R Z913 u84 84),Z2632,(R Z5305 u124 124),(R Z6948 u88 88)⟩,⟨Z1346,(R u57 Z3020 57),(R (R Z5520 u96 96) u127 127),Z1346⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1918 u103 103),Z3593,(R Z5833 u124 124)⟩,⟨(R u76 Z586 76),Z2344,(R Z5049 u124 124),Z6340⟩,⟨Z987,Z2698,(R Z5413 u124 124),(R (R Z7582 u83 83) u88 88)⟩,⟨Z1401,(R u126 (R u121 Z3156 121) 126),(R Z5583 u127 127),Z1401⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R u7 Z1987 7),Z3715,(R (R Z5872 u124 124) u127 127)⟩,⟨(R (R Z678 u30 30) u46 46),(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z5094 u84 84),(R (R Z6516 u88 88) u104 104)⟩,⟨(R u85 Z1108 85),(R u126 Z2818 126),(R Z5435 u96 96),(R u85 Z1108 85)⟩,⟨(R u126 Z1546 126),(R u64 (R u62 Z3268 62) 64),(R (R Z5615 u96 96) u124 124),(R u126 Z1546 126)⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z2121 121),Z3786,(R Z6060 u88 88)⟩,⟨(R Z783 u12 12),(R u121 Z2544 121),(R (R Z5182 u84 84) u127 127),(R Z6644 u99 99)⟩,⟨(R u121 Z1268 121),(R u121 Z2949 121),(R Z5498 u127 127),(R u121 Z1268 121)⟩,⟨(R u65 Z1694 65),Z3382,(R (R Z5646 u96 96) u127 127),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1790 u36 36),Z3534,(R Z5794 u124 124)⟩,⟨(R Z514 u12 12),(R (R Z2240 u99 99) u108 108),(R (R Z4919 u84 84) u124 124),(R Z6260 u95 95)⟩,⟨(R Z938 u23 23),(R (R Z2661 u83 83) u119 119),(R Z5325 u124 124),(R (R Z6962 u83 83) u95 95)⟩,⟨Z1363,(R u57 Z3030 57),(R Z5557 u124 124),Z1363⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R Z1922 u69 69),Z3645,(R (R Z5852 u124 124) u127 127)⟩,⟨Z599,(R u126 Z2386 126),(R Z5054 u124 124),(R (R Z6408 u83 83) u88 88)⟩,⟨Z992,(R (R Z2740 u54 54) u61 61),Z5420,(R (R (R Z7704 u88 88) u95 95) u119 119)⟩,⟨Z1409,(R u126 Z3199 126),(R (R (R Z5596 u36 36) u96 96) u124 124),Z1409⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1996 7),Z3737,Z5968⟩,⟨Z685,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z5116 u84 84) u96 96),Z6548⟩,⟨Z1195,Z2836,(R Z5440 u96 96),Z1195⟩,⟨Z1566,(R u64 (R u62 Z3279 62) 64),(R Z5622 u96 96),Z1566⟩⟩,⟨⟨(R u65 Z428 65),Z2136,Z3823,(R Z6136 u95 95)⟩,⟨(R u85 (R u65 Z843 65) 85),Z2560,(R (R Z5191 u84 84) u127 127),Z6664⟩,⟨(R u121 Z1277 121),(R u121 Z2957 121),(R Z5505 u127 127),(R u121 Z1277 121)⟩,⟨Z1712,Z3388,(R (R Z5650 u96 96) u124 124),Z1712⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13166 ok13166)
