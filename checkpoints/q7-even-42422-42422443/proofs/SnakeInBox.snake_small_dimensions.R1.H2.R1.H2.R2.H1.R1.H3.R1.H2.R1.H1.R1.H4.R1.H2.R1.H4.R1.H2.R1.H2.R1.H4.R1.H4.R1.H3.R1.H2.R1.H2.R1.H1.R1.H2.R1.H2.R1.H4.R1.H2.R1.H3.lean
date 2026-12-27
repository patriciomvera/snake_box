import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s18528 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134999473395925016) (lf 90117) (lf 90117)) (node (lf 3154452497) (lf 7748515291257270468616) (lf 3154452497) (lf 3154452497)) (lf 7047258149) (lf 3482023)) (node (node (lf 2885787659) (lf 774711500119310376) (lf 2885787659) (lf 2885787659)) (node (lf 614467) (lf 1044916484390027284) (lf 614467) (lf 614467)) (lf 1135037413930598572) (lf 819744752848519196)) (node (node (lf 14429642887) (lf 963870383332311094) (lf 14429642887) (lf 14429642887)) (node (lf 120410819158163) (lf 1044953867785797668) (lf 120410819158163) (lf 120410819158163)) (lf 68727732019293) (lf 1116999922186387510)) (node (node (lf 100617059377319) (lf 990899676537126980) (lf 100617059377319) (lf 100617059377319)) (lf 51133398278219) (lf 3309873) (lf 85769423388688))) (node (node (node (lf 1335443) (lf 1135007169977434136) (lf 1335443) (lf 1335443)) (node (lf 3422855189) (lf 8560235080896750436360) (lf 3422855189) (lf 3422855189)) (lf 16040927463) (lf 3383707)) (node (node (lf 9887652997285959254020) (lf 837761897184313384) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 126458200121538) (lf 7969876226739257507860) (lf 126458200121538) (lf 126458200121538)) (lf 16577880243) (lf 819747502097350696)) (node (node (lf 10537361555) (lf 138546787516494) (lf 10537361555) (lf 10537361555)) (node (lf 6241853525) (lf 8117450195821876772914) (lf 6241853525) (lf 6241853525)) (lf 2023663) (lf 117658683621454)) (node (node (lf 7046766601) (lf 1062977062656868447) (lf 7046766601) (lf 7046766601)) (lf 1567320846287716436) (lf 3293509) (lf 94563234840592))) (node (node (node (lf 13221568645) (lf 6346436651858344083484) (lf 13221568645) (lf 13221568645)) (node (lf 2039991) (lf 1062926485121433612) (lf 2039991) (lf 2039991)) (lf 136904835899561) (lf 107214866432016)) (node (node (lf 10035172900632860393480) (lf 9297942734051098345516) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1477237858288304136) (lf 8707908119275567382548) (lf 1477237858288304136) (lf 1477237858288304136)) (lf 8121147447) (lf 94568939372588)) (node (node (lf 10537361549) (lf 891789698409218060) (lf 10537361549) (lf 10537361549)) (node (lf 990909030104334484) (lf 8560181070686570725444) (lf 990909030104334484) (lf 990909030104334484)) (lf 3440913) (lf 981902379597906006)) (node (node (lf 8633913991695816810658) (lf 7969660047360073564168) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 16980353237) (lf 3457359) (lf 100063074762768))) (node (node (node (lf 1122313) (lf 9297942725255005323292) (lf 1122313) (lf 1122313)) (node (lf 1532077) (lf 8560181039900245147660) (lf 1532077) (lf 1532077)) (lf 16846250187) (lf 107214597963800)) (node (node (lf 5704458261) (lf 1116987273641852972) (lf 5704458261) (lf 5704458261)) (node (lf 1613965) (lf 1062947375842476068) (lf 1613965) (lf 1613965)) (lf 16712130793) (lf 981880387217866798)) (node (node (lf 1237135) (lf 115455096930340) (lf 1237135) (lf 1237135)) (node (lf 1108003719927611542) (lf 8707836089169320017990) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490079) (lf 85763786211344)) (node (node (lf 130303739125901) (lf 8117315064743311228936) (lf 130303739125901) (lf 130303739125901)) (lf 1876131) (lf 3277149) (lf 119854284357648)))) (node (node (node (node (lf 1106053) (lf 954857684640038936) (lf 1106053) (lf 1106053)) (node (lf 7583670313) (lf 8707745983091911983112) (lf 7583670313) (lf 7583670313)) (lf 827461) (lf 3375481)) (node (node (lf 10403029131) (lf 774711502401011752) (lf 10403029131) (lf 10403029131)) (node (lf 1663171) (lf 8707610881700160389140) (lf 1663171) (lf 1663171)) (lf 7449731119) (lf 107212853329948)) (node (node (lf 48930482233353) (lf 9298276005921082507318) (lf 48930482233353) (lf 48930482233353)) (node (lf 8043744303020015894674) (lf 7231889380094826070054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980484317) (lf 954865386523361338)) (node (node (lf 127005875364007) (lf 990900776048754758) (lf 127005875364007) (lf 127005875364007)) (lf 138003407855771) (lf 3424567) (lf 783718697226534928))) (node (node (node (lf 872488965) (lf 136347495546904) (lf 872488965) (lf 872488965)) (node (lf 169328146415636) (lf 8707908112678497615880) (lf 169328146415636) (lf 169328146415636)) (lf 16040911047) (lf 3506559)) (node (node (lf 11611119757) (lf 9150539916047970631720) (lf 11611119757) (lf 11611119757)) (node (lf 5973270597) (lf 7969885233938512265236) (lf 5973270597) (lf 5973270597)) (lf 1126035163082014898) (lf 954870334661230632)) (node (node (lf 14698111115) (lf 1135024762163953750) (lf 14698111115) (lf 14698111115)) (node (lf 51132995510293) (lf 8117459203021131530290) (lf 51132995510293) (lf 51132995510293)) (lf 8658034801) (lf 13087146062)) (node (node (lf 15637749897) (lf 6567671468958578475016) (lf 15637749897) (lf 15637749897)) (lf 1810651) (lf 3293511) (lf 94565516541968))) (node (node (node (lf 1105927) (lf 9150341751067296202780) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 7305676342096147333132) (lf 1531963) (lf 1531963)) (lf 1117020816129425576) (lf 117658683621392)) (node (node (lf 10403094675) (lf 9150404810258172526636) (lf 10403094675) (lf 10403094675)) (node (lf 12175256455500754599946) (lf 1044926379994693668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130803) (lf 963864889196724268)) (node (node (lf 990878240020267148) (lf 990868890211549196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 103366625961301253300994070) (lf 8117513256112264724548) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3424537) (lf 1135024764781297750)) (node (node (lf 1417261) (lf 765686706262540296) (lf 1417261) (lf 1417261)) (lf 778319) (lf 3227987) (lf 102262098051088))) (node (node (node (lf 2751602697) (lf 1116978477548552220) (lf 2751602697) (lf 2751602697)) (node (lf 16980074653) (lf 8707836057283482812428) (lf 16980074653) (lf 16980074653)) (lf 68727060930667) (lf 117658683621400)) (node (node (lf 85771907383428) (lf 9150404811357684154414) (lf 85771907383428) (lf 85771907383428)) (node (lf 1062970471896088716) (lf 990899676335603748) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 2056315) (lf 1135014320159031342)) (node (node (lf 2214797329) (lf 909818390569893926) (lf 2214797329) (lf 2214797329)) (node (lf 5973401625) (lf 8560280157574954451026) (lf 5973401625) (lf 5973401625)) (lf 3227941) (lf 100059182202896)) (node (node (lf 3154468903) (lf 7305676339897124077576) (lf 3154468903) (lf 3154468903)) (lf 1892515) (lf 3162467) (lf 1135043453861691408)))) (node (node (node (node (lf 1597573) (lf 1116987273641295896) (lf 1597573) (lf 1597573)) (node (lf 1369155862459154472) (lf 8117459179931387346952) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 15638241477) (lf 3539321)) (node (node (lf 13624369291) (lf 6862972514117985091624) (lf 13624369291) (lf 13624369291)) (node (lf 15369674949) (lf 7305712375291212873748) (lf 15369674949) (lf 15369674949)) (lf 7584211053) (lf 963877533110681628)) (node (node (lf 10330573011789929414664) (lf 9150548933142830039098) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1744981) (lf 7305793452179133595690) (lf 1744981) (lf 1744981)) (lf 1056863) (lf 981891933633462330)) (node (node (lf 1384489) (lf 990902975072010314) (lf 1384489) (lf 1384489)) (lf 1126020867820241050) (lf 3391803) (lf 954855485616750608))) (node (node (node (lf 1409392645) (lf 1135023662652096536) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503480342) (lf 8707529812508821061644) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 15503777959) (lf 13086425104)) (node (node (lf 5301739535) (lf 1116985074618597416) (lf 5301739535) (lf 5301739535)) (node (lf 5973270537) (lf 8560199058696801173524) (lf 5973270537) (lf 5973270537)) (lf 1024115) (lf 92369916395560)) (node (node (lf 51129237069837) (lf 909801897895477256) (lf 51129237069837) (lf 51129237069837)) (node (lf 117112149942421) (lf 8117540267814424346674) (lf 117112149942421) (lf 117112149942421)) (lf 3318163) (lf 963886881576763476)) (node (node (lf 90068884478223274941366282) (lf 8559919828922833928200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16980353243) (lf 3162443) (lf 837765192095219728))) (node (node (node (lf 10134560903) (lf 9150359765465805717532) (lf 10134560903) (lf 10134560903)) (node (lf 12550824107) (lf 7969795157547918180364) (lf 12550824107) (lf 12550824107)) (lf 7315742795) (lf 13087146000)) (node (node (lf 12013756563) (lf 94565516820524) (lf 12013756563) (lf 12013756563)) (node (lf 14698504331) (lf 1044928579017981988) (lf 14698504331) (lf 14698504331)) (lf 16577880247) (lf 1116987276527599660)) (node (node (lf 778273) (lf 882786897200971796) (lf 778273) (lf 778273)) (node (lf 119311441748119) (lf 8707836088069808390212) (lf 119311441748119) (lf 119311441748119)) (lf 3375389) (lf 1117012567442522202)) (node (node (lf 24741897609229) (lf 909801896485879816) (lf 24741897609229) (lf 24741897609229)) (lf 876647) (lf 3424599) (lf 136347495546896))) (node (node (node (lf 9195012228) (lf 963856089681149980) (lf 9195012228) (lf 9195012228)) (node (lf 16979959965) (lf 765693303332306964) (lf 16979959965) (lf 16979959965)) (lf 13429788193594314407980) (lf 13087146008)) (node (node (lf 954848892909928580) (lf 9297996778346138517550) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1728595) (lf 990900775847247908) (lf 1728595) (lf 1728595)) (lf 16980599027) (lf 107214598160438)) (node (node (lf 1368227) (lf 1062942977796333610) (lf 1368227) (lf 1368227)) (lf 66526426865689) (lf 3227943) (lf 119852807421968)) (node (node (lf 131403384938639) (lf 7305712368694143107080) (lf 131403384938639) (lf 131403384938639)) (lf 1990851) (lf 3211625) (lf 1116978477548142616)))) (node (node (node (node (lf 1597575) (lf 1116988373152940056) (lf 1597575) (lf 1597575)) (node (lf 1089973376620322978) (lf 8560199052099731406856) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7047274567) (lf 3416479)) (node (node (lf 15944059559941) (lf 7822239234749645635624) (lf 15944059559941) (lf 15944059559941)) (node (lf 5839118407) (lf 8560090972305744085012) (lf 5839118407) (lf 5839118407)) (lf 942163) (lf 1134996726765027356)) (node (node (lf 1946378259) (lf 116555749425230) (lf 1946378259) (lf 1946378259)) (node (lf 51132995624981) (lf 8707755008982864412714) (lf 51132995624981) (lf 51132995624981)) (lf 974943) (lf 1135009371618508858)) (node (node (lf 2751782921) (lf 1062964968028889170) (lf 2751782921) (lf 2751782921)) (lf 68725718605909) (lf 3547567) (lf 1134999473395925008))) (node (node (node (lf 4630683653) (lf 119854284357656) (lf 4630683653) (lf 4630683653)) (node (lf 12282290327) (lf 891789696731217932) (lf 12282290327) (lf 12282290327)) (lf 66528037642281) (lf 94568939094032)) (node (node (lf 95667109314694) (lf 7822203208151649861676) (lf 95667109314694) (lf 95667109314694)) (node (lf 7046995977) (lf 8117540251321749930004) (lf 7046995977) (lf 7046995977)) (lf 991317) (lf 783720904101576748)) (node (node (lf 10478164982626875817996) (lf 76972189581324) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 121510330671253) (lf 7453376426261984362564) (lf 121510330671253) (lf 121510330671253)) (lf 3244301) (lf 1117009268907638868)) (node (node (lf 129204361732267) (lf 6567707497755597504520) (lf 129204361732267) (lf 129204361732267)) (lf 14832803997) (lf 3293515) (lf 1135002771930857488))) (node (node (node (lf 13355835527) (lf 7895990175650529263644) (lf 13355835527) (lf 13355835527)) (node (lf 16845856939) (lf 7969876222341210996748) (lf 16845856939) (lf 16845856939)) (lf 16846266603) (lf 138551552344080)) (node (node (lf 1220629) (lf 9298113870836938735660) (lf 1220629) (lf 1220629)) (node (lf 1941707) (lf 909824986230177828) (lf 1941707) (lf 1941707)) (lf 9150697582724241866934) (lf 819750800632234030)) (node (node (lf 778263) (lf 91265840758820) (lf 778263) (lf 778263)) (node (lf 1108004270019068102) (lf 8560199086184591867974) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3522845) (lf 136352529055856)) (node (node (lf 7315234829) (lf 1062924286098178056) (lf 7315234829) (lf 7315234829)) (lf 1892581) (lf 3359067) (lf 1135023662652096528))) (node (node (node (lf 11275411588) (lf 9298275991627431346204) (lf 11275411588) (lf 11275411588)) (node (lf 516143) (lf 909808493555646484) (lf 516143) (lf 516143)) (lf 15906726061) (lf 138551552344088)) (node (node (lf 5838675991) (lf 1135002771931398190) (lf 5838675991) (lf 5838675991)) (node (lf 102158438020455122562727954) (lf 1062960569982205988) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203) (lf 981884785264377910)) (node (node (lf 88255274378863047984037892) (lf 909834881834975295) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16711885015) (lf 3326251) (lf 756690501989793808)) (node (node (lf 130853629116558) (lf 8560090965708674318344) (lf 130853629116558) (lf 130853629116558)) (lf 1876069) (lf 3342701) (lf 954855485616750616))))) (node (node (node (node (node (lf 90119) (lf 783720896249823256) (lf 90119) (lf 90119)) (node (lf 7583686697) (lf 7969876220142187741192) (lf 7583686697) (lf 7583686697)) (lf 893029) (lf 3309941)) (node (node (lf 5033271307) (lf 7822194198753371848744) (lf 5033271307) (lf 5033271307)) (node (lf 680003) (lf 1062930883167944724) (lf 680003) (lf 680003)) (lf 1957999) (lf 878301993364799516)) (node (node (lf 14429905047) (lf 9150548930943806783542) (lf 14429905047) (lf 14429905047)) (node (lf 133605361377491) (lf 1062968266563715108) (lf 133605361377491) (lf 133605361377491)) (lf 8389501021) (lf 1135014320695902262)) (node (node (lf 96218610196615) (lf 1044942872669577284) (lf 96218610196615) (lf 96218610196615)) (lf 104576584825608357357961242) (lf 3391797) (lf 1116978477548142608))) (node (node (node (lf 1597587) (lf 102262098051096) (lf 1597587) (lf 1597587)) (node (lf 417829) (lf 8560262102494514708488) (lf 417829) (lf 417829)) (lf 16577798375) (lf 3408255)) (node (node (lf 9887652997286160605188) (lf 9297996775047603634216) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 117661100425350) (lf 8117450179329202356244) (lf 117661100425350) (lf 117661100425350)) (lf 16846315731) (lf 878304193193394216)) (node (node (lf 10537361547) (lf 1117009263874408532) (lf 10537361547) (lf 10537361547)) (node (lf 5973385285) (lf 8560172053591711318066) (lf 5973385285) (lf 5973385285)) (lf 16779231470) (lf 117660831105102)) (node (node (lf 11342766217) (lf 5460866824533992112136) (lf 11342766217) (lf 11342766217)) (lf 1567303803656110108) (lf 3342661) (lf 954857684640038928))) (node (node (node (lf 10000375941) (lf 6420223628153316507676) (lf 10000375941) (lf 10000375941)) (node (lf 16711606441) (lf 7231871351402665394188) (lf 16711606441) (lf 16711606441)) (lf 136355080093924) (lf 10939383824)) (node (node (lf 1204243) (lf 7822239236948668891180) (lf 1204243) (lf 1204243)) (node (lf 1663051) (lf 801731996492808228) (lf 1663051) (lf 1663051)) (lf 7986798647) (lf 107213927071788)) (node (node (lf 10537312397) (lf 909804096918732812) (lf 10537312397) (lf 10537312397)) (node (lf 990910679573102740) (lf 8707755023276515573828) (lf 990910679573102740) (lf 990910679573102740)) (lf 3457297) (lf 117658683834454)) (node (node (lf 8633859947400709554314) (lf 8117233999950018412552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14832803997) (lf 3490127) (lf 1116992771199516688))) (node (node (node (lf 1677795335) (lf 7822239228152575868956) (lf 1677795335) (lf 1677795335)) (node (lf 1532061) (lf 8707754992490189996044) (lf 1532061) (lf 1532061)) (lf 16846250155) (lf 107214866432024)) (node (node (lf 5704491029) (lf 1135001672419770412) (lf 5704491029) (lf 5704491029)) (node (lf 1941725) (lf 891820483057057828) (lf 1941725) (lf 1941725)) (lf 16712130777) (lf 95668451278894)) (node (node (lf 10335993998) (lf 118753631862820) (lf 10335993998) (lf 10335993998)) (node (lf 1777753) (lf 8560280150977884684358) (lf 1777753) (lf 1777753)) (lf 3522847) (lf 92361661284368)) (node (node (lf 15906218125) (lf 8560036922513145774088) (lf 15906218125) (lf 15906218125)) (lf 1925351) (lf 3293533) (lf 1117012562409111568)))) (node (node (node (node (lf 1138821) (lf 963864884028997656) (lf 1138821) (lf 1138821)) (node (lf 7583670289) (lf 7453376393276635529224) (lf 7583670289) (lf 7583670289)) (lf 827429) (lf 3424633)) (node (node (lf 11476770955) (lf 9150359772062875484200) (lf 11476770955) (lf 11476770955)) (node (lf 1728707) (lf 6567806583544469602324) (lf 1728707) (lf 1728707)) (lf 16040943791) (lf 954852741669879836)) (node (node (lf 10330320810210796666888) (lf 1116994970222968890) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8929188018558074372242) (lf 7453367402570055188518) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139105000063196) (lf 954870335869190202)) (node (node (lf 8486285992611741450374) (lf 1062958370959122502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 138003407790235) (lf 3506487) (lf 819747494782369808))) (node (node (node (lf 1409359877) (lf 138546787237912) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 666609713080860684) (lf 1499191) (lf 1499191)) (lf 16040911015) (lf 3539327)) (node (node (lf 774704907278172292) (lf 9298113868637915480104) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7047012421) (lf 8117459186528457113620) (lf 7047012421) (lf 7047012421)) (lf 8121114709) (lf 963862690173468712)) (node (node (lf 14698373275) (lf 1135043453861691504) (lf 14698373275) (lf 14698373275)) (node (lf 6241820693) (lf 8560181060790966075442) (lf 6241820693) (lf 6241820693)) (lf 3187075) (lf 136352529055822)) (node (node (lf 127554691580040) (lf 7231754255613330292744) (lf 127554691580040) (lf 127554691580040)) (lf 16980353243) (lf 3375433) (lf 1116987273641295888))) (node (node (node (lf 4764803079) (lf 9297915703657241051164) (lf 4764803079) (lf 4764803079)) (node (lf 11584834533905444192282) (lf 8560054939110678544396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 136355080093864) (lf 117660831105040)) (node (node (lf 12013707411) (lf 9297978762848117375020) (lf 12013707411) (lf 12013707411)) (node (lf 12175328513094792527882) (lf 801734195516096548) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130791) (lf 981879287706239020)) (node (node (lf 270363) (lf 1044912086343999500) (lf 270363) (lf 270363)) (node (lf 103367511432038939215151126) (lf 8560235113882099269700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473689) (lf 1135024766928781398)) (node (node (lf 3020251173) (lf 801715503818375176) (lf 3020251173) (lf 3020251173)) (lf 1810649) (lf 3277139) (lf 1116994970222805008))) (node (node (node (lf 2751668233) (lf 954848890426392604) (lf 2751668233) (lf 2751668233)) (node (lf 1417373) (lf 8707854071681992327180) (lf 1417373) (lf 1417373)) (lf 68727060930661) (lf 117660831105048)) (node (node (lf 954848892909928580) (lf 9297978763947629002798) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12322920488879339946054) (lf 1044942872669356068) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8389615707) (lf 837769597188259894)) (node (node (lf 303139) (lf 1062940778773078054) (lf 303139) (lf 303139)) (node (lf 66526426882073) (lf 8707908156658962727000) (lf 66526426882073) (lf 66526426882073)) (lf 3309861) (lf 102258473893904)) (node (node (lf 96218744414351) (lf 8560054936911655288840) (lf 96218744414351) (lf 96218744414351)) (lf 1990891) (lf 3228003) (lf 756690501989793816)))) (node (node (node (node (lf 1138823) (lf 1135001672419213336) (lf 1138823) (lf 1138823)) (node (lf 3959873587) (lf 8560181037701221892104) (lf 3959873587) (lf 3959873587)) (lf 15906676933) (lf 3187075)) (node (node (lf 13624500363) (lf 783718701655769128) (lf 13624500363) (lf 13624500363)) (node (lf 14295801989) (lf 7453286327881157722132) (lf 14295801989) (lf 14295801989)) (lf 7584194665) (lf 981874339434151964)) (node (node (lf 10330573015638421454856) (lf 1116994970223247418) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5973385299) (lf 7453367404769078444074) (lf 5973385299) (lf 5973385299)) (lf 1007735) (lf 102265521045562)) (node (node (lf 2751782949) (lf 1044946171204460618) (lf 2751782949) (lf 2751782949)) (lf 1126020867820175514) (lf 3440955) (lf 963862685005709328))) (node (node (node (lf 2483134469) (lf 117655261069336) (lf 2483134469) (lf 2483134469)) (node (lf 12282388647) (lf 765688905285795852) (lf 12282388647) (lf 12282388647)) (lf 9076870068535266164902) (lf 107212852920336)) (node (node (lf 5301985295) (lf 1134999473396514856) (lf 5301985295) (lf 5301985295)) (node (lf 7047012361) (lf 7969939277134040809492) (lf 7047012361) (lf 7047012361)) (lf 8389599317) (lf 107213658914856)) (node (node (lf 51129237020685) (lf 990866691188293640) (lf 51129237020685) (lf 51129237020685)) (node (lf 121510599237829) (lf 8560262125584258891826) (lf 121510599237829) (lf 121510599237829)) (lf 3326211) (lf 981901280086278228)) (node (node (lf 90068884532266470469812234) (lf 8707493781512778776584) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14832853149) (lf 3195211) (lf 954858784151683088))) (node (node (node (lf 11208302727) (lf 6715398554930970476572) (lf 11208302727) (lf 11208302727)) (node (lf 12550824091) (lf 8560090967907697573900) (lf 12550824091) (lf 12550824091)) (lf 7315742763) (lf 136350381572112)) (node (node (lf 14161240211) (lf 1116987273641574444) (lf 14161240211) (lf 14161240211)) (node (lf 1053962173196812426) (lf 1062942977795899428) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577781975) (lf 1116999921515298860)) (node (node (lf 221199) (lf 909808494965243924) (lf 221199) (lf 221199)) (node (lf 135804250415303) (lf 8560280149878373056580) (lf 135804250415303) (lf 135804250415303)) (lf 3391773) (lf 1135026963804553306)) (node (node (lf 59926403964941) (lf 972852292208590856) (lf 59926403964941) (lf 59926403964941)) (lf 942183) (lf 3473751) (lf 138546787237904))) (node (node (node (lf 92368171745412) (lf 9150548916650155622428) (lf 92368171745412) (lf 92368171745412)) (node (lf 138550948757660) (lf 801722100888141844) (lf 138550948757660) (lf 138550948757660)) (lf 13429788191944845590572) (lf 136347495194648)) (node (node (lf 116558702747780) (lf 1116988373153202222) (lf 116558702747780) (lf 116558702747780)) (node (lf 50033618231379) (lf 1044943972181000228) (lf 50033618231379) (lf 50033618231379)) (lf 16980599019) (lf 954863187500105782)) (node (node (lf 1400995) (lf 882803389875388466) (lf 1400995) (lf 1400995)) (lf 8120901657) (lf 3309863) (lf 7516389392)) (node (node (lf 96218677297294) (lf 7748434226463977652232) (lf 96218677297294) (lf 96218677297294)) (lf 1990819) (lf 3178861) (lf 774711497837576216)))) (node (node (node (node (lf 1204363) (lf 1135002771930857496) (lf 1204363) (lf 1204363)) (node (lf 1089971177395601554) (lf 8707773004689676255240) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7047274535) (lf 3506557)) (node (node (lf 24740957921293) (lf 819747498674798632) (lf 24740957921293) (lf 24740957921293)) (node (lf 6912860231) (lf 8707664924895688933396) (lf 6912860231) (lf 6912860231)) (lf 942131) (lf 1135014318951071772)) (node (node (lf 3959660571) (lf 1117009263874179150) (lf 3959660571) (lf 3959660571)) (node (lf 5704933445) (lf 8707908131370195288106) (lf 5704933445) (lf 5704933445)) (lf 115457138689183988937637950) (lf 1135014320964337722)) (node (node (lf 7046766631) (lf 990910671653404760) (lf 7046766631) (lf 7046766631)) (lf 51133398294557) (lf 3178821) (lf 783720896249823248))) (node (node (node (lf 4630814725) (lf 136347495825432) (lf 4630814725) (lf 4630814725)) (node (lf 16577388711) (lf 909804095509135372) (lf 16577388711) (lf 16577388711)) (lf 7584161833) (lf 107213926793232)) (node (node (lf 1140973581) (lf 7895990184446622285868) (lf 1140973581) (lf 1140973581)) (node (lf 7047159817) (lf 8560262109091584475156) (lf 7047159817) (lf 7047159817)) (lf 1024085) (lf 819749701120606252)) (node (node (lf 10478164982626875768844) (lf 765688908842614796) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 990910679573217476) (lf 7748524331441874059332) (lf 990910679573217476) (lf 990910679573217476)) (lf 3293453) (lf 1135023665269669972)) (node (node (lf 102815948431499) (lf 7231790284410349322248) (lf 102815948431499) (lf 102815948431499)) (lf 2072797) (lf 3342667) (lf 100060793061392))) (node (node (node (lf 11208417415) (lf 8043564128240474112028) (lf 11208417415) (lf 11208417415)) (node (lf 16845856923) (lf 8117450174931155845132) (lf 16845856923) (lf 16845856923)) (lf 15906726059) (lf 107212852920344)) (node (node (lf 1946329107) (lf 963864885774172204) (lf 1946329107) (lf 1946329107)) (node (lf 1663117) (lf 972875381952888868) (lf 1663117) (lf 1663117)) (lf 8121032793) (lf 837765199141748782)) (node (node (lf 86441664369572614215221262) (lf 107758515421220) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972895731106496662) (lf 8117513257211776352326) (lf 972895731106496662) (lf 972895731106496662)) (lf 3359007) (lf 138549404860528)) (node (node (lf 59926403915789) (lf 6567788562548890320904) (lf 59926403915789) (lf 59926403915789)) (lf 1925349) (lf 3391835) (lf 117655261069328))) (node (node (node (lf 1138699) (lf 6420241649148895789096) (lf 1138699) (lf 1138699)) (node (lf 1597507) (lf 945837291111481364) (lf 1597507) (lf 1597507)) (lf 16980484325) (lf 878294296783290396)) (node (node (lf 3691175943) (lf 9298276001523035996206) (lf 3691175943) (lf 3691175943)) (node (lf 120410953392339) (lf 990907372917112868) (lf 120410953392339) (lf 120410953392339)) (lf 16846119099) (lf 981891933365026870)) (node (node (lf 1368103) (lf 909834883244310596) (lf 1368103) (lf 1368103)) (lf 16711885013) (lf 3178801) (lf 774704900767711248)) (node (node (lf 3154485289) (lf 8707664918298619166728) (lf 3154485289) (lf 3154485289)) (lf 7315726437) (lf 3285391) (lf 963862685005709336))))) (node (node (node (node (node (lf 155659) (lf 819749693805658136) (lf 155659) (lf 155659)) (node (lf 7583686673) (lf 8117450172732132589576) (lf 7583686673) (lf 7583686673)) (lf 7315693637) (lf 3252619)) (node (node (lf 5033517067) (lf 7895981175048344272936) (lf 5033517067) (lf 5033517067)) (node (lf 1614019) (lf 6567788569145960087572) (lf 1614019) (lf 1614019)) (lf 7584211023) (lf 837759151358033948)) (node (node (lf 963870385950048390) (lf 1116992771199991862) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 133605092909203) (lf 1044956066809085988) (lf 133605092909203) (lf 133605092909203)) (lf 14020102025499227553884) (lf 102265520767034)) (node (node (lf 127005338443943) (lf 1062957271447494724) (lf 127005338443943) (lf 127005338443943)) (lf 121510733439131) (lf 3359031) (lf 1134992876326060048))) (node (node (node (lf 7158066364012550996100) (lf 1116994970222805016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417813) (lf 8707836055084459556872) (lf 417813) (lf 417813)) (lf 15638257863) (lf 3441023)) (node (node (lf 11610988683) (lf 1116985074618318888) (lf 11610988683) (lf 11610988683)) (node (lf 126457193447558) (lf 8560172037099036901396) (lf 126457193447558) (lf 126457193447558)) (lf 16846315699) (lf 92369916117032)) (node (node (lf 14698127515) (lf 1135023662652325972) (lf 14698127515) (lf 14698127515)) (node (lf 5973385237) (lf 8707746006181656166450) (lf 5973385237) (lf 5973385237)) (lf 8658067577) (lf 119857706909774)) (node (node (lf 15637749927) (lf 630578717038575624) (lf 15637749927) (lf 15637749927)) (lf 1567320846287716380) (lf 3162439) (lf 963864884028997648))) (node (node (node (lf 13221601413) (lf 7822176177757792567324) (lf 13221601413) (lf 13221601413)) (node (lf 2039977) (lf 8560036924712169029644) (lf 2039977) (lf 2039977)) (lf 1117020816129425576) (lf 13086867472)) (node (node (lf 5570453523) (lf 7896026213243641315372) (lf 5570453523) (lf 5570453523)) (node (lf 58829979639883) (lf 882796790993436708) (lf 58829979639883) (lf 58829979639883)) (lf 7986667575) (lf 954857689941966892)) (node (node (lf 14832345237) (lf 945832893937762316) (lf 14832345237) (lf 14832345237)) (node (lf 1761367) (lf 8560199085085080240196) (lf 1761367) (lf 1761367)) (lf 3375385) (lf 117660831318102)) (node (node (lf 8633913990596238000266) (lf 8559955857719852957704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 778331) (lf 3539279) (lf 1135007169977434128))) (node (node (node (lf 22541666230281) (lf 837755300114546716) (lf 22541666230281) (lf 22541666230281)) (node (lf 2072763) (lf 8560199054298754662412) (lf 2072763) (lf 2072763)) (lf 15772246187) (lf 13086867480)) (node (node (lf 117108525670547) (lf 9298276000423524368428) (lf 117108525670547) (lf 117108525670547)) (node (lf 1810573) (lf 945863679390810148) (lf 1810573) (lf 1810573)) (lf 16712016089) (lf 1116988376039227438)) (node (node (lf 2214830105) (lf 120952655151140) (lf 2214830105) (lf 2214830105)) (node (lf 5973401685) (lf 8707908146763358076998) (lf 5973401685) (lf 5973401685)) (lf 3178789) (lf 94560952975376)) (node (node (lf 129753983303820) (lf 8707610875103090622472) (lf 129753983303820) (lf 129753983303820)) (lf 1990887) (lf 3318163) (lf 136347495825424)))) (node (node (node (node (lf 1204357) (lf 981879282806915096) (lf 1204357) (lf 1204357)) (node (lf 7583637521) (lf 7748524298456525225992) (lf 7583637521) (lf 7583637521)) (lf 6778560549) (lf 3449251)) (node (node (lf 11476787339) (lf 9297933724652820332584) (lf 11476787339) (lf 11476787339)) (node (lf 1613893) (lf 8707628896098669903892) (lf 1613893) (lf 1613893)) (lf 16040911023) (lf 954870333855924252)) (node (node (lf 84628054144109948558278664) (lf 954865383100809274) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8929206032956583854226) (lf 8707745999584586399782) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1056891) (lf 963872585778118714)) (node (node (lf 8486322021408760414342) (lf 945866978798223434) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1126020867820241098) (lf 3522871) (lf 837761893560287248))) (node (node (node (lf 2483101701) (lf 116555749425176) (lf 2483101701) (lf 2483101701)) (node (lf 11437260579116744491030) (lf 6567707499954620760076) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16577781959) (lf 13086515224)) (node (node (lf 1171471) (lf 963862686750916648) (lf 1171471) (lf 1171471)) (node (lf 4765294601) (lf 8560181044298291658772) (lf 4765294601) (lf 4765294601)) (lf 991347) (lf 963877533915988008)) (node (node (lf 8043618171440365453450) (lf 74773166325768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5704818709) (lf 8560199075189475590194) (lf 5704818709) (lf 5704818709)) (lf 3219847) (lf 138551552344142)) (node (node (lf 1400875) (lf 7305541231908302716936) (lf 1400875) (lf 1400875)) (lf 14832853149) (lf 3424585) (lf 1135001672419213328))) (node (node (node (lf 4765048839) (lf 6715389547731715719196) (lf 4765048839) (lf 4765048839)) (node (lf 11585104751532957909018) (lf 8707628891700623392780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 136355080077480) (lf 119859854393360)) (node (node (lf 14161191059) (lf 837764096207568940) (lf 14161191059) (lf 14161191059)) (node (lf 12175328519691862294538) (lf 891806189405683748) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16712130775) (lf 94568939651116)) (node (node (lf 270359) (lf 1062926485121916940) (lf 270359) (lf 270359)) (node (lf 103367511432038939215052822) (lf 8117540277710028996676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490073) (lf 119857707090010)) (node (node (lf 3020251149) (lf 882780298319003656) (lf 3020251149) (lf 3020251149)) (lf 1802456) (lf 3359063) (lf 1135009369000722448))) (node (node (node (lf 79790579942186610048679940) (lf 9150539909450900865052) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2072749) (lf 8707908114877520871436) (lf 2072749) (lf 2072749)) (lf 68727060930605) (lf 119859854393368)) (node (node (lf 116558702747794) (lf 837765195719196718) (lf 116558702747794) (lf 116558702747794)) (node (lf 12322920488879339945998) (lf 1062957271447273508) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389615675) (lf 878304194132918326)) (node (node (lf 319523) (lf 882798991828877354) (lf 319523) (lf 319523)) (lf 8120901717) (lf 3326245) (lf 5234688016)) (node (node (lf 131403384971431) (lf 8707628889501600137224) (lf 131403384971431) (lf 131403384971431)) (lf 1925315) (lf 3260771) (lf 774704900767711256)))) (node (node (node (node (lf 1204359) (lf 819750793317302296) (lf 1204359) (lf 1204359)) (node (lf 7718002739) (lf 8707754990291166740488) (lf 7718002739) (lf 7718002739)) (lf 129757943210180) (lf 3219847)) (node (node (lf 1155085) (lf 9150368779262130241576) (lf 1155085) (lf 1155085)) (node (lf 1026937276495052932) (lf 7969795161945964691476) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8657969261) (lf 107212853608476)) (node (node (lf 10330573015638421438472) (lf 1135009369001164858) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 51132995625029) (lf 8560172049193664806954) (lf 51132995625029) (lf 51132995625029)) (lf 1007711) (lf 107214866874426)) (node (node (lf 22542605918217) (lf 1062960569982378058) (lf 22542605918217) (lf 22542605918217)) (lf 1126020317460381850) (lf 3506491) (lf 92366493253648))) (node (node (node (lf 4630618117) (lf 1117010363385823256) (lf 4630618117) (lf 4630618117)) (node (lf 12282388631) (lf 801717702841630732) (lf 12282388631) (lf 12282388631)) (lf 1908841) (lf 92369915805712)) (node (node (lf 11745222795) (lf 9298275998224501112872) (lf 11745222795) (lf 11745222795)) (node (lf 7047159877) (lf 8117513229723985657876) (lf 7047159877) (lf 7047159877)) (lf 1024121) (lf 1116999921246863400)) (node (node (lf 10477894764999764770828) (lf 1062924286098661384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 121510599237781) (lf 8707836078174203740210) (lf 121510599237781) (lf 121510599237781)) (lf 3293449) (lf 116559172206676)) (node (node (lf 102816082665643) (lf 666607514057605128) (lf 102816082665643) (lf 102816082665643)) (lf 1810645) (lf 3244363) (lf 95665028186128))) (node (node (node (lf 13355786375) (lf 6862972507520915324956) (lf 13355786375) (lf 13355786375)) (node (lf 16845856947) (lf 8707664920497642422284) (lf 16845856947) (lf 16845856947)) (lf 7181262891) (lf 136352529055760)) (node (node (lf 14161436819) (lf 954857686519414828) (lf 14161436819) (lf 14161436819)) (node (lf 1663173) (lf 882803388063301668) (lf 1663173) (lf 1663173)) (lf 16577781943) (lf 1135001675037114412)) (node (node (lf 778267) (lf 990873288258060308) (lf 778267) (lf 778267)) (node (lf 119311441649815) (lf 8707854102468317904964) (lf 119311441649815) (lf 119311441649815)) (lf 3440925) (lf 1135026965952036954)) (node (node (lf 3020201997) (lf 990866690986508296) (lf 3020201997) (lf 3020201997)) (lf 942187) (lf 3490135) (lf 116555749425168))) (node (node (node (lf 92368171745412) (lf 1116978477548830748) (lf 92368171745412) (lf 92368171745412)) (node (lf 516155) (lf 882786895388770324) (lf 516155) (lf 516155)) (lf 13429788193594314358828) (lf 136347495456792)) (node (node (lf 1237015) (lf 9150548926545760272430) (lf 1237015) (lf 1237015)) (node (lf 102158438020456222141603906) (lf 1062958370958917668) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599003) (lf 954870335600754742)) (node (node (lf 1466531) (lf 990889780932476978) (lf 1466531) (lf 1466531)) (lf 14564384981) (lf 3162411) (lf 136347495104528)) (node (node (lf 130853629149350) (lf 7969795155348894924808) (lf 130853629149350) (lf 130853629149350)) (lf 1597603) (lf 3244397) (lf 783718697226534936)))) (node (node (node (node (lf 1335435) (lf 100063074762776) (lf 1335435) (lf 1335435)) (node (lf 1089973376418857106) (lf 7969939270536971042824) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7986798663) (lf 3539325)) (node (node (lf 9887652990688889487364) (lf 9297978760649094119464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 5302181895) (lf 7305793440084505690132) (lf 5302181895) (lf 5302181895)) (lf 7718199347) (lf 878296496611885096)) (node (node (lf 6107144219) (lf 1117010363385823310) (lf 6107144219) (lf 6107144219)) (node (lf 46734814781461) (lf 7305793456577180106802) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 116559171977294)) (node (node (lf 2751766537) (lf 1062968266563772504) (lf 2751766537) (lf 2751766537)) (lf 68725718605853) (lf 3227973) (lf 819749693805658128))) (node (node (node (lf 9463472261) (lf 138546787516440) (lf 9463472261) (lf 9463472261)) (node (lf 1107986125593821334) (lf 972854491231846412) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 8121032745) (lf 100066497314832)) (node (node (lf 1140973577) (lf 783720900679024684) (lf 1140973577) (lf 1140973577)) (node (lf 1477229060987322376) (lf 8707836061681529323540) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 13724936103172049240148) (lf 878301994438541356)) (node (node (lf 86322065875085) (lf 801717705861644300) (lf 86322065875085) (lf 86322065875085)) (node (lf 990910679573217428) (lf 7969885260326791331908) (lf 990910679573217428) (lf 990910679573217428)) (lf 3326221) (lf 1135023667417153620)) (node (node (lf 129205167055019) (lf 7305577260705321746440) (lf 129205167055019) (lf 129205167055019)) (lf 1810589) (lf 3359055) (lf 954863182198259728))) (node (node (node (lf 13355901063) (lf 783712104586002460) (lf 13355901063) (lf 13355901063)) (node (lf 138001260109979) (lf 8560172032700990390284) (lf 138001260109979) (lf 138001260109979)) (lf 16040943819) (lf 107213926793240)) (node (node (lf 1946361877) (lf 9150548925446248644652) (lf 1946361877) (lf 1946361877)) (node (lf 1810629) (lf 990889780730806308) (lf 1810629) (lf 1810629)) (lf 13872528070710259417176) (lf 954858789453594670)) (node (node (lf 1269911) (lf 108858027065380) (lf 1269911) (lf 1269911)) (node (lf 1108004270019068054) (lf 8560235114981610897478) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3408159) (lf 138551552344176)) (node (node (lf 11611234445) (lf 7231871349203642138632) (lf 11611234445) (lf 11611234445)) (lf 1990885) (lf 3178845) (lf 1117010363385823248))) (node (node (node (lf 1006739467) (lf 6715389554328785485864) (lf 1006739467) (lf 1006739467)) (node (lf 565315) (lf 972858889278357524) (lf 565315) (lf 565315)) (lf 15906676909) (lf 878296495806578716)) (node (node (lf 5838921751) (lf 1116992771199713334) (lf 5838921751) (lf 5838921751)) (node (lf 133605092925651) (lf 1062964968028782628) (lf 133605092925651) (lf 133605092925651)) (lf 9298289549712696230074) (lf 100066497790006)) (node (node (lf 88859811084653856798556166) (lf 945863680263340100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 136354006221012) (lf 3211569) (lf 783712100156669968)) (node (node (lf 3154485265) (lf 7305793433487435923464) (lf 3154485265) (lf 3154485265)) (lf 860261) (lf 3441009) (lf 92366493253656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94563234840600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020234769) (lf 8560172030501967134728) (lf 3020234769) (lf 3020234769)) (lf 7315693605) (lf 3309943)) (node (node (lf 9597722763) (lf 8043555127638289121320) (lf 9597722763) (lf 9597722763)) (node (lf 1630403) (lf 8560036929110215540756) (lf 1630403) (lf 1630403)) (lf 7584210991) (lf 89620667285532)) (node (node (lf 48929945346057) (lf 1135007169977909302) (lf 48929945346057) (lf 48929945346057)) (node (lf 8929206034056162730178) (lf 1062977062656868388) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599021) (lf 107214866595898)) (node (node (lf 100617059360903) (lf 909835982755938374) (lf 100617059360903) (lf 100617059360903)) (lf 120410684874907) (lf 3408183) (lf 774711497837576208))) (node (node (node (lf 1089541) (lf 7516831768) (lf 1089541) (lf 1089541)) (node (lf 303125) (lf 8560280116893024223240) (lf 303125) (lf 303125)) (lf 15638257831) (lf 3473791)) (node (node (lf 10537246853) (lf 954855487496159272) (lf 10537246853) (lf 10537246853)) (node (lf 1035945575395639430) (lf 7748524305053594992660) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16309182643) (lf 107213658636328)) (node (node (lf 14698111123) (lf 1117010363386036310) (lf 14698111123) (lf 14698111123)) (node (lf 6241820741) (lf 7969885250431186681906) (lf 6241820741) (lf 6241820741)) (lf 8658067569) (lf 119859854393422)) (node (node (lf 128104447402121) (lf 6272523563778688778248) (lf 128104447402121) (lf 128104447402121)) (lf 14832853205) (lf 3211591) (lf 981879282806915088))) (node (node (node (lf 13221666949) (lf 756690506821730332) (lf 13221666949) (lf 13221666949)) (node (lf 16644489384) (lf 8707610877302113878028) (lf 16644489384) (lf 16644489384)) (lf 128108541542568) (lf 116561319460880)) (node (node (lf 10134659219) (lf 819749697698054188) (lf 10134659219) (lf 10134659219)) (node (lf 12175328519692063694914) (lf 972868784883023908) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 113038991888536552793096246) (lf 954870334929666092)) (node (node (lf 14832345229) (lf 972854491702034444) (lf 14832345229) (lf 14832345229)) (node (lf 65426780905495) (lf 7969939303522319876164) (lf 65426780905495) (lf 65426780905495)) (lf 3408153) (lf 1117010368419266646)) (node (node (lf 8633913991695749628042) (lf 747672307484622856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 778327) (lf 3162451) (lf 954865381221548048))) (node (node (node (lf 1677860873) (lf 85769423798300) (lf 1677860873) (lf 1677860873)) (node (lf 12550774941) (lf 8560262104693537964044) (lf 12550774941) (lf 12550774941)) (lf 1941613) (lf 116561319460888)) (node (node (lf 117108525670533) (lf 819750797209681966) (lf 117108525670533) (lf 117108525670533)) (node (lf 1941645) (lf 972885277557686308) (lf 1941645) (lf 1941645)) (lf 136905708339416) (lf 1135002774548742190)) (node (node (lf 2214830097) (lf 129749620613156) (lf 2214830097) (lf 2214830097)) (node (lf 8120901719) (lf 8117540285406610391122) (lf 8120901719) (lf 8120901719)) (lf 3195173) (lf 95660598820880)) (node (node (lf 1433647) (lf 7231889363602151653384) (lf 1433647) (lf 1433647)) (lf 1892547) (lf 3514795) (lf 138546787516432)))) (node (node (node (node (lf 1335429) (lf 94565516541976) (lf 1335429) (lf 1335429)) (node (lf 1369119578441187344) (lf 7969885227341442498568) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 15906709733) (lf 3506553)) (node (node (lf 11476885643) (lf 6715398561528040243240) (lf 11476885643) (lf 11476885643)) (node (lf 11953940565910645915652) (lf 7231925398996240449556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407344877742) (lf 963859940924637212)) (node (node (lf 10330573015638421454868) (lf 9150539925943575281722) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8929206034056095482002) (lf 8560262118987189125158) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056887) (lf 981886984287633466)) (node (node (lf 8486322024707295297670) (lf 972888576562495562) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 990912328639266970) (lf 3359035) (lf 92364211552272))) (node (node (node (lf 4630585349) (lf 1117009263874179096) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578646) (lf 8559955859918876213260) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16577781927) (lf 117658683621443)) (node (node (lf 3154255887) (lf 9150548923247225389096) (lf 3154255887) (lf 3154255887)) (node (lf 7047159879) (lf 8707754996888236507156) (lf 7047159879) (lf 7047159879)) (lf 8389550165) (lf 981891932425502760)) (node (node (lf 1286173) (lf 882780300131205128) (lf 1286173) (lf 1286173)) (node (lf 119311307530389) (lf 8707773027779420438578) (lf 119311307530389) (lf 119311307530389)) (lf 3285391) (lf 963886879429279828)) (node (node (lf 32438747504683) (lf 7969624018563054534664) (lf 32438747504683) (lf 32438747504683)) (lf 121510733455517) (lf 3457353) (lf 819750793317302288))) (node (node (node (lf 9597689991) (lf 774704905331245084) (lf 9597689991) (lf 9597689991)) (node (lf 11585104751532957843482) (lf 7231925394598193938444) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1925227) (lf 10939662352)) (node (node (lf 12013723795) (lf 9150422824656682041388) (lf 12013723795) (lf 12013723795)) (node (lf 99740291233317385788735498) (lf 909820588183601188) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880279) (lf 107213927350316)) (node (node (lf 270351) (lf 81370236092436) (lf 270351) (lf 270351)) (node (lf 119311441748167) (lf 8560262135479863541828) (lf 119311441748167) (lf 119311441748167)) (lf 3522841) (lf 119859854573658)) (node (node (lf 7315234859) (lf 891787497707962376) (lf 7315234859) (lf 7315234859)) (lf 876645) (lf 3408215) (lf 7516831760))) (node (node (node (lf 92368171745412) (lf 9298113862040845713436) (lf 92368171745412) (lf 92368171745412)) (node (lf 2072733) (lf 747678904554389524) (lf 2072733) (lf 2072733)) (lf 13429734148749317144620) (lf 10939662360)) (node (node (lf 116558232961156) (lf 9150422825756193669166) (lf 116558232961156) (lf 116558232961156)) (node (lf 12322920488879339913230) (lf 972886377069330468) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8255135803) (lf 100066497511478)) (node (node (lf 352291) (lf 990885382885965866) (lf 352291) (lf 352291)) (lf 5973385241) (lf 3162407) (lf 116553869885456)) (node (node (lf 131403384971407) (lf 7231925392399170682888) (lf 131403384971407) (lf 131403384971407)) (lf 1925283) (lf 3342691) (lf 85769423388696)))) (node (node (node (node (lf 1335431) (lf 95665028186136) (lf 1335431) (lf 1335431)) (node (lf 837769598262853778) (lf 8117477194329896861704) (lf 837769598262853778) (lf 837769598262853778)) (lf 1892455) (lf 3375485)) (node (node (lf 15944059559947) (lf 9297942731852075089960) (lf 15944059559947) (lf 15944059559947)) (node (lf 1630279) (lf 8117369114535909539860) (lf 1630279) (lf 1630279)) (lf 13577380161132323242088) (lf 1116999920441557020)) (node (node (lf 1269787) (lf 9298276008120105762874) (lf 1269787) (lf 1269787)) (node (lf 6241820755) (lf 8560181056392919564330) (lf 6241820755) (lf 6241820755)) (lf 974959) (lf 1116999922454822970)) (node (node (lf 57727112241189) (lf 990907373118521426) (lf 57727112241189) (lf 57727112241189)) (lf 1810525) (lf 3350935) (lf 1116985074618007568))) (node (node (node (lf 2483200005) (lf 1135024762163740696) (lf 2483200005) (lf 2483200005)) (node (lf 16577388723) (lf 882782497342259212) (lf 16577388723) (lf 16577388723)) (lf 8121098345) (lf 107213658325008)) (node (node (lf 11745222791) (lf 6715398563727063498796) (lf 11745222791) (lf 11745222791)) (node (lf 5973254153) (lf 8560235087493820203028) (lf 5973254153) (lf 5973254153)) (lf 8121000021) (lf 1135014319756378152)) (node (node (lf 10478164982626875818004) (lf 666609717040283660) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 119311307415701) (lf 8707908135768241799218) (lf 119311307415701) (lf 119311307415701)) (lf 3178765) (lf 116561319690324)) (node (node (lf 96218878664843) (lf 6124985639985762959368) (lf 96218878664843) (lf 96218878664843)) (lf 16980353237) (lf 3260747) (lf 1116988373152940048))) (node (node (node (lf 11208351879) (lf 7822203199355556839452) (lf 11208351879) (lf 11208351879)) (node (lf 12550758555) (lf 7305793435686459179020) (lf 12550758555) (lf 12550758555)) (lf 16040960235) (lf 138549404860432)) (node (node (lf 7748434236364146507923) (lf 9150539918246993887276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1810635) (lf 891810587452260388) (lf 1810635) (lf 1810635)) (lf 16577650871) (lf 1135014320024813612)) (node (node (lf 188431) (lf 1062930883168428052) (lf 188431) (lf 188431)) (node (lf 135804250415255) (lf 8707908145663846449220) (lf 135804250415255) (lf 135804250415255)) (lf 3490077) (lf 136350381572208)) (node (node (lf 7315234853) (lf 1044909887320260616) (lf 7315234853) (lf 7315234853)) (lf 106994141370981130044981282) (lf 3539287) (lf 1117009263874179088))) (node (node (node (lf 11275411590) (lf 1134992876326748188) (lf 11275411590) (lf 11275411590)) (node (lf 516151) (lf 891794094777729044) (lf 516151) (lf 516151)) (lf 16980484331) (lf 136352529055768)) (node (node (lf 3691192343) (lf 1116988373153480750) (lf 3691192343) (lf 3691192343)) (node (lf 102158438002440724053245970) (lf 1044946171204288548) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315739) (lf 963877534855512118)) (node (node (lf 3020234789) (lf 891820484734795844) (lf 3020234789) (lf 3020234789)) (lf 136903762043093) (lf 3244331) (lf 138546786795536)) (node (node (lf 130853629149326) (lf 8117369107938839773192) (lf 130853629149326) (lf 130853629149326)) (lf 8929278100447367282850) (lf 3260781) (lf 92364211552280)))) (node (node (node (node (lf 1597579) (lf 1116992771199516696) (lf 1597579) (lf 1597579)) (node (lf 8929061901273685835922) (lf 8117513223126915891208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6912794663) (lf 3359103)) (node (node (lf 9887652997286160605194) (lf 7822257249148155150376) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 98531217821735768159698950) (lf 7748515297854340235284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577880275) (lf 783718705078321192)) (node (node (lf 6107389979) (lf 136347495825486) (lf 6107389979) (lf 6107389979)) (node (lf 5704933397) (lf 7969876243231931924530) (lf 5704933397) (lf 5704933397)) (lf 2056431) (lf 116561319460942)) (node (node (lf 7046766629) (lf 1062970465587028060) (lf 7046766629) (lf 7046766629)) (lf 68725718556701) (lf 3260741) (lf 837764092583575568))) (node (node (node (lf 10000343173) (lf 1135043453861691416) (lf 10000343173) (lf 10000343173)) (node (lf 1499305) (lf 1044912086343516172) (lf 1499305) (lf 1499305)) (lf 108807751488355205487820840) (lf 107214597963792)) (node (node (lf 1140957193) (lf 9150368781461153497132) (lf 1140957193) (lf 1140957193)) (node (lf 1477237858288320520) (lf 8560280123490093989908) (lf 1477237858288320520) (lf 1477237858288320520)) (lf 8121147479) (lf 878304193461829676)) (node (node (lf 10537361557) (lf 882782499154460684) (lf 10537361557) (lf 10537361557)) (node (lf 972894631594852500) (lf 8117459212916736180292) (lf 972894631594852500) (lf 972894631594852500)) (lf 3408145) (lf 981902377450422358)) (node (node (lf 6862972516324592599178) (lf 7748299118475156291592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16980353181) (lf 3440975) (lf 963870381587218448))) (node (node (node (lf 13356032135) (lf 9150368772665060474908) (lf 13356032135) (lf 13356032135)) (node (lf 1126002723126591642) (lf 8707745985290935238668) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16040943787) (lf 95668450738200)) (node (node (lf 46731190542357) (lf 9150566939844758159404) (lf 46731190542357) (lf 46731190542357)) (node (lf 1941701) (lf 1044932977064558628) (lf 1941701) (lf 1941701)) (lf 136905775456473) (lf 954870335063883822)) (node (node (lf 1269903) (lf 111057050353700) (lf 1269903) (lf 1269903)) (node (lf 1108004270018969750) (lf 8560262136579375169606) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3440927) (lf 1135043458626453624)) (node (node (lf 15906218155) (lf 7969741112153366380552) (lf 15906218155) (lf 15906218155)) (lf 1876163) (lf 3244381) (lf 1135024762163740688))) (node (node (node (lf 1812045835) (lf 6862963506918730334248) (lf 1812045835) (lf 1812045835)) (node (lf 581699) (lf 990873288056274964) (lf 581699) (lf 581699)) (lf 16980484269) (lf 783715955829489692)) (node (node (lf 14429642899) (lf 9150539923744552026166) (lf 14429642899) (lf 14429642899)) (node (lf 133605361361107) (lf 990910671452045348) (lf 133605361361107) (lf 133605361361107)) (lf 2072701) (lf 107214598438966)) (node (node (lf 88859811120682653817520134) (lf 972885278027612228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1794139) (lf 3244337) (lf 954848888546885648)) (node (node (lf 7583686701) (lf 7453367386077380771848) (lf 7583686701) (lf 7583686701)) (lf 7047258181) (lf 3457393) (lf 1116985074618007576))))))
set_option maxRecDepth 524288 in
private def p18528 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x454605c5490ab5301e1e4811b04ea301c604c4bb1245301e1da83cd06ea20ec49380dd01f2187409b4c05808602aa0dbc1b703ed300e09d80dd107530060a980bb0271046610c821701a20bfa06dc0db02312fde06580ee8247046c5fb41218242048c0124bff81ee044a28bc517069917e629e85f897fb133c29144a18942148a5fdc05500e12fe623181c697ef13b412745d18ba20d320d6c0ad02a606b2086c0d90219029e05380e702912fd60f981f9091607125f9c5490a810e5627d839497e3037c0874119823204da5f7c549021d2f9e2ec85508c3b154c2ae45598a0a156430e4be181f2044a5eac62702192f160928392976f12141764b9f974611ca5c3c12b09f60e4a0d6c24f035a07da315c47b0a1518a6242829905dd189e2a98546857f0a6415f4625823a13ac17983828c4714bc2cf462189d60e0a2bcc5790ac1186619a80ec8c2b013c02881628c27056c2f740d581aa129c10e460d8012005407846058a92044a300c4030a0917fe0b88bd48bcf0dac5c345e588062e7a2e1c3c517c1166613e8bc485ef11545db41b182de06c2167c281059d08c613b823082ff05b40bf417d82da05f2165c281059508b613b822c851f09f4147428385060bda14fc27f053d0bd614182f485db0f24176455f8b32157a2c6c5990b19153e2cc854e82b7179c0ad45578bce155a2cbc5e70b8515362f3854c800f165c003456d8b2e15b229ec5970a79178e2f285e28a77179429d45fb8c0217fa2e0c6010b8116be30085ae8ba318342e845ad8c1a16b22edc6190bb5164630c85908b0718642c145eb8c4217aa299c6210a65176631085d88b9b18842e645bd8c4216f22c7c6210b1d161631085848bc317ec2f045df8c0a177a2dac6050b6915fe302857e8a73181429c457d8c2a15f22b1c6130ac5171e30985c68a37189c28d461f8c56146a303c6230a3517be314851a8bdb189428d45eb8c3e146a263c607098d0f5e2f683d68bd317ac1eb45638bd20f5a2b0c5ef07ad056e2b0815a8abf158c0ad455b8abe056a299c55b02b5001e2998006849709d4125424d84ea0932127c275049d0e0e1e2838286970f1c1a54349878e0d221a6c3c706990bae1e482ea85df0f2417742c985020b22166c28105990b1e14082c685f30a0c17c4295850a0a525ddc41117752ece2538bb2971709f45c54b9d80aa2e725d6c27517592dee2088b7a837f05cc0df41c382e6070a0e0c17303810b4e14482d2860f0a2c183418d82e206320c7c171031d07160b981c4842f05d410b421b82ea086a187c28b061d0c261458308843f05d410f421982ea086210ec1750439071e0b981c6854f0a1c15342a5850e0a92150c28705410a8e14382a2861b0a2c1864bdb850e2f9a5e6c17317990fd61fa8bda974f05d45d3447182e211c22a4c60d0a912fb606680f097d707cc05b806e8abb15740ad45d58bce17522c4c60d0b112fa629181f102c52f9e02f8431054d2f9605b80b500492ace5598313064a0c8c54f4ab395660c7c18d8aa095672acc1968b4686170a2c1854be3865a0c7c5a54449881e11222acc5990ab12f8608f84ef05e60e0a53fca7f15ca29d418c8ae8852b010414a460b8c1a182a5efc51d0a150c2e25380d506152f7635a867700ca19525edc3e7003206325ecc05300dd15e62cb857897af004400c806e97ab10ac029818c885710bc215852297a70a2c066830a94ff2f4c53d831514fd2f4e194831d15f52f46145830a8a6b179429a4bcf850e10941524bcd88ca024c0e24bcb83ea2d7e246848b07ed06ce0b7808103652cf65af8b4f05662cf25afc2b9055a2d7a5e4c7e30f060e743f44a45834206645224bc7806a2f16202828e8b4317942d04bc3943e0c6c5024bc187c60f9427e4bbf87b60f7427e4b7388622dca5dec0e3026d2eee2078aec975f2ebc2914bb989c2148a5dbc08503612ed6205840315d92ece06a830e845f09dc1174bb1850e016415345538c32154a5d7c4f309e20fda0c5c17103152dce0b88b7285ff13dc17f8390975b13bc08f824c97570ee41e64ba989f6148a5d3c4a701aa086a5cdc3d7173611ca5d2c043028603a25d1c5f50ad12e862e686210a892e7e2818472973b0f7c1ec82a4973717cc30985e89733124c2374b97808201c25cac45108dd2e4e09e8162972301440278b8f84ae058a2fac6050be916c62d886130b352e36009800b00e12e2e2048039065a0a3a5c4c4d702060d7229bc5b10c2614da5c3c0f9097e044c5c2c4dd170715342f3860e81e709dc07b84c1046213742c286210c1103b6079800d01d9137e26f81d703aa26ca26fc9a503b2276203cc08b015501de03c800900ed11d622184df0a4511c621381a50472016c0c643cf88ea0f3c2384b8181d22dfe06480c702c516a62f285a88b4b184c2d8452b8a561692589c45308a22b3a2bac6130ae917c6055801b01d1172e2298451162514be29785ca8a5b14b42f845a78a5a169a5bec4730b7316c430985f28a6314c42dc4b7b866e2de22b7c6130add2de614282948aef18142bb4b77819a0cbc07845438c02150a5bac0ff020200925b9c05f031929360eb81d5039629325b8cb0303b228f25b7c2ab05720ad4507417982d605e25b6c05700b6058a4d1c04301e100c601889a3005200b451549a3806226d401989a2806300ac01880371349) (ReplayFast.packedGroup 6 0x2ad2626c0b1090a0bba625c08b0389312628f850a988f050c04581dd180931162e686088b5316a42b540f1819603c24d1c1431345310e1198218828b05140764c418972249261fc0cb01d130f6019840103aa067c0bc4c3b880205e2176c45b0389026604c82ec9873116c2404c378702031261ac60b0bd930ce2d885989813074c604430f87d60c3a618c09308ca0b4a617c0130155247601d891c8c0b13bc3028348985b07a40be4309819a0c225d9c28b176530ae02a82a2877f0efc1e64c29809a05f2613c591049930960e889ec937326e41118225136926e64dc82271395308e27a838c98430f940c6409d81060272165c08308a20b2a0d9c45303a606ca2afc4d70abd2df6041845116fa0b2a60fc033005a26aa60ec623051d2f260c98178893b00ec206828e818b031424e82f88bdf2f242f74c1b807a2fea60cc59b182f15bc0be491d923a05e260ac40f0885304e00d8216982300f4038491d923a15aa607c1db02f1302622985e497472e8c2374c07833a05e2601c0bf01393006029848a9733109c221452d83822e640df443f8a5a10fa5c1cb83021d2ffe004801501dd2fce10c821707ca00540c74bef810202725f0c4650126071a5e4c3c90166056a5d6c43100be063a5ccc3e30026063a48dc08312352dee042845505992dc604180a0923b1684147491b8ad614ec0504911808e2dea487c3fb1731242e04080a08a7314e42b44903807e21a247fc08b037d23f61a78bd290e70d3c21282a685071274062828290d303340774835808e2de2414c27509da17aa182c3e5054a0c12412c17302e207d2182c30506c1128625284a08a0b13b428241b7804a2f940db481f825613ec1c84675823613b4126467389aa08f2313c3b5079908c626280fd0461187e1318bf48c0b1644303460181ee130411845d183b2075c51f45c5960e075453645bf886e22d22b0cb7103ae0754534455f82060d822adc0f701f223122aac06717fd150e045845b0385113608e839b1779112e22583d90899145e07e84c502b6162c1174187816e061c0fc4513807a02aa05ec11b04ea059c05e8135017602fc2ad8549021502f62aa85510a9214cc05e810a898f07cc0b0823c8987118c0e244b181ba059409b44918a9a162a053cbf3026d001e0538006891700fc03844698c2a01c210ac13f0c29029e053821503590d261098bac849f03f41274215814e09ac604820b04290bae065821685870834105888a814f2eac135826306ea029c3f287ab0f961dd43ee87d10a4e13b407c8485049e1f0c11f82090f2d093e1e38275098a084c117813b8b1a187a053cbab06ea0d8c131826b014e04ea057c0b1015e23ca053c20d0416222c46780a71022234c11f88df02d202c4464811f049d04ee41d8927123e05a407c8067053202c408985450b7a173428b82ee825307e40c18187048d04665f281f881af0a2c144838e814f0f0c09280a70da21b4c1068205111622fc11f811902520394180838f0722035c5e6851f02c207da094cbe502c604ec28f848b025200940e2805b03e504ee0fb81f9179a060c1c782fb0209001e00388750f0604ec25d886c82770ed41e6886906c60dd405887f110e605a4258400789fe001c3f2813b035b12ec3eb413b876a0f343e8836306ea12143ba87dd01ba059407c8299021e15142a3858f0b7a17342a9862905d60d241a6815301660b0c1788513026e1edc5e4838d0a3e13ec0d687ca800f001c09d412985a204a41c941318a8604c406040db807e01c404bc01501d1001e04b8007072e0e7c1e6891b06c60f240588167041a082c45488d7047e098447f882f121e09dc07b80670226046c6054007800e02c406d4007841612ec46b8261041a12ec454890f047e001c47f42158976235a06dc4bb1235025e1da83cd06c60dd406d839d02ce025c0a98157016202ec05e882901ba044c07dc6270269025e105820d02ce025c13088d3102212c446e409782ce11a426184850792149c0b3811b09da03ec115823f012e1ffc457854500ce2f8207dc11b04ea059c26380fb042a0932234c167121620a448e82750236019c07c8113078e302a06dc0db04c2059c105846911a6204424888dc8a6317442df44c782ce046c10980fb016223f206dc16708d2036c48588251222124631480dd01f22fbc2df40db841a059c13a811b000e03ec11f88a50ffe036c457400789da046c2938167042609342ca858f0aae185c09b850501ba124433a867310520f2400340fb81f60f2447e44c3904a2444258c62900ce03e4089854f0b89036e31483c901b511a60b38157016202f460088290c0a1552127c3c504ea084c5d682158b2a056c07b80fd106903ee47e8903103e18a406dc0f90133157c2e24097879209d42c785bd0a6617ac127824d05da0bbc0428455042a0d1c20e82cd0a62131a003c4ed023609d42938167042609342ca858f0b22155c0ad86170c0e036c09c80fb0962141430084c3012e026400384690ac12fce2ab85948ab3046c2768559027104ee0b38c0704c2238404d891f016204ec1cb83cd06c620ec06e80670a7f04545f980c08277059c09d88b100d2030429f8553180504ee0b3823f120a20ec07b80dd00ce042c313813a980f059c48982750236247c1e480b1180e0e5c1cf83cd12460d8c1ba883b124e037403380f9181b)) (q (ReplayFast.packedGroup 6 0xf6410481ff04160f6c3c48ca506be32fc24981cf08da1744568879904ca312a652c3d918d633046524caf83da329665f8493039e2b42651c9d9039e272264ec1d9039e28ca640c51f1921240607c80f71201310625a8c4096df288c5b78a0298f3057c65b81f298c30d8c25a84b91242241c49280f70aaa13041ba8545125217346564007800e24aa449c12b024a09ca0fdc8930f2a07ec3da489383fa081c4494c558ee607f440b4b8f80ba0d54153460180ce2f0a1afc35f0c022e3a61ac4ed049d2e3e1538bb100262e3a617c21318c9306628f8ca2960b1f4c07b84c109ba183c2ea84b90fb20dd465687de8c030d5462d8013016e2c12049cc55154901be049860100c201bc11f8245101e2fd646388e106e603dc2418beb022604440b280e1109e235413782631756238c46683750a4a13b412788da97d713042a28585045e084c4668bcd84ca2eee25a88e280df01dc3004053807a01bc0298bea93a3130407b861290532c040cd8ac68c03024c300824510f51806300844b11121044272880f00d627344e98323183e2352300c829047e09140d5880f11c2231c0bd86010b1615341b985550f5120a641488e1111227443d44afd801230ba4e8c43d00d2275a414c241101e22243d4806513ae066c4e38b73105121ee65288e0905323443d4806713ae273c14c82af11b60de44e9481f80d610f44eb479f960e31e457a45f1910608343d14577828202aa289c87b040608343cd44ad808617c2049c51318ba144c2bb8191047e09140d2809288bb2eec64089d881270f6c1ec88cf091e2bf45fa81e70a52104421a85ab0796312425682e90126271c4e789cd13aa269420f804d064e306413e40939892147c241809302be07bc05a845d07222e9c12f881f0eca1e743d087ad0f3e32bc26083c91052182240fc067096a204a049c1f301262f3422e8257103e058c1a889d114ff12d43d649d180ce02fc403880b053228e2256c4110b560f2c1fc82db14fe271c4e789d113aa05b413f841f08a2140c2568b9a94ff0d8c2948411086a0f6c28f848314fe057c1c9880d00ce32bc3ce87a10f5a1e9c304827709820f2427585ea901b201c4098805101a30161e48277098213ac61a4a7f83e6312c045825704c630140b180ab00120034082835106ea29fc40480670f452fd65e78013016e2e3e02e8b0597ea2e3c0f94afd8a52104421a83db07b2120c5dd89d918f60adc156849715ea17f45e782a10c16123c1e580090026005405b834f06ea137430f80e914fe1304461457788960904272841107b60f642d58b73091e0d7e62d82a1002602dc1af8bf504ae07ca289cafd03222c140d18c9d09260f6c1ec848f171a2e745798ac9083e01341ed81e702fa15c42bb8513147e06fc56881ef038a105412b8c6102c5144e5c6803d0a2601c4027861e993b2bf4122823f160e10dc4674b0587b206ac6608cc30926275c57982b1055a2bac2498b0109260f2c1708b05189228fc2818c9c99870f640d58cc1197d2bf603b8afc995308e40c64afd95fa124c4eb8b03196521ee3c3820510f52c0e0338ca895fb0f6c1ec8b0713b2068465f84370576330415082a511162c0c247834f06ee004c05b861f15fa220c076831f150516ae2d58cc3139a0aa44e74cc385620adc5714c7b977631ec4ec4cc180be0a9265fcb0718e2276265ec765197708144014cb9916e08143ce45ab93a62b9c1568aee857f0a6415f834d0b9a16aa65accb5110131fe2948c7e805700ac4e64cb784ae023c5fa4cb585322212652c51f194932ce3b2820d0fe532c610d821904a6033c0b14caf86c6137426080670f3932b614c834c9957099410e4ca980d61e1a161c2c30f55329e21e8888994b12e425a88d51922238a651c3bb0a15189628f84b9096a235431288e29943050c0764c9f85660ae45a14c9d817e1eb264dc43719331eac10288be919f1eac40888c911a6325407b83c904de09944288c8d119d325e46082050f59325600388e491b3236425a88d68be3050c2f84c93803602aa648c3c10a15323e25d87a2991b037405e4c8b89760dec4414c898a760272051c20d0ef5027e26084dc8003028c000809e990f01545e74c85896a2382641c88d041a1eb2640c2ad15e930d661a84dc98ff130463ec49709ba182c2fe4c7b856e2c0a63cc2ab15d931be637888898ef12ec25c88e498eb01541524c7391aa12ec4714c7185662bd2635c3db07b231aa637c437111531b657682b913b131ae0f6818b0387004c0e14c1f86f6189a0dbc825036d145e1e38516825302dc09445c58ba217122aac1690aa9303e068866a978f00cc607462b806a0a3a312c3c10c55074e1cd8624837f074c0df48fd8076307a2a1c32f11f909f613e8bc685ef05bc17b41e183c2150a5c8c37b175506fe04084530361014e04581dd009e014c5c88bf5037d31a601f80ee98cf1084211852298cb13041174c638116021c0fb4c6182ba18545cb4c5f87ce0f7c221430580ba0a8a181c12506060ecc1c840ff802a03fc182445d88ba0b4a62ec1a900ed316e21482a486bf1484080835f18b301640b14c5781de052262ac327065a2afa629c41b02f92a46111822715212a66111822715312c761118b1c98a32d0c2818b3e8cd7128410e46698cd219ac1fb486d8bbe17223f8c7f101c221b2627c2f30736) (ReplayFast.packedGroup 6 0x29241598a4a837f32540df81a907f206440df841111fa05e42b4857f0ad616842b2856f092a11041ed83d9091e079c107823f034a0d7c467829d017e09f44fe8b6113b909f613e836d13c22d845078327079628424f0c9df064e0f2c4f0429d91fa05e42b585a10aca15bc4f289ab1486295c033829d100d279625c85988f4f0cd40a24495837e06a40df841103220fe447e81790aca15ac2b4856f0b4215fc24a819107b60f6424781e7041e06941af80bf142a2d844f244959366297c15b8a6907960a3c1938a6a837f06fc1ed83d9091e068c63c861500e2010420a41bf83220f6c1fc83d90356125424987a70aca15a42ba857f14ca123c0f381ed041e06fc05f89ea94cb0f644d88cc114c20ab452e83db07b2123c0f381ed14c912560d5817b048a08fc1ec8cc1092a28a45368b65017e0ac43b2879d0f5603ce29480f2892b09141fc84951935299652582d505ee299250dcc170ac921ee00a8070853b0a7414d817c901b29b466c8a5e8f4f05e45e3802d136112560f38191035605ec0f6818318b6182c3d3887b09291e9e01981790aca15d45a180bf1452285415582f714120b5450d460b94da26cc1598a628183014c03780c103ae30a2060c469018215063d4880f00ce08fc1228bf4892b27b40f689e481830b6c172860b092612540eb809507ba147c24183cd047e09142568363119e142c116880d01821e843ce87a7180a1eb2060c067018202b466240c180ce05a406085410a92089c0884c6b85323132305c60b1853072c1ed84ad199d182e17282e10a3e120c1e6823f048a0d8c4678529185210d424b850b0bfa182c26e84c1096a232a614c3d90356330421b8bef94522d5c1568b6496c3107c6144b43806614e45f740018066000429cc53902f12cde59b82211581291e45e8a25142a0aa450448bd917a2d0c1588b50917b0ab415b8b6090f72c641598b1a829b05344e2422d91260e4a08ac4e50895014e0378053117a064c08a81d7149a07546358a46822b045445e819d0326335442787a9101e21ec06e8167048208b44634cd584de238c66a8c8499b70dd45d54cd5972212ec46a4115917a045466a4cd7872e0f3266ac20d0412064c051819d196633543ce8241058612d425c8c8319021e8a66ac16519a908b607b822c829b08844fc4115917a08241378c83041a336c66b4111822a05340884cdb9722323a66cc2ab14c5334e25f80f900ce10dc15f48bd992a22f44444c9583ae29340ea8c9504a229561118a54917b22f4669888b096a12e46418c811105334e05187f301ba22041e48787048221f407b80bd10fe099464184bb183e220a45ec263192a222413188bd192b0f741ed81d7149a07540e2801b0446087452a48bd84de320c45e84b5192922f65c886258976220a029c06f117a06740c9851300a605dc669884f19b218944704cd98f52059c12088c7101e335607b80dd045b042c2a282230b0a08b2669c4ad07ba09bc66986251929334e1318cd280a722f40ce8193033e144c1ee820919b2028c029820905863064522c4b51905014e2568cd500a632cc06e89c5136e26e41298a4499b3144c13782631906335466bc4b5058533562568cd38482086402989b899a30dd41e648bd895a0f6c45e8cd1111122f625683db117a33460eb81cb199f089c54682231896094454d48bd999e22f444083c901461e1c120887d196603dc06e80bd10fe09946418c8b198d333e1ed82630286312c66781d70396089c5464ccf84c609bc641887f0a4e13b466788bd85c222f2667c87f0906090443e824f110a0de466348bd88961052051c8bd0412028a45ec77904162102289c1fb0a2622243d482011179333615280b703e5332e02f8c5a999333240384ca991ee07f43f24c9d8f2e082c4584c6d8efa03743b34ad7841608243c8405b80b60632569cc6d160d070e64e8ad280df070c62e806e94ef0894538478994ee089456b406f838632a403781a307b60f642348789091d2e7647c81fd0fcd1e265ce8c790c2a01c40208788999331e430a4cc785ca0f322bbcbd915d911a65c6803d0aee00f423447898f121714155879f17b3076451b47899472076457a4053807a2f6402941fb83f6082c0ff82090f1132a603b81c2994b0ec42854ca38b8a137c15d856098f70acc51c418b80be062a563c9c70336275a22ec05b1951070e037845d0385291628f852108e22fa22e8c9d303322b1a22ec41108ba0f6c1ec8ca30822174422e83d903f6112c2d5824116e60d7a0e1c06f148a06ac1ec81c2948b29142e8c45d07b60f6463d85d10822328e0d2848f06be16aa63dc209041611742e88c7b079a0eec236879888bb3294272845d19461f9460c8cc3896a1f9a651c3db07b2123c65284e5089611741ee8c19047e001c66184df194612b40f78cc5996226e2661c067197f12d441e4b8589822e142aa4ca587b232940d581c3998232fc0d583db07b208fc58281c3031d32fe0f68b04994b1174522c3d903f632941af8cbf03b2330c3ca8a4505c21052522ca4509bd330e103841518320a4465bc8b3195f12ec4534ca587b231ac6608b05994632fc0e78ad105662b3222ec3db07b2123c2e884e50896069421a820b06c60f6460c835f047e117424a846d0fd21f1458287768ba30f6c1ec85d103563304657848e95a72b4c0e68a408ba3))) (q (q (ReplayFast.packedGroup 6 0x12d43ec458582ca03dc06e84b9021e1f1c2a282130b092b6e137865a957b075c0e58a8c955318dc10586b2898f05cc0b88175098d29a6051888094c71f845314a4d94d2082410587988ab72e842ad414f8842111a089c113029e091428948db802e0a922a4c19d13bd044e2a48113101d15262a4811311c115262a4811304de2eea468c3e507d6123a2a4c113029e234446d83b7079a0d8c2a448db82262eea46bcc5b06c12346089814f11aa0dc42a4c513047e1522467c0f9053922ee08d8bbc89230374109810f0922319245cc43709b91e9602180e889d7115c24041d3878e074c27585db0c0d0d661cf80a78cea046c053417b8842110a089c14f0a2609140a785fd0a5205ec0a78513197a08fc1ac87a506d610dc08947a5917608143d2435986ea0f341db84b5192d05ee0a78513048a053c0bd84b90bf905ee45c82050f45053e0bd8053029e233c40787a90d9a1b3c5af88d1091a148446b88e106f60d6427388db048610d407c88c7098a019c1b482be91af1ea446886cd0d9e2d7c46b88db047b0dac0b4823c91af123429082fd86ea0bf21acc52106b1233e0bd88d5029e09140bd84b911c105ee0a7824502f523165508aa9055a2702461cabd09262aea3d0c7a110220dbc46b47a186e6230a0bdc17b06c6053c11f88cf0f42189c461c36d10111e860a7823f119e0dcc0bd455b81fa32b21fcc3f9134d05ee0a78483047e233c21b85290226201c3b2880501620bbc405817b06ea189a0bdc4b91011044e461862706ea044c3d087a50f3a269c622809e8227156c03381690226179c2a6817b1189230e46184b90f45230e5c284b911850d661bb82fd85fa04061ae835902020a92511c28b050e0d62368c6d10da60fda183c307137117fe1d4838c8be3089456d45d795e60ab457543f9897e173430484dc829f014c2468447090601dc56f8b0306be053c60f82410be20dbc1fc85ff06f2175c3d488d111b6231c442c0b105dd175e10687a10f4a175c3ce43f9983e17c41b78b031112217443e85d7110a0de450783f8829f2b7c581807705860dcc4148a13144629341ba8cb5161623440a788da96170dcc10687a1029e1e92526c2c3097217c2414c437194d17fe28f8a4d0bfe20a40cf8193161d2b7e536880e85870b0c47045f18be2235256bca0b16b20ae459c4ac98172058a2c2c58518c922ae25c84b5115505760ae836094d7038442240b381660bbe07e8299098a0bba117c589045d29364e9819f1445278e0cf819313c527960d08199033a2b220e1ca4d038514fe09283b3072508f603389e482af09440e04153878a181207dc23d01ba054c0ab80fa847b05a404d80dd0a7d040e081823c827706745404053827629ac40780530ee6081c3fe8245107611ec65f4a9984621e2415989b894d72b5c105805314d6091409d846709061dd411f8a990ed12b5e535813b00a609144088467090608fc4028a99948a0d8c5074a9181fa0d2a535c13b14d604ec6594a6d996629ae104820b0ec52206440884694d322cc10387e694cb0374070886a8c0b09dc3024a4999522382440c84f040e1e0242ec78f041622023f0c2c304123272183c1a1046308c4406422d860e07f4473822d11d90c1e3e087c9045b03dc617413b8276014c1168245047e283c23d800718c2330a116c13b00a6104c20783dd0a3e01dc507847b10ba0dec1bc8c7305b20b8c11683070fc2081c65b47e18f2a1f9c3ea87e100d60e645e1485d80ee292442e4a639162081c3f24a49800e207c25a88b286bf332c1af481f82ee207a42ecbbb11c118a63c081fd10b9152647088c7109e03dc5f582c182ca152209dc05308ce120c09d8629141e11ec1b182c10412082c3c58799148a1e5c1bd84bb15ad291621b8c7e8583119c5818c8305820b0c1bd8c8b041a323a314c13b00a611ec12086290412082c64e84b50f3118a652282c28a9303740874231844a089c56f413b80a604ec0308549047e0914507847b06c6233c10587c30fa21fa42eb82308bfb32642d6c1ff04161eda2a4c05308ce04ec11f80610906283c160c373086e14a424b86290bfa130425f85490b5a0444160832d1492082c3df83750f792926461837511891f8e0ff820b0f5d05ee307809e8277014c207851f090606ac11f824502f62924467820b0f861f4450783c905b20b8c23d87e9045a149c3f184eb027608c63ee8375035904ee13b84c5027608c2524c053081e06ac0bd823f07ba03cc21b8a49041611ec525c4b50f8929260d58cb90f3a07c40338cb11487275c4fcc22313f114c606e87f085df14c417745d386e60dbc491414f8532269c4f285d3029e17041774a0f85c60f324f2c0f9134e2e8408946298a5231f22ebc0f7053213141a685d30bae17042a78629029e044a4d3c37301f2269a4f0c0f718c9277607b80dd01f5269e14c84bf0699203654c8a808f132a443c440fb82ca03ec087454182ae0bba24acb3d16dd03ce21b837301e5110615c82b315c50fe6511849314490a76605810e837f03440b140c196c22c2a040c41f053d01be04083d10361014e037805301820f6c1ec848f037e075c52681d503da0a740d483d9053a104452f83db091e137c156835f14c50a761ed83d9091e06ac63a880d00823322108c21102f106fe0378053018206fc2a042118ad215fc108427d934e) (ReplayFast.packedGroup 6 0xc6c57d4877816a0712438c4270319039e0d1807681cb03940738be490d7132c26483f68a6f027429b82ca90cf28ac1128a3490cb29dc565477185421dc4431c42d0a452186633844290b722ac42d485d97b61dc40fc409397c6024a42dc8a9097622d242cc289050a0ba242bc3d916f12156179829916b5214e24082e890770fa446d483987ca1502418c3d907c61202411c4851109207e02a8072888b103c1f184591772111240bc1a50229133e0ce881487ff10341ff40ff899e03fa40ac407178d062e218818a81330f2404c47e1884210442234385870a04b23e5c42918e91f1e1d0859d8bbe16722bcc4550af20bda247c429091d1ef6193828e8f7726b415589b08f6b27944f18ac687ff10141ff8b068f071004203840d16ad126e24c849b13e51dd63ba89bb063626fa3bac32d063e28023b9c421081e111a3b5c9b3184a27623b4cc5b0b2600541864607806e26ea2f6c1c30225164e290842902021dc22c4cab506362a8a053c4c5014d14561568a60892307445a14359819a12a21a8c01502590afe1a88104849f0dcc2aa415581ee02f20a9c04d02fd001e051826b047e001a053c0f9057d001e051848304c209b4053800702a61ed413b84c102aa1fbc411883d042613b4292849082ab0814406415382a6055425a890682ab081425a88ea82a7120c13b84c102a6093c43b88650a4a084c27689e10b0e16242c885ed02aa0932127c7c7045f037407b822e82a713042418529040a093c42a84b90f7a215c1ac815310b5093e10284b501ee23c406e822f8426046c05e89e10a2a309c2c340078eea001c3f08904800f08bc1028006845f03dc477885f11f6084c06e8675017a164c28c822e814f120c053824f0ee61da43b0876b0eee14a413b84c1042613b4248c6750b2616442c4860702b23192127c483014e093c5254359874e3342127c483014e0dcc05387bb096a059407b84910f99029e3ba87e50f861e0c3e587e902ca037410984ed0a4e029c1ac824f072e1f5c66887dc901b12d440d47f182ca06fe06e81be8fc3081447447df81961e923eac54106c1020602680808fa70ed41a047c7896a24523dec85310aa218461a88588f7712d43c247b5903a081440a4775907620641028774837f084c05340cf819e06fa3d9ca83044a2b82298c5310fe11ebe1118a9a8f0322f4512477d84462c7a22fc45f038d1dc621482a08a6314c4071882e8edb12e4337c4b5106118160b981e48bfb103c0bd4089886e289c5b182ad16a5021e044808702c5174e004800b017103460688253042d150602c82a4869b12fc14c85410699156e06689a28a2f2c140e581d716362c6415989ec847b023c0b1422d84462cd20d7c0cd01d104d615c89ae8147044c09a80a303fa07fc3b940a3814604d408987670416205a09ac0a3047a04d428b8a48826b028c11e8a4904de08f4051811304ca144c314823f02ca0374116858b0b0e155c2c8813503fa1f243e081af0236084c125413591da1ed408d809b0269145e089851703fa08f46614517847a028c25a88f8860729c40e78a82847b028c089820b03fe144c2fe823f0f5e0c0c13782650efa1ec408d8213047a0d8c1b883cd076e1eca181c11303fe082c17ec4b50f7106b65c184dc81470bf4051811300a606b4131826f0a3e120c338866f1076209c3b9883d10462d7c1e482070a4a13b43fe823f103a1304302824f10720c0c41942fd8146123408980530a4206b4338866f1076209c3f7877316be059c10380b10ffa08fc40e82770ab60994411811b0426145c41984b905fa20b22adc1ad014632fc41d41ad8146044c241820b14da1dd43b6823f0a520f243b484c101f609943b586050ee20eac1e6836309721dbc3de8c8081f71dd425a87768147028c07d81ad04de001a0d6c0a301f6247c1e4811310ea1f94531823f120a001c07b80dd04ca02f448940fb814603ec13782630226082c24187e10fd21f2c11f852709da1f0c12787dd19b606b207dc1130416028c02987e10f0608fc3e180fb04ca1f2c08d8213160608f606e80f702ca043c4ee854703aa160c11440fb8f06037407b81650ca619545af87d1091a148407d862705fa0d8c3ee810f098a156a07dc1ad0fd1028e05180fb04de174c66d84b50fce248411e89288ba7028c07d826f188103ee029817b0146044c2e9862706c60dd43e3823f01f61e04433823d10e103ee313837512020d8c0b280dd021e15142e680fb0f9e269c3ed45d380a605ec05181130ba631043e3823f0f7612e443547bb84ca29943e980f70f751f4e07d87c08f8f044c03b8881103e1e5407dc067013603ea3ddc4b90f751efe0eb81d514611eee3ea890d12320f2405e458581ba038443140a38226120c051826f0b0a08fc10587bb1756336c1b187be8f770dcc1058a4b148a11b425c87d88b0b044c25a8a4c8147014c0bd80a302261f1c132820b0b0a189c1b183750f7630643dec48308ce29122c2c20b0f7a0dcc2c284b90efd1ef610584b90f791f1e029817b0146044c10584830f8e189c1b183750f7f1eec40685290fa621743ef47bb8a521eec3df885d886e0fe2406c46d14891f1e105835f89721f1a051c5290226082c104848d00a61484263823f10ba18dc0518373086e2d7c1af83f90f26037417e855f01da129c4064b0386c62b7e1dd83cc8f8f)) (q (ReplayFast.packedGroup 6 0xe5221cc4af04c210e408d8662895f0f24332443984c209dc0b386790cc610e40ad8595042619d221cc3f107be0fb41f38287051603d407e866906c213341cac4b50ced026e04d83950dae0fc41ef83ed07ce091425a86d0872b01cc04d86c2827319b41ca8662813701cc1cb8439047e082c04d812f05120a2c39486ff02721d3c1ca8272827309dc05883c902ce047409c85510a6603dc33844398d7e01ca1c6c3bb00d501ce1c68073077a18ca039c63b003e0fb4008812f015601cc32c82650a1207140e1438d84da1964039c3b50976191a035c0730c8a1944035865518be14a421b809f0c8e0f341ba83630c960fe4318409f8ca210dc322848507920a1c145836d07ea0a64325855f0c7e130413b84370a5200641428011050e0a24145863100e2291404f80890c1217ac2748501071a1964132864d09de19021fac285050e0a2c5b18b41062a2d72035c6510c8a0f7c1f38287079a0de4122864b17ae18c431b8447053201ac21d8a1280e701cc13783f5050a0a2c1a083df07da0a14144826b0286214a218c75d0e361cb43aa875f0cf21c0c242852904ea047c1e480b109de05a44e843f584de10c4135801f07da1cf4120826307ea07140fa86bf022510c613782450e7901ce257801f002202ac218866f02ce09840e4809503ce0fc4011801907be0fb413d828507ce0a1c1e681dd04da01cc2238439025a13f42c786a70d461acc35b86af02461aa2337c26103920254011823f048a0f3413687a506c61a4408d866f0cf22774381466f82360a14145834102ce079c13d866f13ba1bc437f81230de919be142828b068219c433b84b30cdd1a4638b84b50e3510c600f8011095e02ac218824504da1a5c25a869a895f12bc34884318d2a19ec00c83df07ce00442188073088e0fd43da46918d9e2164257801907be0f9c00886910d6e20243598073088e0f34142828703be10e425d86af0d531aa41ce837b01121ad2404c3df07da1202348c6cf10b212bc1f8802307be007c1f6848104c2077c21c84fd025a163e00c83df07ce004403984470f6a063422e858e88730a2414580d7071a057c28f81f688630a1c145855f0d22090432d86970a5210e421846cf895e216423f86bf0d871a7410686ce8d7f081c554458f84762fa22acc2890516308a257c28505120ba42c784af047e0f7c1f686ff0e521a5424083c904ca19c42ac87148b1f12bc2c7875d096a09143ac458f88fe2162257c23f050a0a24257858f04c20ba42c7847f0e5a1c6c381867d87921a6c2ac86788b1f0f7c1f688590902099410586bd0d86197433e86bf0792156607b8c8c895f0a1427f802300220a2c12280e906821cf2235c9bf0d1910762668a2282df0de41ad412389da09d4293848501620f241cf88090ab21544235858f0b7a17ac2578123176e313420e816e954713341bc8a2295370e0451041ad85120a2c27a81ac952b0ecc53e4a8f850a0a2c18e831f96920c7c551431d850e0a2c54782ab16b60c745554a8f96d20c7455f4a1f96ce0c6c5a649bf8cb6006414280110c6601c403383290632281418e89c286330c6418a89ba86530a1414589bf143e0ca45004a7d824a035a53bc285050e2d4c50282b3167d29b6058871e94c70a1c14580f701f20e2637a855f0e6109c61c4812d04e22efa1e0c3c10681298662d81f89493118c12c81c6810f021c56447f58fea08143b14a3594fa088c54a42c394c60b0a3f7ca6501c61fba3c1c4c30a450ffe3c183ff15da0fec5754895912a08143cb41cf86422a8a0d8c1cf03d2114c62980030361286e2fa83ce93f30c9455249f383f213ae02984ea93db116c17681c1011a07e226bc4d70f0e01ac3b244d780d2019c3f9410389ae040a2edc5db17b522e61f283dd088520be25f8367117120b61b98a449013046c09c4301864e18aa093c12706020e3a3fcc82d0cdf1dbc337882f048a08343fc466f8ede19bc404820b105919be136866e93cf20c4224423d811a08f24d4c48505dd0f6e1f183db0885176e5c48b728b9f101c5d188148b8732242b545198036002c07440b3891202ca287c49905f1143650d8178889b0e642e14383873611345f385c28697143c28682f306960e0c288c5db0b9d13e6246852289ef26a411189a48763069c225439582560e520d6c3b10719056627b84f907ed054628c815102b214440d649e580822fea4f1c04706622de24d9c3271335115609985b7059f17841d1408587920f140428455059d26b62dd856d1879236e48a88db1251269e25d8b7c8fbf050c3ef491387920f144894929878a246217ac3c5078e126417a486d878a0f1c24c8317125221b417a4929878a140c18b83a09243140c2f183a08c470f141e3831b0932188c2cc49198a060e82311c62305e924561e483c508a20b1a489c0830591243609983a291b716942ee42cd88a20b322bcc40d179105be0b785788bcf0dcc5c2443182d201942f3409f86e6027a02fc05f0861063e5b6818e917b22f41138223151d175e5888b150566279a220c8db0882175a218c4310549240646d819f13f1236e4eb89cd0556273a261c259098522f653a822515a921de43b81f4916b128410c48ab93ea27c415489ee8e7b22ac39e84b90ebd22ae25d84b50e7122a60fa81f7016e0632251c0651371127e251849f0a45221618b8ae49103) (q (ReplayFast.packedGroup 6 0x9e432041bf821a007c04c806b003200441dd8c5f00e206fc134870b0e2a1904331827980ce0a6a0dfc09b00320044086807118be0eec143828b0abe007c04c806b00460a140758243037e199c09c867107360222121c023002203ac23541bf858a0a14143828b0652037c09bcaa7055a2a7a086c10d01320a1c145809b0abe19e43ae8703049e1962086c27b00d61cdc3238205037d02c613c81be813f166c5c5401f80d60a1c145809b0abe007c1628666803f0264259801e80e704dc288844c803f0a1c145801f0abe026a00fc09f003e1a6c54a82490862196200fc099013e007c05880730a521d72058c289051613a427785ff0ea901ce04f801f0e5a027c00f875d013e007c32c83c90132027c00f836b04ea121408d81670162184c0398678803f01ac13d866704f6043404c852509da046c13a806b02ca298c00f86df0e3e0f24121427b8966026204fc1ad013e026e0358207003200441be809a813f09d41c484ef06de317c1dd811f078a13fc04c82870516157c13d809f058b026403586470e6e1bd4127c529086e179a04fc019002201c413a809f016205a4033829b0dfe03dc605824e85370a14143828b086e02245038315144109ee62f83c5013201ac13d86670ce20e5431686310a52121428d80b1086e17042fd83f5176e125c14d84b70956082c1628b9a86df0e6404c806b0d1219141df837d0cca1ca41a28529086e179c1b74399871202640358019050a0a1c38f839b07761ca462f843701122d4c245831c871b0d5c26c410d813201ac143828b02190e2604c874f0a5201ac399828705160eec3268c5f0e4e10dc1fa82990e82157c37d85e70cd904de1798a90821b12fc2608388813301ac39c8c5f01321d7c0868751152a1a5c1cf83a9004600440758a8e821b02643af806b18be1ce400c828505160e6433b83c3151e122c300865481331cac1dd81ad18be1d6409b801900220a1c145809900e21c042af838c813319dc00c828500220a1c32a807100ce02645028a110556289a04cc65502d202c407b8277035a1d441e2806b0e72081c1cd869704d21c5c08f80990a660e042a2810d0651026e038809a80d701ac137806b0022008c074828505160f02133c16502d218ca035c20700d61d7c206816f0dae0ed41ba874b003e008c142801105160d04074875d0a520ebc3aa82670c1220ba133c6e90eba121c29483c506d609e42f584ef04ce1c6a1b5c287051612fc1b5441d94e2088c545440d80d6007c37481ff0eb90f0e10383cb02dd0e561f883df07da0f9c143828b097e1304334855f0cc101ae03583b7096a0ebc1e18375072a1caa1dbc20702dd0ebe1d78a7c872b0064008807118be0e36142828705160e341ca8299076e103421c80670ca2107432a4439850a0a1c14586770ce2107621b808907022d72206c287051628441c08a0c876f081c326874f0cda334c3a8439587e20f7c1f6828507ce0a1c14586690e8e192c3a2874100ce10dc54d8088871b0fc41ef83ed07ce0a241c682990cd21d1c325874500ce10dc50c438d850a0a1c1448ad682730a24145813886df0a1c14586f10abe1c8a1b6c2b305722cea039c287051603e407b807286d713040394243891217ba103c20706c60f32103c207076a0da41b28666840f090c10383b506d6199a103c363083a0ed4103836b86de0d8c20e836d0ced090e1da873107e20f7c1f683e706de19a2103c3730e7106fe00f86de82df026c00c801100e1054e206891c81370a1404d82870719026e142809b15ce054c1f880230486086c3be4153850a0a1c1ef83e7088e125204dc1bf050e0a142d5816f040e054c1b582ad13be026c2b785650af2075c0ea878105ce26ba1b5c36b050e0a141c6cc5f09290dae14282870b5612541f8802307be0f9c1118b270436090c2234207850a0a1c24a83df07ce069422341bf850e0a141f8822b0046086c2d581bf044622aa0dfc287055a0fc411580230436088c593416f805e00ec4e941538ba2064c2a44147881a05e209bc4850e55026e20f815280e71c0c2af874a80d7004401180e9050a0a2c3e94065917a1e241558230803f01ac04d801f077a01cc1f8822b0046086c032867b0022008c32d8bd701d2128a032c2450d2e12e41da868c803f026c035801f00ca0e5207ac23b0319019656d801f803e03d409b824100c904de137869681eb007c13783b709721a32032c26f0d05007e03980f5003e12d436b8703047e081c35b401f80ca007c38182410ebd019611f82450e01007e07a807317ae007c0328aa90d39007e1ef801f07da05bc33d869d028e098c24081370d6505be10386bd04821b4a09bc1c508da1daa07ac0f5048204dc1358696826f12d4135869a81eb09ac341409b80d601cc1cb83f100460044143828b025e059c1c6809b04c210e40df821d01d212bc1b586f10dda0f2405880dd04ea046c09b85510a6603d407c84b50dee05bc380436b82ce0a1c145855f047e09045eb850100ca2f7435386a30d5a0dac1e480b104ea046c06e88ce8a030044097802301d20fc410e89b8895f1c0c11f8bd709461ada0dfc43901360984039812f037e1cb433e871a837f059c1cb81bf0e0e0f2405884af023a0ea438844af81ee09dc30e84b0837f059c1cb81be887301cc21c80b10cc910e604d807308720e5633086790482) (ReplayFast.packedGroup 6 0x8cc5d6402581960092070c34d01c2038c3b0434d8ede03743bf434b87d608621a3c50718cd0cf609681628653064403b431d806614e418a4319876a0cf218ac03301390bfe17f82d2861f128410d430187160bce23082d285e305641c9428181aa2e1c5d94005880611441408381093217a41eb85b50a5e0012177c22714690b46168838e858b00a4601427784ee03dc606429d84a2035214dc3ab07990a66291817718b50a2e2c48317064e2a7a144c37117e10a1e0f6845e827b04f45c0428582ee0a9213dc3e507ba111a13cc41f0ac509a619c8144812f002404b4267884e111a121c30f05a5001616680050a1d082621b843b1091081e1de83cc83a704dc00841bf8f66089c3d741b79462089c520411d89ea329200cc11d003106b60db81bf035a074c32b8017096a194c12282030c69074e1368638837f005c10281b7802e193c0db875b04021ac412284b50ead06de327801704da07f436641ad83fe005a0bdc40f090105de02e8c5882e3075405f802d0b86133a0b7c047019a0cc407741198852218a008c01102310566008815881cb00440724121802204820a3c01110d504e600881b6826f00445af413180222f2a095c011175d048e0088b74804b0044012410d80220fda080c5ad195103f60f681e50bd903ae1ea85e481bf07540eb8a5e803f0c8400f40d78a5220ba056c03b028d0266204830080eb022c04c40738022079c00b8be480430d9c1a6401d86d20fe200cc39d0961005e00c817102e620940f98521098e007403983bd002e316c28f853f02c202b424183f30042003c1e6836300ea0c34075807106fa037c06b80fd05ce13940b9851681fb057c010800f18ad037e0af8021001e02a462b40d782021b22039c8250a42131c0b9817103e6057c0568021001e0ef416d83cd029201d4077401d8032209429084c702e605c40f9815f015a147c1f98021003a0fbc06b807305a60ea41c883cd17a20b6416d83790c0a028a039c019104a05c40b981f3015a148426380d702c2057c28f83f30042005c06f83cd07260d8c18680eb00e6190c327863d13521922039c019104a05cc0b881f301be005c28f815f18b60f341b18393015a148426380d702ea097c2418073078e04340b381230dde1c74382872504ee131407e811b073613bc1a5861282470fcc010830d05de1be4379839b10a9043634382ef0d01040636082ef0d7501ce00c882502e205cc0f980ad0a42131c06b83e1001e037c28f815f16f2005c0b083cd07e600841c9830d01d60d8c0ba825f09061c84397868f0e861cfc1cd810100e60ba423f820b0d9104063478167003205c40b987430c5e05d40f9815f104a147c12f870d0e420074007809501560724091826d0e91037e00c882502e205cc0f980ad0a42131c06b84830796037a039c101021a1a0434286930d1601cc34c410d821a1c3c37587090e261c6413b84c50a4e074a086c10d08ce04ac37e874d0eb601cc39a412b82ce04ac39d83830ea504ae08d827502ce0f2427685270a0a186c30b859702b617ac1a38c4c821b05cc0e186050d961b5435d86c500e7131403941018e5e12ec3a440eb8a42235a06fc2e507e600841f4817305c60ea40e18605061a040435d86c50d821b241b282ee81af189c03ac483002e0f840b8800f06c60dec1ba817b00e21ed40d586ab0d4a0bbc350401981ae19fc06f86e7096a1b94122801904d61ae200cc69f02ee006436d8175002e05c400782410db2084c561819900ea272a06fc0d704de19fa06bc65f01ae1b9c09780190db605d4010800f01ba03a406f8a7304da084c35c86d9047e1a7c10486e281bf05cc0ba841d04da072c35c40d7825e008400780d70cbe03a400c86db02ea05c412082450db21a7c10980dd14e6064c54240d7896a1b9200cc2630cfe0064370811d0042003c13286e7073a197c07484b1096a154437285d90c420bc406b83b506f60cf206bc6e709761b7200cc12b003102c61dc81488127091403b40238a42139a00fc32306262d2200cc17502e613ec12f4011803e2a8c05880eb0046006400883b706f603bc03883cb01ae024c098820b0c8d035e05881c901ae156444940b1803200440388011040e05bc00f837b004603bc1e5828501621b1c32e80e101be0434033863a816309ac0584131850a038406f810d00ce192c179864c821b0c644e140df850a0a1c14581370651024e00f83f107be0fb414283e7050e0a2c33386690cda0bcc19484e506da024a058c011003e0dec01180ef07962a8c1f883df07da0f9c14582430162199c33480e3189e19b40d684bb0cf102c600f8aa3040e099c06e80df01621cc45318647078e043c0338a6d0a96270c098829c81bf037400f8aa301be06b4086874104f6192a086c2870516313c32680670e4e0a644de40df850a0a2c3ba84bb01bd03ae3388019002201c43288067076e007c011828506f60f2c077873706520c6407089c281bf019c32c409b938e088c4ed409983ba130a044c3a909f901ae15c8b16803f043400f806b0046006400880890cce198c09c8269077603ac32d8c5f073601c418e8a76811304341dd809b0032004403881bf050e0a2c2af810d035a0264035802318be0b1413c826901d6090c06f80890e9e194413dc39b00ce270a044c285050e10dc0448315154909e600f80990e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x7141ee8263037a136203ac3cd07760ed41af4057802e02ac0e480a3034a07d403a8c6718c61e0c11f805707b6218462583dd04ca060426c40578392028c055801708d206940fc80b7002e2f3c17080568157072412281010156063c0a581c3076e05040858c9082970724256814b060502ae13780aa82970724080814b11fd053e0a789e683b3141c3b98522829f0d1c224405380a6053a0ebc52909b9075619f8ab30ff107363c488bd055a26e20e5c40f182a20c4283886080af16ac0eb8a46802f015c03b80170126015a0a5c265015712d4055410b88c6076200bc01704de099411f810a802f005c0a0c0ab096a0402085c05700c2005c0a08101031e073407b81d5042627842c585870a9a160c2c8810b0452052c0e541f780260e420f0c38f09f9076612c81c083ab07543e481fd11d9075610581ff0f61072e0e5824a839b1f8c0ec40ab973a082c0ff87b880af005c0fd823f002e07ec02b82630155015e00b81fb047e015a0a0cc55041607fc3b34057802e015c0fd8265015702ac0a081cc831f07540c741cd802e07240d5852d0385050616f801703f602ac0a04057802e07ec11f8056831f315406e862880af005c0e4827303f6063c05580170356070c12b825900ad063e0e48273039220c400b81fb015606ac5d6818f04ae07320ecc7c103fa239a0eac20b03fe31b2055c017015608fc0fd40ab85c202aa0c3c80d103102ae00b81fb03562eb40554141802e06ac5d6844103aa0412055c01708820e4c0e581e100d5015e215818e802f02ac03b801703ee02ac0e4801703b2141c0a08057091a061c63c828505ce073613e81d5039a0e2c1ab82b31391076600b81d903ef07dc0fa81f3091a150428b41f7802e0eca0ecc017039213ac0fa8187802e0b7c1ce4141802e07242838241014607d411d852281df02c4291408b839201e4283805783ea07dc02b838c80f320c427588a8808b015c0c64017815601dc0e4808b0482011400b80ab00f1022e0228017015603bc045410586ca1eec15c851481df02ac00b81c90b8a137c0ec82bb16e6158463c837902ee0a8a045c1c900f30b0c2e284df087a10dc1d7805b80ce1e52022c1c900ea011412080a3030e016a022c075008a02dc02dc2e1002e03bc1c94045808a072463c808b03f2187c051807900120034663816306f20412022c017015607240f58b7300b601141c9405b80f2098c0a08c4b02c60f8c02d41d98b8a076426f42bf944a2d4415c8b6a83b30764159860b03ae28e20ecc1d503b2171463884de802f0ee428381c90712116c05581e7002e11ec13282ed0026006c05a83bd0a42028c09b80230482085c0b182bf09510ef60f380170a4607e4058842f03190ee605581c91872014c5268831077a098c17689ed0026063412083b8877b072461c8053149a09cc12c83bd06de283a1dec1c9077312d416143af8ec6082c3fe438d885606321c1c523085602c40c6436594ae297415989aa86af28e40e68acc86670cb4145427d84fa072c1c58c7b13490bbe5fe84d302190b4611888bd056a061651a82ef0be104b63ec84b50fad04a608c8bb082430cb41958b4c81df046415240df81be2a944e282ad1559037e06f82b9055626f206fc9bb05662a72058c4d509a20432055c0ef0392091405181290156068c63c8c1100e200fc02082d101be09bc058835e81bf037c2e283b702420ad42b041218b8a037c15583751856089c1dc879e815703bc0558ca3198e02ae12281c9014604a407781e7002e02ac096826f06be0ebc19b833302920a4c090412d835603bc05581c303d6061412281c9014604a411f83b7025a0cdc0de83570036023c1b2435797b60724051878309b2128454c41bd86ea0eda096c0ef075e02ae0d5818503920914051823f01de318c055814104c60e341d940ab839209140518c63035604a407780ab001a0114096839d030a08fc03a81eb0f060ed40de412d839209140518c630156011400684ad03560614094823f01de0df41c1830300ea07ac3c1835702c606f412b83a902590ee60ec8a38876f0e0c07682d0871b07ac3c18c4b02c60fac1c64303957a0c0a0dec41517be06f4139421f87d6087a06fc0df0aed0ece02f8516875f171426f82b901be2f6456943938882075c1b341bd83ce005c0de8257021a058c5fe810485a31efc51581d9150503be11f80ef0392068c12280a3171a07d41cc878304ca20c461c83dd09b20b8c1e6818186ea0d7a077c2df0392091405181ab030606040c2839d071207ac0b182e701de141c28482650a460e4c1ab83cc81df07241ce838903d6058c22d80a309020f74077852309b20d5c50740ef871209642618bbf04e60e4c005801b0766052416882fb01dd0e7602f839c8757274c58082b915cd0e7622081cb00d50e6e45e89b9057208c21ccc9ed03e90e5622d810c872707ac1c482ed02c60e4600d810487172b440e68a3e84bf148c12f84a109b10d7e1c5835f0fae082c491435f86be082c620438b897612e43f4820b12550e2612b808f05d90e0e070820b070329943f787f886e3141c291436f89c6148a1b6c54103f10dae60a847508b204aa1b4c12306090d9e5f78c9f14120aac50a406b8bae0d9c03589e886cf0aac15689ea826b299c09a8a5881eb10bc07a412b825612021b2c10502c504ae0a3812a869b) (ReplayFast.packedGroup 6 0x34c04883870485087e15e82fc82af094410f815683bf0ff40ef430187fa100c58342f193f6088c4ec4297852e273a15ec2bd14860ac417842fd85fa0a0c58042fd83c2088c4fa82b3164d0bde57c8223165d0bc6579822316550af615782bb03c20a5e11189f08507088c59942779652088c57842559662088c57f41e3829e0d2c0c041e187120aec15789ce83bf136c25e41b1938a089c4eb41a191422244102878c83370da4153410b88ee042a0c3c13f01d104a609481f88307275411189f6811f29441118a3c811b02fc1f74017838e023c046801682eb148c219815882e7067c0d089b482bf066c0d8415d86c60d1a09bc1ad026d05460488300804b05d4012414182e60e52002c3170009044608883dd17a504e600888c10f5a08144714117875e296a088c309024a0bc2062c2df00c101d60c1813880c301d462e807500ee044403a80bb047e018413080c4822301d405d803f04d603a2062c21700c902ee006887a8167102c20483fd15d502862ba856f05ee2c445b08b0880e308dc12a852280c301d4507806106f230aa030c2d905c611e403a8055141e01c401f8027001a30445c6807703460d8c14b847f00c230ac1a28353069e0d541a0814118ea0f9405d85d303be06440e487f904d608fc130821d050a04b41bf80b30a9616bc15e840902a60a3c2cd85a30b4a171c29e83c3018a02840998a73050629ea05dc3e507e2298427c81b502be0782059c1110aaa1612053c2ad15e101d603a839b03be01d41ac840f086a078c22583db088617f41f28425084609b4130826b047e0b8c45a852309fa0b6423381cd01b203b45078363065e05741c78117030e02ec0a88067014e0814482891f0166249a053c8f511d2029c47941518f6e1f0c3e880b30fb902ee0a882fd00ce05a427b84b5017609dc483820511d50bf617e83e10f821f3c05987da87c3121c4168a4a830f03ec0c38205103a209c059883286b30d641cdc4e5141d0d6620785fd173207d2065c37b01d901d6065807504c209ac12083e1141e0dec076839a819701d40ef847d019611041358c1f01da037e11380de80eb11fc1fc80750403082c25a80ee80eb078c03a810503be01ac22083f9032206ac13083590816124405f822314860fbc15589f08317282c50c82ab13fd03be1008897116608143cc407588fa0fe423f81df035a11e417182d9091e0fdc0c58261048e03bc03a84a501aa303c0f04075820601d21fcc1c903c6077c23e82e305b2032c20681e7048e01ac220810507f21ed40ce8233120110360f380cb020a01ac0c883f9888200cc2058179092215942b580bf0aea168417b8a17013227fa140c34106ea0a021fbc05f03550fd642e80b705450fc6065805f07b233321f7c22313dd0fb618d8a1c83e31ed4119830683db2fcc45a81f1020104e60f681388317032c0c5414b847e052a101c20311350fa6017803913690d661198bf286172f6c5c48bac85e32f4c18483e505e107ce1a7830a8197017c098883903e501ce0fa813103e6148428f807301960d6212ec235046e097429143e78836143212ec16304ba08720aec15d071d0f561ea832711090f8645a88d104310f7e24f8bd287af16fc459401f877e007a1eac88115d10efe1908327077d007e00f8a1e878728ec5bd8a32818b2b740628afa8143242c0508083159d0f0628e852102150efe18b8b46877b2f8c55b831b15490ee605f8536876f003464943b3876a0df209ac135076626c415a89aa87670adc15d8a5c875f02fc50240cf802a02e4067439d865a27021c9c41110690e4621d88e0871b0b741e6438b857627f21c4c9d305662bba1c2c523023213621b4c013002a0e140bb43658822099a1afc7ff086e1ff210ec0cf04390d5e20e822710c90d1e1918184841f0fac1074221945e0884529433d958a2d8457143338efa2b9a18fc223149d0c161118b248607295452042ff95d20bbe1118b2084a708d4129816285170874468866a82830504195828a85db15fc0fb401d8a520072144ca79044a2b62142c261067909f6070820d070109c63fa87fc84b70374088424b829e0872114cb4f065a2aea108c51d09cd083e1ee84808413082443a843d108d082e107820a8407081444742018402080c10687b884031f9c10088f8841f083c101820d0f6d083e47b82010fc9082e44a88b0826f04dc0fc41ff95ee2cb41108ab083b3096c0ec4121864a04820fec83b06d107ee008890e826306b409841f78022083a05ac4a5016907660698270839f004410841bd83b6173a0c7c4570889044e0088112830b061419281ce830b2d341958aa0830307940e3814f84a2079204ec09d0bf22e5207fc21701fe08620a5cbad0355051e091835c811f023c0e3414186660c7a085c2ef0a4504060678216816b095410c40ab85fe0432045c165051101d6182818b0ce60a8200bc1f702c500460e48017002201d40fd814f015609043b9808a815701d40e480170022053c20781ad08b630e40a381d880eb005c00881c9048a072a02bc185117a0adc4dc405382c211c40fc401180ae06b400b81c9016a01d405581c309c2090402987830016004c00d8871002102d6055801709ca331a055c01700ae112a051c0670f2d01d60fd8057848a005c05581c900ae070c05181a503f202d42618c670f0608fc03a83db10c2)) (q (ReplayFast.packedGroup 6 0xb5c4c0410d85be044406282d902aa283c173893f023a25441718981122616dc2d9852f0bc2169c0d6810d12fa0c5c17a410d865e03340e28977026e07144bb89810256087c0864137881e260c1598136821b0cbc066830d038a25dc086815908ae2f141b5818b13060acc497421f87920f1c20b829f0092012c245892e82570f141f583dd025624bc0c5812f074a13fc240412b87ba0fac1f282b3130604ac45c41c58a860d3c1f282a08223283c0aa82d9081207140e5831106360c9c171810b132e033410f89890a860d3c1f283f3054e0444306421f855a083e6348932838b283c0aa811d018a0b9c49b81c5064e0b8c4a441c5838a0f2c4a441c587920f141e381f50b36167c29585a50b8e178416482c705ea0e8400183d1128a13fc14f81c5128107d624e893883a30c8c4d94155823a0b7c16c80c505ce250c4bd895302aa0b8c4c84155878a0264193859b0b3e171c2f082f50746263409781d1130e0ab4498818b02a907460e883270132166c2e382f5131a13fc50781c5841e150a08ec2df05b2031417383c5038a04744bd832d043d047617380c505b20b7c0e2811d07fa07d4145811d07fa07140fa8236844b0f1448641c587920f1449f89431716166c2d2808505920b1c49d807b089e0714128822512790476148825d127e250c4a5840f05c62e2c4a4859b0b3e16942f08085023a24ec27f8c3884bb0a441e2825d12f6087e1718b8b1322087c2cf4291865a0a2e19582e31301097611b8409039508de1e282e3122611544c0421f82660b3a0fac32d039507461e28099064e1f1a0e5c9130b6218aa0e1c19f02a505562048035051e166c2d28913131e0aa44c3413798d224ba08ec3c50741042e193832d12a9041600883b881e70b2c2dc8370819f004460340b988320f241e38197009a05e42d4829e8167125405982b5071102ce05982b1055e281a059c38b168102c606e889f02aa2262046cc41124501e62038b9f02f101ae11980b480a70a2c00d80ce802709b4132807915be0eec137806b08960f6c0e581a518ba064411f8c4917be22d402981f5011a00441ab89b9002610442218417084a1e2402580b10f521d943d582ed01e61e72058c01100ce32ec407401384da01e456f806b08960eec0e58c4904ca317411f88b504de2f7c046801305d22bf4058401384da01e456f806b08960eec0e58c4904ca317411f88b504de2f7c04682f3002602c65e781cc811b12b4488839880d709b408980b904da09941dd826f00d608dc335850700360edc1fc406b817209b41328079035a09bc08e82e708ee11ec283825d021602c43b880b3026e03b406d83ed0622091c0c881d100d61104082849102a6023209bc50707ed04761dd826d01722f7c132826f023a12b41cc411d84da099403c826f06c102e6136826500f22b7c1dd826f05be0b8412b850b023a312427884f3054a0dd414880b9026e004c5c682a3153104de26181c306a102e613682651956310c10f801b002a04dc05c42a58a1613c45ef825704da09941be8361195602d406a8235001a006c42b82a486c300441a8c3af04620af411f81bf0926231c117c8cd0f52203c11788e0854b104c1b0816306a20a92209c1610fa9071e11e81c680f3099456f826f04da0eec27180790226097203cc093048a090460f826f01da142c05a801100f104de43b8136880b0e441e643ed8a3207121f3c40107cd04ee09d89c487c7064403b87b482bf15d42b7815e87872a0c2498a8081c71fe407187ea84ff054c1888144813b124c05f809c84f309fc13c439984e6146412e83f886e310145ca428584d60a120e0c32307d9014e0e081c500a608f21b7c04706622fb21aec35307e90d6e1ae835b085a0a92012c51900490d960ed815286170de41fa42fd83ce0c2a12ec37104e5048e09182fc8407080c3c54257866e03b20c3c0c9030d087e250825c837b037453540f981f22f520d3c4cb09aa091a044c3e507c62b7c04483cc831f06941b2418b807e2dda0bdc1a700ed050608981f4827b013c004813d0c2903fe40a81bd0ace0f4421f40b781aa157c07f407989ae26e2038c0b7041e044c0088a0f031e05041398079057a091c038807709ae290a03cc513022609041b7825900f1050616f851302260044131839900ee135c02f8c43120102de28982d905be0b9c08980110f0e02dc1cc818f01ce017c1398105088204bc05f818b01660f0a05bc011111a02dc28980790482103205bc0110a262234418845b02f6083c0a0841304ae27cc05b825904a2044c008854100ca122c10f836f081b12d444542578a2607ac12b845d02c50fe617982e887ef1dc403243e18b3a0a3a1e1c03312360e3a12ec25d19610ebe1d787ec8783166c14743af8ef60ebc428884f041a091442043af909e1dec534824f047e21321cdc32f10d1063e0c7817a8257044c0954395864e054a1c8c3b5028908de291823711690e3e019817887130adc1548a12870f093c465434b83c20d2c4eb4359866a0cdc17442ed985a07a417685708217141c085435581be11021a5c2b115e505fe20d817e85e70474179850a823304641534347856e0ad44eb4103820619cc1534313862628021a2cb5309262d52184c40917690bf61e08360857b31bc414839083a3110403581d10209090e4e682bb15d5034e03081e48123) (ReplayFast.packedGroup 6 0x223206ac0111112004402280d5179a238206ac01101aa0ebc137801111c6011464240d5825e00d60098272805f00d4017803b13490116022826b016a03d40c8811500ee038409280d5136a064c4db412580be063c07840e181c201141358c1f07010386106804504d6307c07040f5808a09ac0c8807701ea307c13e812182e604ea07ac04504d602d660f80ec808b09040c8811300ee01143da8115177202d403b801109ae10144dc40458482064403b8c1f0242132c26480f509c201146588bff060d04860c88c1f0022135c1208113024201dc29180b5024a10143d38bff09ca0de40c682f114860f7c1ec819f092620d41ea88d4824b01dc4dc412183220476062801300e1044607e8006807b00f4422410d821a0adc15a8a28821b2d5c15d8a0882170d1c12140f1918a03c415b82b115390416016860681e700fc245821501d103c64dd82a9137903ae57a8aed055a276206cc4090f7903560ce819914dd02f61a9838481630dd412f403d807a02c205cc03d017902b601e855c813f00f40ad409997b604a204ac15d030a04841938ab8810b0d6c151408180220b12025c3ad024a052201ec04b007a020404282dd129102160258081010a24dc086894d007a0cac46d82d512850216040804b010a2514086894d007a0b744368948810b012c04089390096020401e8331008e04344a683c505aa0b744a18949122a140c2db85e104460e9449e812f01e10206170803d8096025401e8311010224fc4c0832b19422542040c03d062202540258327021632844a4403d812a020401e802f0172027c08682db010a267c04c8990810b1024147859b0b4a04340568995010a311c4b8409f812a020401e802f021a027c06c82b7055a171c17a80d5044e259a06cc081007a00bc20483c0813f04344aa80ad12ad020604a804b021a24fc4c2809f130100f604a804b021a00f449f89851302020404fc8db05b625ea040c03d125e02544c0804b127e0c84195831712fe2544040897c807b0254075803d064e0c6c08581d11266265c040c48b031601440278b92807b03ac04a810d007a267c4b2803b0132036201ec0eb021a03cc01c80ad126a043401c80ad020a26840bd896b007a2fec4c580810a56027a082c03d007202b408682ab17f6262a079c0eb01e604344b3894f125a24a42458c010bba01544ac852b01022572079c10d007602b44ab8935027a122a075c0950096252419380b9007624e206cc2db132102b620480ac81ab1024147859f0bc20264494899713222624048899a81731024025810d129a2524056c3e1125102666198914812b012c08682e505ae253449f8943122a16942cd8b8b126e07d402583230f4e251a025c0990806025402580350c460a3c0e5859f0bc224a4056898d05ae265a056c0950096026420181cb0172035416b8953015a0f2c4c740ad806a100c14785a30ada072c15b82a91262261c01f881f12be06440ed80ac81ab00d4201828f0b3e1784494859b0aea2594111897501aa0a7412481b312dd02e604c8095009600d4201828f044e167c2f0892901720b5c4b240b98806089c0e5895e809702e407982d500960364088404b8132025405c80f305ba0b544c889290bc6180c2f085f70a0604144a983310726012c4c9895f131e076c07581de8223257c1138952820b03cc05c8095013204144c682f50b92177c49482dd1321041616a80f3817225ec04a809912b603cc4be886d022103ce16b8981125217842fb8c09044625b414e89728173025404c84030792114416585bb0b4a14f42b685f30172256c0ed8315102a083423740b985ba0f2416585b70bc224a429782f5132e25941e482cb0b7614f401981db044e2dc44aa812f06dd025604c83c9012a02e407981d113020b544b28105132103ce05c809901e60b7408e82d712f504761e4895b020b100c0ed89a681e70f2401a8323020a0b5c4c782cb0a6e03cc2dd820d0ada02b44b1410583b6258a05cc3cb017102061e483c7010102e605c8095062202644c0810b006a188c4cb80cd041e00d41e482ad131202440828990817312ec04c8403012a0f2416e82d512ca04744c840958622026420183c90a060c9c18b832b012a012c4be82d512c204744c6409586420c9c2818403079225fc16a8963023a263a025c0990a060e5c20180950792012c05c8133129e0b54095413387920b5441a83dd0a86257408e8986817304344bb809105d1012e2818403017225444ad85030066076c481892f099e16a41e483c70096067414f83d100f102e616a83c90172253c095c953023b076c5be40b987920e4c05c895f00222df205cc3c90066076c5be8993017225a460082b31261026608683c9078a02644c2811d0622259c16e899f0656255c16a8393132a268404189ad059104760868099130a0b544ca812b082226844b38c3d023a1592095c083021a02644c283c9078a0b242db852f0bc20bd44cc89e312ae089416e899e823b16944894099821a02644ce82b513420aa44c58c87056e24d204cc409021a04744c58099133202444ca81cb064e04aa048c34f054602440bb4099821a102418d81cb05ea265429782d70b3e02644cf411d806a1024086811d13320c6c60e82f4823b04341568935023a04ae1e5899e823b04341e28099064e167c2f083a3025e04cc0c589568223))) (q (q (ReplayFast.packedGroup 6 0x2160b08084800f001c015408b80c2092a044c0bd0a45021602c8084808b0794045813080870474013403d8046112a015c03504da03bc01184b50415008e011804504e20904101803d006a09b4130802b01de068466b87f0807b008c0228027006a09ac42182050ef100ae011803504da03bc25d837b0079008e0158043006a09ac01184e10112108404a8119001214640c3813b01f2026204ac0890046108401a826104d600ac02180cb01ba0264071803d012a0da45e740e385f6066c1a140dd8112008c015827b183e1da404c40cb801206ba044c2410046022404cc02b008601dc022803504d6101460f80e301e102265b9842506d9008e03b802b008602cc27382110046133404c402b806a09ac272804300ee032c015837707ea0d52015c03504c2010c03b8045019600ac01384e5048201841ff81e7002200f407183c3097605e42b4857f04da07dc400889d1146037442540438482040401a8411022a1f845dc8447008606d40444101806a09ac1c6825704c201dc080806105c207940458a9882030c2c1c640b5842e086400a8c20811704040f788b4808709ec05a40378fd21ddc1b987c5006e1fa43f38611098210dc0eb40378a9e16343e287e90eee03dc4f080370f0a022c3ec854f05820d8c313403784c6084c3e6402b806e010c015413f846204cc0df4123835a048a09ec1ad02e904ee0d68146815706b405540e5835a039204fc275013d0156291835300a904c60f181e50376304a06ec0f701b9027e08d809e81bb037405c4129825226ec1928a02825f08a419189f882530c8c1ce411d8876002a012c1e1004a2c0204ec411088500a61fd80290022027208ccab3067e00f2015c02b14e900f601e826b0251029e06e886e807b091401e80450f2100f612082450ff2011401a82610079023600980a7004e011404640a78262029c1368924814f091425a892280c30b7c03080a700260474122812e814f0ed41e6806106f6004c08e8011014d015602a811881f305dc1534027804e03e46574027916609bc013884681f3307c0054027806a1ff413088a104da22cc3ca816701ba002c09d836306f60de401388a7115a0e7c07c88ba827709b40058261114222cc1e683970fe2090444d413780122fda079c0bb01e504ce24981318022042a08bc039012d042e01a823f021609bc1d788c7006a0914132822e8217238c00c880e81c706f4071410588a607ec0af85f281af09dc17f82ad030500360e0800c81a7034c4338337146d034e1138223145a0cdc527405b80b60a5a038c0710435031600980110189033e051812a818b139422580a7814608fc09540a3896a0064408405b82da09e2023c02d019d010e01d8104807f065c1f3402586c60d2a010c1ad03a5007608583aa8017009400580211161002e01f8025001608241af836300861e5c051825b0a8a16f400e885b06ea22bc63588a48087009421b800a807f09ac01a4025806a09b4313885a8043002c00e84b507ad007613680110579002e03b844b001600d41358a430362003e04b80090049002e225801d006a09840078247033a01dc010800b05c21102005c0c507c608ec119823903ca08f4143852317f2002c0a88359060d008602f83e2803b00740108026803b028c03380270f1e00743c9837509721e42010c021090a1fda010c7ff004212e43fc402186ea1fec06b860f0baa165c01087f6804f016c3fe400f80ee09ac13680ed048e112c0f8885a801b0c4c501400b847207ac0b14009814e04cc11f824104da08042028133008e010c06981b9026e029c0768061047e0904225803f004e003c006800b0012186420a8117047203f40f5838303120564142411785d206e40f3831108960ffc1f182d306ea0dfc1fa811707fe0044220836702f2054c2b589210689045e0e78440816b099c09840a78266011c030813304d603b41888261016a00fc0238043004e0794313833506ea0ba46188be106fe0fd40f383090322045c22080eb034a04ec48c8ae9014e275209dc5dd0bc215bc2cf85990679045e0c8801102f2054c2b2856b0ad215bc2f1857f03ee045c1d08c510a062d8458681a506cd02d6099826b016a091a09bc26b02670e4401a8245047e0f341b18011002604bc0958375002200643b2880f100e2014411880a82571eb40958812825f004408f412b91c60e1c472402f805e23f44e68029146d00660948035002213fc0958019047e12d446487ab01ee15542a285cd025e23741ba811e825f131465688d2803312d401a823f079a04ac094801109fe23243d585550a8e154c08f8bab074e0ebc00c88de825704a400883630c4e1e82094c2450069049627682130499047e63b88d881ff101c07f410f867220d207ac425171d03860978bec807304fc0b1403780760fa2015c039006e00aa06acbc118cd01c6129821c80df004461681e900dd00d6008811301aa038402287f301ea090443e80f7006a098c13283af00e222340b280dd021e151c2a98019110e2ea427184e1079a230c1d38144806b03840228011006a09bc5c88625111903d6070804500220d8c120887d01ea21fc3f983cd072e0494443811f069216542ab84b1040e0eba092c3ad053609ca07ac0e1008a00441b183cd04ca223425d83b51105038606a80e1041a0044161801314fd03860088013081a) (ReplayFast.packedGroup 6 0x21a40064001832200440308021007200bc184803104fe0e5c00288fd02f215ac29d8535001e0ccc02080bf02e20204000800300fe01f403684b105ae041c084855312f202b2018c0210322018401c802f002200c401980090612001447e81790ad614ec007803f056e010404082b1163a10945e78541022e01ec0fe4041801e0c7a01fc03903220184010802f00120c24008800f0efa023c12a8153017e0efc18880e1000100ce002800f0066290c15b800f04462c8a01cc021002206440078039044e22f41ca822305ca2a5a01cc061002206440078005044e22f40df89b9072a088c54b8a2d02e20b5c5494021804200bc01f4033801e0a0a010c2e100c200c400b8039004200ca01cc00f166d008600b8021001e05c416a81fe8067003c110403180c200c4019802f0072050c5d280ed019a0b9419d4039880210d40088191001e001447e8c3b016615a40a5857f03ce073c0fb8493060602fc1784033800a00c421a81ab086a00ca018c039006200fe13483cc8067017c0194039805e00c6030819105c200440028031187615a42fa800f044e06fc2498223145a03fc25a83ce8043003c002814c801f003c1708021006a00e4010c021001e005c0028061047e09140d5801100d6034421581ed04a20994130811f022202c41c64039801e005c02d804c80430b84007c02100720bac131800e8073008411a803f001e00e40728136807f08fc015400f801e008201dc23300990086010802785ca014a010c03b00420044013803d032208fc5d38ab302a500ee010801989ca004400c81148043009c0308021000a032c09a822702420d9409482b9025d0086008802700c200cc010834d00d603f41ae8522804300cc002803b057200fc0a98227004100fe18881f3077900ee00281b10076054c0cb8227136d00ee18881f30ee9009e0138011007600fc01e823f048a2e9c45c833f1566075410c806704c21e8a01fc02701920aec1138aa08077004401d811509ca006640b88b9047e0864128826104ca050400c403b804e067400280c90066010c0d5823f029601ac068835d053100ce00280de804f001411389ba800b03cc01d82df002e0ca42058005046206fc0998493004e068c1138223150a00cc51681dd020a0d5a019c01106520e3c07f8569096a286a002c03b000a02ec5cb804f00e20f7425383190529001601d82df05c202ec5cb804f00e20f740208b8d13ca129c1f5812301ce024c024803300ee005c0b583b3044e00fc55b8aad157e2a1c20f800505aa2ac201fc133029e08fc10b403380760b7c00b840b00220ca40db8033071e089c2b28a8915822abc2b7803f00de05fc0f38a8d045604c40ab403b80c603cc5c6806106520c2445e81bf18ba00ec1688065046204fc24981cf03ce0152031c0bb0652002c11f830f042e0984089405598361f2c0f28a4900a9016e03080ae809b0f8c0054047808e0984026804704c2008c008810b00c622fa023c0470026206c01184b51031011e02d8023002623ec3dc88f9008e002c11f824f11d5016e023800b00b6008c25a87b702d2004445f826b10be046c11f88e901ee049404a859480c71e6c023800b049e08fc45b405b804623bc00984b511e101360088802808f0644015402195022a1c0ca89c48017008c0054017871a0314170818f008e104462e8061022a13940f2809d11720f6c009886104b20354025805b047e013410c89b905aa02e4033812d0526049c1ba8021002d016e62e804705c2139403080c51172004c04e81e50822218412c80d5022a0a34025823f017a08644dc80b9017e034c3fc404d813a0ea406a40479222104408783cc8033042c09c8019197900be0178035048a08fc0098011019d00be004839b00b609ac3d380ed04ae14640748097187e030c06d8073007a2f3c0c8802f00c20794174826117c2079c2328311061200440d282d306fe01341e9806300d207dc2bd85810afa171c2d0856705f20a3c0238ae480c7026c20f8296809b035c017830900c6026c14b804d16c214342b989cd0b420362031c02f06220c2403481f7017a15ec2c0857d00c615bc2d0856702fa0a3c0238ac480d3035c05f80690a060c0a039c05b04d601843d3825701b607941748465001203a4063826117c230fc04b851901da061c20a8b8103d607bc05582d3035602d40d3813c80b7050c0768087188e0b84030830904da18640f38311001230fc04b839b002203cc03984e5007a2f3c0d28191047e0b6c02d815307de2c7402385650ade0284060405b81ae0c240758b130a0600dc23980690be6126c02d809a80e70b8403083110012004420a807300be0b6c220830901320bfc1f78b1d008e15942e382b3168a2c8c61b8b4a8133054c04f819d1485014e66382e105b6008c00880130fbe0264140811f03ba098402983f1016d032e08682be817b008c00980fa80d30f341ba83630026019c034883d100220dc11f8821104620aa05cc01300460c44008811f04c212e405483110a6212ec3f48917107e21e410680b910b603dc11f890881530c4405e4023848a008a039c0a900e503261138aa480e701cc043406f8ade15d4026806e817b12ec620892a816b06ac0118103048d02be0a782330169021e004809701d203240638086813f00440e140438046010a04cc3cb05020df204ac0af013d)) (q (ReplayFast.packedGroup 4 0x184019803b037e26e4118802d05aa00a2019c02500c207245c680bb172e00fc0278051007606fc118802d09260b540198083172a17cc2d282cd06fe0a12012c02500760b42012c025001f06ac02f800e804b009401d8064804b01840f28b8d00460f2c174846505a602440258341004900ee030803a805300a401940438056091411f826d006e08140234037825a12ec01b402584da011c0128042808f02a4046404583e2091a01dc261008a08fc01d40258a6212d43b684b9014d000600080248057079c015404380020f0a020c1e7038d00fe0008300807b0fc4023403980ea011a00ec001003900ce00082888063079c0c0402d8002219a010ca61008d007e1fa8046801f0004220400783ce001a006c0010b5500160fc8046800707ac0234001800600040078005033a067c01e8a428007002c000c061002206440078021007200bc000800d003e000c15b822c801b003c00283ef02a60c442ad800c803f00040108039005e00440c8802d02a60c4417289a3019a007a016c001007200840c882e5001e00440168c4705de0b6c2e5850300f100060308021061200440c8800f00020c0c018800f000a0bc405f831d05ae0bda018c0610002003c002803105e1000e0078304800300e40c88021005e0024007800500020fbc27b83650622) (q (ReplayFast.packedGroup 3 0x1c0178009002e03cc0064009800e03cc0d54003801e069400380f3005e002400e816f05fa00f40018b7f0071003e00380f303562f3c02c805d022d001e00a800f002e00940038018800b164c002401985ca00641a18042800f003c00b80150046009417288b9014a0064003823f04c2010c10c8341039a10944398089088607640bb401983ba00f402981cc802b008c007802500c207941ed88b9002e069400c8057001a022c14e801b002a021401880208033003c012802300c207941ed8017003209b411f8261039a00b44dc80f5017e010401b8375003d00960d4800f804a0b8400780251836009c0324025804a) (ReplayFast.packedGroup 2 0x18023002208fc00080230022004c00240018002028a002c0010255000e01a8001800e008c001844b001200bc00e800102de176c01580850009002600380230006112c022800a800f01dc001c0090006001c017800d01e60002006c023002e0ec400640098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18528 : (runProg 6 (evenMask 217) (s18528,get4 s18528 0) p18528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h58 h76 h82 h88 h90 h96 h100 h102 h104 h112 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s18528 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4936 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1188 24),Z6842,(R u24 Z1188 24),(R u24 Z1188 24)⟩,(R u49 Z2545 49),Z3830⟩,⟨⟨(R u1 Z200 1),(R Z5200 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7050 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2801 u120 120),Z4138⟩,⟨⟨(R u79 Z556 79),(R Z5640 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2116,(R Z7284 u82 82),Z2116,Z2116⟩,Z3185,Z4464⟩,⟨⟨Z948,Z6555,Z948,Z948⟩,Z2300,Z3550,(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4990 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1296 26),Z6871,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2621 113),Z3881⟩,⟨⟨(R Z272 u38 38),(R Z5255 u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1812 u100 100) u103 103),Z7132,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u113 Z2953 113),Z4202⟩,⟨⟨(R u79 Z645 79),(R (R Z5836 u103 103) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u58 Z2148 58),Z7593,(R u58 Z2148 58),(R u58 Z2148 58)⟩,(R u127 Z3257 127),(R Z4626 u103 103)⟩,⟨⟨(R u24 Z989 24),Z6703,(R u24 Z989 24),(R u24 Z989 24)⟩,(R (R Z2369 u38 38) u48 48),Z3639,(R (R Z4791 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5057,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R Z6915 u82 82),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,Z2688,(R Z4004 u72 72)⟩,⟨⟨(R Z375 u40 40),Z5326,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u36 Z1844 36) u40 40),Z7170,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,(R u63 Z3025 63),(R Z4282 u103 103)⟩,⟨⟨(R u94 Z705 94),Z6067,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z2187 u122 122),Z7738,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3394,Z4676⟩,⟨⟨Z1071,Z6743,Z1071,Z1071⟩,(R u102 Z2391 102),Z3684,(R (R Z4835 u72 72) u120 120)⟩⟩,⟨⟨⟨Z141,Z5101,Z141,Z141⟩,⟨(R u96 (R u94 Z1528 94) 96),Z7006,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,(R u113 Z2743 113),(R Z4072 u76 76)⟩,⟨⟨(R u26 Z475 26),(R Z5415 u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7225 u82 82),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u92 Z3106 92),Z4350⟩,⟨⟨(R u79 Z751 79),(R Z6211 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2241 u111 111),Z7789,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3465,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨Z1112,Z6775,Z1112,Z1112⟩,(R u113 Z2529 113),Z3746,(R (R Z4895 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4945 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1195 24),Z6846,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u58 (R u49 Z2549 49) 58),Z3858⟩,⟨⟨(R u65 Z225 65),(R Z5205 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7066,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2826 63),(R Z4160 u103 103)⟩,⟨⟨Z583,Z5652,Z583,Z583⟩,⟨Z2131,Z7297,Z2131,Z2131⟩,(R u94 Z3223 94),Z4486⟩,⟨⟨Z961,Z6587,Z961,Z961⟩,Z2340,Z3575,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5034 u76 76) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),Z6881,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,(R u113 Z2632 113),Z3885⟩,⟨⟨(R u102 Z293 102),Z5296,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u36 Z1820 36),Z7140,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2961 u122 122),Z4228⟩,⟨⟨(R u79 Z659 79),(R Z5861 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2154,Z7601,Z2154,Z2154⟩,(R u63 Z3269 63),(R (R Z4640 u103 103) u120 120)⟩,⟨⟨(R u92 Z1016 92),Z6718,(R u92 Z1016 92),(R u92 Z1016 92)⟩,(R u112 (R u102 Z2376 102) 112),Z3649,(R (R Z4796 u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,Z5071,Z88,Z88⟩,⟨Z1447,Z6937,Z1447,Z1447⟩,(R Z2697 u100 100),(R Z4026 u72 72)⟩,⟨⟨(R u65 Z437 65),Z5350,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1893 u38 38),(R Z7185 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3045 127),Z4290⟩,⟨⟨(R Z719 u80 80),Z6087,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2211,Z7755,Z2211,Z2211⟩,Z3434,Z4690⟩,⟨⟨Z1076,(R Z6749 u82 82),Z1076,Z1076⟩,(R u63 (R u15 Z2421 15) 63),Z3701,(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5170 u103 103),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u94 Z1536 94),Z7029,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2755,(R Z4098 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5441,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u102 Z1975 102),(R Z7253 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3124,Z4368⟩,⟨⟨(R u15 Z763 15),Z6263,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z2251 36),Z7837,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3491,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R u24 Z1130 24),Z6784,(R u24 Z1130 24),(R u24 Z1130 24)⟩,(R u113 Z2533 113),Z3765,(R Z4903 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4950 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u24 Z1204 24) u32 32),Z6852,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,(R u113 Z2570 113),Z3864⟩,⟨⟨(R u65 Z238 65),Z5210,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u102 Z1755 102),Z7098,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u24 Z2863 24),Z4168⟩,⟨⟨(R Z589 u28 28),Z5696,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2136,Z7444,Z2136,Z2136⟩,(R u63 Z3235 63),Z4496⟩,⟨⟨Z970,Z6615,Z970,Z970⟩,(R Z2344 u111 111),Z3591,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5041 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1366 u28 28),Z6899,(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u113 Z2636 113),(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u15 Z309 15),(R Z5310 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u36 Z1827 36),Z7149,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u58 (R u26 Z2972 26) 58),(R Z4242 u120 120)⟩,⟨⟨Z680,Z5999,Z680,Z680⟩,⟨Z2171,Z7623,Z2171,Z2171⟩,Z3326,Z4652⟩,⟨⟨Z1046,Z6728,Z1046,Z1046⟩,(R u102 Z2382 102),Z3661,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5086,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z1478 94),Z6966,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u49 Z2706 49),(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u65 Z449 65),(R (R Z5394 u103 103) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1906 102),(R Z7199 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z3057 127),Z4306⟩,⟨⟨(R u15 Z730 15),Z6131,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2219,Z7761,Z2219,Z2219⟩,Z3451,Z4704⟩,⟨⟨Z1082,(R Z6756 u82 82),Z1082,Z1082⟩,(R u49 Z2514 49),Z3719,(R (R Z4881 u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5180 u120 120),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u94 Z1546 94),(R Z7038 u82 82),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R Z2777 u38 38),(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R Z510 u90 90),Z5453,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z2083,(R Z7261 u82 82),Z2083,Z2083⟩,(R u127 Z3151 127),(R Z4440 u103 103)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6343,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2258,Z3501,(R (R Z4746 u72 72) u76 76)⟩,⟨⟨Z1174,Z6809,Z1174,Z1174⟩,(R u113 Z2537 113),Z3794,(R Z4919 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4964 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1283 u90 90),Z6860,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2597 49),Z3875⟩,⟨⟨Z258,Z5240,Z258,Z258⟩,⟨(R u36 Z1770 36),Z7104,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u58 (R u49 Z2920 49) 58),Z4186⟩,⟨⟨(R u15 Z619 15),(R (R Z5820 u103 103) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2143,Z7459,Z2143,Z2143⟩,(R u63 Z3242 63),Z4510⟩,⟨⟨(R u24 Z976 24),Z6667,(R u24 Z976 24),(R u24 Z976 24)⟩,Z2354,Z3620,(R Z4783 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5048 u76 76) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1375 92),(R Z6908 u82 82),(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2665,(R Z3986 u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5320,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u36 Z1834 36),Z7163,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u58 (R u26 Z2981 26) 58),Z4254⟩,⟨⟨(R Z695 u30 30),(R Z6035 u82 82),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2180,Z7733,Z2180,Z2180⟩,Z3375,Z4668⟩,⟨⟨Z1053,Z6735,Z1053,Z1053⟩,(R u112 Z2387 112),Z3668,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5096,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1482 94),Z6996,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u113 Z2731 113),(R Z4048 u72 72)⟩,⟨⟨Z459,Z5402,Z459,Z459⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7219 u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3068,Z4318⟩,⟨⟨(R u15 Z737 15),(R Z6171 u82 82),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2236 u111 111),Z7773,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3458,(R Z4724 u120 120)⟩,⟨⟨(R u24 Z1092 24),(R Z6762 u82 82),(R u24 Z1092 24),(R u24 Z1092 24)⟩,(R u113 Z2525 113),Z3733,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z5192,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7045 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2789 102),(R Z4120 u76 76)⟩,⟨⟨(R u15 Z519 15),(R Z5507 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2108,(R Z7270 u82 82),Z2108,Z2108⟩,(R u127 Z3164 127),Z4450⟩,⟨⟨Z887,Z6537,Z887,Z887⟩,(R u112 Z2274 112),Z3525,(R Z4751 u72 72)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),Z6815,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2541,Z3817,(R Z4930 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4937 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1189 24),Z6843,(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R u58 (R u49 Z2546 49) 58),Z3848⟩,⟨⟨(R u1 Z201 1),Z5201,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7051 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2806,Z4140⟩,⟨⟨(R u79 Z557 79),Z5641,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2121,(R Z7285 u82 82),Z2121,Z2121⟩,(R u58 Z3194 58),Z4468⟩,⟨⟨Z949,Z6559,Z949,Z949⟩,Z2318,Z3564,(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4999 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z6875,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,(R u113 Z2622 113),Z3882⟩,⟨⟨(R Z273 u38 38),Z5257,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1813 u100 100) u103 103),Z7133,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u113 Z2955 113),Z4208⟩,⟨⟨(R u79 Z646 79),(R Z5850 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u58 Z2150 58),Z7594,(R u58 Z2150 58),(R u58 Z2150 58)⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z4628 u103 103)⟩,⟨⟨(R u92 Z1004 92),Z6713,(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R (R Z2370 u38 38) u48 48),Z3641,(R Z4792 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5058,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1429 92),Z6922,(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R (R Z2694 u100 100) u120 120),(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z406,Z5345,Z406,Z406⟩,⟨Z1871,(R Z7175 u82 82),Z1871,Z1871⟩,(R u63 Z3036 63),(R Z4284 u103 103)⟩,⟨⟨(R u94 Z714 94),Z6071,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z2188 u122 122),Z7739,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3395,(R Z4682 u120 120)⟩,⟨⟨Z1072,Z6744,Z1072,Z1072⟩,(R u102 Z2392 102),Z3686,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z5120,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z7007,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R u113 Z2744 113),(R Z4076 u76 76)⟩,⟨⟨(R u26 Z478 26),(R Z5416 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7248 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u92 Z3107 92),(R Z4358 u120 120)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z6215 u82 82),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z2242,Z7791,Z2242,Z2242⟩,Z3467,(R (R Z4734 u72 72) u76 76)⟩,⟨⟨(R u94 Z1122 94),Z6776,(R u94 Z1122 94),(R u94 Z1122 94)⟩,(R u113 Z2530 113),Z3747,(R Z4896 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4946 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1198 24),Z6848,(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u58 (R u49 Z2550 49) 58),Z3860⟩,⟨⟨(R u65 Z226 65),Z5206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7069,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2847 127),Z4162⟩,⟨⟨(R Z586 u28 28),(R Z5685 u103 103),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z2133,Z7354,Z2133,Z2133⟩,(R (R Z3224 u122 122) u128 128),Z4488⟩,⟨⟨Z966,Z6595,Z966,Z966⟩,Z2341,Z3578,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5035 u76 76) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,(R Z6884 u82 82),Z1341,Z1341⟩,(R u113 Z2633 113),Z3886⟩,⟨⟨(R Z294 u72 72),Z5297,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u36 Z1821 36),Z7141,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u58 Z2968 58),Z4230⟩,⟨⟨(R u79 Z660 79),(R Z5872 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u58 Z2155 58),Z7602,(R u58 Z2155 58),(R u58 Z2155 58)⟩,Z3318,(R Z4644 u103 103)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z6721,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R u112 Z2377 112),Z3652,(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5072,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1468 u30 30),Z6943,(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R (R Z2698 u100 100) u120 120),(R Z4028 u72 72)⟩,⟨⟨(R u65 Z440 65),Z5351,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1894 u38 38),(R Z7189 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3049 127),Z4294⟩,⟨⟨(R u15 Z726 15),Z6091,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2212,Z7756,Z2212,Z2212⟩,Z3436,Z4692⟩,⟨⟨(R u24 Z1077 24),(R Z6751 u82 82),(R u24 Z1077 24),(R u24 Z1077 24)⟩,(R u112 (R u104 Z2491 104) 112),Z3703,(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5175 u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z7032,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,Z2764,(R Z4100 u76 76)⟩,⟨⟨(R Z507 u76 76),Z5442,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1998 u40 40),(R Z7254 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u63 Z3127 63),Z4422⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6287,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2252,Z7846,Z2252,Z2252⟩,Z3495,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨Z1167,Z6790,Z1167,Z1167⟩,(R u113 Z2534 113),Z3769,(R Z4904 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4951 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1236 26),Z6853,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2573 113),Z3866⟩,⟨⟨(R u65 Z239 65),(R Z5219 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u102 Z1756 102),Z7099,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u24 Z2872 24),Z4170⟩,⟨⟨(R Z590 u28 28),(R Z5705 u120 120),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u58 Z2139 58),Z7445,(R u58 Z2139 58),(R u58 Z2139 58)⟩,(R u63 Z3237 63),(R Z4502 u120 120)⟩,⟨⟨(R u24 Z971 24),Z6619,(R u24 Z971 24),(R u24 Z971 24)⟩,(R Z2345 u111 111),Z3593,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5044 u76 76) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1369 92),(R Z6902 u82 82),(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2645,(R Z3980 u72 72)⟩,⟨⟨(R u15 Z320 15),(R Z5311 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u36 Z1828 36),Z7158,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u58 Z2977 58),(R Z4244 u120 120)⟩,⟨⟨Z689,Z6015,Z689,Z689⟩,⟨Z2173,Z7624,Z2173,Z2173⟩,Z3327,Z4656⟩,⟨⟨Z1048,Z6729,Z1048,Z1048⟩,(R u102 Z2383 102),Z3663,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5089,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1479 94),Z6968,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u49 Z2707 49),(R Z4042 u72 72)⟩,⟨⟨(R u65 Z450 65),(R Z5395 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1923 u103 103),(R Z7200 u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R u127 Z3061 127),Z4308⟩,⟨⟨(R u15 Z732 15),Z6139,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2223,Z7763,Z2223,Z2223⟩,Z3452,Z4706⟩,⟨⟨Z1086,(R Z6759 u82 82),Z1086,Z1086⟩,(R u49 Z2515 49),Z3721,(R (R Z4882 u72 72) u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z5181,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z7040 u82 82),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,(R Z2778 u38 38),(R Z4113 u76 76)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5486 u103 103),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z2084,(R Z7262 u82 82),Z2084,Z2084⟩,(R u127 Z3152 127),Z4442⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6411,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u36 Z2262 36),Z3505,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),Z6812,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2538 113),Z3810,(R Z4921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4965 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1285 u90 90),Z6861,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2598 49),Z3878⟩,⟨⟨Z261,(R Z5244 u120 120),Z261,Z261⟩,⟨(R u36 Z1771 36),Z7105,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u58 (R u49 Z2921 49) 58),Z4188⟩,⟨⟨(R u15 Z621 15),(R Z5821 u103 103),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u58 Z2144 58),Z7486,(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R u63 Z3247 63),Z4512⟩,⟨⟨(R u24 Z977 24),Z6675,(R u24 Z977 24),(R u24 Z977 24)⟩,Z2355,Z3632,(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5054 u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1376 92),(R Z6909 u82 82),(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u36 Z2666 36),(R Z3988 u72 72)⟩,⟨⟨(R u24 Z356 24),Z5321,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u36 Z1838 36),Z7164,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u58 (R u26 Z2984 26) 58),Z4262⟩,⟨⟨(R Z697 u30 30),Z6043,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z2183 u122 122),Z7735,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3378,Z4670⟩,⟨⟨Z1057,Z6738,Z1057,Z1057⟩,(R u112 (R u102 Z2388 102) 112),Z3670,(R (R Z4830 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5097,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1483 94),Z6997,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u113 Z2733 113),(R Z4052 u76 76)⟩,⟨⟨(R u26 Z465 26),(R Z5405 u120 120),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7222 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u58 Z3085 58),Z4322⟩,⟨⟨(R u15 Z741 15),(R Z6195 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2237 u111 111),Z7783,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3460,(R Z4726 u120 120)⟩,⟨⟨Z1095,Z6766,Z1095,Z1095⟩,(R u113 Z2526 113),Z3735,(R (R Z4891 u72 72) u120 120)⟩⟩,⟨⟨⟨Z194,Z5193,Z194,Z194⟩,⟨Z1659,(R Z7047 u82 82),Z1659,Z1659⟩,(R u102 Z2796 102),Z4124⟩,⟨⟨(R u15 Z529 15),Z5508,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z2110,(R Z7279 u82 82),Z2110,Z2110⟩,(R u127 Z3166 127),Z4452⟩,⟨⟨Z917,Z6539,Z917,Z917⟩,(R u112 Z2280 112),Z3545,(R Z4752 u72 72)⟩,⟨⟨(R u24 Z1183 24),Z6816,(R u24 Z1183 24),(R u24 Z1183 24)⟩,(R u49 Z2542 49),Z3823,(R Z4931 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4939 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1192 24),Z6844,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u49 Z2547 49),Z3854⟩,⟨⟨(R u1 Z213 1),Z5202,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7055,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z2814 63),Z4142⟩,⟨⟨(R Z562 u76 76),(R Z5650 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2125,(R Z7287 u82 82),Z2125,Z2125⟩,(R Z3201 u30 30),(R Z4482 u103 103)⟩,⟨⟨Z950,Z6563,Z950,Z950⟩,Z2328,Z3572,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5000 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z6876,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,(R u113 Z2623 113),Z3883⟩,⟨⟨(R u102 Z283 102),(R Z5290 u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7134,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u113 Z2956 113),(R Z4222 u103 103)⟩,⟨⟨(R u79 Z648 79),(R Z5851 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u58 Z2152 58),Z7595,(R u58 Z2152 58),(R u58 Z2152 58)⟩,(R u63 Z3265 63),(R Z4630 u103 103)⟩,⟨⟨(R u92 Z1005 92),(R Z6714 u82 82),(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R (R Z2372 u38 38) u48 48),Z3642,(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z6929,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,(R Z2695 u120 120),(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u1 Z426 1),Z5346,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1885,(R Z7178 u82 82),Z1885,Z1885⟩,(R u63 Z3037 63),Z4286⟩,⟨⟨(R u94 Z716 94),Z6079,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2189,Z7745,Z2189,Z2189⟩,Z3432,(R Z4684 u120 120)⟩,⟨⟨Z1074,Z6745,Z1074,Z1074⟩,(R u63 (R u15 Z2417 15) 63),Z3688,(R Z4837 u72 72)⟩⟩,⟨⟨⟨Z158,(R Z5135 u120 120),Z158,Z158⟩,⟨(R u96 (R u94 Z1530 94) 96),Z7013,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R u113 Z2745 113),(R (R Z4092 u76 76) u103 103)⟩,⟨⟨Z492,Z5417,Z492,Z492⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7251 u82 82),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u92 Z3117 92),Z4362⟩,⟨⟨(R u15 Z759 15),(R Z6219 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z2244 36),Z7794,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3488,(R (R Z4735 u72 72) u76 76)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z6777,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u113 Z2531 113),Z3756,(R (R Z4901 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4947 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1201 24),Z6850,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u49 Z2551 49),Z3861⟩,⟨⟨(R u65 Z232 65),Z5207,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1712,Z7080,Z1712,Z1712⟩,(R u127 Z2850 127),Z4164⟩,⟨⟨Z587,(R Z5690 u120 120),Z587,Z587⟩,⟨Z2134,Z7360,Z2134,Z2134⟩,(R u63 Z3232 63),Z4490⟩,⟨⟨Z967,Z6607,Z967,Z967⟩,(R Z2342 u111 111),Z3579,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5039 u76 76) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1362 u28 28),Z6888,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u113 Z2634 113),(R Z3898 u76 76)⟩,⟨⟨Z300,(R Z5300 u120 120),Z300,Z300⟩,⟨(R u36 Z1822 36),Z7142,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u58 (R u26 Z2969 26) 58),Z4232⟩,⟨⟨Z669,(R Z5963 u82 82),Z669,Z669⟩,⟨(R u58 Z2156 58),Z7609,(R u58 Z2156 58),(R u58 Z2156 58)⟩,Z3320,(R Z4648 u103 103)⟩,⟨⟨Z1023,Z6722,Z1023,Z1023⟩,(R u112 Z2378 112),Z3654,(R Z4798 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5075,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1470 u30 30),Z6944,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2699 u100 100) u120 120),(R Z4032 u72 72)⟩,⟨⟨(R u65 Z441 65),(R Z5360 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1896 u38 38),(R Z7193 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3050 127),(R Z4302 u120 120)⟩,⟨⟨(R u15 Z727 15),Z6095,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2214,Z7759,Z2214,Z2214⟩,Z3437,(R Z4698 u120 120)⟩,⟨⟨(R u24 Z1079 24),(R Z6754 u82 82),(R u24 Z1079 24),(R u24 Z1079 24)⟩,(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128),Z3716,(R Z4848 u72 72)⟩⟩,⟨⟨⟨Z162,Z5176,Z162,Z162⟩,⟨(R u96 (R u94 Z1541 94) 96),Z7034,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,Z2768,(R Z4104 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5451 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z2001 u40 40),(R Z7255 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3128 63),Z4424⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6311,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u36 Z2256 36),Z3496,(R (R (R Z4743 u72 72) u76 76) u103 103)⟩,⟨⟨Z1168,Z6791,Z1168,Z1168⟩,(R u113 Z2535 113),Z3771,(R Z4905 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4953 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1242 26),Z6854,(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R (R Z2593 u82 82) u122 122),Z3868⟩,⟨⟨Z247,Z5220,Z247,Z247⟩,⟨(R Z1762 u100 100),Z7102,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u24 Z2874 24),(R Z4180 u120 120)⟩,⟨⟨(R Z591 u28 28),(R Z5706 u120 120),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2141,Z7450,Z2141,Z2141⟩,(R u63 Z3239 63),(R Z4504 u120 120)⟩,⟨⟨Z973,Z6623,Z973,Z973⟩,(R Z2347 u111 111),Z3595,(R (R Z4781 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5045 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1370 92),(R Z6904 u82 82),(R u92 Z1370 92),(R u92 Z1370 92)⟩,Z2647,(R Z3982 u72 72)⟩,⟨⟨(R u79 Z340 79),Z5312,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u36 Z1832 36),Z7159,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u58 (R u26 Z2978 26) 58),Z4248⟩,⟨⟨(R Z692 u30 30),Z6023,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2175,Z7625,Z2175,Z2175⟩,Z3357,(R Z4662 u120 120)⟩,⟨⟨Z1051,(R Z6731 u82 82),Z1051,Z1051⟩,(R u112 (R u102 Z2385 102) 112),Z3665,(R (R Z4810 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5090,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1480 94),Z6969,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u49 Z2719 49),(R Z4044 u72 72)⟩,⟨⟨(R u65 Z452 65),(R Z5400 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7217 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u127 Z3062 127),Z4310⟩,⟨⟨(R u15 Z734 15),Z6155,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2224,Z7764,Z2224,Z2224⟩,Z3454,Z4708⟩,⟨⟨(R u24 Z1088 24),(R Z6760 u82 82),(R u24 Z1088 24),(R u24 Z1088 24)⟩,(R u49 Z2518 49),Z3722,(R (R Z4886 u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5190 u120 120),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7043 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2779 u38 38),(R Z4115 u76 76)⟩,⟨⟨Z512,Z5497,Z512,Z512⟩,⟨Z2104,(R Z7263 u82 82),Z2104,Z2104⟩,(R u127 Z3153 127),Z4444⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6435,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u112 Z2269 112),Z3517,(R (R Z4749 u72 72) u76 76)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),Z6813,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u113 Z2539 113),Z3813,(R Z4922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4988 u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1286 u90 90),Z6869,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2608 49),Z3879⟩,⟨⟨(R Z270 u38 38),Z5246,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u36 Z1772 36),Z7128,(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R u49 Z2932 49),Z4192⟩,⟨⟨(R u15 Z622 15),(R Z5826 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2145,Z7588,Z2145,Z2145⟩,(R u127 Z3253 127),(R Z4622 u103 103)⟩,⟨⟨(R u24 Z982 24),Z6683,(R u24 Z982 24),(R u24 Z982 24)⟩,Z2358,Z3635,(R Z4786 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5055 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1393 u95 95),(R Z6912 u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u36 Z2667 36),(R Z3998 u72 72)⟩,⟨⟨(R u24 Z359 24),(R Z5324 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R (R u36 Z1840 36) u40 40),Z7165,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,(R u58 Z2986 58),Z4264⟩,⟨⟨Z702,Z6051,Z702,Z702⟩,⟨(R Z2185 u122 122),Z7736,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3380,Z4672⟩,⟨⟨Z1064,Z6739,Z1064,Z1064⟩,(R u112 (R u102 Z2389 102) 112),Z3680,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5099 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1492,Z6998,Z1492,Z1492⟩,(R u113 Z2738 113),(R Z4060 u76 76)⟩,⟨⟨(R u26 Z471 26),Z5406,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7223 u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R Z3096 u28 28),Z4342⟩,⟨⟨(R u79 Z747 79),(R Z6199 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2238 u111 111),Z7784,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3462,(R Z4728 u120 120)⟩,⟨⟨(R u94 Z1110 94),Z6769,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u113 Z2527 113),Z3742,(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5195,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7048 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u102 Z2798 102),Z4128⟩,⟨⟨(R u15 Z531 15),(R Z5630 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2112,(R Z7281 u82 82),Z2112,Z2112⟩,Z3175,(R Z4458 u120 120)⟩,⟨⟨Z940,Z6547,Z940,Z940⟩,(R (R Z2292 u76 76) u100 100),Z3546,(R Z4753 u72 72)⟩,⟨⟨(R u24 Z1185 24),Z6839,(R u24 Z1185 24),(R u24 Z1185 24)⟩,(R u58 (R u49 Z2543 49) 58),Z3828,(R (R Z4934 u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4944 u76 76) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1194 24),Z6845,(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R u49 Z2548 49),Z3856⟩,⟨⟨(R u65 Z221 65),Z5203,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7065,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2815 63),(R Z4158 u103 103)⟩,⟨⟨Z574,(R Z5651 u120 120),Z574,Z574⟩,⟨Z2130,(R Z7290 u82 82),Z2130,Z2130⟩,(R u94 Z3212 94),(R Z4484 u103 103)⟩,⟨⟨Z960,Z6571,Z960,Z960⟩,Z2339,Z3574,(R Z4768 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5033 u76 76) u103 103) u120 120),Z35,Z35⟩,⟨(R u58 (R u26 Z1308 26) 58),Z6878,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,(R u113 Z2624 113),Z3884⟩,⟨⟨(R u102 Z291 102),(R Z5295 u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1817 u103 103),Z7139,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2958 113),(R Z4224 u103 103)⟩,⟨⟨(R u79 Z657 79),(R Z5860 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u58 Z2153 58),Z7600,(R u58 Z2153 58),(R u58 Z2153 58)⟩,(R u63 Z3266 63),(R Z4632 u103 103)⟩,⟨⟨Z1006,Z6716,Z1006,Z1006⟩,(R u112 Z2375 112),Z3644,(R Z4794 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5070 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),Z6930,(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,(R (R Z2696 u100 100) u120 120),(R Z4024 u72 72)⟩,⟨⟨(R u65 Z434 65),(R Z5349 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1892 u38 38),(R Z7183 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3042,Z4288⟩,⟨⟨(R u94 Z717 94),Z6083,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2209,Z7754,Z2209,Z2209⟩,Z3433,Z4688⟩,⟨⟨Z1075,(R Z6748 u82 82),Z1075,Z1075⟩,(R u63 (R u15 Z2420 15) 63),Z3697,(R Z4842 u72 72)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z5169 u103 103) u120 120),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u94 Z1534 94),Z7028,(R u94 Z1534 94),(R u94 Z1534 94)⟩,Z2753,(R Z4096 u76 76)⟩,⟨⟨Z503,(R Z5440 u120 120),Z503,Z503⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z7252 u82 82),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R (R Z3118 u122 122) u128 128),Z4366⟩,⟨⟨(R u15 Z760 15),(R Z6227 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z2250 36),Z7833,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3489,(R (R Z4736 u72 72) u76 76)⟩,⟨⟨Z1129,Z6783,Z1129,Z1129⟩,(R u113 Z2532 113),Z3763,(R (R Z4902 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4949 u76 76) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u24 Z1203 24) u32 32),Z6851,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,(R u113 Z2568 113),Z3863⟩,⟨⟨(R u65 Z237 65),Z5209,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1737 u38 38),Z7097,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2855 u103 103) u120 120),Z4166⟩,⟨⟨(R Z588 u28 28),Z5691,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z2135,Z7389,Z2135,Z2135⟩,(R u63 Z3233 63),Z4494⟩,⟨⟨Z969,Z6611,Z969,Z969⟩,(R Z2343 u111 111),Z3589,(R (R Z4776 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5040 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1364 u28 28),Z6898,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u113 Z2635 113),Z3951⟩,⟨⟨(R u15 Z308 15),Z5301,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u36 Z1826 36),Z7143,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u58 Z2971 58),Z4236⟩,⟨⟨Z671,Z5991,Z671,Z671⟩,⟨Z2166,Z7610,Z2166,Z2166⟩,Z3324,Z4650⟩,⟨⟨Z1025,Z6726,Z1025,Z1025⟩,Z2381,Z3656,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5085 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1471 u30 30),Z6961,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2700,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u65 Z446 65),Z5361,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1897,(R Z7194 u82 82),Z1897,Z1897⟩,(R u127 Z3056 127),(R Z4304 u120 120)⟩,⟨⟨(R u15 Z728 15),(R Z6103 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2217,Z7760,Z2217,Z2217⟩,Z3439,(R Z4700 u120 120)⟩,⟨⟨(R u24 Z1080 24),(R Z6755 u82 82),(R u24 Z1080 24),(R u24 Z1080 24)⟩,(R u49 Z2510 49),Z3718,(R (R (R Z4880 u72 72) u103 103) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z5177,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z7037 u82 82),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R Z2776 u38 38),(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5452,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z2002 u40 40),(R Z7260 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3140 63),(R Z4438 u103 103)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6335,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u36 Z2257 36),Z3498,(R (R Z4744 u72 72) u76 76)⟩,⟨⟨Z1171,Z6808,Z1171,Z1171⟩,(R u113 Z2536 113),Z3774,(R (R Z4918 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4963 u76 76) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1282 u90 90),Z6859,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2594,Z3873⟩,⟨⟨Z249,Z5221,Z249,Z249⟩,⟨Z1765,Z7103,Z1765,Z1765⟩,(R Z2880 u40 40),Z4184⟩,⟨⟨Z618,Z5707,Z618,Z618⟩,⟨(R u58 Z2142 58),Z7458,(R u58 Z2142 58),(R u58 Z2142 58)⟩,(R u63 Z3241 63),Z4508⟩,⟨⟨Z974,Z6659,Z974,Z974⟩,Z2348,Z3613,(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5046 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1371 92),(R Z6907 u82 82),(R u92 Z1371 92),(R u92 Z1371 92)⟩,(R u36 Z2664 36),(R Z3984 u72 72)⟩,⟨⟨(R u79 Z343 79),Z5314,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u36 Z1833 36),Z7160,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u58 Z2979 58),Z4252⟩,⟨⟨(R Z694 u30 30),Z6031,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2177,Z7630,Z2177,Z2177⟩,Z3372,(R Z4664 u120 120)⟩,⟨⟨Z1052,Z6732,Z1052,Z1052⟩,(R u112 Z2386 112),Z3666,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5095,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z1481 94),Z6992,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u113 Z2727 113),(R Z4046 u72 72)⟩,⟨⟨Z455,Z5401,Z455,Z455⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7218 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u127 Z3063 127),Z4312⟩,⟨⟨(R u15 Z735 15),Z6163,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2225,Z7766,Z2225,Z2225⟩,Z3456,(R Z4722 u120 120)⟩,⟨⟨(R u24 Z1089 24),(R Z6761 u82 82),(R u24 Z1089 24),(R u24 Z1089 24)⟩,(R u49 Z2524 49),Z3724,(R Z4887 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z5191 u120 120),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7044 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u102 Z2787 102),(R Z4116 u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z5506 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2107,(R Z7269 u82 82),Z2107,Z2107⟩,(R u127 Z3162 127),Z4448⟩,⟨⟨(R u26 Z875 26),Z6535,(R u26 Z875 26),(R u26 Z875 26)⟩,Z2271,Z3521,(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),Z6814,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u113 Z2540 113),Z3814,(R (R Z4929 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4989 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1287,Z6870,Z1287,Z1287⟩,(R u49 Z2610 49),Z3880⟩,⟨⟨(R Z271 u38 38),Z5251,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1791,Z7131,Z1791,Z1791⟩,(R u113 Z2952 113),Z4194⟩,⟨⟨(R u15 Z634 15),(R (R Z5835 u103 103) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u58 Z2146 58),Z7592,(R u58 Z2146 58),(R u58 Z2146 58)⟩,(R u127 Z3254 127),(R Z4624 u103 103)⟩,⟨⟨(R u24 Z983 24),Z6695,(R u24 Z983 24),(R u24 Z983 24)⟩,Z2367,Z3637,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5056 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R Z6914 u82 82),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,Z2669,(R Z4000 u72 72)⟩,⟨⟨(R u24 Z365 24),Z5325,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R u36 Z1843 36) u40 40),Z7167,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,(R u63 Z3024 63),Z4268⟩,⟨⟨(R u94 Z703 94),Z6063,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2186 u122 122),Z7737,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3393,Z4674⟩,⟨⟨Z1070,Z6742,Z1070,Z1070⟩,(R u112 Z2390 112),Z3683,(R Z4832 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1499 u95 95),Z6999,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2739 113),(R Z4062 u76 76)⟩,⟨⟨Z472,Z5410,Z472,Z472⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z7224 u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3105,Z4344⟩,⟨⟨(R u79 Z748 79),(R Z6203 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2240 u111 111),Z7788,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3463,Z4732⟩,⟨⟨(R u94 Z1111 94),Z6774,(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R u113 Z2528 113),Z3745,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5196,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7049 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u102 Z2799 102),Z4130⟩,⟨⟨(R u79 Z551 79),Z5636,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2115,(R Z7283 u82 82),Z2115,Z2115⟩,Z3177,(R Z4460 u120 120)⟩,⟨⟨Z941,Z6551,Z941,Z941⟩,Z2295,Z3547,(R Z4761 u72 72)⟩,⟨⟨(R u24 Z1186 24),Z6840,(R u24 Z1186 24),(R u24 Z1186 24)⟩,(R u49 Z2544 49),Z3829,(R Z4935 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18528 ok18528)
