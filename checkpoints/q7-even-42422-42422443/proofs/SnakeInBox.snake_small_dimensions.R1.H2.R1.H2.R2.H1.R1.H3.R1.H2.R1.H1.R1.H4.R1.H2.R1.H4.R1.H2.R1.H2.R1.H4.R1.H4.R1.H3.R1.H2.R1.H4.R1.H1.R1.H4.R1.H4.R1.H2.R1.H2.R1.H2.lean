import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s22261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842220) (lf 57349) (lf 57349)) (node (lf 1368201) (lf 927843785336537146) (lf 1368201) (lf 1368201)) (node (lf 16443482261) (lf 8560117987306438590472) (lf 16443482261) (lf 16443482261)) (lf 68727732019293)) (node (node (lf 9740205143286557491204) (lf 136352529055856) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1107986675685277846) (lf 1004393985495842824) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 8560054943508725055508) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 1677893651) (lf 1008926169741606928) (lf 1677893651) (lf 1677893651)) (node (lf 680003) (lf 1004413778718703654) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 7231952432688632627242) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 85835946946058649289785356) (lf 963856089681149980) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14698504331) (lf 1098986069003329604) (lf 14698504331) (lf 14698504331)) (node (lf 8121131123) (lf 990895279363031100) (lf 8121131123) (lf 8121131123)) (lf 3416479))) (node (node (node (lf 1204363) (lf 10939662382) (lf 1204363) (lf 1204363)) (node (lf 128654337392778) (lf 963880278936961096) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101255833) (lf 6936642381429482881036) (lf 15101255833) (lf 15101255833)) (lf 1153060609606779068)) (node (node (lf 10403029131) (lf 1116976278524854288) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 1098953083654496264) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 8560117993903508357140) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 14429659287) (lf 1008889885857513496) (lf 14429659287) (lf 14429659287)) (node (lf 56630687948871) (lf 122606955888682) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 990885383758381098) (lf 1925227) (lf 1925227)) (lf 3539287)) (node (node (lf 8117414157133615939732) (lf 927851479636181036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 131405532717255) (lf 1044957722653294666) (lf 131405532717255) (lf 131405532717255)) (lf 7986667575) (lf 13086588944))) (node (node (node (lf 565253) (lf 900822190994817082) (lf 565253) (lf 565253)) (node (lf 133603213631667) (lf 9150566958536455831630) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675210) (lf 6936777489418304241676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023663)) (node (node (lf 85771370446980) (lf 119852807585808) (lf 85771370446980) (lf 85771370446980)) (node (lf 1126003273486450858) (lf 76973062479884) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990851) (lf 8560181044298291658772) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 10268893321) (lf 9298059816646293913624) (lf 10268893321) (lf 10268893321)) (node (lf 8486466157489704943750) (lf 1004413779926663224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 9002893911361545863218) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3228003)) (node (node (lf 1826977) (lf 1135030259721961516) (lf 1826977) (lf 1826977)) (node (lf 7583899665) (lf 122610311331932) (lf 7583899665) (lf 7583899665)) (lf 13872528070710259515496) (lf 138549404860432))) (node (node (node (lf 4765048839) (lf 1008923975214694486) (lf 4765048839) (lf 4765048839)) (node (lf 958521) (lf 9150593986731289870426) (lf 958521) (lf 958521)) (node (lf 15101305051) (lf 891789699281633292) (lf 15101305051) (lf 15101305051)) (lf 3162371)) (node (node (lf 10035172900632860393480) (lf 1008908577555300368) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980091067) (lf 1004418175557320724) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 7231952430489609371686) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 10537361547) (lf 85769423519772) (lf 10537361547) (lf 10537361547)) (node (lf 13490512009) (lf 1044957721713770556) (lf 13490512009) (lf 13490512009)) (node (lf 13577380161132323242088) (lf 9002902921859335503928) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408241)) (node (node (lf 15100813469) (lf 136347495825454) (lf 15100813469) (lf 15100813469)) (node (lf 8929206034056095482002) (lf 7231790284410349322248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056315) (lf 878301993364799516)))) (node (node (node (node (lf 90119) (lf 136350381572140) (lf 90119) (lf 90119)) (node (lf 1515657) (lf 1008908578629353530) (lf 1515657) (lf 1515657)) (node (lf 65426781003847) (lf 8117414143935113560072) (lf 65426781003847) (lf 65426781003847)) (lf 68727329235005)) (node (node (lf 10268778629) (lf 1135043458626453624) (lf 10268778629) (lf 10268778629)) (node (lf 3825655833) (lf 882780300131205128) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 6936777493816350752788) (lf 778319) (lf 778319)) (lf 3227925)) (node (node (lf 10537312403) (lf 1117015860944044048) (lf 10537312403) (lf 10537312403)) (node (lf 1728707) (lf 122606687453222) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 828755797172748330) (lf 66528037642313) (lf 66528037642313)) (lf 3178833)) (node (node (lf 86322065875085) (lf 9150566931048665137180) (lf 86322065875085) (lf 86322065875085)) (node (lf 14832722061) (lf 1004418178912763974) (lf 14832722061) (lf 14832722061)) (node (lf 13724936103172250681444) (lf 1098981670956924988) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3359103))) (node (node (node (lf 1597587) (lf 138551552344110) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 9150566955237920948296) (lf 3020251149) (lf 3020251149)) (node (lf 2040009) (lf 6272640659568023879692) (lf 2040009) (lf 2040009)) (lf 1007735)) (node (node (lf 13624270987) (lf 837755296490422288) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550665754) (lf 1004393985764278284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 7305757411287486660628) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 14429905047) (lf 819738698689396760) (lf 14429905047) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 846774592856358962) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 6936804531906789441586) (lf 7315742763) (lf 7315742763)) (lf 3277149)) (node (node (lf 516129) (lf 109958679560236) (lf 516129) (lf 516129)) (node (lf 999912930287337614) (lf 1099000918181838922) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130743) (lf 102265520603152))) (node (node (node (lf 10000375941) (lf 1135009371618508858) (lf 10000375941) (lf 10000375941)) (node (lf 1089971177395601554) (lf 9298167932724164952142) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 7231952416195958210572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067577)) (node (node (lf 5301723147) (lf 138546786959376) (lf 5301723147) (lf 5301723147)) (node (lf 1548349) (lf 1004393986301149204) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 9002920916466635718676) (lf 7315726437) (lf 7315726437)) (lf 3440943)) (node (node (lf 12416393365) (lf 9298122867041077215256) (lf 12416393365) (lf 12416393365)) (node (lf 40136939708425) (lf 1044936275599810616) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7231970454783723536440) (lf 1957999) (lf 1957999)) (lf 3178857)) (node (node (lf 1237135) (lf 1008906378532012078) (lf 1237135) (lf 1237135)) (node (lf 1513271053890732048) (lf 127558314983528) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 136905775554793) (lf 89620398587928))) (node (node (node (lf 13355786375) (lf 1008926176385433690) (lf 13355786375) (lf 13355786375)) (node (lf 958485) (lf 9298276025712291807322) (lf 958485) (lf 958485)) (node (lf 14832853149) (lf 6272640663966070390804) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 5570453523) (lf 981894675969933328) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 1044916484390510612) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 8117414160427787976742) (lf 7986815079) (lf 7986815079)) (lf 3195205)) (node (node (lf 14698111123) (lf 8264961085922410414108) (lf 14698111123) (lf 14698111123)) (node (lf 128106595131529) (lf 1099000917242314812) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986896979) (lf 990893080339775544) (lf 7986896979) (lf 7986896979)) (lf 3309941)) (node (node (lf 1400995) (lf 8265069186607118663734) (lf 1400995) (lf 1400995)) (node (lf 1728661) (lf 9002677715489687502856) (lf 1728661) (lf 1728661)) (lf 8255135803) (lf 89620667564060)))) (node (node (node (node (lf 1138821) (lf 100066497314862) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 9298276008120105762874) (lf 1400875) (lf 1400875)) (node (lf 16577650887) (lf 7305793433487435923464) (lf 16577650887) (lf 16577650887)) (lf 114852675792889672121417788)) (node (node (lf 1138699) (lf 819738698689216528) (lf 1138699) (lf 1138699)) (node (lf 1515703) (lf 945830694914506760) (lf 1515703) (lf 1515703)) (node (lf 1827023) (lf 801722104780570644) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 1237015) (lf 1135043453861691408) (lf 1237015) (lf 1237015)) (node (lf 11953940559313576148996) (lf 1004406082405629994) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044872) (lf 8560136020396645777450) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293521)) (node (node (lf 103914654638229) (lf 9298167905236374257692) (lf 103914654638229) (lf 103914654638229)) (node (lf 13557596300) (lf 1044957722384859206) (lf 13557596300) (lf 13557596300)) (node (lf 16712114405) (lf 1098986069003436100) (lf 16712114405) (lf 16712114405)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 963877534855512118) (lf 1409359877) (lf 1409359877)) (node (lf 7315365933) (lf 9298167929425630068808) (lf 7315365933) (lf 7315365933)) (node (lf 1117015867253129368) (lf 6789167508031340363788) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 115457138689183988937637950)) (node (node (lf 24740957921293) (lf 1008892084880637968) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393267) (lf 882782499154460684) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 8560136008302017871892) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 31337759301641) (lf 8264961083723387158552) (lf 31337759301641) (lf 31337759301641)) (node (lf 113812943986823) (lf 1004411580500721714) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943819) (lf 9002839868166017318962) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 778267) (lf 1008923970718318636) (lf 778267) (lf 778267)) (node (lf 6510207049) (lf 1044957723190165586) (lf 6510207049) (lf 6510207049)) (lf 16577781943) (lf 113260637044752))) (node (node (node (lf 1105927) (lf 1008916280780783688) (lf 1105927) (lf 1105927)) (node (lf 3825623061) (lf 981902374027870294) (lf 3825623061) (lf 3825623061)) (node (lf 68725718605853) (lf 9002839847275296391180) (lf 68725718605853) (lf 68725718605853)) (lf 8658034785)) (node (node (lf 13892706439) (lf 7516569616) (lf 13892706439) (lf 13892706439)) (node (lf 33539064438813) (lf 1004406080929234964) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 1044916484659019796) (lf 7852630117) (lf 7852630117)) (lf 3408183)) (node (node (lf 6789122479188201341064) (lf 1008889886931681304) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7047028805) (lf 1099000916973879352) (lf 7047028805) (lf 7047028805)) (node (lf 16040943823) (lf 9002857885863061717048) (lf 16040943823) (lf 16040943823)) (lf 3342697)) (node (node (lf 2214830105) (lf 102262098051118) (lf 2214830105) (lf 2214830105)) (node (lf 12470404365078690807826) (lf 6272523563778688778248) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 141303956283625) (lf 107212585173016))) (node (node (node (lf 13355901063) (lf 1117012567442522202) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 1135043453861691504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 8560036929110215540756) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 14161191059) (lf 1135017065582231568) (lf 14161191059) (lf 14161191059)) (node (lf 1548449) (lf 1098959680724262932) (lf 1548449) (lf 1548449)) (node (lf 6912794663) (lf 6789203553321033809962) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 8043681221830785957916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519692063694914) (lf 945863680263340100) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 1098979471933669432) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 1368103) (lf 1008906379606097974) (lf 1368103) (lf 1368103)) (node (lf 1810629) (lf 7231889363602151653384) (lf 1810629) (lf 1810629)) (lf 16980598971) (lf 1135014318951071772)))) (node (node (node (node (lf 1138823) (lf 117658683621422) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 927851481917931592) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843415) (lf 1098953083654602760) (lf 1843415) (lf 1843415)) (lf 139104664395965)) (node (node (lf 2885902347) (lf 963853888912556048) (lf 2885902347) (lf 2885902347)) (node (lf 16711622839) (lf 1044909887320743944) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 7305739396888977145876) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391773)) (node (node (lf 5838921751) (lf 9297861658262689251352) (lf 5838921751) (lf 5838921751)) (node (lf 1876165) (lf 1004423674591936554) (lf 1876165) (lf 1876165)) (node (lf 16712016101) (lf 882798992701292586) (lf 16712016101) (lf 16712016101)) (lf 3277139)) (node (node (lf 121508719730837) (lf 109955994992684) (lf 121508719730837) (lf 121508719730837)) (node (lf 1695823) (lf 1099000917913403462) (lf 1695823) (lf 1695823)) (lf 8121147479) (lf 107212584452112))) (node (node (node (lf 106501) (lf 100066497790006) (lf 106501) (lf 106501)) (node (lf 1466419) (lf 8043744299713359953998) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 8560054939110678544396) (lf 51133398278171) (lf 51133398278171)) (lf 2105567)) (node (node (lf 9887652997285959254020) (lf 100059182366736) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102816351084699) (lf 990868890009985036) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 8117450179329202356244) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 10330428900450345598984) (lf 7600959361861928157208) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8486466157489772093634) (lf 1004406083345154104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 846774593728774194) (lf 15772246187) (lf 15772246187)) (lf 3514795)) (node (node (lf 86441664369572614215221262) (lf 1117012562409111596) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6510206993) (lf 1099000918718709842) (lf 6510206993) (lf 6510206993)) (lf 66528440393833) (lf 123158389325840))) (node (node (node (lf 4764803079) (lf 1135017070347386952) (lf 4764803079) (lf 4764803079)) (node (lf 958515) (lf 9150593984532266614870) (lf 958515) (lf 958515)) (node (lf 12839492374438441861148) (lf 9002857861673805905932) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105597)) (node (node (lf 18143082815497) (lf 1116992771199516688) (lf 18143082815497) (lf 18143082815497)) (node (lf 8389107757) (lf 1004411578487455764) (lf 8389107757) (lf 8389107757)) (node (lf 958565) (lf 6936741474914936373286) (lf 958565) (lf 958565)) (lf 3391803)) (node (node (lf 3959644171) (lf 1134990677303492632) (lf 3959644171) (lf 3959644171)) (node (lf 13490512069) (lf 1004413780195098684) (lf 13490512069) (lf 13490512069)) (node (lf 7584211049) (lf 882806689282687032) (lf 7584211049) (lf 7584211049)) (lf 3260781)) (node (node (lf 6509830169) (lf 1135017065582231598) (lf 6509830169) (lf 6509830169)) (node (lf 14698602707) (lf 630578721870413832) (lf 14698602707) (lf 14698602707)) (lf 16712114361) (lf 89620667007004))) (node (node (node (lf 40133852209157) (lf 123158389456992) (lf 40133852209157) (lf 40133852209157)) (node (lf 100617327796375) (lf 127558314950719) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 6789167512429386874900) (lf 2072797) (lf 2072797)) (lf 3326217)) (node (node (lf 14161240211) (lf 1117005965339246608) (lf 14161240211) (lf 14161240211)) (node (lf 140750106329248) (lf 1004403883113906214) (lf 140750106329248) (lf 140750106329248)) (node (lf 15638257831) (lf 8117369126630537445418) (lf 15638257831) (lf 15638257831)) (lf 3260743)) (node (node (lf 33537050976269) (lf 9298059818845317169180) (lf 33537050976269) (lf 33537050976269)) (node (lf 14698537163) (lf 1044942872669577284) (lf 14698537163) (lf 14698537163)) (node (lf 16846315699) (lf 9002893916859104002108) (lf 16846315699) (lf 16846315699)) (lf 3187075)) (node (node (lf 12282290311) (lf 8265042167208377647162) (lf 12282290311) (lf 12282290311)) (node (lf 1613973) (lf 9002812823478508863496) (lf 1613973) (lf 1613973)) (lf 16846250171) (lf 102265520603180))))) (node (node (node (node (node (lf 90117) (lf 123158389325868) (lf 90117) (lf 90117)) (node (lf 1908903) (lf 8265105217603160948794) (lf 1908903) (lf 1908903)) (node (lf 16443285653) (lf 828737105475076104) (lf 16443285653) (lf 16443285653)) (lf 70926889492573)) (node (node (lf 9740205143287027277828) (lf 138549404860528) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1107986675685179542) (lf 1004396184519131144) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 794719) (lf 765693307761541140) (lf 794719) (lf 794719)) (lf 3375377)) (node (node (lf 1946361877) (lf 119854284357648) (lf 1946361877) (lf 1946361877)) (node (lf 1614019) (lf 1004418176765280294) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 7305739408983605051434) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 85837127663781805736280084) (lf 9150548916650155622428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8634058124478159274122) (lf 1099000917779185732) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867109) (lf 9003002003250161090620) (lf 68727597867109) (lf 68727597867109)) (lf 3441021))) (node (node (node (lf 1335435) (lf 13087146030) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 9298122893429356281928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843401) (lf 7231790286609372577804) (lf 1843401) (lf 1843401)) (lf 1139548161054572732)) (node (node (lf 11476770955) (lf 1134990677302771728) (lf 11476770955) (lf 11476770955)) (node (lf 67623924883483) (lf 1099000913752653832) (lf 67623924883483) (lf 67623924883483)) (node (lf 843843) (lf 828743702544842772) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 12282159251) (lf 83570400264216) (lf 12282159251) (lf 12282159251)) (node (lf 56630687883271) (lf 1098971775352168490) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449976939) (lf 9003001993354556440618) (lf 7449976939) (lf 7449976939)) (lf 3359067)) (node (node (lf 8117414157133615939724) (lf 963880277192015916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113813078204559) (lf 111057922941002) (lf 113813078204559) (lf 113813078204559)) (lf 16712130803) (lf 10939121680))) (node (node (node (lf 9463472261) (lf 1008908582051905594) (lf 9463472261) (lf 9463472261)) (node (lf 133602945163411) (lf 9298140911126400680014) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 801717706734059532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023647)) (node (node (lf 1171471) (lf 123151745122320) (lf 1171471) (lf 1171471)) (node (lf 1126003273486450842) (lf 122604942622732) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990819) (lf 891794097328144404) (lf 1990819) (lf 1990819)) (lf 3457325)) (node (node (lf 88520954912905) (lf 8265069170114444247064) (lf 88520954912905) (lf 88520954912905)) (node (lf 1646665) (lf 945857083193573432) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314407980) (lf 9002902918560800620594) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260771)) (node (node (lf 1269911) (lf 136347495825452) (lf 1269911) (lf 1269911)) (node (lf 7584096273) (lf 1098999263142862940) (lf 7584096273) (lf 7584096273)) (lf 13872528070710259515448) (lf 138551552344080))) (node (node (node (lf 9597689991) (lf 1008923977362178134) (lf 9597689991) (lf 9597689991)) (node (lf 7852204053) (lf 9298167939321234718810) (lf 7852204053) (lf 7852204053)) (node (lf 123709890977949) (lf 8560280119092047478796) (lf 123709890977949) (lf 123709890977949)) (lf 3187075)) (node (node (lf 1204243) (lf 102262098051088) (lf 1204243) (lf 1204243)) (node (lf 139100906021021) (lf 990873288056496148) (lf 139100906021021) (lf 139100906021021)) (node (lf 134155989721284) (lf 7305739406784581795878) (lf 134155989721284) (lf 134155989721284)) (lf 3350935)) (node (node (lf 12550643867) (lf 1134992876326191132) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147913) (lf 103361341284412) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990771) (lf 8560199078488010473528) (lf 1990771) (lf 1990771)) (lf 3457393)) (node (node (lf 1319065) (lf 138546787516462) (lf 1319065) (lf 1319065)) (node (lf 1810643) (lf 8117233999950018412552) (lf 1810643) (lf 1810643)) (lf 8389615731) (lf 837759151358033948)))) (node (node (node (node (lf 155659) (lf 136352529055788) (lf 155659) (lf 155659)) (node (lf 1908921) (lf 9150593969139103825978) (lf 1908921) (lf 1908921)) (node (lf 12618104422856248672278) (lf 8560136001704948105224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 68726792364093)) (node (node (lf 13490004101) (lf 702645106632753168) (lf 13490004101) (lf 13490004101)) (node (lf 8120639543) (lf 1004410478170505224) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 7231925398996240449556) (lf 1843423) (lf 1843423)) (lf 3326229)) (node (node (lf 10537345173) (lf 1135030259721961488) (lf 10537345173) (lf 10537345173)) (node (lf 1613893) (lf 1098969576328912934) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820872) (lf 9002839863767970807850) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211601)) (node (node (lf 103914386186389) (lf 9298140883638609985564) (lf 103914386186389) (lf 103914386186389)) (node (lf 14832672909) (lf 990900776048754758) (lf 14832672909) (lf 14832672909)) (node (lf 16712114419) (lf 8560181070686570725444) (lf 16712114419) (lf 16712114419)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 837769597188259894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234859) (lf 9298140907827865796680) (lf 7315234859) (lf 7315234859)) (node (lf 1646745) (lf 6936723446222775697420) (lf 1646745) (lf 1646745)) (lf 1007727)) (node (node (lf 11476885643) (lf 927827290380009488) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550600218) (lf 1004396184787566604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 7453331363877431509012) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 7896026202252887867526) (lf 1008889885857529880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 98531217821732469624815622) (lf 1004406082942500914) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 7231952437086679138354) (lf 7449960523) (lf 7449960523)) (lf 3293533)) (node (node (lf 778273) (lf 1135017065582231596) (lf 778273) (lf 778273)) (node (lf 1071978770998050958) (lf 990907373118521426) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880279) (lf 107214866432016))) (node (node (node (lf 13221601413) (lf 1135014320964337722) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376418857106) (lf 1117005965339525198) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 8117396131735627300876) (lf 1810525) (lf 1810525)) (lf 8658067569)) (node (node (lf 5301723143) (lf 109955994992656) (lf 5301723143) (lf 5301723143)) (node (lf 4094124077) (lf 1004396185324437524) (lf 4094124077) (lf 4094124077)) (node (lf 7852597349) (lf 9002956945263654748180) (lf 7852597349) (lf 7852597349)) (lf 3457327)) (node (node (lf 101715631349897) (lf 8265123213309972791320) (lf 101715631349897) (lf 101715631349897)) (node (lf 7047028807) (lf 1044957721445335096) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 8117414170323392626744) (lf 7584211023) (lf 7584211023)) (lf 3211625)) (node (node (lf 1826967) (lf 100063074762798) (lf 1826967) (lf 1826967)) (node (lf 1728595) (lf 1099005860212703327) (lf 1728595) (lf 1728595)) (lf 16712130805) (lf 837759151089598488))) (node (node (node (lf 11208351879) (lf 119857707090010) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950966112276) (lf 1117015860944175200) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16980353243) (lf 6567788569145960087572) (lf 16980353243) (lf 16980353243)) (lf 3293443)) (node (node (lf 10134659219) (lf 1008916274136809488) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 1044957719029415956) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 846767996659007526) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 12550627467) (lf 8264979100320919928860) (lf 12550627467) (lf 12550627467)) (node (lf 15638012041) (lf 891820484734795844) (lf 15638012041) (lf 15638012041)) (node (lf 8255332435) (lf 9003002001051137835064) (lf 8255332435) (lf 8255332435)) (lf 3252619)) (node (node (lf 1466531) (lf 8265105215404137693238) (lf 1466531) (lf 1466531)) (node (lf 14832787605) (lf 6936723444023752441864) (lf 14832787605) (lf 14832787605)) (lf 16980599027) (lf 107212853608476)))) (node (node (node (node (lf 1204357) (lf 107214597963822) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 7896134315027861192776) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430036119) (lf 8560172030501967134728) (lf 14430036119) (lf 14430036119)) (lf 114852675792886373586534460)) (node (node (lf 2885787659) (lf 837753097467133968) (lf 2885787659) (lf 2885787659)) (node (lf 12416639129) (lf 1004418174752014344) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 9002812830075578630164) (lf 1843297) (lf 1843297)) (lf 3490073)) (node (node (lf 3691192343) (lf 8043483061248158040088) (lf 3691192343) (lf 3691192343)) (node (lf 11953940559313576148996) (lf 882798991828877354) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860028488) (lf 846770195682263082) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3342673)) (node (node (lf 103914654638221) (lf 1116978477548830748) (lf 103914654638221) (lf 103914654638221)) (node (lf 14765605004) (lf 108858899685446) (lf 14765605004) (lf 14765605004)) (node (lf 16980549861) (lf 1099005860212736104) (lf 16980549861) (lf 16980549861)) (lf 3539327))) (node (node (node (lf 73733) (lf 981884785264377910) (lf 73733) (lf 73733)) (node (lf 7315234829) (lf 1117002666804641864) (lf 7315234829) (lf 7315234829)) (node (lf 1794139) (lf 6936741460621285212172) (lf 1794139) (lf 1794139)) (lf 2105595)) (node (node (lf 9887580933094851559428) (lf 85769423388688) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399583387) (lf 1004410478438940684) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 846758101054357524) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 18143619751945) (lf 819738702581776408) (lf 18143619751945) (lf 18143619751945)) (node (lf 127008023109831) (lf 1004423675128807474) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 7231970451485188653106) (lf 16040943787) (lf 16040943787)) (lf 3440993)) (node (node (lf 188431) (lf 117655261069356) (lf 188431) (lf 188431)) (node (lf 7583948873) (lf 115455969452114) (lf 7583948873) (lf 7583948873)) (lf 16577650871) (lf 119857706909712))) (node (node (node (lf 1006706695) (lf 109962102440008) (lf 1006706695) (lf 1006706695)) (node (lf 7852204083) (lf 9150566962934502342742) (lf 7852204083) (lf 7852204083)) (node (lf 68725987057693) (lf 8117414146134136815628) (lf 68725987057693) (lf 68725987057693)) (lf 8657969249)) (node (node (lf 113259295359110) (lf 138546786975760) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723570860077) (lf 882786897200971796) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 9003056024455457079316) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 1269787) (lf 9150593950447406153752) (lf 1269787) (lf 1269787)) (node (lf 4899512329) (lf 882808887433527356) (lf 4899512329) (lf 4899512329)) (node (lf 16040911055) (lf 7305793459875714990136) (lf 16040911055) (lf 16040911055)) (lf 3178861)) (node (node (lf 2214830097) (lf 1008916274136809518) (lf 2214830097) (lf 2214830097)) (node (lf 12470512451469747699730) (lf 6789032397843495747592) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 17249018101) (lf 1116999920173121560))) (node (node (node (lf 13356032135) (lf 1135026963804553306) (lf 13356032135) (lf 13356032135)) (node (lf 101717107957927) (lf 122605479125012) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 747678909252026388) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 12013723795) (lf 981897974504865808) (lf 12013723795) (lf 12013723795)) (node (lf 2105533) (lf 1099000914557960212) (lf 2105533) (lf 2105533)) (node (lf 16040927463) (lf 6936777505910978658346) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 1286173) (lf 8265042150715703230492) (lf 1286173) (lf 1286173)) (node (lf 12175256455500754599946) (lf 1004418178778546244) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 7305793462074738245692) (lf 16443662547) (lf 16443662547)) (lf 3473785)) (node (node (lf 56628540203047) (lf 9150593966940080570422) (lf 56628540203047) (lf 56628540203047)) (node (lf 2007261) (lf 8560054936911655288840) (lf 2007261) (lf 2007261)) (lf 16846315739) (lf 10939121708)))) (node (node (node (node (lf 1204359) (lf 119857706909742) (lf 1204359) (lf 1204359)) (node (lf 10994736881380184383498) (lf 9150512912042392404040) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1761481) (lf 6272559594774731063308) (lf 1761481) (lf 1761481)) (lf 1153060609606975708)) (node (node (lf 5033385995) (lf 981868287690473488) (lf 5033385995) (lf 5033385995)) (node (lf 1515673) (lf 1044957718224109576) (lf 1515673) (lf 1515673)) (node (lf 843877) (lf 7453313349478921994260) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 10268893331) (lf 819738698689380376) (lf 10268893331) (lf 10268893331)) (node (lf 1613957) (lf 1044928579018416170) (lf 1613957) (lf 1613957)) (node (lf 15638241481) (lf 891806191956049962) (lf 15638241481) (lf 15638241481)) (lf 3359063)) (node (node (lf 121508719730829) (lf 1008906378532012076) (lf 121508719730829) (lf 121508719730829)) (node (lf 5302214727) (lf 990902975072010314) (lf 5302214727) (lf 5302214727)) (lf 8121147447) (lf 89620666875920))) (node (node (node (lf 4630618117) (lf 107214598438966) (lf 4630618117) (lf 4630618117)) (node (lf 3959873587) (lf 8265105228598277226574) (lf 3959873587) (lf 3959873587)) (node (lf 67626072694811) (lf 765688909715030028) (lf 67626072694811) (lf 67626072694811)) (lf 2056439)) (node (node (lf 9887652997286160605188) (lf 102258474057744) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 138001260109995) (lf 990868890211549196) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 8560172037099036901396) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 84122774184073) (lf 8265042148516679974936) (lf 84122774184073) (lf 84122774184073)) (node (lf 7896134315035445444742) (lf 882806688410271800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129722712109) (lf 9002857882564526833714) (lf 62129722712109) (lf 62129722712109)) (lf 3539297)) (node (node (lf 1319067) (lf 1135026961187029036) (lf 1319067) (lf 1319067)) (node (lf 7583948817) (lf 1044956066809110620) (lf 7583948817) (lf 7583948817)) (lf 66528440295481) (lf 10939662352))) (node (node (node (lf 2617368583) (lf 1008919577168183374) (lf 2617368583) (lf 2617368583)) (node (lf 7852154901) (lf 9298167937122211463254) (lf 7852154901) (lf 7852154901)) (node (lf 1567320846287716380) (lf 7305793435686459179020) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 17249018081)) (node (node (lf 1140957193) (lf 900822184887795728) (lf 1140957193) (lf 1140957193)) (node (lf 8389107741) (lf 909808494965243924) (lf 8389107741) (lf 8389107741)) (node (lf 827461) (lf 765703203366191142) (lf 827461) (lf 827461)) (lf 3440955)) (node (node (lf 6107127819) (lf 900805692213264412) (lf 6107127819) (lf 6107127819)) (node (lf 128106595147973) (lf 1004418178241675324) (lf 128106595147973) (lf 128106595147973)) (node (lf 70926084186217) (lf 9002893914660080746552) (lf 70926084186217) (lf 70926084186217)) (lf 3342701)) (node (node (lf 6509830161) (lf 1008923970718318638) (lf 6509830161) (lf 6509830161)) (node (lf 14430134419) (lf 6567707497755597504520) (lf 14430134419) (lf 14430134419)) (lf 17249018089) (lf 107212853051420))) (node (node (node (lf 40133852274697) (lf 1135030262339436640) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968418983) (lf 1004379691844468744) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810589) (lf 6936741465019331723284) (lf 1810589) (lf 1810589)) (lf 3178765)) (node (node (lf 14161436819) (lf 1135020364117164048) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 1004406082137194534) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 801734199408476202) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 51129237020685) (lf 8265069172313467502620) (lf 51129237020685) (lf 51129237020685)) (node (lf 15772278987) (lf 1044957722250641476) (lf 15772278987) (lf 15772278987)) (node (lf 16309182643) (lf 8560181066288524214332) (lf 16309182643) (lf 16309182643)) (lf 3219847)) (node (node (lf 15503646887) (lf 900822187572265018) (lf 15503646887) (lf 15503646887)) (node (lf 2007189) (lf 6936804508817045258248) (lf 2007189) (lf 2007189)) (lf 16846119099) (lf 107214866432044))))) (node (node (node (node (node (lf 155653) (lf 10939662380) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 8265123232001670463546) (lf 12416508041) (lf 12416508041)) (node (lf 1098999269451923604) (lf 9002839845076273135624) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 68727329366109)) (node (node (lf 10268778631) (lf 138551552344176) (lf 10268778631) (lf 10268778631)) (node (lf 1107986125593821334) (lf 1004400582565707784) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778331) (lf 9002776801278559600660) (lf 778331) (lf 778331)) (lf 3440913)) (node (node (lf 1946329093) (lf 1135026961187029008) (lf 1946329093) (lf 1946329093)) (node (lf 1630403) (lf 1004423674323501094) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 8117396148228301717546) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260747)) (node (node (lf 85837127663781805736280076) (lf 8265123215508996046876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14832722117) (lf 1004413780866187334) (lf 14832722117) (lf 14832722117)) (node (lf 8389599349) (lf 1044938474891575356) (lf 8389599349) (lf 8389599349)) (lf 3506557))) (node (node (node (lf 1597579) (lf 136350381572142) (lf 1597579) (lf 1597579)) (node (lf 1053944578863022218) (lf 8265123239698251857992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2040033) (lf 666609717912698892) (lf 2040033) (lf 2040033)) (lf 1153060609204125884)) (node (node (lf 13624254603) (lf 85764859985936) (lf 13624254603) (lf 13624254603)) (node (lf 94902964506261946789871642) (lf 666609717040283660) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 9002839851673342902292) (lf 942187) (lf 942187)) (lf 3408159)) (node (node (lf 12282159239) (lf 1116976278525018136) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 1099000916034355242) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 1044928579286925354) (lf 8255283307) (lf 8255283307)) (lf 3490139)) (node (node (lf 8117414155484147122316) (lf 981894675969933356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405532684431) (lf 122609103372362) (lf 131405532684431) (lf 131405532684431)) (lf 16712130791) (lf 100066497314832))) (node (node (node (lf 10000343173) (lf 102265521045562) (lf 10000343173) (lf 10000343173)) (node (lf 837769598262853778) (lf 1008919573745631310) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 9002812825677532119052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958111)) (node (node (lf 1140973579) (lf 7516553232) (lf 1140973579) (lf 1140973579)) (node (lf 1126003273486385306) (lf 1098955282677751820) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8929278100447367282850) (lf 9002902902068126203924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 10805780629) (lf 927825093638864920) (lf 10805780629) (lf 10805780629)) (node (lf 4899528773) (lf 1004418177973239864) (lf 4899528773) (lf 4899528773)) (node (lf 13429788191944845590572) (lf 9003056040948131495986) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309923)) (node (node (lf 1269903) (lf 138546787516460) (lf 1269903) (lf 1269903)) (node (lf 1513271053890732104) (lf 1099000919389798492) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 13872496543863466164280) (lf 89620398571544))) (node (node (node (lf 10134560903) (lf 1135024766928781398) (lf 10134560903) (lf 10134560903)) (node (lf 499733) (lf 1117012562409291866) (lf 499733) (lf 499733)) (node (lf 1810651) (lf 1044912086612508684) (lf 1810651) (lf 1810651)) (lf 3219847)) (node (node (lf 3422724115) (lf 1135009369000722448) (lf 3422724115) (lf 3422724115)) (node (lf 16980091037) (lf 990873288258060308) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 8560118003799113007142) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 14698127515) (lf 1008892084880785436) (lf 14698127515) (lf 14698127515)) (node (lf 15638012101) (lf 122608163848252) (lf 15638012101) (lf 15638012101)) (node (lf 7852679251) (lf 909828287046959160) (lf 7852679251) (lf 7852679251)) (lf 3482023)) (node (node (lf 1843361) (lf 9150485880549023481910) (lf 1843361) (lf 1843361)) (node (lf 1728709) (lf 8559955857719852957704) (lf 1728709) (lf 1728709)) (lf 8389615707) (lf 981891931620196380)))) (node (node (node (node (lf 9518817189505810874372) (lf 138549404860460) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1908873) (lf 9298167921729048674362) (lf 1908873) (lf 1908873)) (node (lf 12618104422856248573974) (lf 846751503984590856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852675792889672658419772)) (node (node (lf 13490135177) (lf 83565836697616) (lf 13490135177) (lf 13490135177)) (node (lf 66524279136281) (lf 1004411577682149384) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 7305712375291212873748) (lf 1827035) (lf 1827035)) (lf 3375385)) (node (node (lf 10537312389) (lf 136347495825424) (lf 10537312389) (lf 10537312389)) (node (lf 1459221259681833026) (lf 1099000915765919782) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13282160193960349040712) (lf 7231970447087142141994) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244369)) (node (node (lf 103914386186381) (lf 1008892085954936860) (lf 103914386186381) (lf 103914386186381)) (node (lf 14765605060) (lf 1004423676470984774) (lf 14765605060) (lf 14765605060)) (node (lf 16980549875) (lf 891820485607211076) (lf 16980549875) (lf 16980549875)) (lf 3408255))) (node (node (node (lf 1089541) (lf 878304194132918326) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 1008916275210747976) (lf 59926403964941) (lf 59926403964941)) (node (lf 2039961) (lf 747674511205515276) (lf 2039961) (lf 2039961)) (lf 974943)) (node (node (lf 13624500363) (lf 963856087935844368) (lf 13624500363) (lf 13624500363)) (node (lf 103916399648939) (lf 1004403881369075724) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 7748479269057321205780) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 1253401) (lf 83570400280600) (lf 1253401) (lf 1253401)) (node (lf 118211393167559) (lf 882803389875388466) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 8560118010396182773810) (lf 8255266891) (lf 8255266891)) (lf 3318163)) (node (node (lf 221207) (lf 1008919572671741996) (lf 221207) (lf 221207)) (node (lf 1071978770998018190) (lf 1004423677276291154) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577880247) (lf 109962102112272))) (node (node (node (lf 13221666949) (lf 927851485340483656) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 1135020364117442638) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 8560117989505461846028) (lf 68725987057755) (lf 68725987057755)) (lf 8658067553)) (node (node (lf 5301985295) (lf 119852807602192) (lf 5301985295) (lf 5301985295)) (node (lf 4094124061) (lf 1004400583371014164) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 990873289130475540) (lf 7047258181) (lf 7047258181)) (lf 3391797)) (node (node (lf 10805780617) (lf 981868289167409176) (lf 10805780617) (lf 10805780617)) (node (lf 4899528713) (lf 122607895412792) (lf 4899528713) (lf 4899528713)) (node (lf 7584210991) (lf 8560136028093227171896) (lf 7584210991) (lf 7584210991)) (lf 3228009)) (node (node (lf 999887088542466190) (lf 1116992771199516718) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 63228026216531) (lf 1099005867393450088) (lf 63228026216531) (lf 63228026216531)) (lf 136905775554745) (lf 900827138058944536))) (node (node (node (lf 13355835527) (lf 119859854573658) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 1135030259722092640) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 6789149498030877360148) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 10403094675) (lf 109958679560208) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 81371108990996) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 9002857875967457067046) (lf 7047274535) (lf 7047274535)) (lf 3260741)) (node (node (lf 14698111115) (lf 837755300114546716) (lf 14698111115) (lf 14698111115)) (node (lf 1044945627757707400) (lf 1004411581708681284) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7718199347) (lf 1044936275868319800) (lf 7718199347) (lf 7718199347)) (lf 3375481)) (node (node (lf 827437) (lf 8265123229802647207990) (lf 827437) (lf 827437)) (node (lf 16443400389) (lf 6789167505832317108232) (lf 16443400389) (lf 16443400389)) (lf 16980599019) (lf 1116999920441557020)))) (node (node (node (node (lf 1335429) (lf 102265520603182) (lf 1335429) (lf 1335429)) (node (lf 25841543503883) (lf 8043708267617806041160) (lf 25841543503883) (lf 25841543503883)) (node (lf 135804116066455) (lf 8560181037701221892104) (lf 135804116066455) (lf 135804116066455)) (lf 139105067245757)) (node (node (lf 5033271307) (lf 900803493189845008) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 990866691188293640) (lf 16711622839) (lf 16711622839)) (node (lf 8657838173) (lf 6936804515414115024916) (lf 8657838173) (lf 8657838173)) (lf 3522841)) (node (node (lf 5838675991) (lf 8264843990133075312664) (lf 5838675991) (lf 5838675991)) (node (lf 1459221259480481796) (lf 1004411579963850794) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016103) (lf 7305793452179133595690) (lf 16712016103) (lf 16712016103)) (lf 3162451)) (node (node (lf 103914386137229) (lf 1134992876326748188) (lf 103914386137229) (lf 103914386137229)) (node (lf 120959836651660) (lf 122608834936902) (lf 120959836651660) (lf 120959836651660)) (lf 1135043461982863588) (lf 10939293712))) (node (node (node (lf 4630585349) (lf 981891933365026870) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 1135017065582559304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133398278219) (lf 7231889365801174908940) (lf 51133398278219) (lf 51133398278219)) (lf 2105591)) (node (node (lf 9887652990688889487364) (lf 1116978477548142608) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001394393259) (lf 1004411577950584844) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 9002857866071852417044) (lf 1990887) (lf 1990887)) (lf 3260709)) (node (node (lf 31337759285257) (lf 8264979098121896673304) (lf 31337759285257) (lf 31337759285257)) (node (lf 118211393151111) (lf 1044957721042681906) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 8117414167024857743410) (lf 16846250187) (lf 16846250187)) (lf 3473761)) (node (node (lf 778263) (lf 1008926169741606956) (lf 778263) (lf 778263)) (node (lf 5302198289) (lf 122609640243282) (lf 5302198289) (lf 5302198289)) (lf 9150697582724241866934) (lf 119859854393360))) (node (node (node (lf 1543577607) (lf 109964249923656) (lf 1543577607) (lf 1543577607)) (node (lf 499763) (lf 9298140915524447191126) (lf 499763) (lf 499763)) (node (lf 1567320846489067610) (lf 8560136003903971360780) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17249050873)) (node (node (lf 1140973581) (lf 1008906378532012048) (lf 1140973581) (lf 1140973581)) (node (lf 68723570860061) (lf 1004410478975811604) (lf 68723570860061) (lf 68723570860061)) (node (lf 893029) (lf 1098959680724369428) (lf 893029) (lf 893029)) (lf 3522871)) (node (node (lf 3959660571) (lf 9298167903037351002136) (lf 3959660571) (lf 3959660571)) (node (lf 57729259970569) (lf 1004410481660166204) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407344877774) (lf 8117450199120411656248) (lf 131407344877774) (lf 131407344877774)) (lf 3195245)) (node (node (lf 6509830173) (lf 109958679560238) (lf 6509830173) (lf 6509830173)) (node (lf 12470512453668770955282) (lf 6936606350433440595976) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 141303956283577) (lf 1134996726496591896))) (node (node (node (lf 7305658333200028598407) (lf 1135026965952036954) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107957911) (lf 122606687084582) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 9002758786880050085908) (lf 15101304989) (lf 15101304989)) (lf 3211529)) (node (node (lf 14161207443) (lf 1008919572671741968) (lf 14161207443) (lf 14161207443)) (node (lf 1515681) (lf 1004396186532397094) (lf 1515681) (lf 1515681)) (node (lf 16577798375) (lf 7453286339975785627690) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 51129237069845) (lf 900805694897848348) (lf 51129237069845) (lf 51129237069845)) (node (lf 12175328513094792527882) (lf 990899676537126980) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 8560172059089269456956) (lf 16443662515) (lf 16443662515)) (lf 3506553)) (node (node (lf 1324114368627269638) (lf 9298167919530025418806) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1810581) (lf 765686710691774472) (lf 1810581) (lf 1810581)) (lf 16846315707) (lf 100066497314860)))) (node (node (node (node (lf 1335431) (lf 123156241842222) (lf 1335431) (lf 1335431)) (node (lf 102266058326154) (lf 8043744296414825070664) (lf 102266058326154) (lf 102266058326154)) (node (lf 2040023) (lf 6567707499954620760076) (lf 2040023) (lf 2040023)) (lf 1153060609606975676)) (node (node (lf 5033517067) (lf 1008889885857349648) (lf 5033517067) (lf 5033517067)) (node (lf 2039993) (lf 74774039224328) (lf 2039993) (lf 2039993)) (node (lf 876645) (lf 7748461254658811691028) (lf 876645) (lf 876645)) (lf 3473693)) (node (node (lf 10268893319) (lf 900803493190008856) (lf 10268893319) (lf 10268893319)) (node (lf 1630279) (lf 1044957720505810986) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 9002920928561263624234) (lf 16712016073) (lf 16712016073)) (lf 3424599)) (node (node (lf 6936696433977169445004) (lf 1116992771199516716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7449731147) (lf 1004423676739420234) (lf 7449731147) (lf 7449731147)) (lf 7986896951) (lf 107212852920336))) (node (node (node (lf 172037) (lf 1135007172595253302) (lf 172037) (lf 172037)) (node (lf 7717969971) (lf 8265123242996786741326) (lf 7717969971) (lf 7717969971)) (node (lf 104576584825608357357895706) (lf 9002776796880513089548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056431)) (node (node (lf 10537246859) (lf 109955994976272) (lf 10537246859) (lf 10537246859)) (node (lf 138001260109979) (lf 1004423672578670604) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 882786898073387028) (lf 1925315) (lf 1925315)) (lf 3309863)) (node (node (lf 10268893333) (lf 900803495874592792) (lf 10268893333) (lf 10268893333)) (node (lf 8486430125394151096454) (lf 1004410481391730744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930605) (lf 8560172053591711318066) (lf 68727060930605) (lf 68727060930605)) (lf 3162467)) (node (node (lf 1319063) (lf 123152819290156) (lf 1319063) (lf 1319063)) (node (lf 7584096329) (lf 1044957723861254236) (lf 7584096329) (lf 7584096329)) (lf 70926621122665) (lf 13087146000))) (node (node (node (lf 4764852231) (lf 113260637323342) (lf 4764852231) (lf 4764852231)) (node (lf 499769) (lf 1117010363386036310) (lf 499769) (lf 499769)) (node (lf 1567320846489067548) (lf 8117450174931155845132) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 2105593)) (node (node (lf 2214731789) (lf 927843783054671888) (lf 2214731789) (lf 2214731789)) (node (lf 68723570745373) (lf 1004413777510744084) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 6789203551122010554406) (lf 16443580645) (lf 16443580645)) (lf 3473723)) (node (node (lf 6107389979) (lf 981870486713892892) (lf 6107389979) (lf 6107389979)) (node (lf 110514274869385) (lf 990895278490615868) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194665) (lf 8560181064089500958776) (lf 7584194665) (lf 7584194665)) (lf 3285391)) (node (node (lf 10805813401) (lf 1117015860944044078) (lf 10805813401) (lf 10805813401)) (node (lf 16309248211) (lf 6789068426640514777096) (lf 16309248211) (lf 16309248211)) (lf 16712016057) (lf 89620667023388))) (node (node (node (lf 9739988966106397196292) (lf 1135030264486920288) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828762948696850582) (lf 666607518017028104) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980353181) (lf 7231889370199221420052) (lf 16980353181) (lf 16980353181)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 117655261069328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 1004410480183771174) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 9002812842170206535722) (lf 16040911015) (lf 16040911015)) (lf 3342663)) (node (node (lf 51131384569877) (lf 927827292662120476) (lf 51131384569877) (lf 51131384569877)) (node (lf 13893197963) (lf 107759388057668) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 8560199080687033729084) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485)) (node (node (lf 1035927981061849222) (lf 9150485882748046737466) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443482309) (lf 7231952413996934955016) (lf 16443482309) (lf 16443482309)) (lf 9298289549712696230074) (lf 119857706909740))))) (node (node (node (node (node (lf 548869) (lf 13087146028) (lf 548869) (lf 548869)) (node (lf 15637733513) (lf 981886980865081402) (lf 15637733513) (lf 15637733513)) (node (lf 1761367) (lf 7231970428395444469768) (lf 1761367) (lf 1761367)) (lf 68727329366077)) (node (node (lf 13490004103) (lf 1135043456478969976) (lf 13490004103) (lf 13490004103)) (node (lf 1515577) (lf 1004403881100640264) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 6789203541226405904404) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 10182728842672787832836) (lf 123152819290128) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1663171) (lf 1044957720237375526) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 8560118005998136262698) (lf 1908841) (lf 1908841)) (lf 3342667)) (node (node (lf 85837127663781805736230924) (lf 981870488190664732) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624713357) (lf 945864779774967878) (lf 13624713357) (lf 13624713357)) (node (lf 8121131109) (lf 9003056046445689634876) (lf 8121131109) (lf 8121131109)) (lf 3539325))) (node (node (node (lf 1335443) (lf 138549404860462) (lf 1335443) (lf 1335443)) (node (lf 4094009387) (lf 981894677446475848) (lf 4094009387) (lf 4094009387)) (node (lf 1843353) (lf 9002677717688710758412) (lf 1843353) (lf 1843353)) (lf 1056863)) (node (node (lf 11476787339) (lf 85764994203664) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550665770) (lf 1004384090159480844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13060808272824844976194) (lf 7231970434992514236436) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3440927)) (node (node (lf 14429642887) (lf 1134990677302935576) (lf 14429642887) (lf 14429642887)) (node (lf 98530627489893313900199942) (lf 1004403883919212594) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742795) (lf 1098971775352274986) (lf 7315742795) (lf 7315742795)) (lf 3244381)) (node (node (lf 8117414157133615890572) (lf 1008916274136809516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1071978770998051014) (lf 1098989367538212938) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130775) (lf 107214597963792))) (node (node (node (lf 13221568645) (lf 1116994973108994106) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376620322978) (lf 9150593980134220103758) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 6936804511016068513804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1153058960071049438)) (node (node (lf 3154255887) (lf 136347495268368) (lf 3154255887) (lf 3154255887)) (node (lf 1126002723126591642) (lf 1099000914021089292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 8560199058696801173524) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 10268876937) (lf 9298086838244058185752) (lf 10268876937) (lf 10268876937)) (node (lf 57729259987013) (lf 1004423675531460664) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314358828) (lf 1098976173398786098) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342691)) (node (node (lf 1826971) (lf 1135043453861691436) (lf 1826971) (lf 1826971)) (node (lf 1513262256589701136) (lf 127550597431391) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 13872528070710259417144) (lf 107212584615960))) (node (node (node (lf 11208302727) (lf 1008926174237950042) (lf 11208302727) (lf 11208302727)) (node (lf 958525) (lf 1135026961187209306) (lf 958525) (lf 958525)) (node (lf 16980353243) (lf 1098955282677858316) (lf 16980353243) (lf 16980353243)) (lf 3227907)) (node (node (lf 5570207763) (lf 927851479636181008) (lf 5570207763) (lf 5570207763)) (node (lf 138551150198940) (lf 1004423673115541524) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449944167) (lf 828753598149492774) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 12550627475) (lf 85769423536156) (lf 12550627475) (lf 12550627475)) (node (lf 13490495625) (lf 1098981670956818492) (lf 13490495625) (lf 13490495625)) (node (lf 7852679219) (lf 9002920936257845018680) (lf 7852679219) (lf 7852679219)) (lf 3277173)) (node (node (lf 1368227) (lf 9298059833138968330294) (lf 1368227) (lf 1368227)) (node (lf 2007251) (lf 666607518889443336) (lf 2007251) (lf 2007251)) (lf 8389615675) (lf 1008913529384468508)))) (node (node (node (node (lf 1106053) (lf 138551552344108) (lf 1106053) (lf 1106053)) (node (lf 127555698213000) (lf 1135009369001164858) (lf 127555698213000) (lf 127555698213000)) (node (lf 14430134471) (lf 9002857859474782650376) (lf 14430134471) (lf 14430134471)) (lf 114852675792889672658288700)) (node (node (lf 900803497552822404) (lf 83565970915344) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8120639513) (lf 1004413776705437704) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 8560090972305744085012) (lf 1827031) (lf 1827031)) (lf 3408153)) (node (node (lf 702645114753925252) (lf 138546787516432) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1459205866317692932) (lf 1004403883382341674) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13282196222757368004680) (lf 8117414162626811232298) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260753)) (node (node (lf 88521223348365) (lf 9150593952646429409308) (lf 88521223348365) (lf 88521223348365)) (node (lf 120959836651660) (lf 1044943972181205062) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980582645) (lf 1044942872938086468) (lf 16980582645) (lf 16980582645)) (lf 3441023))) (node (node (node (lf 872488965) (lf 900827140072210486) (lf 872488965) (lf 872488965)) (node (lf 4094009357) (lf 9150593976835685220424) (lf 4094009357) (lf 4094009357)) (node (lf 16711950489) (lf 6567806579146423091212) (lf 16711950489) (lf 16711950489)) (lf 909407)) (node (node (lf 1155085) (lf 981870486713761808) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 1004406080392364044) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 8117414150532183326740) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 13745439023113) (lf 1116976278525034520) (lf 13745439023113) (lf 13745439023113)) (node (lf 127007486189767) (lf 1004410480989077554) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181262891) (lf 828760195219259442) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 221199) (lf 113257214492716) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 1044950569250971730) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781975) (lf 109964249595920))) (node (node (node (lf 882786900221427845) (lf 1008916278633300040) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 466995) (lf 8265123247394833252438) (lf 466995) (lf 466995)) (node (lf 53332555816989) (lf 828739304498331660) (lf 53332555816989) (lf 53332555816989)) (lf 8658034801)) (node (node (lf 13892706443) (lf 123151745138704) (lf 13892706443) (lf 13892706443)) (node (lf 8389107771) (lf 1004403881905946644) (lf 8389107771) (lf 8389107771)) (node (lf 860261) (lf 9003001981259928535060) (lf 860261) (lf 860261)) (lf 3359031)) (node (node (lf 12416393353) (lf 9298140881439586730008) (lf 12416393353) (lf 12416393353)) (node (lf 57729259986953) (lf 1098979471933562936) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449731119) (lf 846777892263657528) (lf 7449731119) (lf 7449731119)) (lf 3309929)) (node (node (lf 1318945) (lf 1008908577555300398) (lf 1318945) (lf 1318945)) (node (lf 12470512453668972421186) (lf 134155384815724) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16712130793) (lf 89620399128600))) (node (node (node (lf 11208417415) (lf 1117012565295038554) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 9298276029010826690656) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766813) (lf 6936723450620822208532) (lf 139103053766813) (lf 139103053766813)) (lf 3326211)) (node (node (lf 12013707411) (lf 1117002666804314128) (lf 12013707411) (lf 12013707411)) (node (lf 1548473) (lf 122605479493652) (lf 1548473) (lf 1548473)) (node (lf 7449927751) (lf 882796793678037030) (lf 7449927751) (lf 7449927751)) (lf 3293509)) (node (node (lf 14698373275) (lf 7600959364060951412764) (lf 14698373275) (lf 14698373275)) (node (lf 1663051) (lf 909834883244310596) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 9003056044246666379320) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 160535408902148) (lf 9298140897932261146678) (lf 160535408902148) (lf 160535408902148)) (node (lf 16443400341) (lf 6936741458422261956616) (lf 16443400341) (lf 16443400341)) (lf 16980599003) (lf 1134996726765027356)))) (node (node (node (node (lf 1597573) (lf 113260637044782) (lf 1597573) (lf 1597573)) (node (lf 58827026571307) (lf 8265069196502723313736) (lf 58827026571307) (lf 58827026571307)) (node (lf 9076798001593970114710) (lf 1044909887589253128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224719037)) (node (node (lf 2885804043) (lf 927825091356721168) (lf 2885804043) (lf 2885804043)) (node (lf 12416639129) (lf 1004423672310235144) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 7231952420594004721684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375389)) (node (node (lf 3691175955) (lf 702645112269930520) (lf 3691175955) (lf 3691175955)) (node (lf 1646789) (lf 909820589593149482) (lf 1646789) (lf 1646789)) (node (lf 15638257865) (lf 8560172049193664806954) (lf 15638257865) (lf 15638257865)) (lf 3227987)) (node (node (lf 121506572181645) (lf 9298275991627431346204) (lf 121506572181645) (lf 121506572181645)) (node (lf 14765555852) (lf 1098987168514957382) (lf 14765555852) (lf 14765555852)) (lf 2023543) (lf 89620398407696))) (node (node (node (lf 1409392645) (lf 1008913531129298998) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 9298276015816687157320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978131) (lf 7305676342096147333132) (lf 67626206978131) (lf 67626206978131)) (lf 2105583)) (node (node (lf 9887652997286160605194) (lf 1134992876326060048) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 138001394393243) (lf 945832893937762316) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 7305793440084505690132) (lf 1892547) (lf 1892547)) (lf 3309861)) (node (node (lf 10330428900450345598996) (lf 837753101091291160) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023044231) (lf 1099000916571226162) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846250155) (lf 8560136024794692288562) (lf 16846250155) (lf 16846250155)) (lf 3490145)) (node (node (lf 516111) (lf 119854284357676) (lf 516111) (lf 516111)) (node (lf 7584096335) (lf 1098993765584724050) (lf 7584096335) (lf 7584096335)) (lf 2039929) (lf 123156241842192))) (node (node (node (lf 2617319431) (lf 1117002666804314179) (lf 2617319431) (lf 2617319431)) (node (lf 417813) (lf 1008923971792142422) (lf 417813) (lf 417813)) (node (lf 1567305453124927516) (lf 846753703007846412) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 17249050849)) (node (node (lf 1140973577) (lf 100063074762768) (lf 1140973577) (lf 1140973577)) (node (lf 4094009373) (lf 891794096455729172) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 6789167522324991524902) (lf 7852564549) (lf 7852564549)) (lf 3359035)) (node (node (lf 6107144219) (lf 1116976278525575192) (lf 6107144219) (lf 6107144219)) (node (lf 7047028745) (lf 1004411581171810364) (lf 7047028745) (lf 7047028745)) (node (lf 7584211053) (lf 8560172056890246201400) (lf 7584211053) (lf 7584211053)) (lf 3244397)) (node (node (lf 2214797329) (lf 1117002666804314158) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222074355730) (lf 8117197971152999383048) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712114409) (lf 1135014318682636312))) (node (node (node (lf 1122313) (lf 123156241973344) (lf 1122313) (lf 1122313)) (node (lf 135802102669491) (lf 122608834625599) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304989) (lf 6567806583544469602324) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 12013756563) (lf 113257214492688) (lf 12013756563) (lf 12013756563)) (node (lf 2105529) (lf 1004400584578973734) (lf 2105529) (lf 2105529)) (node (lf 15638257863) (lf 7748434245155675324458) (lf 15638257863) (lf 15638257863)) (lf 3227975)) (node (node (lf 51129505521677) (lf 9150485866255372320796) (lf 51129505521677) (lf 51129505521677)) (node (lf 12175328519691862294538) (lf 1004423676336767044) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 882808888305942588) (lf 16577880243) (lf 16577880243)) (lf 3539321)) (node (node (lf 1324114369164140550) (lf 1116992771199991862) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 2007237) (lf 6789203534629336137736) (lf 2007237) (lf 2007237)) (lf 16846250203) (lf 107214597963820)))) (node (node (node (node (lf 1597575) (lf 123158389325870) (lf 1597575) (lf 1597575)) (node (lf 128655344099490) (lf 8265105225299742343240) (lf 128655344099490) (lf 128655344099490)) (node (lf 1761433) (lf 6789068428839538032652) (lf 1761433) (lf 1761433)) (lf 9445872513900345000124)) (node (node (lf 9597722763) (lf 83570400100368) (lf 9597722763) (lf 9597722763)) (node (lf 16711622809) (lf 122604674187272) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 8117396136133673811988) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 12282175639) (lf 981868287690637336) (lf 12282175639) (lf 12282175639)) (node (lf 47834058006599) (lf 93465736896554) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 9002956957358282653738) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490135)) (node (node (lf 8117288054694580748428) (lf 1135009369000722476) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7449731143) (lf 1044946171204460618) (lf 7449731143) (lf 7449731143)) (lf 7986798679) (lf 10939105296))) (node (node (node (lf 4630683653) (lf 1135014320695902262) (lf 4630683653) (lf 4630683653)) (node (lf 102816619585683) (lf 981897975981359182) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 6789203536828359393292) (lf 121510733439179) (lf 121510733439179)) (lf 2056415)) (node (node (lf 10537246853) (lf 113254932512784) (lf 10537246853) (lf 10537246853)) (node (lf 846779546229620890) (lf 1044957718492545036) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925283) (lf 9002893894868871446548) (lf 1925283) (lf 1925283)) (lf 3326247)) (node (node (lf 101715094462601) (lf 9150485864056349065240) (lf 101715094462601) (lf 101715094462601)) (node (lf 8486466154191170060422) (lf 1004411580903374904) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314408036) (lf 882803390747803698) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195235)) (node (node (lf 1319055) (lf 1117015860944044076) (lf 1319055) (lf 1319055)) (node (lf 6510157841) (lf 120953527591004) (lf 6510157841) (lf 6510157841)) (lf 66528306077753) (lf 136350381572112))) (node (node (node (lf 4764917767) (lf 981902379597906006) (lf 4764917767) (lf 4764917767)) (node (lf 466965) (lf 1008926170815397978) (lf 466965) (lf 466965)) (node (lf 15101305051) (lf 882782500026875916) (lf 15101305051) (lf 15101305051)) (lf 2105569)) (node (node (lf 2214731785) (lf 981886979388424208) (lf 2214731785) (lf 2214731785)) (node (lf 12685107357) (lf 945837291984273428) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 9002812839971183280166) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 10537361555) (lf 1008892084880769052) (lf 10537361555) (lf 10537361555)) (node (lf 15638012103) (lf 1004423675799896124) (lf 15638012103) (lf 15638012103)) (node (lf 8657969261) (lf 891813888537444408) (lf 8657969261) (lf 8657969261)) (lf 3375473)) (node (node (lf 1319069) (lf 1135030259721961518) (lf 1319069) (lf 1319069)) (node (lf 14698569875) (lf 6936642379230459625480) (lf 14698569875) (lf 14698569875)) (lf 9445854497302812360888) (lf 819744752848519196))) (node (node (node (lf 9740205138888510980100) (lf 136350381572208) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107986675685277862) (lf 1004384089891045384) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16980353181) (lf 8117333085738890510356) (lf 16980353181) (lf 16980353181)) (lf 3293453)) (node (node (lf 1220629) (lf 1135024762163740688) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 1004411579695415334) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 6936804527508742930474) (lf 16577781959) (lf 16577781959)) (lf 3162443)) (node (node (lf 51131384569869) (lf 8265105201110486532124) (lf 51131384569869) (lf 51131384569869)) (node (lf 15772377291) (lf 122608700719172) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 8560280145480326545468) (lf 2007157) (lf 2007157)) (lf 3391869)) (node (node (lf 1515687) (lf 9298059835337991585850) (lf 1515687) (lf 1515687)) (node (lf 14832672917) (lf 7305739390291907379208) (lf 14832672917) (lf 14832672917)) (lf 2072701) (lf 119859854393388))))))
set_option maxRecDepth 524288 in
private def p22261 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaaa21ec15d0879391618b83909c870de42214e41822a04e271fc4f7074d38f6281833e9c1f055c22885e50879380e1bc8446835f1d7c36286d7035e08da0dbc5e70c2206dc3be86c5046d11de0f08477093137f623884989be705bc2fd84469be30c5c1cb4de59be206126f0c3f7072d375e0aa818488e711cc24c468f8d321a3a0d7c1af0555372633486ec9b8f125c3088dc38ece1cc26ddc7430e5d3686031806503991e4e0dc87468f230e8c1a0478f8c9a114c24b478d81f615ec125478b809237223c0c4831b751dfe17d8dc68ef700cc6f0477989a2375a3b8c1d31b411dae01a8e0e8ecb122c701431585f60c523a5c2fb1be51ce61168dfc8e5b0bf43a547258086370a372c6551bc918960f48624846f0bb411b432585fa0c92195c2fd06550dd617f8374854f0ba415343d386020f4a193c2fd064d0ca617e8328879f0c041e743d786020f5a1e8c30107a110f6242843c8d4f1b9435346e18dca1b8236ac6e50da91a56372869483731ce40dc469f8e721a7a371c7390e490036371800c8d731b8c35c46818dc61a0233cc6e30cf119ae396866a8e571cb439547118e5a1c4233fc72d0cfd1d8e3b287628d971d9436546c38eca1b0a38ec7710e391d9e3c0877e8db31e0436c46cd8f021b323a1c78b0e8519be3c5866e8e471e2c391471b8f161c6a36bc78b0dad1b3e3c586ce8ebb1d743b347298eba1ca2393c76b0e4d1c363b5870c8e071dac381467d8ed619f2385c77b0e151cf63bc873c8cc31de433047158ef21c52318c7930c611e263c686308e8f1e4431847458f1e18c23a1c7890c61129e3a184a68e831d04253473f8e7e129a39ec73d094d1ab63a384a68d571d1425341b98d5606e2354c6a903711a9e35681b88d471a9c0dc466f8d4606e2006c66f001919ae335800c8ccf199c00646618cc20032152c2e905490aa617482a885570ba4155440b890e102a206c48708190dce17f837286ef0bfc1bb437185fe0dc21eac30107a9125e24184969c6707a47194db3891a36ca713c1e91c4d37de2bd8df69b7f0bec6df4dbd83d636f26f3c2e91bcd378e17e8de29bd312346f443af89220eba10ec1e9043908860f48220843f07a410f4441891a11021c1c3070705368e0f58da2875312441d443a789220e9a1d6c491075907f60f381fc848b07ac122424983d609221f0c30907c10cfe182833e882f123c20b424d83d60932123c1eb048d092e0f5824a844b07a41124341860a0d0219ec30506790ce6182833886770c1419d4449891a1122222c48d0889110e2468442888f1234223449989161262718c3051c61088e0f48222834f07ac0d34e3b89ba1652348c7710d211a9635281b89c7300fc1894e37896a165238fc7390e3d1b4e3b886d29c6b01ac0e64e33814e0882718c0730a060d02189c2fb062511be2f7846f0c3d38be0aa81828d431b943504e2d8be20b02715c11f04f938a6399876f8ee21dba713c3070a721312712c0490a8d388e0dd81c302a1140628084fd0c8d38860ee81509c3f17c41614e1d8cb20be270dc0811c331d3c33bc72d0ced385e2f882c49c2b058c0d142238a7202b41114e138c9216143074e11899a143a10dc0930435383e1aa84cd06253836325860e9c1700ec18ac4d306291bbe39686ee9c131bc4345c6e30d15381e25984b50bf9381632f81e505f1380e32f84989c0319643104dff8a9a0bb406382368ec31dfc3c0876086230bec26983109bfb024c6ea460789a2181c2a24dfb860a124424783409bf3136426a8d909bef03ec1f0427185d609c26fac6750dd137ce01a8310848700ac08e824305011b163c586c49be31cc434cc7810d3137be2f685eb098937b629885549bd717bc23786209bd317cc1ee84448e6f1ce439b4de78bd205741544de58b1e187a0d3c57b01f609220d2c1a50376069a6f1c4f100c20caa6f0c1ef1bbf01fc6eec6b10ceb1dec33a4ddb8eae1aca6ecc71b0f161a326ebc6050a8937560178dd381b602d26e8c6630dcd0c3617d830c9b9f129c3a987790e79373629385409b970bec18a4dc9818206240c781cc9b8f0c442a28dc58dd61d5e3b587569b87064c060466d8dde19b46e0c6b703dd1bfe2d981290501050e37f87790dcd04ee0a1813b039936fe26b803f062936f62bc85fb049536ee0ea81b9092e1a8c3c5872e9b7302d41dd85408ba31bfc3bc867a8b9317242e886469b6f171c349c6930e721dd26dac6cf0f161db26d9c5ef0889151e05180c08a87173c2ed8646893b151c24e85429b5f149c2a24d9f893e1432312c0a3044103ae07680eb0399188e31186330c491bee038802a8d7f07ac6cf4007800e000c6d743ab89220eaa338c6710d7d1af635e872d0df51bce3bc86fe8cc7198c37946c18ef21b026d8c6f50e011c6609081cc8cd319a438c4001800e00043a5c4eb06511996332874a8deb199437a4daf8a4e0dd26d6c6ff0ef21d4a6d5c64f0b8536a60a4810e8d771de435d46878eca1a1a08ec125024600aa08dc11d023600aa6d3c48d06f20eaa0dbc1b7035e179c15586111b4b1b5c3c5877c9b4703bc1244da1816203826cfc0ef0aea09226cec1bd0386068a6cdc4cb0b7e16226ccc1e7096a09040fe4d979b32365c130824f1a75366612e8d989b2f365c6ccc26704aa34c26cbcd2904b235426cac06b00de0732187c2fb061d) (ReplayFast.packedGroup 6 0x93c5e68b3501de3dce2ba824a8d131a245bd445d88ba2f22344c343068a3dd45c8445d806e039c07f83cb1ee63de45bd83f7020e1a2439383f1179a02bc0e081c709222ef40cf860508ba3b344b74f79806e039c1808e091c153dce0bd8bbd1ee60fcc5e64f7382f22d840bd8bbd1ede0e145bd8dbf04c6096c3788b4b166a1a040a78a9b0e723d5c58e4f6f9ede3dc61fa8aeb07e63de2065c0190181032606480cb0cc13dbe24584911ee63dbc4a38f7112a93dbe5de8f7d1ede0b645b04f6f85de3dba7c0c3fb1eff3dbc1778f7a9efb122c7be844d12413df6246891e9ef72f341338b609ef309a45e64f77891e12347b24f75891e12342488339067612cc00c83829ee73dbc1778f730c7e18e41fd861e9ee72d841328aea9edf3dbc5e6826116953dc61dc88a29227244c7b8894b08a6253a7b8c44f08a225527b7cb4b04be3db61fd8aea8a9f03342a74f6b9eca10127b4c3611d81382670481069ecf17a43c48de694a3122c247848d0922293c52883b714713d961848df69def1ba43328ec38de219e437386631ded2ad655a8e3115513b06034833a9d7317ec0b782c49c7b01cc71e496f9d863b044b7491392263ae448a4f63852e0a0a7b0ce7b0a1907d603081f49e4302547904f5f84522fd27aec4a507a93d6e11984d51b7208cc26a81ee9b8319fc6e04db9812a149c6dc4f5989ee0cf27abc2ad04453d561dc84569ea717bc2204f51899e07ba7a7c4c91e2e3d3673081ee9e97036c05d4f49812a02d27a3c5271e8b15742a04f43855a092a79fc0951e7d3d06275834f00b20ca279fc52706e936c6275834f1b61086e294822d043518762f8861c9e7b13b47514f3b89d60d3c2874f3986ae3cde2ae850c9e6b16cc75d4f2f9b92372a074c0e91e5d3cce26d804103dd3cc626d80410cdb19b46e54f2f8ada0f52796c75d0eb1016e04b805b00193cae33886f09e53015c7864f278a521502792c05701013c8e11981ee8ef314a43bc4f21886a0dda77bc35709d6016477b4f1f9bb615026d8c0591b613c762ae85271df3150477c875a9e2f13ac2ae8f169e3702e42288dae9e33036c03f4f17869614326d8c39b0651001e33f8dd480030e6c0038db100013c56275850c8eab1324275834b0aba14343aa85409e2736c41ba477f8c0a1dfa788c4bb04493c3e2eb851e9e1b00d41898df500fd3c2e01a86f10dd219e43328081051a3842784c6d30d453c1e08a80f91e0b1a4c09b4f0380b20202780c4bb0b293bfe02c813501013bf61238245096a006c0fe4efb812602d277cc6b903dd3bde396807f0776143277ac5290e793bce29783749bbb37740f74ef18a0601cc0fe4db98d5e1adc35986f30cfe1d5c6dc83749ddf13ac1924eed881e3bae034833e9dd315d41234ee7812602e2772c0a304393b8e1fb85de9dc30d1c2758e109dbf01041874edd89ee0cfa76dc2e90bce1d0a473cedb11ce285c1dd88ea91cf0f0c1db88e69db723b450c83b914593b66020866d061915de2bc85769daf179c3084ed58b3204542064ed380ae00d40408df5061d1bee0e680f50df53b4618e850706d93b3e0b785fb0889370e3268dc28ecb07943b24ecd862e101272ec2dd04263972765c4530309102e08a859908151b6e36986da8f131b643c446ad8d721ab2764c6051afd3b1e1f384169d8b1d8c34e4ec3877a0ec44be4ec1876e25d275fca2b077a299a75ec1d502ae113c6f2cde5092d3a260ea8e8893773af44dd844f12c53af6226845312b9184e29e86129d7704a420b4eb9889a246207cc5990b8503d607c80f503993ade0b181cc88c7118c24c4eb582c60b12735c47b017e0c6c1cb4e6980f639aa6cccd991cd13abe329853d0bca11343084e7584263aba525c2210aa239d247cc8f914d624341dc8a4a91f323e41e183bb148d23e648483b711f126fe4df89c29d6702f41be838e945f0f0c5174eb19d32365a757c23b19e526fe4df83c3118d39f673e83129c2f0b8c70b443d8bd210f2756c47f0c41392e0b18e1e87030e040b78e4b05893a1e2f48e869d1305542f4844f05563a240c24eab862e11e4754c37907193a9e33483d49d4b010c0604ea380ae07da750c53704493a7e08181d10305393e2f28610830f393c0c34e9d808a023a091c12304f93a6e0af8109033d379e11d8de69d3303bc1224dc3892e370c3074e9784e21b543184e9587c210120dbc213036d3a4e184830708853a1e1098dff1d0e0aaa748c2131bfd0e061c0816d088d3a3e00d810e8d1f0de474745a18d1e060208cc1190b421e4a747c6330c6e111c746c1c507553a2e3c381849d131a7c36f4e878db21b1a742c6910d453a0e02480c09d0307142234e7f8d021bc273ec50f1cf719943744e79808a36840154e779b86125a73ac539075539ce27f833e9ce31a640c2465783ca197c6fe44738cae11ca725c221043a14e47254e6f88f20e5a736c15f02c200aa735c113027139a613c82489c2f058c70b4e6782be04240d04e658c6a18ec31045778aee191a2a7c54f046d398e0ef8e149cc319943584e5f8bf20b1272ec1550bce0aaa38cc48f0e31396e18b838c9cb3084c1554e0382ca380a72bc0bf021a067a3aac6650ea939560e481509ca704741414e518bf61122727c69b0d2204da726c7230d2d392e0b784469c931a6435247878d421e1a723c15d0bd2)) (q (ReplayFast.packedGroup 6 0x1a04332845d09de0ddc295852d0aae2b647188409159229fc02b835501661984708808103ee045c2dc85bf0b7a10dc09b455795e62b9c56a84cb0076372c37386f3012a13bc1cd837289df123c246843515c20c246fb849584b22b3222ec48f092213b42758ac91c622b620bbc05b07ca2b8421a848d08ba125456c867b14fe0d5c0bb4495891a12441a5839b14291176246849106b20d9c56c845d14fd05de06d88e881b3123c24884ed09d62c047188b84816700ec0bb80d9016510de34a86308813123c2488f68879b13341aa850e873b123c24884ed09d62bf47188b6c86570c741b64325891e12445868e3117310c8e1fc80af071d0c86247849109da13ac0bacb051c622e3202ec3fb15ce2b7402e8aee82870f9c57040e9886a03a202ec09500b61324293814315c20fb456a803b1b961b9c37886eb0de61a043ab8377046601720a1c52705fe3c8437986e71c1603261fb8ad4813703bc125405d812a3c6a02dcf7f1ede016c55f80c900ba2bac2008229163a3e141c7405d80ba3dbc5bd805b157e00ec7bf8f71177a0f9c5d880e70286372c37386f10de61c5434083d50136129458e8f211d7d050e7b784db16f503267bf83f301923e0402e805b0382071c246819f12b903267bf8f6d00b62afc7bf817b07e62ef204dc05b157e3dbc5bd803b02f602661148ee680bb3dbc5bd805b157e00ec7bf83e707e60fec5d88bbd15d610d40bd8ba11f0a2c745e4822d1dce39fc18a405b9ede2dec7bf8143025a122c24783fb15d6016c1a184310bb22d2c09a8a9b013201a402e4099891e016c1a18f6f16f6124419d805d868a2e4202dcf6f16f63dfc1fd8aeb007e0fcc5de830f0dce1c5437983e71762039c02d805d1742017e21a839b07aa12941b8405d9ede2dec7bf83fb15d600fc1f98bbd061e016c374870b0dce1c54378814300ba04541f38bb101ce0bec53c84811f0a2c7404c805f09420c8c19083d5001a10e404b86a703b2075c1e3405f81323dbc5bd848d1792134c7c28b1d0a523dfc1f38bb100ba0fec575803f07e62ef4187805b08121bb439486e70286045407382fb0afe29e424584810922017c39e856b01360c9422b8a3d03a205d406486a6864b12042468491092a1d0c3b685c1064a0edc50a842914810c965328429144d026e2468491073e0c9204ccf6f16f612345e484d31f0a2c742948f7f07ce2ec402e83fb15d600fc1f98bbd061e016c20486e90e161bb439486e70e2a039c17d8a790902124404c805f0e7a15ac04d84951d4e18c4192c557147d026e2458481091a115452f86030aae18c204cc409094213bc19083d5086e18c424a855f0789016e37886e70286017408a8f7f07e62ef41f38bb11722026421a805f1742167c02d8721081902665c886ed0e521b9c38a86f30de2050c02e81151ede2dec7bf83fb15d600fc1f98bbd07ce2ec407382fb14f212041ea84a50ad615a420687210e3e016c5d0837106ee03241ce809b0e8e1a9c24a81d108ad016e248848f1c622c1c0a1805d022a3dbc5bd8f7f07f62bac01f83e71762039c17d8a7909023e147ba8b1d06c2016c54d813300ae1a9c04c800c80bf01747bf83f3177a0f9c5d88f6f16f60bec21a83cd17423e1458e8bc90a52134c39e405d9ede2dec7bf83fb15d600fc1f98bbd07ce2ec407382fb0afe050c53c848f090212342488f7917423e140528b1d17920e0c18a84b3095612ec52886e70de210e421b86630e2a0f4c25085690ada2cd4344805d172238c46fd8f75160e006c034842900b62a6c09a8133025e1a9c3bb85950496171470b810313050176245848f09020cac192805f00ba0e7c50f84291442296452b855f0b823dee3b78744944307643538ea6943f122c2478a1f076e2882344cf6f0d113de67b78b7b1efe0fec575803f07e62ef41f38bb101ce122c247848d092210d41e88a4f147219a437683b1061d3dbe1fb8f7e9d7f3e145d04ea7873e12543184bcd80c213c41944b619d7e298a3bcc1d90ca2125c71485c684371c74351414384362e845e485270ef22dec7b88bbd1d4e2ec421a8f6f16c22f342b283d5001600141bb814306293dbe29387170cd21c0c376837700060c525b0cf6d0ef22dec7b88bbd1d4e2ec410d8ba1086a2f242938f6f007e039c18a86e70de21bcc38a868b06ee03a41ea8107013a2cd42b1817d163a2d8415682470526097c5a54ea7891e12341848df7166a0fa412b8aea92c701a46fd477987ee2f341f28bb10aca086c5d083f107f21de45de8aeb0e0a10d40738ea68ef30f945d883f7179a086c5d08bc91ede18fc31c848b091a0fc42158bbd0c3610d430286c114560ec453146c18a4e10d41b8467b891e1244034835d0675117606d839b11e5086e10d8bb108ba0fa4575460b845a1de222ec48f091a0c1c10d8bb11bee095c59a421b9f0a2c74246849104362afc0528bc9070e0e0c2948b7b095612ec269845d15d600fc6e586eb0eae097c1158269169615145e685d90bfe165222ec21b157e0e1c5bd8f6f028e2a6c1a9848b092210ac473421b9ede1174575821b16c22f24119863f0c72042c7bd8401177a1884305817f12c5086e22e8aeb17923e1458e8f7d0cf61b0410d82a11ef13e1624684911f0702b429c83829efb00e422e8aeb179208cc77d8f7d01b62a6a7bec1471edd3de61778b4b04c2) (q (ReplayFast.packedGroup 6 0x3d3a191c0f9040b1c6c3b640998a0e050c04c8055068e133401f831300be097c77b8b4d040a2a7a10dc73d0a422882099c25704ca2caa04cc055068e133428383fb019200fc18986e90cca3c5a02fc50700be032402e8aa900920fec586825904ce098457b8afb15f203bc191405f961204cc581805504362bf41a38041099a0c4c373805f160a0fcc586856501322c0417e80530a4e1cf206cc2ad05cd026602a82fd00a63e1457a8a191611017e10d813301fe112c202805504362bf41a38041099a0c4c37387150de604cc58180d90132017c580409982662c0c10d8afd008201541a384cd06261b9c37987150de21a0404c86eb0eae1ba4332805314422c2429084ab0976157429f850b064317fc2db859481330364554817b06422c047c2809915e90c8621a8f5d1e41086e0998b0307ee0fc458280ff00aa07040e3834b04362c041c38aa9033e05ec2458491062e25bc4b9421b891a12441cd84351d9a2852099c48f091a0c246fb8af707ce096c58640d9891e123407380e516063d9457b40c58042004c060409780623bfa02ac50701b2032402a83e914cd015628380d9019204cc19280c515fe09641338055012e12d450f40c5891e12447188133064a1594180850701b201741fe84cf00a62c2410d873d0e92031210dc5210a4e2884580413381b22942062c0c5147e133c0298f39161103660628a3f04d2099412f8257064a1aac04b85751eee299c18080d903fe2c2409986b70dde1dac1fb8afc82672bfc0628a3f0066133c7a88f2304560ff457a80a3055a089412584b3003637ea06cc48f09222a02062c4091481020e0ca8e8280ab096413080970d5609cc6d140538a0e139427684eb00a628fc4b180550192020c35582610d11020e4b18a9a80ab13b42758053147e2bfc12f82050d55014e27584ed09ca141c55f8083064a014c02e80c907fa0524024825904ce025c077810f032a1dfc5ab405389d613b40418325156a0e741aa803514ea13a424d84a10902096c18986e70de21c543458679012e3ddc533805301ce0f4c08383d502ae0152029c4ed09d6020c192825b012e3ddc5338ab5073a0d5401a849b06261b9c38a84a102020f5409984eb09da2ad41ce8083064a04040298a75025e120427484a106aa00d424d83130dce1c5412d80971eee299c1e9840d0e421a9c38e86e90cca139c21d87450b7a13bc2ad8512812f123c2488a7280a70d5401a849b06261b9c25180530cc20314786408389d613b455a839d06aa00d453a84e909361284251848f090212441fd845d07e60f9c189832114ce1b9c073871507a60f5421a843901b23e140418133025e103439086a700a6198404b8776810713b427583e714ce0fcc19084a107f611740738ab5073a0d5401a849b06261b9c38a83d508720f4c37886790d1629d42748481020e0156041808103a60154029821b08192afe27584ed0a0e1aac1308325028613ac276825f0d552ad62838a7709d613b413483f7064929de1fc80c894eb123c2488a771c6229d254dc20515fd2a065ab8e3115f529fe3758a798eae14fa539cb311c622bda533c48f09222c0c7188b8894a3141c0a14a4184022bfa51fc48f09222a347188a80943f0324077805d07fa0984355877f03fe2bfa3bfc049091e1244718833915f60654215810e8d57123c2488b3f1c622be21fec48f09222ad2191c1951b5105de24784911d81050e1fd80c995de016c267805d154e0ff40648af302862b747c2838715960e2456a822b15ce0d44020877e828703245798a1f07fa016c267845d05fe1d043ab814302ee2b541f88ae70c0a0c8a0a1c0c900b6133c1fe845d15e6287c17f87410eae157429f86ab0c0a2b541f88ae68193016c06481429443123424880a507050ff6293852915ba3e1456540c982ee03220a1c14300ba2a9c02d848d0922288456a83fd15ce0e1c56e84350aba28fc513839b06b22b62510c4cf08ba010418986e90cca3cda355c6ab0dde0c3250fc48f091a15942b38ae11eca2b3250cc4c91de9260e5d28435176917162e2899492bb39ec7084777962a38c457a45898c0a1622344c3fb0649167e1418e988ad70fd41cb405d80ba016c2cf856b15dd13be247849109da13ac277456b8922133c7c2856b0d1200e424581ef0d6e1bbc1898b7f062e239a34ac021021d1a261a18f75172a0d1c1fc8b7e8b73015c3bd417782ee0d1c56c459f80ba16e42cf45c594ce113c53645b980b614a47c2856b099e3d1401c84cf0b89167e02e8f8515963e1401c856b1642016c1fa8b190b3e133c2ae85b9093a17163ad86b91e4516e6245848d08a2114c52f459f8072133c24684910b3e1adc359867f0eae02e404883830a423d122cfc039099e3c8a2b5c23304522c822b4c0ef021d155e1cd8bcc8a5b39ec189452b86aa1d2a277cb951c622c22059c3551e1500061a5800080bb01741fa805d00b62b7405983f115aa133401d834706261b9c331839b1e822f3453f8201159110de18b8a188647157429f40b3816601720bbc48f09220d0c1aa833b00d229fa08bc6990e62125a059c05b0922123c56c8e311592102453f83f115aa02cc1f98af28167132c02b802f06aa0c4c37886791e31017602d848f0902124402e832315ce2b745398af305fe0254265817715aa00ec6e586e70de21ba435d86f30cf2) (ReplayFast.packedGroup 6 0x191a77ac5f31de93cfe2d285a30989171e2cc85c68ba33d242e88f3e9f4713fc3234fa1823e054263eccbd045631f27cfc20d041605427cec30706060e327cdc06d074d3c2e25c8f0a9f330ce4036c33f00da0eaa5d8c1d305ba02c45d84f9788fa188a7cac05f00b53e4e52f8a6d08a226327b7cf6f1aae0d146ae4a9b81e62a6a6fdc28d1bf529ce26a8a729d4f17cc7534d8b8b66362a725c2e31c951bee18286fa9f2328b4513844f12e93e3e32884969ed33e347b44c35846608ac61a4f8d84623e327bdcf7b18c93e36119822b186535ee1a283511af527ae089811513d53e2e1158d069f1308bc61d4f87989e08a46844f7d84663df27c0c41d06713bce04e8ef299af133c26a84db1b1d2fce673822b19ad1c8602b872097e332ec1a98be4977b2ef45f8835117e52ef61ab8bbc9eff3dfc6058351180d3dfe1ab83531ae93df61158bd09ef708a46924f5f9ebe2f626f6c3a11bd93de668c82271aed3dd601e8be099df36345e68cee97db08ac5f64f71845634027b7c3510696354a77fc28d1dfd3db61198c549ed3315c1148d128a9f084c2a74e6989b63b625dec3531a2d23ce1148bbc8dc314242b043db87b610c236ac63d02ce36ec16346119cd21842318c2e90b360a2c11d86310daa1b840d6c8f3035a0aa27b3c06103ed1a4e08a869301f12e861478ba09e470b6c3c34e35992a095c69446458c8a3c8c71a81fc9ec703bc77343358086023a03ac33500e93d8619880748347068c1fa819c9c63114c7184dbb8c8a03cc6dd418785d2061a7aec57504913c8e0378f229d770a3c75d4f5989be13ca121c76b04853c8e31e86450c6e3c8a7a5c0a1013e07327a3c04b01813d1607b82af04893ce6036833c9e6f14cc1104f2b81560732791c50103f93c8623284409cef040c0e886490b0a3bfa0c3c483030e1a223c3c5e508a2055c3c34a818b0a194473b4781889e055c3c0411788a6045c5404f1b8a66087a782c599022a3c142e34f1986ce0e32753c4691d4d2c36089859b16193c5e1df88be9e17007419e4555896a12ec2aa478783061e1c7094eff8226166c70c4ef78b2a365a55ac2c1156a0b0a5d0c64d0206114c5d04ebb8c92075475d4ef587ba0de42204ee78092043a765c1e703d609fa75fc5330c493aee16d8eba9743074424b87330e621a4434c8ba1026d3aee22985851cef39dc24b44f389e6147a6efc0331bbe2902277c55309dd3a9e1ee8a189d0b07ac184857b098939fe3e287c70989202e404880b0989200e4008803098939ee06981cc917f22fc1d888bc9cef1ccc398876f0ece170c3148e129cd31e1c0c14e578db21a92153c5e7054d0cae03b832a9c6339dc76b4e199e0a170a708c4851c21385e010801b01a504a6094828488e707942394e1185d63d9a701c3c31c05382e14a85de9c070edc45f4dd98c6e190414e85de8273376409c4dfb822623ca6ebc2d11bad168608181d10b4204da6fbce3106d937d60208dca95fb016457e8f149bbb166c14685c69b833a1409b4dbb81ee0732349c693027136de1ec84309b5300cc520834f00b2377a6ccc1390d26170a6c5c129050530561de88c29827006c0474c11847622ea0fac4f103e92f261e083b3117d2c5607b8b14977b00e46e08efa800700e46e080029763055c7458e4e974b00f40f74ba1835a060a5cac5df0861236646c828f0516224246cc8d9051222824fbc9f7051e0a2c49949f793ee0a244ab4b0381422c0a5c8c19b07192e16023808e96f70b7c7524b5788d6186a5a5c16f058d29d62cd8db714e92cd61e58ecc9663161407c4b2182de05941734b1d80e2104c19f4b15855e092a586c6910da61dbc479813704b6170a339c67300fd2c2632485850b851e4e2cd81130f25032e00780ca960f0ab4274445d9e561172581c18d018102ee02480ba95eb004457a4b018566089257fc0eb021d2bf670c807e95f716146b841878bd236ea05dc195021e008406040b783a2061a001c0bb000602da1b1c36300d23d624d7c3b9135d2be66fa874a95ef3dec2e34af58032023a575c06906792b261a88310957f3d841894ab581560882390c0330e41090e2608242873b00e41ce458989a21622555c4c91e712aa60178f4a953701bc6cc46138c96184a540c1d51d9529d60eb8e68870317ec1c0468983aa1a220c2c44f030929ce01c8f2288bb133422e4a6789923c5a528c4c91e8d291623d8e568ed704943b546a78b661a9a520c0331ea128fe08f8f6288c707842314a1f88da380a295c4cd0a5528561be80cf075123ce2cd827091cf23cc51288e9077228523bfc77f11cd28660b2844491e723cc1df83b5147923ce48083b111e525be25b84af0a3d23d60e181bd033d1dfe3bf88f5076a0f0452248f58efe23d41d9890692c714c41c1477f877e0ef41d888f68eef01b40e6476b83f20a0a393c76b0eee1c9c1a58c128eef1ddc3b5c3530ed51dde3938c108ed70d5c1a68d8a8e4f0d441a28c148e43377403e471b8aee092a353c3e71d751a2622784968b7b1c9c38b450b93ba031c484426b847609aa277c5510989126623083790d1e12640dd81bf088e18f41d544e981460892273c6370c7a186a251c1df05f106160ab81d5030911761a38e38887715d42ca4099832a389202fc507028602641fb805f04be07fc59e43fd9f0a08ac555439d8466)))) (q (q (ReplayFast.packedGroup 6 0xc9c1eb8471149d0f5e2448487090611841bc8a3a878f0d0c1ac836106be2a645bc8baf006a135c574432787ae03b4244848709060e141c48b791562131c1a1835f06d62dac54480db00b20f1c37b8326898f119424284830832116652f8a25078224021f0c4f30a3e13dc1d643d787c60fd404884d707120f5c38b86690dda36fc6e5803b15490f5e048826915bd0c56244848509060c521e7c35315310dce27a85ab09890c5620c8a3c81db0f3c1b98091062a03b41348ac4879f0fc41b9c3cf062a02441b983e50c0e2eaa1b9c3150aba0244244848307ae0d5c1b943d78122132c18a855d0c0a16f422c83d70e521cac3ac87690a7e12946cd860906b2011c034808f07ca053c5a143cf88b2024418a80ed0aba132c5ba85bd0c0a2dc42e88b6f079e0d5c1f08a88879f02441e7831488b3024418a80ed0aba122424184c70df22dac22c86f707891be626383150aba0244244848307ca26c438483c4898f131c048831501da0d2c5b58b8b0b7a1c2a263c091062a03b4263834b0df1131e048831501da131c37cc3f116d5131e18a809101da116437c866907c60fc426340ed89960d4407643158122284c2658b7d06a20c3437386630e2a287438b8b931766103c18a83e3036128761a5845887c301a41b08485090e120c207870f1d8212d41bc8a4f07c2109c009808e942702441fc826915d926c6331871508b21c5c5c346f78e1a1bda389c21313611c3e1b08eec8ba3149c2e88dad0a7d1c2e1f28b868c130f9454846078b7a09a41fc8ae48b030e8c79c402d863200b222bc36101e301140a3808e805b115c078809116fa00b42c0875307122dbc293860716a60bbc1308b3a8c0f08c430345818de617441c48b6e805b03c45be845701222ac42718ad7005a12b42c080db151200b42388485090611941b58a248b0300e4119848909060f1c38986811df6099c589825916a62cb40778f42898f1c5c5b84457812203c45ba8b7d0b7a2bc45b843eb832a05247b143cf8912120c2ae8373878a1c3c39483d681db03b41b941b1871a0de40d843738912120c2ae83c4862b12142438483143a108c52741b18912121c2418a13084628ea078c0f10a0e138a078c091005a2c1c1e781b101e22a74020831515220fac1348a7c81e3112c374870b0dce1bcc244848301e20f1c06d86e70de61744263803515d23b64115826906e62adc1f58aa486e70dcc1c48ada86e70dcc05280a3162d11562c0873c86e7065c74140f18956122424280f101b62b045698373013a189458f43cf898e1d2c54e8041062106c6376872903622a741eb8a948363131c37687290c5e12140d881ab0c4e120c13483cf177e03c4591845508ae036c30481811d8a15821e7c6ed0e521b9c37985d107ae0f3c5728b9b01b6099c55d8b5d014a020a21fc43f173e1d2c37386f30ba22f1a583c20d09c52ba61898dc90e2d2b4e5df8ac107122e8a1e7c48909060f1c076cfa7061900b626384a9090a121c1a180ed15a60d4c1a8834515322e3c0348eeb081e2ebc2b283cf0cd21bb40168147029e2ba41318b48805b023c0168dca95a703b41a184a916f20d2c1ab8b6b151201a4775841f011e011456b4ac587ea2b4a38bc565090a121c1e740ed958a03b45b5834d041a2a222dec485090e15941eb85bd079d0f5e2428483169d03b65628ad7158a2e045b88b7d068612ac26380ed151200cc1eb8ab10e2e1abc13381ef16a608ac12c8b13160e2cb238bc565090a121c5cb43d780661594242848701b608cc53986af0d6e1c5433f83d7001602d2076c56516fa12c425784850902121c1b18069008a2e9c5588b670056038c07683d70e2e1c0c2e88b6f07462c2a5b3c06906c612040678b66976f02940154ba78aca12142438a730d5e2e5e38a83ce97032b145784b6781422c2e09d833495e30fa456bc26915a52b161a18353068a2bc42428483158a010418a8a9107d229f46df86ed0e520f8c5a78a94862b12142438314958b12142438b0b00822b5c5c383158aca2b1418a4ad784d20fa456b4b4f8c0a1152585cb0b008212a4775840f00d20c5437886b9169e29cc55b4b4f8086107c0474b0b898e12142438565079e19a43768df495e3131c2548485090e2e4c54e8eeb0082103c5d985651b962b166e483ce9543027c05283aa8ba31224242852706e1116624484871ddd02460488af104be2d3c13282ef16cd0f4611985d081232e04244848709b62f2c5508fb701222e5c02c83270cc61b9c3a540f18912120c5e1409197962a8422c8b0b00e60c140f38fb7091212142418edf0dce1ba437987150e160f1c06d8ac5009203c40158091014a0dcc5d340f1890a121c07180f107a22eda5e5cde306a208345e54de3808a3b7c3738663028e3ea4243808f04022c2c6f18361172d3ea6244848700a201a41938b9697873b7c7d383c6964712242418fa888b3015c7db84db1f72036c5628ed91f6e136c01a848509060c4c37886ed0cf21ca4040812d01762d9c16b822705b22c8c22c8e25032e2f0a7dcc4db1e523ede1a98b8187f22e027dac52706ed3a8e017807e816713b402b86e701661aec7514fb39e36088c1d54fb18b52191a7d6c0731f593ebe2d385de9b2b36540fe4fad8a060cf2750c2b51d413eae2bb82469f533b7c7d383c49b4b36943074fa78e1a1baa7d2c5710ade) (ReplayFast.packedGroup 6 0x1432072c5290a8900061b1805b07d6081c5bb8001171a19ec54b8a410d661d5c0728387173a29445e0400186c6016c072820716ee0e1c5ce83eb178200047a74363840e2ddc2458491086e2e341b18a9706d21dfa21bc48f09220d6c0da436381ca081c5bb8387173a0e6c1a68491086e03941038b77070e2e741cd834d091612441b18317142d0d8e1a6836307d60f0c2dc848886c713545e0420786c6136c1f58ed882eb0eec4d640e5957a03945ce8bc114e61acc3ab8f85163214a426a8175152e0fac2a0855d041a016a072c46116ee039426c83f71789039655e809502ea2a5c2308b7700720fac0f7820701ca09a45e2420787f22b9a072c6b70cf62e3417e843f01ca19ac03082071f29118655e803907d6136c3364175957a05d45e284d908c22e747c28b190acf036c479446182ea2f1426c8abd012a00e41f581ef0d6e19fc6e9417588c2123c248805700b205d2230cabd0ae62e747c28b19012611845bb83ed175a0c042b34573957a0bfc04a846116ee159e2b380e5087d159e01c83eb0cce19f46e9446180720fac26d8461098f1d2c37886811ba512261018b0487d70fac5e04207840e2c121f5c3eb04562c64240cf85071911861a1848f09220d541a4805b036a2e321b1c49106a20d141a9805b171a0d8c54b443f88062b9a1f5c3f7178a10fc58c822704522d7c55e826904b209845738b3307d62d1a21fcbc504d22f1421f846100b609841058b4688c32b9c7c28b9d05fe118426c850700a6017455e80a3032a2f04293873d1d4a1d245558a96887f2f141338b5e81cb039c072843e88c3159c2b2843f96663ddc5d64417912208ec44943dd8aca0f520d6c28b0476166c2f381ad0eda2c220d6c6cf0dae06b21e7c45303aa370a19cc2e11c3d0c562c8858b098903b60ea8de4805b121c242848901da00b418a8a38805b00b4199c4610ec906d627b8338805b03b42448483090e28ec20d802c82db05b41ee41ab80862eda016c4170666121c241848901da28ec016857f0c5a06ac0da8627142e3eb42b9841f083a250c52384c7079e01dc6cc8287051a362c4f44417890603b424484871476107c24180ed0912120450b8487147600b42bf862d035606d431389430b06291c1fb86a7087e105c4f44583890603b42448487083a28ea240c48301da1224240457387ee00b2270c3d908850cce07683330912120c240c487083628ea207ce8b0c1d0cce01684dd09c212a407684890906285c2078aeb079d0cb64c683c1116103b619680ed005a0fcc347432d81da197c2418485065a0ccc2438a4f083e0a3c4a54333890a121c2418333149e174419980ed090a120c240865914c512062408333090a120c52f853d1369120619684810ee61d8c199862f090a189c24186e114bd1206016857f0c5a189c2e143338cbe03b2196c0ed065a12142438483149e196c529432d883203b401684850906174c5304327864e0eb2076c573005a16ac2d783330b7a160c241848501da219c31384810c5a0e847d2832d144a21a42bf81ab036a0fdc20f841d129629841bd84c509ba0f3c03b828f1b3116be24284830b0603b42d5802d0afe18b40d581b50c4e1a9c4f685af0b16106c20f8a61144a252c14583f7087e36622d7c5830b5603b424284830be616f44338869005a13bc1d681c906f613142d78ec68be700b4242848309c2137420785d08b7b00b41fb838c8b5716ac2c184870906121452780ed805a0de41f380ec8b57160c2438483090a119452745838eca15ce1f9802c88cf15c42b98a1888b305bc2fd82c288930a7c0f182f8887f0d4c1a68b6a879f10fc1e78b78887f0d441ab8a88882f0a346cc440f8b7a0d441a58b6a87bb05a401543d7851a29d21bfc3a707521904193c1c9082d06c61d383a90c7a3a02076c441088618f4746409182de3942016c657064e12242438483012203b40168a3b14920f642338f52805b03b40488657090e120c0168a5b1d5610fa016c41f083a00b41938657083603b404884831b6e06c41d583a7038a0c14221837f08ce21ea0d8c0ed0cae36dc193863d1e4103b632b8485090e120c22c8a4e8123195c0488485090603b40d8841d0b0a29821e3cddd1b6a37ea0d8c65701da02442448483036210742c28a4683630c9c07681b107560e9c0e2840f08ca110a0d8c32701da18f41ec8f2081db195c19380ed005a02442448485090e120c4318a4f1476218421f842914b2160c0d8863d09de0f741e38449038a0ea20d8c4870906195c21f8343091228ec2428a4f064e0e9c1ac83d7036110fe24384830cae0c9c2448a3b13b6121452780ed005a10fc1d583a7019e034419f84b309ee11946f98a03044a1c4c58d443f890e120c43084891476121452788630c7a13bc1ee8f2087af0d0c076809106be0d841e38b79087e2a621bfc3a70756103c19981c508920dce2f985f709890c9e1eb837906e60c9c243848909061d9451d437388320dcc1eb83790912120c20e8a4686e70f5c19380ed06e62eec07683d90b562eba1b9c41b005a0c1c1eb837f090612241bc841910b60dcc2db83270122161452483d91b66070c20b84c789ee147a1ebc32707ae106426345d1883628922decb8f068a2de22d5c0ed012216f45e344c7890a120c19383d708b3106c22c43d7890a121c2418765149d0c9e24284870906)) (q (ReplayFast.packedGroup 6 0x3002183c34906aa35720e7cbed180500a65fe834517fd00960e780250fa200a41e08798839f10b405b4029804a0c243e680b70fae10bc4284025861200943d783070f6a2142012c025050e02dc2348203142613040e7802888d30c14181801f002e04b423444af9efa3d7a014c0290495009614381cf0512007c01284bd044a005c096808f105a1fb43d38813095e1f8406087f7042602c45e844af8eda20fc3fb883b042614f45fa4309885202da183c425016d073e184830701220a8414380b70cba20bc425866f1c0a0be43b081cf0f3a12dc25785bd0f861eac3dc88670e621e843de876705ba3aba2dece05018e207c1e18822896f02dc32e82f9037a212c0128303002e0c1c2d487e70406177c06083f3072912be143882f016e1974425866f06120c1c0488e050ec21e7426084af097a12dc3b187d302261e043dc85bd10051e06184830701220a843f587ff10ea1e0432988848fff26c41e1886c8fd71f0c4d887aa8fa71f4c41b47e78b520a0a3e9c0b7107e20d44d8841d022a20c23dac3bf0fad1e763ce8e050f6919be14380b70cba212c33780b70f3a10943dac7eb0fcd19be184830701220c14143882f016e197442588591e6a217c00b8025025a00a408782c903a2040c06087b502ae1f4c4328829101e1f0c17680c701620606337869703011ed601284bd04421ed43ff80b10fcb306c1158c248fa7074405b815708a23a7c34b86990e62219c3e984250fc91f4e05b84250fa5219e326849690b30b2442c828903a21d8c05b883f106a204c228841d090a055c4188e9f022a1a5c33780c70f4d216614487e090970b7c251482f816e197401284bd0be20b8417c81bb04420b12403c1e30cb20b8417c47f1806a22423d5c30706121ed404887aa87af193c1eb47ed905e01ec3d347db85361db23ebc7af078621523e9c7e7143a1ee40ab881f0cdd11c623c8404816f219c05b4469811e1c9a05bc471101e12bc238888914761f5c14784c10b2a00a401284bd06060c2411087d3052220fc1248469080a112c3ed80b70fda040c3f8847510fa19447c78b0d0e651fb663b8259190902de01284bd044220a4432821310961fec3f88869020608a405b4469804a12f41108829002e00a4087846910ea0fd43f6821310961fee16f89e88fdb0c1c18487fb100e10d43f648079a3e096467b47fb9a3a096467a47ed99f2096469147db83b2074443e84750fe11f4e23887db0fa621f23edc025097a088400b8471111228ec3eb828f003e22143e1842310b225bc047850900f62fb46b647d3910a0f0c3e147c785de32d2238c7fb147613042578595005212f418184b7002e0c24529810f080a11c43e3880b0fb63aec0e8810310061e1c22f87fe88e3294c01280170ff612f41108471018218461778f6888e30c0c26084af0b2a0c2400b8a3b0052294c087840508961fec1838a7505ce024423886110fa616146b8825f19a9184626084af0b2a1fb430844718606130425785950612005c51d8029021e101429e8471100d1fb61478afa8c23291c3f688711102074408185e502ae14f43084a7d8b0a16ba53ace05098212bc2ca8017147600a4529810f0ff6201c29e86f894a711ec7ce47fb804a12f411082c9098200a416d82d9059e1f6c3fd81631d6a0afc31982490522128a51dca3b060e009400b830301820e42527c1fd041d28ee26084af0b2a042c18183091475291e32586491101217e243848510bd0f5e28483d6903f031c40f4a3d85aa38ba3f5c3c30fd528ee23d840490cb0c1418481150226219251cc3c30f5d2876176881e942f071c32340e98082136c79780e8942716a413f49e982c60afa4e6c24904da07da4d8c64d0f0126be01984d51df1045e3268116816702cc295495d832a03024a2c4010729224657c808090f70a2443cc4f11ecd219641f8f3510c91d8e17582ed102506de16981b68ec31d843b187f090d30b6c16b880e900f2214403887911021f443f582dd1741219e18183070e2711e41c6446988d21c4a431c6090c0d218608982eb1c923a7a2dec87910fa21a432585bc8fcb0c141848113022a20dc79a88628ee714f476b476d83be0b9470e476390fa113c43a47618ec2114422988688ec31f9c22687e48eb3070c0de81a08e2f1c5c6c0822b1a1d1c5e11382311a411c4e0b28e928e1732ac657843519591c266ad825f197d1be665982691b111bde13386068dc30a4c71544ff89fe169c775468f9e9639ea33ec8c5135e26f233dc4ab1e0111ae2358db28cdb0a244e6461d8cb2187201dc03b062519ae0ca8ee68ccf13342768abe8cb70ee44a24139822a04e476a45b38ec21582094c5b3025118be1aa895d0a5518b60f18fa08b5f35c42d78c508a07140c0ff86ff03f918a605685390441189e25a84ad0a3d183e3318f408c13096413382691911181e303825704ca34ea303ccb504aa324a2fbc1131e1237ea224c65d089117ce32c82e51d590f7e10e80cf1f6509362bb824c854b0554152416982d20f7c22145d1855e0932154c629055116f629e8bb08b7317c470045af845a342a0d6c2cf035916ae10e80a71e55160e23a87648ae708241008d8a8a8b35d41a58d728913145428c84c488c3089c61d443f89b6133c6ab4437896612ac28f43eb8b520a021b4cc351a3208a462f436389aa3c7c539420789da) (q (ReplayFast.packedGroup 6 0x7a42a58cf28c13084c3ec4607804e0054213810e8ba7181c0f581e9057e38b40948023002a1e7c3d480c10ba5181e237812905da130c0f584b1004612fc25c8015018e074c1668e050c0e055406086090b8e0a7414d87f5101639fc11d8b290bed18262e981288c0f11bc70282cd03d607a415f8e2d004e008c00a80c10ff202c4620829b021e095c61045d38426174a166c1eb03d20afc71682cc88df1824303822700460054060846e8c0f181c304c79f10020f0c402460783d2008c00a80c11f1a11bc0f48f888ba707ac0f482d119e630cc05885c704761e922a5c25718f511be0f48f68859f20ac423829983d6079c14c8a128583192c23742bf825207ac0f485c705820afc41c82cf0ff620ac3fa853d05a6084c68942cf85820afc2e387df004607a400a80c10fea0b747b442bf8a96130c0f580270962008c0f480151b2e165432e844909460be408781bb057e03041678f691c6a0a243e2454b85360a7425884c30b2a07ac01381e9002a152c37b810f0ff60b3a2a5c2c105360a7425884c30b2a152c0f581e90ba61fec30381ad0b0a1fe429e8d888c0f04a40f581e9108e08ec67982131011174e0f58027002a043c30486068a971eec09480c703d607a43e7887f03ae06b442280250ff60afc43587e902a6121422882db10c10b062e387c1107a152c14d82c11105152e2a584c303d612c477b45c783d6079c14885b384fe09f431a81bd05f10b063ea81d70a96221c09480c7058221242d9880c8583193c094854d05da07ac0f4802505820afc43985e102a612143c945b38faa152c4438129042637fc36486d3047637ea2a5c1eb004e079c0f48015053a197422484a305f2284c3ea87ef021e06ec41e8103057e0a241678c9488df16cc72743cf83c63872166c2cd0ff20b5c3f142cd85960b343ec42cf879e0b3c16c87f8879f2034165884884df09bc3db429f87860eec42d42958f3e0f0c400426f876e1ec2135c39307e20e420c1c5e902ba075c327879282531fcc14a812910220a7c3e4826f104a0a342378183079e205411d81ad1bf6209c36882e50d9a1f74081826a852b04a4408829f0f9209bc412828d08de0f3c40a81eb03d208ec0d68d2919e6209c14a82290cb2206c6208023002a37ac060426f8252204423781eb0046079c00a865d053a1e8c2a584a30fba03040588c2b188e09bc620454b853a04a42e9881082530a4414f87c903d6079c0948819022a11bc1e78815004e07a400a8a1304fe09f441285970c8207242a588270eda1f7408787f302aa040c14785a1045231e22a5c82508de060c1e788150bce1924410854b0b8e1fca2a5c29f0f92121c1e7881505d21e0c3be871d0e863b542a5831d075a205a14fc1eb03ce0a7c37088108b8f192c29e860c853f171c14f84490ba70f3c40a823b10421fcc2e9825f0cde1fcc0f5802303d208ac29e823318ee209c617876d1d0519be0f5802303d2324467d82290106310a2e9c1eb03d233c41158d2e8b8f0f3c40a81eb03d2209414d823b051633c4697822b0fe5060e0c1846f879e205416587f28307060c4138585104a0a740c188270b0a20941e7881503d6079c509881104761fcc410853d04c234ba0c1c1830fba15fc32c82e50eda11bc40d8295879e205414e829b052220943e488110476379c36d8dfa83070a543e48183104a05cc0138015051e040c08782a903d60bbc30442a983d609646434295830620940b983cf102a07ac01181e703d2005414d8e2b10221fcc145823b19e208a40608c3e830709a42e38827079e20540b98027002a109440e81830896113c40d85ef0dca10b43e4810f05de1b0a0c1c425103a07541e7881502aa060c21686970dae1a6c36983cf102a05540b98027002a1f2408786c3050e0a54408811304760aa413845c7879e20542e9866f0f9207442e380ff0fe61b7451e869f0f0a1a8441046dd88a6109440e45c782e60f3c40a86c305de171a361c1eb03ce284c40882890476040c643466f8ba617fc33746a18c961dca337c449079e05cc17345d38b0a20921e7c1eb03d21fec3ee84c309620f3c71682bf0582209c0dd81c5038e18cc17c85c70cde181c2ca85d3053e040c3e4460783d6181a2e9c1eb03d21fec1e78e2d057e06ec0e281c7058218cc17c866f104e171c3ee82db0ba519be00a829b15fd174e26184b1196a0a742ca45c783d6009c00a8585104a0a7c0878608879f07ac0f487fb0fba009440d815705920b844138451079e1f240e88e9f02061e1c3508825084a171c40e43cf879e109c40e43cf85c2209c1e78585085a20921e7c2e1104e07ac0f487fb0fba009440d85e505920f3a2e3c0251036113c0ea873b10cd00960b78024835f084c2a681af0ac116f61728e00846b05742f482ab046a1b0c36e452d85860afc260c5370c4908162e382051da912f62e585d30c8d12de286830d0613127c53f4305899a0184296850d076e1cb46e88312860728c44b98451144902de27684cf0a1d00a601f8e09062500960f581e90bf60b1a00bc0b7084a005c0148025016d005e0148017016e10a451c4029816e109400b83bd07821ee2012c42910a1007e1a78d52802f0c0c014801700f61ef200bc303025a00a4184801f002e023c0124303816e10b43e8402986122152012c025016e0c0c18287270bba00a2234cbff068e) (ReplayFast.packedGroup 6 0x1764218814f04ae0f741618a8b0aea0d3c5b6833b003628fc12443dd899e017c029848f09220d1c6fa83550dce2a3454286bb067615d4028801b13990b3e2838143029104ce0a485d904160b3c17781490896032402d83170c7e18e43108cd70cf604cc1328b54826718fc31c844b0c4207040e381a100a60d0c245848f091a0c3473486f10dd204cc13286b90cca3d945ad8b650a1a29cc29e842b155e244c510810316b210d44c542cf87f60522161c257165d09c628b84c484df3ed400583dc8307123c248835f03690526105814901fe060c0f9c317091612443bf4183889607ca0a4c05b099e09c4161805b099e060c13880c900920bbc5b2814907f22d520a4c6051bea010437886ed04b21ae43948b2b02920fa40f7856916b608ac0b98b1108b63e14137427181920fe41338b83179e37d411886f10d723cca0f9c4051eee07ca0c1c18304e22b1c02e826505870bbc5b4427184d229da0c1c18317062acc134805c8307016c267844b091e12346fa80410de21ae40f78271158e017407f8f6b030509c6134805d04e10aa645b88af089a22c201fc4cd007e372a14fca850a562cba059c05b01663e5214cc2e512150a567b28b4484e3112c1ca83fd158509be21a8b588433395c72c405580ae01520f9c183092a2bca0c1c26904ae2cda0b7c64d090638343c1877d0ede1d0c2ac85c08253319c1148d26812303bc335407982de17ec75c82c30c52069c048402787b20cfa012c64d089a371a00ac015004d008e1348c86802b01e4012826f03060b2409484c303d612c401184bf03ce12e40f48015050e07cc1368a1304fe09f443f863b03860b1c167880b0c0e08644378a1f018107ce03c81830046005413882890fea07cc16782df052907ce13882890fea04b414f8183025207ac0f48213043207cc05d825304c631da138c079053e09c4154842d02520a643e242a98252130c25884bf0972202c14cc21304c207ca138c27100f2202421687c484e30a1c03c802503060bcc14c884b04e10a660118015052b030410c4271908e21143e5842f0a950866130829f03e608a414f81eb049e311203cc02704c2009c143828b051e01e414f81f303d6093c1158d4683e707ac0f4824f19f901e60f581e70fea38ac3e24027804e201432b8294804f0a7c0c181eb004607a400a82ef004e34c42d7825701820654652402783060bbc14f8027030607ac0118015045209641348c3f12ba0aa2013c1eb03d233c412c8d0a804b060c164812905da07ac0f381e90f7615343b980790f7e193c01287b3090a009c3d2827f04fa165c31d81c3058e1ea42f4815d0f3e1e2472c4027804a1ecc3dd80790f7e193c3b981290a9a0a7c0c182c9004607a400a828b0b3638443d4879f05be0b840608a7d0f81009603c87bf0ee60a7c09481eb03ce07a401287a9004e04b471587a5051608ec6988cf119ba161c13482130e420aa40a38bf6804f1dcc03c87bf004a1ea413781eb03ce1e5c0f9828f0f4a009c13f863b143d01e63b982990f4a01e401287a9085a07ce11d812903d607a43cb828919e2084c3cf4079885a10a43cb87730f661ddc14c87a50f2a0a7c0c182c9003a079c00a87ad011e083c2ed884b0f52379c36d8113051204a40f581e703d208ec6988bf719e233741388079042608640f984d903de167435647778ee61ddc21680278f360a7c01380150f2e043c08182a919491dde14c87a5051210b43cb477385de060a14fc773084a10a414f47738306130c25885950c321dcc0c18023002a0a7c18b839705ca030214fc29f10a621dc1df87ba8ee718643b2429f853e1edc1de87ac853f0f041e1884e84df0a7c137885d0772195c43b429f8f7609be137829f0f620ecc21187ac853f0f041dd8423109909be14f826e8ecf01c43bb476388a22ec23b0ccf3045634e239dc65905ca37aa37bc0d100551b9623c86228dc33b3c1c480908a27179422687430e5e219a288c6410c6e177a24dc5130936144236ec4fb1f45122616c8e12802f005c2444315802e0c520d5c01703550dce00b837282db005c0b646d3802e39b2368c0171e7d1b3600b8e5289df005c27746c3802e39e2350c0171bdd047600b811c8237005c08d402b802e00aa262c01709891a6e302849c8c17182c79685888d2f08ac1198c288cdf336c1148c2c8c8b11ec6f845d383aa174a08bc1d5022d140e03985028c5b17bc5ab42438986090a2e8c0f70ba10a4e149862c8c63119477a460981463a822e9c64d1c61171e1458b0c848716b412144fd86863c5a237c28b1ced0f5e27e8644859b03447b042bf89a614fa0c1c3d708de0b3415f812903d607a432c876d1bd6174c2e381831cea20e22e9c5d3059a0afc32c8deb0eda0f5c237812903d607a42e38183042633cc303823b1065181e0ae8e868ba70afc166876d02521eec2a6829d0ba6193c3df45d387ae0b3415f86591bd61ecc2f484850eda11bc14e85c70f7e18c43d243d783d607a415f8e2d108a1ea4166876d05220a7414d882b108e1f2c1eb88410786108c421446f859a07ac0f482bf1c5a196423787a9108a11dc2a5c3c3108511be16682bf0eda19646f582cb030704a417684c3096212fc25c829d05360a443cf88050ffa202c73f87f5018e15342428182859b0b340f581e9057e38b42e987e308de04a4303860903d6))))) (q (q (q (ReplayFast.packedGroup 6 0x96e00084bc84a700047d5424d80022bfa10dc0010d1d07ce000854283e300042d541cd800209320e5c0010e35071e0008f4a838300047d24183800236520bbc0011f6104ee000813a82a300042bb414980021bea0a1c0011d6d03d600080f482670004361410780023682075c0010f1503a6000850081cf00042e440c9800203aa05ac0010c8d02ce00081cc812f00043b3833c8017002c00280b48123127c1ba405f894a12841ba800906510176146887880b71ac43328f1480a7117443c403788f20b9a000c03705de000201fc2331cd100de01f803716d209940298af2806f099c01b405580663c9201bc26900a62b42000c001007e2d441348053159d00360078e8e80030034000803f07ea00da029c00d07ea000201fc00d07e6000201bc25f0675003601b83fb026600dc07f805d001a04b402f803f155a2d4412c826703822c9a01fc00d025a122c01b8097091e10c41a183f90266016c2678053051e143c3a786ef061a02ca01bc0370266060a01bc05f001a04b401b814916a23ddc0f94037801a04b4245848f0266032402d805f006e2cf401f86e90cca0154218834300a6133428686eb0eae072c3218f9503e20a0c73482c304ae2c9c2ba8247055a2d34587853d059d01562db842900be00dc59e813300b6014c1e68a871dc2054201bc00d025a04cc02f86390916123c3218106801b00dc1fb805f012204cc02d80371f2a03a412b8b2701fe133c246848f1eca2d1407382c30c86072c0f882830aea091c1568b0f060200f402a8a87167a37d420486e70de22cfc35d86b900c207d40f78215001903a6048805f0c86072c09980371f2a07c4141805b099e014c064805d08060fbc35f8aad167a2d1459382fb1bea03a42b686e704362d02048c133006e097c0a14037806e097c01b80550266032402e826104ba093c5518ac7166e2da40a38090806f04cc02a805f150e2d4401b8aad02ee03240e381f384b22c9a0e3c05f16a2051c13381c181222ce20bbc05f03e6112c07f8177080a3ddc59340378266016c267805f03e62cf46fa86f10d1600dc02e418384be0322083c31707ee2e5201bc05f091e12340bd8037020e05dc0738295164d05de02f825104b62d420a8c177167d02ce1308b8280ab04cc02a80c900b6017c1fc8151167a0d5429580351da61bc405986aa82a30984099805501920fe41fd805b17060d5429580351da61bc419280b38cf23c0a04bc13300be18e432183fb0bbd0156099805f0c72190c07f8183016601540a883e70bbd015607f818301663ddc02f805504ae2c9a02ac317068603fc0c180b31eee01dc099805b00aa19e43788251053d01560188081012e01520a8c0ff038d02ce0e081cb00ee017c0a8813302922d1405983f716e5060e07f81c1039601dc02f81510796060c0a441c78382072c03b805f02a2122c24784308307017c0998f9503e2083a0a4c13300be112c31c848b091e190c2ef8ecd086104ce106814907f2017c0e3813304a62a7a099c18300be05241fb83f9041a071c18f85650266122c18b848f0382072c0a884310b6e10bc2c487690cfe0ff41d88add1f0a0e1c5658739154d0ff60c185650916052418b848f0382072c1fc805f041a054421885b7151e3e141c38a830c1629ea1d8c05f026a2d047c28387161e1ce4556431f96a20ff45794133838e08340a483f907ee017c09982530c0a2d4409a8af284a72bbc09a8b4c838f05241fb86390c7e112c30d81830382072c1fc805f041a05441f283170916071c24684911226067c1c3831f04a618144c188e6863f05241fc81c10916072c02f820d02a20c5c248894712aa0ec44a041838382072c0a483f900be08340a883e507ee0c5c0c1844b0c7e18e4247849117122b845a28a93026a116c30d894712920c7c4a0445b82920f941fb8bb90c0a2ed2217c14907ee18e431f844b0c360fe418b818300be123c2468491086a290c5158a55063e2cfc5cc826315b10cee1308af284a705241c383f7062e122c2468491175210d447341498292094c1fd8b8300be098459e41498676094c1fd814900be136c0208df50de219e435c8f3304c2093c12e8b3716d210bc551805906923c0c03f812d0122036c563442f8396190c0a38091158e08a459282ad0402167a19dc25307d20fec02f848b091e2d145a8856509ae0cec543836b028e10c42db8df50dda1d742c48b4c867705241a4825307f6017c5a884d70e961bc433c803504b2099c5938b390292094c02f80591e0601fc096809101b62ab2129c05f08960cec2028f77085e2b3c5798253159910be7bb805f085e2d4412d8b26885f3ddc1318251166d0ff609a8aa286770cec56a805f04be2cf21eecf9f08610cee2eb84dd00be112c26d8df50dd61d5c19d825f04ae2c9c21d85ff169a0b3c2408b0e8677175c26e805f08962b3c1278acd087617fc57782cf09022b2a167c22b01c90b0e1618acf04ba2b42161c25f04ca2ce20a4c18300be2cfc12f8ad904c20fec5cc4045808a043a099caa30c0a2a7a02fc1ff00be082c02d405f82920fdc16184cf0292017c02981330916123c2ec8431025a053c167830d1da61ba4332850d0aba2a7a167c48b0266123c0a485d90862053c09682c3059e00f4267805f00a62a2c02b80810cf21d44286855d16fd0b0e16781490266122c24786430922) (ReplayFast.packedGroup 6 0x166408a83230819202e0c8818b020d0d161a883449013004c60948058dee0eb2401cca704d235e22b4c02b0dee15a2400c6f703560ea23ecc18f0fb11ffe1e183b914011f463e88a6e8ffb242c46a81ad11c11fee3c68404857b07140df819c84ef09d413b82bd142e02ca3fcc33100550c061808943077625423a3c54d0e8d1fde1d0836c8ca71724326865314e11bde06786f6839b03dc0e647f5876e22aa3f9c5791d690af605982bd0f790a1608e828482f305e463147ef9b7a286235ec6bd10f11fb63c988b1077625ea3f5c0f704911f7e3ef854085170a2c144828f13391f3e02b84ed0f9d131e04f84c68237046c710413d827a1fa60e38e8288d303bc0e54235842608d2183c66514cd007e00f830708d1006e00d80d301ed06961f981a48d571b0c35541278c520e5203ac12700e9076e0ed88668517246c145892480eb034403a401f9aae007c5fe47e386d20d4c25747e19f1635b23efcdc506251f766b58269193d1f660848189000200aa3ebc2571a550c26189830902951f560e9889c8fa7076c0ea888a8fa3114453046ed9ee23562345c68b04621bb23e7ce1b0a1913162c6859309891f361aa8e68882b30141348bdc836b135420a81ee80db01b40da47cb9cd23522038c071075d1f2620189448f8b14a41b142b585e60ad405a454b89ee152a3dcc55d093519ae052833a8c7f19ac1c845358a6a09fa31cc6390c7e1ee23b1c53d0c961d8a3e1c3171cdd1f0622889008f7f02c40c247bd81ee092a3ddc65d09451ee662382331a9d116676781a708b11ede27783a68f6b095c69947b3845e31923d8cf6d1b090a0e141833e8f4f1e9c3d7c7af12160eec52447af876e0f0c47d44619f1a11823d6c7ad18ba05f461147ad82fe05e465c42839c0e0a0a3c3c1c30f0d196e18083c30cb51eae0c9818d0165048e07b81228f5312a471b4555849615540e547a7921e29b41dc8a4c8f4b389c1c647a39942095c69647a19eba03de07b80f3016514c63cc8ede8a1f14c4287479f862a14421a2c34519811e7605b84cf1e990c0644f8301112d0c9629b853306491e6e0208039007a308a2bec6410c7a15f427747999ba22f323cbc8b90786266a3cac62907211e4e4be88b3077226323c7c4ef07591e2e29a86cc8f131e241328255191d1e2669b825719611e1e0de819c8b83124c2e042cf86a60b3a39ec5790e79172632785c88f0307543c7429f8cb20a7a3bbc08b010e121e00a802a8233121c08c45f785d617da1b1c23306c51dce132826719491da623283968adb07442b6428185023b2c08e45f58bea079c13e43db88620f6c79a46cd9d961b32305c953126a182c4aa476793be27244ee81ad139d174e1c3838908090b5616a85d28e8336ec122473d8562091a1d8c3b109891ca631e862086070a0c2a5416b860605ac4bc844f145505b60b684428e433dfc1138bbc8e3708c41158d108df708ac1188cd88dc31b841ab83531aad1aae3558bf48ddb33fc1158d4e8dc32ff41a88c008dbb010433346db845608cc61c46c3845608c45f746bf87ee0db2230cf69045e1182356c3530d1d1aae1138c0c8d1f136c79445cd8b9a3b3a04ecce71abe3594297809d07363c4c2ab468b9a12089c6a7466d99b6089c675466b87fe0e4a323c537043d190e5e98233180518fe1178c4e8c7308c41198c468c3f08cc6ac45b59f0e08cc1158c30824304842da45a789ea16d2095c5a70255182e0d689308bf3075c45845f58a6a0a022f8c0ab160117a61568247097613a22ecc28913e516b62d6828f0cd916b62d6892e8bab02ac11245cd834e167a2e4c6510c9229b22e2c93312b2255c0d68936838313740e085948b831714229844d130d16c62fa85f9002d0ace15981f08b5f120c57a45ad851624a215ac537056916ae4a881031319167e2fd8b4a8b0f151c05182df043915de27684eb19c515b60818f22856b0ad410f456986fa0eaa2b2c1d91501134614e84d0852b197414a4559862e0db22a5c001067d151607481828a031404651454392820a244f345358b6216b4262450f8a6a02d2280c2571a5d0c962e685d501690ace15980b280e301c419244fd87e20e4a26ccd7b0a89135e53c874c89a31b442ef44c7827a051405944c3814614b410e44bf8142030225ec41d1c7912e60e281bf034112c631d86330bbd129e20d8e9480bf198c379805f0e791286051853904461b841c14495869e2bf2248c4dd0aea389a247cd5104d23252246c4eb0297133455f413f829604fc059448b84d23162241c141029a02ca240c6d301651176077802a881f055c2f2840e87df0c5c1f743b5876a117222dc37308810ed61da845b13410ed627e83b51359117645f88c288b70ee44d34433870a326a217c3f907ca327202ec67100ba24e220acddb0d35102626a84d919a90ff6252852107aa10cc1c143ef884a1dfa1ecc0391e910f36119852706c50ec66f4838286eb0544124433d867a31841148d1a867b08ac1198c36867714d41c142ff8a4e0bfc26885651b9e3732137c4d10a4e0bfc21a85650e82129c381866904dd05ae229844d12e1059e0b5816700550c9620a8e72863f06fc72a430d87b21194767406f80de01ac0594301876e2272167c035098d0b0e0c480b2853f17c4170861e852b16a4705424d81661b4c126400180021d9a141c0010db9)) (q (ReplayFast.packedGroup 6 0xe1c66a8cc90a4e299c1cd805f0e910a161068cd3198a0e7466a4277840231d2060c0c1184e011c3568069002a04f413b848302ce0a1420f873d103d0a161068cd304463354642855d0f8909de6138277008e1ab409e839307463b0466a842104660ed213bc20d19a60e1466a8cc90aba0f32060c0470d5a01a400a813d041a334c1c3838b19aa33240a68141038e030436984270906068413b8c85045629441da875307321bcc779427780d238cc77284b3055a1c3c3e8413d827a0d9c65f413d99aa0d0c104820118ea04f41b08cc4827b329402084db06261b9c35d8e6910f200fc115848f049e09b46138c850bd200ea02ac35718ea13b402b8cd515561d243a787510d7619dc35c81f700aa290414482310f8d04ce127803a824b080c63a41098cfa09dc48940258bca0092048c1c5037e067a03ac6f30cc601641cd8091065101be024806f018a04f4087406f831e062400a80bd021201bc02487d907ea0654733813307f60fe41f4838d00ea0db409284a1050a0cec1c18eb50976026c10585b30c390a1600a8ecf0fde111431d828504161872122c63d1432258a092c18f0312005405e810900de04cc0ca8049059a0cc40928ebf048a146c2be407587f20fd41c6884f031e005405e810900921f640ca8e6707f60fa403a877f100a2124314863d01d63ad409287410afa1464271407587ea213c0c78189002a02f4084806f032a399c099810b086201d43bf484f87ea1d922e0c5c11f25213616586068f83114c3e04849802a06fc0e4809f01a204243f445d58baa253a04ec09d1a11176646c89f70786182c14785d8908f0f0c4e045d594d20a344f7419d89d217540ce445d874e11741d4484597220e423cec1c3056505de0a881768c1b35742ab8d6281b3036424745bb80721e72286cf73091d140e1098502835f00b429e864f0a9a0b4c2f3850d0b7606ba0dbc54d0a7a06da286c5e70c9e3b6c3af877d0ac216fc30645038bce19342268da51c8d131e2818e3c828b1374787413b85de083a01dc03b19be05146a2813b17f20d5c02b84c7188a036c4248dde898f05146a2813b17f2211c0968845192600ec66f84ed06ae02ec69d84cf098e14343a886b9148208c46a34197832e1d92423c1451a8a00ec66f84ed02762fe41ab80550cf21d445558d46908b03fc12f8d3105de218a09dc1451a8a04ec1a8834b1a82350c02386ad028e053c42346ad80d20d74047413b8d5a3114104813a8d5b05146a2803b19be13b426784c70a1a1d4435c8a731a8d131e0a28d450aba351a1a7c0db0d59051601d8cdf041a2fe402b8145069e350426d83531e1a1fc406d812d188a02ec1058d96869f0fe40a2cc9304be082c698413b808634c46cb825f1606324c05d8083013e04ea09ec1450279016e2678a41069e016a01dc4c7188a21241008bf9098e311442282031a8a290435b86ef1b5200ea422c4c7188a0804422403b9a86080c6a284cf0a0638f41a18359007521261198d46898f131c0ff8d96898f212442681950092020c25f84c6909b07fc423c8471a6121260ff8d310176211e12f8c92908b036c5fc403b80763502421cd030456357a420c411060520fe274883e9073186c41c85ed0bd6005a41fc5f1033d20e6258861a903b0a743b64071839201c23c9ceeb103909de146879282ef09dc3f5412b82ee04aa408c8391022257a41ec36f1c890a8e1518dfe90770fcc3b248398846256c45283c112c1204640889608c3f187c624410d9d42043241bcf311aa91ca631b87288f8f1f1c652445985be116210cc2e9018e086241ac03903dd20ce4d488bd0786269a418c06301a503f60e280fc905f104c218482d87ea0fe41cb482b8a6e0882414cd9d1c2a07c2245c48b18411e1e27d8dec85731e1c0f88787028509d613a82b90165060e0c1820e830f15340c344d78992157426b8a66904f136c6fc41e783ce01cc01548259a0a08ac6b443738c7a0dca0c1cfa11c46060a372c4af06d20d5436d42b981560ae478887bc8b1f163c372482387e60e32116c22d0db5208610f84b316390d26257836906920cf2116c34b06a2316c6c6822d1a29183e1b486db095e0cf4307852a903f107c76044b5896a12b428f8a4e903b38f4107479393ea25a422889ec8db71b6c7bd469193761e4a195c6910e3a39041958ed481fb072407e86f68fab07443ea481b845630f240cc22b1a19205e2268a648fa3005401587d1018120560af81a08feb027c06940e981d207f21b9c0b50a0a0dca3f6ccaf04ae34d23e8c6d301f9194e1ac87d08acb0a3c2b2461d9d62123a299c2df1cc5144e249865289e30b8430e445d8a6638ca0f5c1eb08b912de26684b6890b1214289430589e20c123e8c4f71f01134632e84d0881f1144207411985d604623c9c9c1136a11444af4331866215a233ec7d1131e265c226898886630cc440241758cfa380c0ba88c28d2b0fa476741a38f261fb41e187930fea1fb2008c0110d2905860b081a2821b3cdc05a4109821a04240154813818a3b9a3e8c7d108a6113c53447f38c6e0be2122c0ef1b461fcc1224811878622923e9c1d90fa50a5e14b8fa08ee708041018df68c1f183c373448f90221dcc247481184be09741308cb4901f03dc122480d995e09a46c1473d87560ea42a9833e8a8b1cf47a28544881b1bdc27783aa8647) (q (ReplayFast.packedGroup 6 0x28c2a38f370eb212e41d5877f07de078421b817c80fb016c653807f1962002c1c58caf196608345ef803309aa07bc3598757087236ba005c07f196230841f08cb314e61adc33f8cb30e7231ec1198dd50012135401c8db91956036c0058aa90d661d5c35a875d0cee1abc38a805b194e01fc65884df0ef601f41a681d1195213dc713856307e20fdc1f28caf000a32b42c4869b07a6193c1308f0480ff0f34657842117be00cc65984d500b6329c2ae8357065230840258443148208ac63d83870a8e32ac0b98527040e1d243a7874d0de619dc39587570a7e181400283ed195a1c2c360837700123d5403f420788422f7c2218a4119660ca4610822b18f6028c79b805b194e0f341c3804b0a8e12e41d583570aba13545338207195231bc18b8fac888710846598bdf079a32bc2ae84d500b6329c35986b10eae1994555849f0a7e10e630283fc86530ca47308a72879b32cc2ae805b194e0f34659442180b6329c659855d08420f361c2838b19560f3461044219966016c6538caf087230841c38cab0a4e1084002860509ae32a417e814f091d10e6659855d09aa016c6538039046607bc35987570d360ff2210c05b07ee329a1fec3f70009016e02d8bdf04020ff46378cb308420dcc658442180b60f821fec05b17be0d441068cb086e7157436e405b87fa32c41aa8cb3084208ac63d803f1842028c79b805b18de189410e882b03fe123c12d83730cf5016e29586e90cca1b9c1aa84d305f61b74276805b016e14ec22a442187fa1f34658440984563c9a1feccb306a600d418886f10cf21b9c35d8e69007e08ac6108c7b07fa0d7c6548f03080f082c1018c9510f631ba1fec20b091e175c21b862487d320cc60a88c487c308345ef43d587aa08bc1198d8887ab319c1188c5880930134024839687a30a3c59843c985da1d1a015c085011200aa1dac4cd1cf90e762df8f3a844f08c41138c8286bb0d747bc439b862e1dfa1c9c6f707510dce1f982c285d70bac2cd8af682fb050c0ce417982f205f40bd8c5482f305e46bf407597e20d5c03a42bd86a61d2a15cc2bd05710d76118881886b311e416142b59e360ad2038c62903e2191c78d807101690c26350862084e709cc7ae4305838a1e7217ec0470d5901c6320807085870b842dc428583aa1f520c7c18f058509de264830884e3010c40041f789a61f7a0f4c64d090906de1a8830480db13dc036417f8d7a2f320b6c1bf148a1bda09ec2cb1c8d0496726843c8233146c13840dd8c9e192c51b40d584260b4474440b987e21d9204ac64b036d01d65f2835117c1019e2ae89ae80bf24ec44a83c3127901761158d0a80b308ac640405588f612e200ec361103d0016002801d0722017c66a806719a62fa402e822b0462321465a805500b1019e66a8005197e09dc03383110dce198c00e8cc900ea0d7c06a8cc480eb001465f827719aa017401f8c27045632140518f37046232d430481f3041610dc65282fd09d1019e0028041197d01760028cbf04ee39a200eccd5000a32fc13b801c80b7015c01a84d30a560d5427686e70cce3c343f8862f0d76156c0eb8eff1e79016677282fd19490076734822b0c523212002c05b06ca016c1068be9000a0e1c61380db070a333c66a805d00b2331432983a103e60df4204823311e6000c642817f1d4232d2002c05b00ba01646628653073208345f48cc9000a309c01780db00cd001602e8cc900b6137c2ed85cf00b23314329839909ee02e41c58cd5199e0f9420e8ccb1dba01b421a86c10032007427787070e0a158c35c866907aa001466a840903de123c115810d1909016602d820d17d201641a68095199201d41cd8c270716335466783e519961b0438086f501ab155c092409580b608345f48387184e036c66a834d00b2035202ec0b9194a025402d820d17d2137c28f84f309ee13e46628c7500b20d3466a805d070e309c06d80d59d4619d43588a7280bb331466483a70aae0e6c37e805d143502e6105805a812b016c105805b041a0c7c26f8427085a0f843bf406787a2335202dc095184e0e2c66780d51992334c05c8cd50aba016c5f4804706320f94665843501ba0054513816d088201a4033863b0c660dca06ec0d519920254613838b199e332c21a80b900b62fa40238cd30696331403480dd088605b422081c51e1618f46d340dd99a60d2c6628cd50aba016c5f480470d5a240c21383bf14bd035604a8387184d02e602d813d17d1025666a8095199200e466984cf046636e47a8409599aa02541c28cce812b334c2ae805b17d208cc01c804714e60e741b186af0d6e1acc66285290a4a148c35d87150cfe1c443ab806906ba321424e81e9015a180c01580e3094a127c1f28ccb07fa0f4c1ea8399080e11442268439079238f405c80d501ba31d4004811903ed016e02d8cd480eb025401780db00ea19ca02dccd30992016c613802f06ae036c2ae8495198a0d64142432986ae030202dccd300b6157466a405b99a6016c02a8ca519aa08ac1188c85196a0bf4772405b99a6016c1ab89a880b7016c1ac8cc480b7016c66942fd849e0ab401d42cd84663cc202ac1ff00a90a162ae8233135109de1a9835117d2083466940c1899e15746cf836280bf0834669805f197e0d4466a855d0dba09da02fc20d19a6133c0608cc505fa13ac1a58285184e) (ReplayFast.packedGroup 6 0x132c1ce44098c761022219c0a7043910be24a843a801313dc004440d80821412182c1bb0609067641f819c825704ac05a416182c20042204c63510810e3e1738ecf0d210c6e1ba827b0371094600382691add00ee002803b04a2008a049c09311dd06c6154816b07821702013c0150efe0de40d8831b09520c641c784090c7a287c22080cb004d10261bc8da71f360714270431b86f205a4318840d06360e321fec6110b690fa61778c4a87b302bc41e8e0e878b12bc2da813503810e6e0518f4686e7146c119822f1819063e1cd838c827f027c050813e80b7097c12e805a8313010c2598099031e06221b8c8d5077a235a1a7c01507250c062d486cc801f006400784d685ff124c1a1829e809f02fc027402f8a6e00ba167c23b09010aee3138e3a856b0fe41fb8209091d062671280a3031207ac26142ab86f61eda137cec91b0d099e1fc800a84b3002c12f8e3484531ec411887b2844b110c365823683e7100c0054093945e28ca038c65905c201c2036c06d0125064632d83008317062c0c880b283970f0c49041c184b21f941148c82837302d415881ca82ef05dc24741b5994609a46b8415184ca099c00240c194e63984060413384c204ca073cc7f04563332036c3a7083a01b2049c4df1eb238fc28f40678b6207ca01cc15503721b7c15540358d2e19ba017c2bb0449001e01a8c97000e307c0178387193500be01a8c97085e00d464b83fd0072327c21a83cb06de00d464b802f09be15fc1b28ca30c0a019c00a845b0a3e0ad42128b6080cf001c60f8035192e13941374039806a0fc464b402f806a325c01c8ca3006a325c0038c1f070e326c293838b193e328472d855d17ba083c03389af18f208c47728c95055a00bc53384c7193100be1ab84c90aba1d243a68663036a36c41cc8fad1931001e01a8c97000e2f740178039840200e4636402f85fe001e01a8c970126328426f8ca3005e326c26a8233000e159c1a1834d18f2326427b8e27028a147c32985db07420544011402f994600bc7ad40938652328a01ac035059e024c60f830b0382039a01ac093183e0c2c65181c1194208c464a803505ff08345ee42cf97ba0d4c7344093869e2f7417f8c790126136c11482ce85ff0d3c5ee80db06a60bfc650830b0d1e3b7c01a8c6d0de2325427c8681045e095413383d9190e00142488c9a869f039c17fcca305fe0ca45ee42ff8616080464b832118d907066518c9706a21574264850706423b7c63686f10dd61ae43ab840918f208045ee81c10a5d06d6293870d0e061d5c1e28371089a14fa01ccca109da328c2ae83e507ee3274002826f183e00e411981b505fe10cc64f426f87160e1c64f826f19350c861a8837284ef3a142fa40e7841a328201ac0e7192e00d4190827719450c861a98c9684ef325c188803f0de2307c35c852e81cf080c6368c9701ce0d3c60f40e7992e0104651853b045631e40e0855501cd07061a984d3057a1ba43328041194215743128277093612ac25d832081cf328c64b80410a7608ac63c80a31e6e137407383e909ea15bc3d240e78c12039c17981c08aab325c02084d3057a1bc435c853b0a5e08ac30c8c79014618241798f3701ce0702297cc971e6608ac2978c788a773ccc35b86ef06a60c420b1c1df02c514be2478023055a3b92033c52f0456019a20ac207082900261af8144800f036c26a88350ef61adc00480068a4b005415a452385be3ad2222ce71088901ae03587f48a372f641188bd4851b2bd41468e9d00c603aa09bc8c7117204dc461450580663dd2154c2a90f822414227890a89d72bd4021833509af2c0c3928106840f097c10344cd9e36072c010821c8967028c752427584ea1e82252c6fb0cd9127e35386bf0861127617887bc892b0fdc24a8619072d12561708575090a0314125448585ca11f42ba81df0586399c125412180ea09947bf402d805a0482098c02d02610f2601683c885d700b41754219805a0862241c02d1b81120601685f688bb00b476d4459805a1d1222ac02d0d45111601686a4888700b435441b9805a06e221cc02d0e850fa630b8615016907760ee819f11ea071421c8e22856b195441c429f87d220cc1df83c113790a360328e9c826f194444681d902260a342cd82b50e663e3c2258443119211144088103026e3864346857f0d9e0a7c6088dfa888b112c24980150eda0b940ef8e67041608240ba83e9062e0db47598e6b0ff1110e7c7844b04da1e042268811118211640d688ba856b19440ec85c682ef05dc431423d813e02842d7418f80ca018c0c74121847a178c74b411f843e0ad40f884b30976047c090433f867e0e8c38c416382c60b7c0d04439802a0224042817c88430664702440f83a6103a203c44b0ec90fbe29b825a87db3994282830884b308cc3f240238046001412b803a804709640114181840228fc0474131826204d40c043e185ae0f4e081800a868f0d1c19e43cd849e097c6478c8b068e32321bbc24f04be323a1adc25f1975081e130800480371554010801a83c326a4058897482fb07742404081924201fe49183c3111901f6314845c801701fc658820300b6329c005838718de01fc658805b194e08345ef8057006632ac03e834306b632a42ab86fd0ce219e4203808080fb32ac03f8cb100b6329c005804b19660e2c03e822b18f6)))) (q (q (ReplayFast.packedGroup 6 0x25d451a82dd0cae28b43268325144e3af40f088ec81ab067447681e101f2195c5168325144e06744ba8117026228d416189fb01aa2752098c325144e06744ba82c90cae28b40c2869f0f0a04c47c885e5091210b4519413183b613ac1928a27033a25d41648657145a02bc49e88ed02ae07547c881170176040c5718be305de04c400341db83b601dc47682c9033a25d432b8a2d064a289c4d489d50f7e031c34e86870ee1076e49e88ed05920c94513819d12ea055c32b8a2d03aa3e4408b82ef03c2312c55c8bd70263035c098419d83be045c4d481db146a0b9416189fb0be63e5c16585ed090a0fec005819d07e3095c3b041db9352045c0ed89fb0a6601bc0b141db8cae28b41928a2705b223b42f2815d03b639644ea41db8dbe1cdc0ed42e39c960b8c2428622822f0c94513847b12ea055c32b8a2d11da11e451a89a903c20b7408b43d3851e1682192c33308ca009a15ec009041d09be21484bc82f30fdc1e9414f82fe0cf206dcd3d0aba34fa047c5730861000e00182b50892361406d808f00061c6c0c484410015036e1048002811f000c02182b51aea036c1a1814700d2115c047814f088d036e00182b51cd235d2001cd85181600cc26a846704de315421a82bd01b629cc0018db902f109be233838709aa302c019832503de1acc3ab84671afa36bc1fb83f104dd119e6ba8f7f08cd05e60058d7d070a05e2233c3251cd1112662a8d75059a3612223c05b1a99110e12f800a864b0c9438d42bd9b0a315453986b70dde135422183f91aea0af41048c0a8887353413083fb1b0d0c9621a806f086a002c3c4827584be35341348d8704ea38cc29c83250cf612141cd871284eb0bd413a444184be35321ecc0150086151c1ec44218a1a04aa116c3f70459047e0f1811e87bb0ab426643b1847a3a921b8c3f31bc10c9e1b483510db50c4611184fc844b0bb411240cd85da03342a786cb0885017e102805e84b30dc41df83c113e104ae12c825d04ca001a00cc019004204aa175c4210ec906fe1d1807c828b20840f841198a02097c1278c90821302d43c3844680230a740088009091d004600481090cba0a7417c81bd0022051474c40118cba0be40de81bb08921eec0088119028b080c3f3411981de368c1ba85791e6e0b12084c29d1b2d013e25d85710aea2ad2004c3fb028a10ac26e8015001205140df81190aea28541b583e707ee175c084804f01fa0eb42a4863708ee0fcc2c6831101f2082c283808104861e5c14589bf106e14042e482eb078e058c300823b133d0c4603e83990686082c121820302c61764421831119ce14c46ac4311800e00f44218f7106221e641938c73045631a2193c25f17e5042610585d7028a108c08488110102040c19389be821306fc004814500fa175c21184dd002a04642ba84bb07ee080c29a8109000e0fcc1c6882506f2163448982a90b82040c1e185010a7a2642084c8d913ee0f0c1f9838d06f21634084825f01cd04661558118844f089c00541bf89ba175c1fb81450a2e108c0df8659002a1a842f983f307f6106c21584c5071a1104148838391f2068c0c88103064f0a3c00341bf802a16541f9842b0cf60fec1cb838d014a0e0c1d884671642068c3d383d10321051641d814509ea0f9c00485d707f6005426e84f30c4e1dfc3c78327037e07241ee43e980fa128209fc0cb066a04fc75243d982ce0b121eac4ed07690f4e1f8862287a30b6c1e943a7850a1f4c2fc433f80020cfa1a2c76314c1017602e8d7086770e1c1d3432b9026002a0edc44d03b50c7618b845c851b1a7c37183d90309051e39382091ede1c9c18e825f028e0a3218ec7270686097412f84d9008a0a3217fcbc901f10a361a282fe81e3051c146400d81e2051c00642ff996e0d2c65d4205840a0efc1e08950840b227c1de889c831708cc40d404590123a74405804481ff19747d740eb81d6062c07880fe81d703ac07fc0050412097c6b840eb80c601940a383f91b2203ac07f8f3081d7018c032801901d5062e1048d710316097c002418b86ce116a07fc3d50316003207cc205138a195c4de82ff0986248c07c847b1d76204207cc32b040a271432b89bd05fe194425989b30b6e130c49181d908623aec2c283d110223c1c07c83230d261dd407f844d063a01dc38f89b70ab2102c7538e3b16690cae17f84c3051e248a102c2ff0986248c14783e9136e11e417f84c31246195c4de81d9096626cc00a82050a0e0cac4d48357069604e2195c3170ca2076419587330d1220440ef82e51cce0c5c73785bd1cd61ca41c680bd06620cea102c3e9136e11e432b89bd05fe194425989b30b32130c49181d91e0a08143bc80ff063a113c40882e500aa05d439483ac87d3195c4de82ff0ca212cc4d985990986248c0ec81150cb21cec4088103051e38642bf862c85ff270c32b89bd05fe0fa2265c29d0f75130e213842b053d12ce20d89a9118a10641df89bc87d310a44d4403b87d2314a011c02304c200ea254c4a90b7e305c09a8cd08953001409a8c188937227c451888d11260254447444582ae111222ec4651d510f360dd81c30fd2388a00fc3cd003d0e7e1cf845c89230fcc0eec10b03b9116e1fa806f072d0e4e1c986f7014a047405940f981f238a47c741438286203a220c4bb0b4e143a21dc3f7181d10d61188f6c873b) (q (ReplayFast.packedGroup 6 0xbbc025831707ee0e2c3b2802301520bcc58181df070e1dfc14f8179067601b412980010812177c0c08293082a017c0d2835704a201a409a80050c0a05020d2c14d012612a40e741438212077c1c3831707161d943bf804b07ee06940a183ab1cce09320a1c1df0efe18dc27d83a509462c7403782910286218a084c387062e0e2c3b2877f053e05e402580c501963d1c1cd84bf069e0934130873d0c8218dc31e84130212071c0d882f10e2d05e61fb838b02f2139c1728aa11e8d06961c3838b142a0ea47a3806f097101a60348cd0832f22cc29e88b682fb246429e8916829b037429e803a81bb03744a0814d084e28c206ec0dd029a28c41478425146d05ee0cb847502c503760a68a3111e200ec4ec80c702f628ac06e89ff02ba05f470282c90c0e26aa0bec8f103ae0a4414e89e7059e28da06ec17b1456276447880c70076153417681d702fa0a4414e89e7146e03742cd81130b8e1b2422c84551bfe17840ab82110a4625e20bec17b145627640a68a310cbe23c406382ed03ae212c4bc810302ae10642418115144505ee4ec814d1462197c0bd89ff02fa212c4bc810308be1a54003417d91e2075c0a68a3100760a4414e89e7146e03742e386c91bfe117c10885cc82f7276447880c70076153417681d702f60a4414e89e7146e03742cd823b0b8e120436482a308b105ee150814d1462197c702846305cd0536195803a828305041df83c114d9051600485dd0045050648783bd121504e61e083bd121103c618b805e81a7047413e40a987f2081c3ee407d80fa3e0a044c3fb0349021605480d280d309a46c9403f9aae35b401f8c4c80a300741068098803b00f404c8051018200740428069066a187a042c0c11aae051c078401d8182355c0428089003a03c601d855d1ab100760608147003a05046ac861f0dda08c41d88d4902fa06fc4224051813200f4060829f007a355c02880f90a120f0421288c680a3026401e8d57018210fc09c805100d2354c07886af0cc61cb41cc814481e320d45d28c4901e2001a09cc03d1aae026406084270402338421f8335189216ec41a86af0cc624740a288bd0732075c5e681390832268a0a2c0f905fe26841dd88bc8183355c6ac8343087e03046248043028a1bb411881890a8e352400388451eae1f5a0a2c55d068605140038ba50d661ac43ab86651b3e15020a2c343018231240c48d010a521d541968d52807b02641d0803d074e0fdc1068d6f0aba05141a58387070a35846288d6b05fa0cb40ee800702f6109c122414586ce00ea01ec36707ee08341d38d6f0aba00f46b0834b007500f61fb83f9000e359c1b3836318a20ad411e803d041a35bc023806905fa0f940a68141071e01743e882ad02890d8e293820d06c635ba1d3c3f903150e861fb81cf87f206d204cc1cf0132001a1c7c4c91e39026604c8bfd04d20fdc60243638aba0d8a0e7c09907f22ff204ccc030742026408b82311e6102661c78099039e3cc21d0c2cd17a50e3e1858007071e190c11881cf022e3b94156825717ed0e3e7988bfc867f083477141c589560712075c0eb18310cb6034845685d304b41d342ab88960e3a016c59d0059036606c802280730ba401c4097867e025a0e2c4bb0555046e085811a82db07140b64245865a0ef41224393874209c21bdc3c312290d1608a8444866329bc5358345121106e617981b886570f0c478432594e2205c535428d93a60f0c46540ab815616ba122c3bf1165075647589d3144a27e430389a6833f0f740114129851a1e1205ac31708b5024619282df03be0b94164847b03ba3a6c6f88f73008a2bd40cf88f50122087459083fd05e60804004827d0db60cac2c88425016a1dfc1bd81291dc60e5205ac58b0b2211ec0ea85fd1dc60f9c05a8395002a0912195c5ad13ee236429e85d50a86181c2848a10864b0b7c0ef82e505920a74308867b044617c423d87c9033d016e02d826504be352a02dccb900b6001a15fc729057d0c5612a8c8a826324ac4a5884d1269005600a8130805700540154309802a0e4a155c0150555019e00a8066857f00541f6417d802a05f208dc015023505b600a816c84eb00541844167802a059a139c0150b6103f600a80fc84e300541984267802a09c2130c0150ad1093600a86f683ef00543c541f3802a13420f6c0150499005e00a801683c3005418a41ab802a06aa0edc0150da5075600a86d0833b00542774149802a052208ec0150239062e13480068177040c05d8006827f09a46ad41318aa2154c3cf4129802a168c27f878e822f04a4098812904c2045a098c20b17f504a60018129181a157407c837300de002c134843a8253303460380411efe04a4001855d06422b245f586e90dd619943ab813106e6189429082bf0bfe07fc5fd87b904c216dc33d8c0e8263301c7bf8e688253000c5f78129180e3dfc0208c0d0d56157429481f6825330345f786c30a5204a400184cf0aba15043ad86b9174a07ca094cc0f04d2099a08bc009181d04160c5812881ab0e34335839680ab11ec38b8055149500ee1928657022e06744ba8f9101aa26a4098828711da078416b803b00de031409f800b0fda203438b8c09020604140f6800904e609d43e78ce88263067406a813111da07841e7893d13520c9432b8f9112ea045c16b81030656314a098c9a9033a) (ReplayFast.packedGroup 6 0xa4403c829b018a3b9c14e835901a2034c052805506f6036e05283c312aa1d8c4a540d3850e0ba41f080d3116222dc45a82a905b22a02069c3e101a6172407082d90b0a036c00585c10a7a095c6c48f5d1a7103864c883c31329036e17482d90b0a15944c689690c26171c3c140d3931e0f0c4c940d186b2204403f80d1026d012e06283590096034c702404b818a0d64069835901b6032c1ec83f307020d6416281bb0386059c1e687e90096016e02d8691122619f4147868a81b719ec31240d385223d7433d8ab481a303e41e8884681532304464856d118d01fe05780f9014a01fc49080a908e6193c493817b102203441648585081e0ccc48f40d180fe2484239892701f202a432780a51c0a0a4403c82db0b0a103c48f408b85de1aaa034c657032201a432b864500bd01a632b8055014a072c05e865708f60154045806901e20e32045c3c3014901a60ef808b0cae0154495894b01a201a402f40d1814a0b2416f8607126901a6735847b03be399c13883930eee18dc2ac820b0945015607c865712a203444a680d3122e11ec0c8805f01e219141c68eb300d2256422680db05de01bc02a40db8cae2544068894d01f2034c48b805f08f603c41c6806912b211342f2819106de191473581df01b6038473382df126e10a421e89570e461df424440e183be09c41c986370612212c21485c481b7077c0af8b030fe609c2069c951014a02c407880d312b2193416e8ebc81a70294058844f08f20b5c1618713030a24dc1b7812481a3195c06840a99242109449240a5911a195c02f80a91116029444d889d089e0a1406988a3062e11e43e18713058602bc1b78893087a39346eb40d38152222c052889b113e0b740948eae814b227c0688499014a225a068c191063a017a061c4731d560642054c0c3085202a2061c5830152030c44d831d0321030e45080d3113216642c180c31146161444e889f0bca113406887850e6e3e3c44681a905b205ba069c41b015103462c1889d0186228c22685e51142122444640c388fa0b8c44982e50eda16f47cb85ed090a0a4420b821f111a0b2c3b040a98b06017a052c3b308462252047c01d011d022e50f863d08da05947218379148a05a40b68149075d021e18b86590e2639bc23c80a50c3617ac74180c5094d020e23f80691cb5014e4d18999117a269448e811505da031c0eb84448083059c163401d86ce01041c8804106ce15ac02082090686014c00e8e6900fb16d4030c25f03810076029804106ce08241b58077003a0da407c8061049e036a030c36700820e5c1f9823906ce0dac66b80410f3607bc357866301f20804104808b011a0d841a184e3084605d41cc8a15038a33bc0fb855d0abe1e5c0f98081078e26fa029c36700820d843b4807c8083020c05283610412018404381ab01163a940ed806f01521c940348389011a0dac03b820101860fa43b28b7b008200740688389014a0c04091800f1d99010603480a506860104029820704be093c0698301001e048a069c5d91dd216dc1ea8c6a80a701047348577000e2fcc421814b076a014c29881b704da0eec3fe40c380c2020c0528209010e06ac0458ea503b601bc054872500d20dac03b80fb01ea030c00e8201014a08240458087035603ec0698389011a1d945bd80d188521762061c3431dbe1ba408c80230cca003c2db87b881530294752838903be0682041c06f00c23c64104836106d601dc1a1820101a200742bb80070082052c134855d01850186104836106ce0dac03b834300c23c6410083f501063b7c37380eb0cc602a412f860c8153331c2ab8cc081070d6c00e406186ce0dac043808d04120d841a18389035601840548e6900de0d6a030c0e3014a0384100806101060624001825d0d15018607580611aba097c66040eb99ca097c63840e19b1e08ac3148d1680c33b7c37386bb00820bec298806103ea21e41cc8661042a18a43b28d0705120642068c3f3040d030e1f980ea8183003c0c980a5017e1eac08e87a100d20e1c215819507ce108c061877706c20eb41f486d50412034466b83430bb2001c06088431c721ba408c83070f45030e1b68ef10275003e0348387031a064c3d4841b001e0db40008790801f07240618069070e10ac0ca80bf07ce108c052800f0fa220c422e80e105be3ba2070c2390eee106c2bf80af047e0a4410086cd0b2e01dc06882c9021204c407083c303b204d446988cd0a7a009209ac1d905da153409a88e503d2237a09ac54d042608dc36486c70ede1b6409a813d054e29a2070c2c901c20a6448088cf11c214f411a40e183ae038434286830ede1b1409a89dd1d22282a09ac28f1b5504c60988a6b120e295c2e4828f03ae1a4a098c1d902620384487890d120611342b2413183b2144c34286870ede1cd424b8325051e170a084c131021225444ac894d126e140c4964131913a126c451844d113504261e1813081a303e44df80a9051e072c44640a9868639a4060406985ca3e5c39d82e503be0fcc2de87290c8a0e1c05f806f01aa20541384005862e0e2c3b2877f02f2012c14f8109017a077c0a182ef05e60b7c2c38195000a19041fb80230efe0c2c18c819d0486203c06883a500d210b419f805f082a01b40a68207039d01b612c834d0512210a034c627096a01dc103801c800b04240a182df032a))) (q (ReplayFast.packedGroup 6 0x275c4f2893f099e13b405b80330a9a044c332802d0e7e0f5429082171aee344c1fb86250442058437c4019884a0036049800d0cba0a7442584cb03be20740a68013085a009c15e805b032a00c402f8f1b0c8e087400c81f08063132c14e881d029a004c32e884b085a009c15e805b033206540ef8e9901de0f743c687ef003609b46c585a90ed600d41418399029d009e022880900b63dcc08c400d801a009c00f8370801b009c1048093041a007c018814d001901762168808801b003402d40318cba0a54288858f09e20184129805e804f009c01880090416017423c814c80c30bc4038877e80bf04cc2da405d87ea016e10381b48063024c0098030804f024c009802700630a7410740278a0e00241058525002200ec164828d0a9a009c06e814d007605ac1608a25078623a2009c01304d600c40028013104500c60ff803100de123a02cc0bf017a121a018c20303fe01bc00a802300620724035809f00b207ec02d855100963d1c271827708e20b9a02dc1ff009607fc037802305e6031418d4059802a3bf2018c1ff00de008c17882f3002a00c4059827907ae0732018c1ff00de008c17880f7002a02840c6817108ca06340508f4700260e32010c48f05ee0bd40bb40138402004c1c380210c5200c402e8c7c80a710ac02a40318062004c1c3820319ae008420683890c52372c374866500ba01d4073805300b20e1c2ae803b096e106c2ff877308460de402485c080a718a40108013044e1ba43328031070e080c66b81ff081a33445f38ec31986081c08c805300b5017612f80318c5207fc0108013070e103410186e1000e1bb418786e90cca026466b87e11d86210c029868b00f600c408c805b8aea005424e405380e60e8c042403183fe080c1c386e1013218a42ae87b9007612dc2db841b085617fc3b980c100610126143800080270084314806100250086101820100b618a4029806f00ba18a4029837d00de118417880c905e60eb401081e70802012202ec3990f0e0fe4307405b8c52014c03786db00260e641d1833d040212bc7a086630dce1d24295839d06d2100c0824053816a195c3bf40218026118418d8132802707fc2da40018096077c00a80011ee63ba407980130cba1f9c137801b03f607140f0401380961db43d4800103be010400a8f7301ee066c01080131dd20f9c004818d059200142c18845001e16040a383db01ba00ec08d88311c8607541e188cb117a236c0d788ee800301040cd876500de0104025805302321db43d483e7001206340ef800500020a7c3bf80bf108a053407e81470166025c417400180961db43d48041001206340ef8005003a106c35f80010682030442240538eda01bc21285cb085a10a408c80bf017a0a04034829f051209640a6404b8082066c002806f002a1fec011404393c2278c4e881ad139501060ef806f002a123c21083f31ccd007e00e83b0802b012c16f80c500863b9c020865d00b6032c03c801503860adc15783eb01d2051410740158096010c03c82df05c2016c02080c51dce01742128015003e019c28e8519028a014c120819d0efd014e02582df018a016c02082e100863b9c02e8079002a007c10182f1082a051428e8273084a19740d3841d0ba60c0c14f805f00da0534103809c803f197414a84b11bb20dd416340158012012c00282df018a010c7738041084a016c17082c9015e0af400a85fb05620464214841d04de007c0b5814d00a6204200ac04b00b6002417882bd05be0b8402080c500863b9c02e80cb058e096c54d80150435017630480a301b23cdc12d4043885a0106037805b0086017418f81e300960b7c14980410196008c3f5842b09690176021804b05be02341d84043809601e4020820700b601040258005000e04fc20682df05c203640218343104e0c4c37886b900ba07ba03dcf3100bb09a402e404380960b84020805b05be031406c8023055e195c2188383053e0c340d882f100860e241f1837f105e104405983a50371010e10388248083016c02582df0196031402082af085e3d7426e804300f6083c13c827b05e206e410d80b30cae0e9424f407b80960b7c0208079008703147ae81e308560ec414b404180960b843d4805b05be032c062804103c6109c215841f05761e4c3bf82670305010602582e10cf6016c16f80cb01a21bfc312859f0152001c0048041041e010c408810300fd010e08c809900121e8c003867b0c4a00c429e80db008602ec0708196806300c42bf80550176065c4ca8993130201ec3248323000a12347b840a980960b8433d86250b3e016c37f81190afe0b7c16480af01a602a429e8055051e264c48689e114ca29740e882ed018e11441a240a985c20b7c16480af01f2204403f864b01520a3c20789b881a7012c170867b0c4a016c08c82df019603ac069807f051e271a069c59f01a6002402080db041d03ae02a828f14e1036e0048423000a131c00f80dc81a7010c147899706620f0c488404381b605f2020c201008609fc31d804081a3012c17087a905be032c0fe8009027601e600e84ea80b70bbc025c04b00de013e23d8162809701bc03c80c5091e012c32e82f9037606f42968f5d0fce07ec0278ebf0982096a027c48f1cbe0782025c0791c0a123c0278359009618cc2fd84c105f2078c247859506320fcc02d40798cae) (q (ReplayFast.packedGroup 6 0x54416801905de008a00cc011002a0dc2008c0010022006432c862d010d0066008859307ee0fcc0048013003a006417782bc803319640098e0104ea0afc2f7832f01a90046008841b000210ac21487d30a26009c00c8055004a00a44b688b31302259c2f382d3022a08640ae831d130d00a616e878108a61cbc39886d70d3200a405887bf1bae0c74503402991c639744684025804a1e04399872f0e621c7434c802911fa243447188f70b320e7c76a402988a602c46eb87fe804b22cc1dc897c803300441e18011000210ac3e980270a7a0edc2148513083600740528029004a22a445a88ad114e179c00c40258a7a0b7416a8025063a237a014c8dd05aa22aa013c0110852144c000842b0fa6106c01480270056244447f80a511ca166408a8155005a23ec06688d2805b10a428988e5063a234c0c389048057004421480010a260f0c014c493132a243c50780b105a2055407685c1063a1e9a013c4930002038445b4011884610a4013801100520b4401589df121629b430387af063a298a015c0270052055420d842b050a00ac016892b0836276c08a802702aa0b44019402d883600a4013815508560a1401582d1005e00b40d9803388f20c5c1cb80af07a500be16880a500aa181c061894a805b084c168802d0c56153401c811514ad00b6109815505a2004c11b82250d8e04444f586d9052209f411c82a4805727742858a6b14b2254c2a68213022a0892014c029004e004420d8a0d08562824505864f11c2074c0588659140624d408a82d702060a3c2d08f0702ae15fc3168a048053009c008841b08560d64142801514b6242c5368a6f12aa172401484610c5218fc1f04029816200541778103051e3c142ae8c4e804f00440008991004e0d644b54027800222c44b280c7131a153420d897f0022264474882130d921c742158429122a263c1748115081608941e5815302ba11ac4c24011802200042118965131a14f4325841b12fe00742158429122a263c00c85e5130a0c740d140198b32153417683c908721c7c3af80188023108c008842b05090046008842914d6106c52b85990c9200042c2802700aa16ac08a828f1c31009e096805280230044013802905220a6c46a846f014900a629e8013003a083c15e836508b6016a00cced500321582013c53d085202c41dd842b05ba004c00e8027041e04ec1488c570bfe01bc00a83d10c15009e009834306be0d94004820b00b601bc6168c610a62317a008c4290bfe0cc418e88f880030004008846103be00cc15c401180260b7c0088027001a16dc10f821d023e10dc57a813a804f0b7c00882f3099a088c1778013003a0af401182eb07be06640c7401180220b7c17782f3059200040ef801307fa00d402f81050036098c1cc81c1021611a474c809b04da12b40138343003a05fc107835f0679009e009800d008a16dc279820e8023002416f82ef0002004c09d801d0122124401340018b060054772806f000a077c008801300020824177829d04160a44045802d081a0d7411384a519ae015c71c82fb1e521fc437380df01ae0404097866100520f0c3b3854d042a08940a9815b02b206842328a048053004c25280430dba085438d8d2480030014017820d19ae007400a8ee500de05cc0208001005613ac00387e10dda038c0968351005100be00982bd009500460418473002620743ed843103be1db4172865904163e5c008847d1cce164c02c8275066e0afa00cc3171da1005e6488233183900460448f96801b004401b802f002e01bc006820d0fc50046006801700de00bc01b805d06d2004417780190cba177c37286db09fe0d1a02ec0090dca0cb41164037802e0fec00c801105de00dc32e85df0b46169401784e31c4e003428880ff1f32051a01bc02f002e01bc00880190cba173c08680ad07ea0e52017c3f9002f004417780190cba005c0cf8037005d011e00982bc802f00dc00b801105de00640068005085a10941e28204806f00441788019002e10b4177865d001a004c1068047067e2e1417e84eb15ea0c042d1806500c6041c15985d1045a008a00bc05d006e005c00880190cba172c030810c80bb00dc00c801700ba0024008800d064e00ae275823d005500de00b802f8012004417780218026083a00bc01105de00640098023002e070c3f38f44802f0064010801105e21974177802307ba003410680170af61074202854b069200540258036802f004417880190cba0084177802307ba0034009820d0a2a005c3de80b3002a2c741a44017802e07243f38249048e385c2a880668043004417882ef0032197400684b101fe177c14a85a300461744181814680230064008802104121eec00f402180220064010800c80230064006802f06e60d5c0088228805f118400c800d041201840088f37005e0cb41fc8146805f04ac247802f04b5018605380aa80430014008806f002a1c842748f1b08660fbc010403387ea20a2016c2ef05ea013c016803185721182016cee5000a1c8200cc00d0cae04e453583bf1219003601d800d08e6037400c84250cbe00b442589fd13ae101c04a402d801a1094477847301ba00ec4bb8763077628a424c8a1a8033003423980dd0416006410482ef05b2045a00cc01905de00340f28857050e00ec23980dd0c96053400982d905220a6c0018ceb16c6) (ReplayFast.packedGroup 5 0x3000a00640008023001200d2002c01900060074283820f0002004c07c855d0231000e105800305de0bd4002800107ee001c00c8788800f003400c8001005a1f3400380151dca003a003c29b0062002c0008265000d003e113826507e10036000835507f600b2002c0190009001e12a8016800b000400e811704ca09545ed400380020bbc00c886280030004002800d00060004013801d05e20bbc179813b0a8a001c01481f904f2013407783ff021e07ac0f68533019e006a006c3f70001000e0008027003a0fe40a8848b022e000c19486f8800f009c00e841500b6081c003826918a20ca46b74001801e0004008801f00320a44774829b002a013c0058265001a08bc1188c24801b00644088e6907e61eb2005c0190016003423083f3024d003640881030019007e00c820b03fe0544401800b000609a4676801902a20c8437c40118032003c1058001003a0482007c0190002123c004800f003a011a007c01d006e026400382651a92000c1aa87ca801b00ac48e400180320bbc0008009003a0084007800d1cd1003e00080090aea2c5424a801d001a004400f82f105e60054173878d0f7a006c0cd8e43108a003c3fb8032803f00242ba8b15092a0b2400e8021007622f417882f3002a0b9c3c6801b0336390c23b83c303a900460008009001a00940178011003e03e2017c0010012003401d801f004b0d6c01f400d8002002400e86e104be01d2000c2ef004a00e4017803d002a39a4008800d000216dc0628627049500f600e820f002639a201cc02f003a0d4c20a402585de0092017c20703161c22012c207000e016c1348041027d007e2ae8d5904be32f200ec01d004a082403b801f0092000401740258032082403b8025007a0fdc1034025804a00dc31c8038804b011402180250f360fcc0ee805100fa01840254051841a335c03b81ef0d661d5c0178427041a335c127825f00a217fc4038495023e04640728c7680a30fcc1f38f31055632e2022c02515ea010c025807d0089012e17983dd0442087418283390cf5011601282f105e600e41458dfd011d010e03b820700b6001c028826900830b34628403980ee00ba01bc25d088500d61bb87a28067172c12d850f0bf900be7988050805b00b413287b4805b0c54005402b8856108c008808080530064149402786ca082c05c800907f2123c0118005004e00a414f4027800a0ab41884025884a16dc006829e803301bc4164011862e004400a80190f2a118200cc011002a0bbc00c8025055a009c014c1050382098c2da40278022005441640258022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22261 : (runProg 6 (evenMask 217) (s22261,get4 s22261 0) p22261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h40 h82 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4298 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5684 u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2181 106),Z6826,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3185⟩,⟨⟨(R Z165 u20 20),(R Z4724 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1390 u95 95),Z5968,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,Z7079,Z2401,Z2401⟩,Z3380⟩,⟨⟨(R u26 Z462 26),(R Z4894 u72 72),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6264,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z7424,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3663⟩,⟨⟨Z692,(R Z5180 u120 120),Z692,Z692⟩,⟨(R u102 Z1906 102),Z6567,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u26 Z2969 26),(R Z7728 u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4358 u87 87) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5776 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u108 Z2275 108),Z6890,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z225 65),(R Z4749 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1447,Z6027,Z1447,Z1447⟩,⟨(R u49 Z2515 49),Z7115,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R u79 Z545 79),(R Z4948 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1782,(R Z6344 u118 118),Z1782,Z1782⟩,⟨Z2700,(R Z7484 u118 118),Z2700,Z2700⟩,Z3724⟩,⟨⟨Z720,(R Z5374 u86 86),Z720,Z720⟩,⟨Z2015,Z6620,Z2015,Z2015⟩,(R u63 Z3037 63),(R (R Z3988 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4474,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1274,Z5830,Z1274,Z1274⟩,⟨Z2342,Z6960,Z2342,Z2342⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4794 u72 72) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1495 u95 95),(R Z6095 u118 118),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2537 113),Z7142,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3517⟩,⟨⟨(R u108 Z600 108),Z5020,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1817,Z6464,Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z7596,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3769⟩,⟨⟨(R u79 Z746 79),(R Z5414 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z2049 40),(R Z6696 u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R Z3092 u44 44),(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4678,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z5864,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u102 Z2376 102),(R Z7007 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3317⟩,⟨⟨(R Z374 u24 24),(R Z4845 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u96 Z1530 96),Z6148,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2575 113),Z7333,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3596⟩,⟨⟨(R u79 Z646 79),(R (R Z5085 u86 86) u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u108 Z1853 108),Z6524,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2881 u24 24),Z7659,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3827⟩,⟨⟨(R u79 Z788 79),(R (R Z5506 u87 87) u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2135,Z6738,Z2135,Z2135⟩,Z3124,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4306 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5702 u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2203,Z6835,Z2203,Z2203⟩,Z3196⟩,⟨⟨(R u84 Z181 84),Z4732,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u26 Z1397 26),Z5991,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7096,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3415⟩,⟨⟨(R u106 Z492 106),(R Z4899 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6288 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,(R Z7432 u118 118),Z2664,Z2664⟩,Z3689⟩,⟨⟨Z702,Z5185,Z702,Z702⟩,⟨(R u102 Z1959 102),Z6580,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2986 u42 42),(R Z7732 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4368 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1082 18),Z5781,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6917,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z233 65),(R Z4756 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z7119,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3464⟩,⟨⟨(R u79 Z557 79),(R Z4953 u87 87),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1788,Z6407,Z1788,Z1788⟩,⟨(R u49 Z2707 49),Z7567,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3746⟩,⟨⟨(R u15 Z729 15),(R (R Z5379 u86 86) u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z2025 u104 104),Z6628,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3051 127),(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4510,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1285 u90 90),Z5834,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z6972,Z2347,Z2347⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z315 15),(R (R Z4798 u72 72) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1500,Z6108,Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z7151,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3539⟩,⟨⟨(R u108 Z607 108),Z5046,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1822,Z6483,Z1822,Z1822⟩,⟨Z2806,Z7633,Z2806,Z2806⟩,Z3793⟩,⟨⟨(R u79 Z751 79),(R Z5439 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z6704 u118 118),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,Z3099,(R Z4062 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4696,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z5868,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u106 Z2381 106),Z7053,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3324⟩,⟨⟨(R u1 Z426 1),(R Z4863 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6159,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z7349,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3633⟩,⟨⟨(R u79 Z657 79),Z5123,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1860,Z6532,Z1860,Z1860⟩,⟨(R u49 Z2926 49),(R Z7683 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3848⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5628,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6747,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u63 Z3140 63),(R Z4178 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4318 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5707,Z1023,Z1023⟩,⟨(R u108 Z2223 108),Z6839,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3201⟩,⟨⟨Z194,(R Z4738 u72 72),Z194,Z194⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6007,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7105 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨Z512,(R Z4903 u72 72),Z512,Z512⟩,⟨(R Z1735 u38 38),Z6308,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2672 u20 20),Z7441,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3694⟩,⟨⟨Z709,Z5189,Z709,Z709⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6592,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u106 Z3005 106),(R Z7768 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4448,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1094 18),Z5785,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u108 Z2293 108),Z6934,(R u108 Z2293 108),(R u108 Z2293 108)⟩,(R u63 Z3247 63)⟩,⟨⟨Z261,(R Z4764 u72 72),Z261,Z261⟩,⟨Z1480,Z6063,Z1480,Z1480⟩,⟨(R u113 Z2529 113),Z7125,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨Z573,Z4987,Z573,Z573⟩,⟨Z1798,Z6416,Z1798,Z1798⟩,⟨(R u113 Z2738 113),Z7577,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3759⟩,⟨⟨(R u15 Z734 15),(R Z5404 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z2035 40),Z6664,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u127 Z3062 127),(R Z4018 u72 72)⟩⟩,⟨⟨⟨Z88,Z4576,Z88,Z88⟩,⟨(R u26 Z1291 26),(R Z5854 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2358,Z6981,Z2358,Z2358⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1508,Z6128,Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R Z7170 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3574⟩,⟨⟨Z612,(R Z5051 u120 120),Z612,Z612⟩,⟨(R u40 Z1830 40),Z6492,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2846 127),Z7642,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3800⟩,⟨⟨(R u15 Z759 15),(R (R Z5451 u87 87) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2105 u42 42),Z6716,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3108,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4704,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1364,(R Z5872 u120 120),Z1364,Z1364⟩,⟨(R u106 (R u102 Z2385 102) 106),Z7065,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3328⟩,⟨⟨(R u65 Z441 65),(R Z4867 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6167,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2610 49),Z7411,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3641⟩,⟨⟨Z669,Z5152,Z669,Z669⟩,⟨(R Z1892 u38 38),Z6547,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7687 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩,⟨⟨Z917,(R Z5647 u120 120),Z917,Z917⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6783,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u127 Z3154 127),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4346 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,(R Z5765 u120 120),Z1038,Z1038⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6883 u118 118),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3222⟩,⟨⟨(R u1 Z211 1),(R Z4745 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z1429 84),Z6019,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2504 u104 104),Z7109,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3452⟩,⟨⟨(R u15 Z531 15),Z4920,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6336,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2688 84),(R Z7451 u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3703⟩,⟨⟨Z716,(R (R Z5317 u86 86) u87 87),Z716,Z716⟩,⟨Z1977,Z6600,Z1977,Z1977⟩,(R u63 Z3024 63),(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4458 u120 120),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1235,Z5823,Z1235,Z1235⟩,⟨Z2302,Z6943,Z2302,Z2302⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z272 u38 38),(R (R Z4786 u72 72) u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1490,Z6085,Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z7133,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩,⟨⟨(R Z590 u44 44),Z5013,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1812,Z6452,Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z7586 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3763⟩,⟨⟨(R u15 Z741 15),(R Z5410 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z2039 40),Z6672,(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3073,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4588,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),Z5858,(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R Z2372 u38 38),Z6991,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z364,(R Z4836 u72 72),Z364,Z364⟩,⟨(R u26 Z1518 26),Z6136,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7296,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3591⟩,⟨⟨(R u15 Z632 15),(R Z5055 u120 120),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u108 Z1846 108),Z6504,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u40 Z2865 40),(R Z7650 u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3814⟩,⟨⟨(R u15 Z765 15),(R Z5472 u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2110 106),(R Z6729 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u108 Z3113 108),(R Z4126 u86 86)⟩⟩,⟨⟨⟨Z156,(R Z4712 u120 120),Z156,Z156⟩,⟨Z1381,Z5942,Z1381,Z1381⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7070,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3359⟩,⟨⟨(R u65 Z450 65),(R Z4881 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6248,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2624 113),Z7419,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3647⟩,⟨⟨Z688,Z5156,Z688,Z688⟩,⟨(R u102 Z1899 102),Z6559,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2956 113),Z7696,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩,⟨⟨(R u84 Z951 84),Z5668,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6817,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u127 Z3165 127),(R Z4266 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4300 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5694,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2182 106),(R Z6827 u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3191⟩,⟨⟨(R Z167 u20 20),(R Z4726 u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1392 u95 95),Z5972,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7080 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3392⟩,⟨⟨(R u26 Z471 26),(R (R Z4895 u72 72) u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6272,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z7425,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3665⟩,⟨⟨Z694,Z5181,Z694,Z694⟩,⟨Z1923,Z6568,Z1923,Z1923⟩,⟨Z2976,Z7729,Z2976,Z2976⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4360 u87 87) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),Z5778,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6891,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u65 Z226 65),(R Z4750 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1467,Z6028,Z1467,Z1467⟩,⟨(R u49 Z2516 49),(R Z7116 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3460⟩,⟨⟨(R u79 Z550 79),(R (R Z4949 u86 86) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1785,Z6347,Z1785,Z1785⟩,⟨(R u49 Z2701 49),Z7485,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3733⟩,⟨⟨Z721,(R Z5376 u86 86),Z721,Z721⟩,⟨Z2016,(R Z6623 u118 118),Z2016,Z2016⟩,(R u127 Z3045 127),(R (R Z3990 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1277,Z5831,Z1277,Z1277⟩,⟨Z2343,(R Z6969 u118 118),Z2343,Z2343⟩,(R u127 Z3258 127)⟩,⟨⟨Z300,(R (R Z4795 u72 72) u86 86),Z300,Z300⟩,⟨(R Z1496 u95 95),(R Z6096 u118 118),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2538 113),(R Z7143 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3531⟩,⟨⟨Z602,Z5032,Z602,Z602⟩,⟨Z1818,Z6471,Z1818,Z1818⟩,⟨(R Z2777 u38 38),Z7604,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3771⟩,⟨⟨(R u79 Z747 79),(R (R Z5415 u86 86) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z2050 40),Z6699,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R Z3094 u44 44),(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1304 26),Z5865,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2378,Z7031,Z2378,Z2378⟩,Z3318⟩,⟨⟨Z406,(R (R Z4846 u72 72) u120 120),Z406,Z406⟩,⟨Z1536,Z6153,Z1536,Z1536⟩,⟨(R (R Z2593 u82 82) u118 118),Z7334,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3613⟩,⟨⟨(R u79 Z647 79),(R Z5087 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1854,(R Z6525 u118 118),Z1854,Z1854⟩,⟨Z2912,Z7664,Z2912,Z2912⟩,Z3829⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5507 u87 87) u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6744,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,(R u63 Z3125 63),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4308 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5703,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2212 u44 44),Z6836,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3197⟩,⟨⟨(R u84 Z183 84),(R Z4733 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u26 Z1398 26),Z5992,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7097,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3420⟩,⟨⟨(R u106 Z498 106),(R Z4900 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1712,Z6291,Z1712,Z1712⟩,⟨Z2668,Z7433,Z2668,Z2668⟩,Z3690⟩,⟨⟨Z703,Z5186,Z703,Z703⟩,⟨(R u102 Z1968 102),Z6587,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u106 Z2994 106),Z7738,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4422,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1083 18),Z5782,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6921,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z237 65),(R Z4760 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1471,Z6044,Z1471,Z1471⟩,⟨(R u113 Z2526 113),Z7120,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨Z562,(R Z4962 u87 87),Z562,Z562⟩,⟨Z1789,Z6408,Z1789,Z1789⟩,⟨(R u49 Z2712 49),Z7568,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3747⟩,⟨⟨(R u15 Z730 15),(R Z5381 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2027 u104 104),Z6659,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3056 127),(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1286 u90 90),(R Z5835 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z4803 u72 72) u87 87),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1505 26),Z6112,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2543 49),Z7162,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3540⟩,⟨⟨Z608,Z5047,Z608,Z608⟩,⟨(R u40 Z1824 40),Z6484,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2814 63),Z7639,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794⟩,⟨⟨(R u79 Z753 79),(R (R Z5440 u87 87) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2083,Z6707,Z2083,Z2083⟩,(R u108 Z3100 108),Z4074⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4698 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1311 26),(R Z5869 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u102 Z2382 102),Z7055,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),(R Z4864 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6160,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7351 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3635⟩,⟨⟨(R u79 Z658 79),Z5134,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u108 Z1864 108),Z6535,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2929 49),Z7684,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5639,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2169 106),Z6768,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3151 127),(R Z4180 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4320 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z5762,Z1025,Z1025⟩,⟨(R u108 Z2224 108),Z6845,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3203⟩,⟨⟨(R u1 Z200 1),(R Z4739 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1426 96),Z6008,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2454,Z7106,Z2454,Z2454⟩,Z3437⟩,⟨⟨(R u15 Z518 15),Z4916,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1736 u42 42),Z6311,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2673 u20 20),(R Z7442 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3696⟩,⟨⟨Z711,(R Z5190 u120 120),Z711,Z711⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z6595 u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u106 Z3008 106),(R Z7852 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4450,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1095 18),(R Z5786 u120 120),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2295,Z6935,Z2295,Z2295⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z4765 u72 72) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1481,Z6064,Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z7126 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨Z576,(R Z4988 u120 120),Z576,Z576⟩,⟨Z1808,Z6436,Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z7578,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3760⟩,⟨⟨(R u15 Z735 15),(R (R Z5405 u86 86) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z2036 40),(R Z6667 u118 118),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u127 Z3063 127),(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4578 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1292 26),Z5855,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2364,Z6988,Z2364,Z2364⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4812 u72 72) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1509,Z6131,Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z7171,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨Z618,Z5052,Z618,Z618⟩,⟨(R u40 Z1831 40),Z6495,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u127 Z2849 127),Z7643,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3810⟩,⟨⟨(R u15 Z760 15),(R Z5469 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2107 u42 42),Z6719,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u108 Z3109 108),Z4116⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4706,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,Z5882,Z1369,Z1369⟩,⟨(R u106 Z2386 106),(R Z7066 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3351⟩,⟨⟨(R u65 Z446 65),(R Z4878 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6168,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2621 113),Z7412,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3642⟩,⟨⟨Z671,Z5153,Z671,Z671⟩,⟨(R Z1893 u38 38),Z6548,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),Z7688,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3862⟩,⟨⟨Z935,Z5648,Z935,Z935⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6790,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u127 Z3162 127),(R (R Z4254 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4350 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u17 17),Z5766,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6886,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u1 Z212 1),(R Z4746 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6020,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u49 Z2509 49),Z7110,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3454⟩,⟨⟨(R u79 Z539 79),(R Z4939 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6339,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u84 Z2689 84),(R Z7459 u118 118),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3716⟩,⟨⟨Z717,(R Z5348 u86 86),Z717,Z717⟩,⟨(R u40 Z1978 40),Z6615,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z3025 63),(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4460 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1236 26),Z5824,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2314,(R Z6944 u118 118),Z2314,Z2314⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z273 u38 38),(R (R Z4787 u72 72) u86 86),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1491,Z6087,Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z7134,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩,⟨⟨Z593,Z5017,Z593,Z593⟩,⟨Z1813,Z6455,Z1813,Z1813⟩,⟨Z2757,Z7587,Z2757,Z2757⟩,Z3764⟩,⟨⟨(R u79 Z742 79),(R Z5411 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z2040 40),Z6691,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3080,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4634,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1298 26),Z5859,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6992,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u40 Z366 40),(R Z4839 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1519 26),Z6139,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7305 u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3593⟩,⟨⟨(R u15 Z633 15),(R Z5078 u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1847,Z6512,Z1847,Z1847⟩,⟨Z2870,Z7651,Z2870,Z2870⟩,Z3817⟩,⟨⟨(R u15 Z767 15),(R Z5495 u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2113 106),Z6735,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u108 Z3114 108),(R Z4128 u86 86)⟩⟩,⟨⟨⟨Z159,Z4718,Z159,Z159⟩,⟨Z1382,Z5956,Z1382,Z1382⟩,⟨(R u106 (R u102 Z2392 102) 106),Z7071,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3372⟩,⟨⟨(R u65 Z452 65),(R Z4882 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6252,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7421 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3649⟩,⟨⟨Z689,Z5168,Z689,Z689⟩,⟨(R u102 Z1900 102),Z6560,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2958 113),Z7702,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩,⟨⟨(R u84 Z952 84),(R Z5669 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6818,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u127 Z3166 127),(R Z4268 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4302 u86 86) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),Z5698,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z2187 106),Z6828,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3194⟩,⟨⟨(R u84 Z175 84),(R Z4728 u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1393 u95 95),Z5980,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7081,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3394⟩,⟨⟨(R u26 Z476 26),(R Z4897 u72 72),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6280,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z7430,Z2645,Z2645⟩,Z3666⟩,⟨⟨Z695,Z5183,Z695,Z695⟩,⟨(R u102 Z1955 102),Z6572,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u26 Z2978 26),(R Z7730 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4362 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1075 u87 87),Z5779,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6899 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u65 Z227 65),(R (R Z4752 u72 72) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1468,Z6031,Z1468,Z1468⟩,⟨(R u49 Z2518 49),Z7117,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3462⟩,⟨⟨(R u79 Z555 79),(R Z4950 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1786,Z6348,Z1786,Z1786⟩,⟨(R u49 Z2705 49),(R Z7486 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3739⟩,⟨⟨Z722,(R Z5377 u86 86),Z722,Z722⟩,⟨Z2022,(R Z6624 u118 118),Z2022,Z2022⟩,(R u127 Z3049 127),(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4502 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1282 u90 90),(R Z5832 u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,Z6970,Z2344,Z2344⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1497 u95 95),Z6099,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2540 113),Z7144,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨(R u108 Z604 108),(R Z5033 u120 120),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u40 Z1819 40),Z6472,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2778 u38 38),Z7631,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3773⟩,⟨⟨(R u79 Z748 79),(R (R Z5416 u86 86) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R Z2051 u38 38) 40),Z6700,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,(R Z3095 u44 44),(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4692,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5866 u120 120),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7034 u118 118),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3320⟩,⟨⟨(R u1 Z414 1),(R Z4848 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 Z1542 96),Z6155,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2594,Z7340,Z2594,Z2594⟩,Z3620⟩,⟨⟨(R u79 Z648 79),(R Z5098 u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 Z1858 108),(R Z6528 u118 118),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2920 49),(R Z7665 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5615,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6745,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u63 Z3127 63),Z4172⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4310 u86 86),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5704,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2214 u44 44),(R Z6837 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3199⟩,⟨⟨(R u84 Z187 84),(R (R Z4735 u72 72) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1404,Z5996,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7098,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3432⟩,⟨⟨(R u106 Z503 106),(R (R Z4901 u72 72) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6292,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2670 u20 20),Z7434,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3691⟩,⟨⟨Z705,(R Z5187 u120 120),Z705,Z705⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6588,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u106 Z2997 106),(R Z7739 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4424,Z35,Z35⟩,⟨Z1086,(R Z5783 u120 120),Z1086,Z1086⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6930 u118 118),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z239 65),(R Z4762 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1478,Z6056,Z1478,Z1478⟩,⟨(R u113 Z2527 113),Z7122,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨Z565,(R (R Z4963 u87 87) u120 120),Z565,Z565⟩,⟨Z1796,Z6411,Z1796,Z1796⟩,⟨(R u49 Z2717 49),Z7575,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3756⟩,⟨⟨(R u15 Z731 15),(R Z5393 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2028 u104 104),Z6660,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3057 127),(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4558,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1287,(R Z5836 u120 120),Z1287,Z1287⟩,⟨Z2351,Z6979,Z2351,Z2351⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z4808 u72 72) u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1506 26),Z6120,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2544 49),(R Z7168 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3564⟩,⟨⟨(R u108 Z609 108),(R Z5048 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u40 Z1825 40),(R Z6488 u118 118),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2815 63),Z7640,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3795⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5441 u87 87),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2095,Z6708,Z2095,Z2095⟩,Z3101,Z4084⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4700 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,(R Z5870 u120 120),Z1341,Z1341⟩,⟨(R u102 Z2383 102),Z7056,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3326⟩,⟨⟨(R u65 Z437 65),(R (R Z4865 u72 72) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z7352,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),(R Z5135 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1867 u104 104),Z6536,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2932 49),(R Z7685 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3858⟩,⟨⟨(R u26 (R u18 Z882 18) 26),Z5643,(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u106 Z2170 106),Z6781,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3152 127),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4322 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1026,Z5763,Z1026,Z1026⟩,⟨Z2235,Z6853,Z2235,Z2235⟩,Z3210⟩,⟨⟨(R u1 Z201 1),(R Z4741 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1427 96),Z6015,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u40 Z2468 40),Z7107,(R u40 Z2468 40),(R u40 Z2468 40)⟩,Z3439⟩,⟨⟨(R u15 Z519 15),Z4917,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6316,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u84 Z2682 84),Z7444,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3697⟩,⟨⟨Z714,(R Z5191 u120 120),Z714,Z714⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6596 u118 118),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R Z3013 u90 90),(R Z3895 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4452,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1100 u24 24),(R Z5787 u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2300,Z6936,Z2300,Z2300⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z270 u38 38),(R Z4766 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1482,Z6068,Z1482,Z1482⟩,⟨(R u113 Z2531 113),Z7127,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩,⟨⟨Z579,Z4998,Z579,Z579⟩,⟨Z1809,Z6440,Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z7584,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3761⟩,⟨⟨(R u15 Z737 15),(R Z5408 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z2037 40),(R Z6668 u118 118),(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z3068,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4580 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z5856,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6989,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u40 Z357 40),(R Z4834 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1510,Z6132,Z1510,Z1510⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7172 u118 118),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3579⟩,⟨⟨(R u15 Z621 15),Z5053,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1834,Z6496,Z1834,Z1834⟩,⟨(R (R Z2855 u87 87) u120 120),Z7648,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3811⟩,⟨⟨(R u15 Z762 15),(R (R Z5470 u87 87) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2108 u42 42),Z6720,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3110,Z4118⟩⟩,⟨⟨⟨Z139,Z4708,Z139,Z139⟩,⟨Z1370,Z5890,Z1370,Z1370⟩,⟨(R u106 Z2387 106),Z7067,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3352⟩,⟨⟨(R u65 Z447 65),(R Z4879 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6236,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2622 113),Z7415,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3644⟩,⟨⟨Z678,(R Z5154 u120 120),Z678,Z678⟩,⟨(R Z1894 u38 38),Z6555,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z7694,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3863⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z5649,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6791 u118 118),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u127 Z3163 127),(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4354 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5774,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6888,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u1 Z213 1),(R Z4747 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z6023 u118 118),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u49 Z2510 49),Z7112,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3455⟩,⟨⟨(R u79 Z543 79),(R Z4942 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1765,Z6340,Z1765,Z1765⟩,⟨(R u84 Z2693 84),Z7467,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3719⟩,⟨⟨Z718,(R Z5350 u86 86),Z718,Z718⟩,⟨(R u40 Z1980 40),Z6616,(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R u63 Z3031 63),(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4466,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 Z1239 26),Z5828,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2319,Z6945,Z2319,Z2319⟩,(R u127 Z3254 127)⟩,⟨⟨(R u102 Z282 102),(R (R Z4789 u72 72) u86 86),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1492,Z6088,Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z7135 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3505⟩,⟨⟨(R u108 Z595 108),(R Z5018 u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1814,Z6456,Z1814,Z1814⟩,⟨Z2768,Z7594,Z2768,Z2768⟩,Z3765⟩,⟨⟨(R u79 Z743 79),(R (R Z5412 u86 86) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z2047 40),Z6692,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3082,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4638 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z5860 u120 120),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6997,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u40 Z368 40),(R Z4841 u72 72),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1520,Z6140,Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z7320,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3594⟩,⟨⟨(R u15 Z634 15),(R Z5083 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1848,Z6519,Z1848,Z1848⟩,⟨(R u40 Z2871 40),Z7657,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3823⟩,⟨⟨(R u79 Z785 79),(R Z5504 u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2115 106),Z6736,(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u108 Z3117 108),(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4720,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1388 u95 95),Z5959,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u106 Z2393 106),Z7072,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3375⟩,⟨⟨Z455,(R (R Z4891 u72 72) u120 120),Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6256,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z7422,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3651⟩,⟨⟨Z690,(R Z5169 u120 120),Z690,Z690⟩,⟨(R u102 Z1901 102),(R Z6563 u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,Z7709,Z2961,Z2961⟩,Z3873⟩,⟨⟨(R Z969 u87 87),Z5670,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u106 Z2179 106),Z6819,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3175,(R Z4294 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4304 u86 86) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1006 84),(R Z5699 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2189,Z6829,Z2189,Z2189⟩,Z3195⟩,⟨⟨(R u84 Z177 84),Z4730,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1394,Z5984,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7095,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨(R Z481 u42 42),(R (R Z4898 u72 72) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6284,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z7431,Z2647,Z2647⟩,Z3670⟩,⟨⟨Z697,(R Z5184 u120 120),Z697,Z697⟩,⟨(R u102 Z1957 102),Z6579,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u26 Z2980 26),Z7731,(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4366 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1081 18),(R Z5780 u120 120),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6900,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z4753 u72 72) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1469,Z6032,Z1469,Z1469⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7118,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3463⟩,⟨⟨(R u79 Z556 79),(R Z4951 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1787,Z6404,Z1787,Z1787⟩,⟨(R u49 Z2706 49),(R Z7488 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3745⟩,⟨⟨Z723,(R Z5378 u86 86),Z723,Z723⟩,⟨(R Z2024 u104 104),Z6627,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3050 127),(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1283 u90 90),Z5833,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,Z6971,Z2345,Z2345⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4797 u72 72) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1499 u95 95),Z6100,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2541,Z7149,Z2541,Z2541⟩,Z3538⟩,⟨⟨(R u108 Z606 108),Z5035,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1821,Z6480,Z1821,Z1821⟩,⟨(R Z2779 u38 38),(R Z7632 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3774⟩,⟨⟨(R u79 Z750 79),(R Z5417 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z6703 u118 118),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,(R Z3096 u44 44),(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5867 u120 120),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u106 Z2380 106),(R Z7036 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3321⟩,⟨⟨(R u1 Z415 1),(R Z4860 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6156,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),(R Z7341 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3632⟩,⟨⟨(R u79 Z656 79),(R (R Z5099 u87 87) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 Z1859 108),Z6531,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2921 49),Z7666,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5616,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6746 u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u63 Z3128 63),Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4312 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5706 u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u108 Z2217 108),Z6838,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3200⟩,⟨⟨(R Z189 u72 72),(R (R Z4736 u72 72) u87 87),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1410 26),Z6000,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7104,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3433⟩,⟨⟨(R Z506 u90 90),(R (R Z4902 u72 72) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6304,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2671 u20 20),Z7440,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3692⟩,⟨⟨Z708,Z5188,Z708,Z708⟩,⟨(R (R u102 Z1972 102) u104 104),Z6591,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u106 Z3003 106),(R Z7766 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1093 18),Z5784,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u108 Z2287 108),Z6933,(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u63 Z3244 63)⟩,⟨⟨Z247,(R Z4763 u72 72),Z247,Z247⟩,⟨Z1479,Z6060,Z1479,Z1479⟩,⟨(R u113 Z2528 113),Z7124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨Z567,(R Z4964 u87 87),Z567,Z567⟩,⟨Z1797,Z6412,Z1797,Z1797⟩,⟨(R u49 Z2719 49),(R Z7576 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨(R u15 Z732 15),(R (R Z5394 u86 86) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,Z6663,Z2029,Z2029⟩,(R u127 Z3061 127),(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4574,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5853,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2352,(R Z6980 u118 118),Z2352,Z2352⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4809 u72 72) u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1507 26),Z6124,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7169,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3572⟩,⟨⟨(R u108 Z611 108),Z5050,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1828,Z6491,Z1828,Z1828⟩,⟨(R u63 Z2826 63),(R Z7641 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩,⟨⟨Z758,(R Z5450 u87 87),Z758,Z758⟩,⟨(R Z2104 u42 42),(R Z6712 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u108 Z3105 108),(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4702,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z5871,Z1343,Z1343⟩,⟨Z2384,Z7057,Z2384,Z2384⟩,Z3327⟩,⟨⟨(R u65 Z440 65),(R Z4866 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z6164 u118 118),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2606 49),(R Z7360 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),Z5149,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1871,Z6539,Z1871,Z1871⟩,⟨(R u113 Z2940 113),Z7686,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z5646,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R u106 Z2172 106),Z6782,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3153 127),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4338 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,Z5764,Z1027,Z1027⟩,⟨Z2241,(R Z6881 u118 118),Z2241,Z2241⟩,Z3216⟩,⟨⟨(R u1 Z206 1),(R Z4743 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1428 84),Z6016,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2477 u44 44),Z7108,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3451⟩,⟨⟨(R u15 Z524 15),(R Z4918 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6319,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u84 Z2683 84),Z7450,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3701⟩,⟨⟨Z715,Z5192,Z715,Z715⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6599,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,Z3018,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),Z5788,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2301,Z6937,Z2301,Z2301⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z271 u38 38),(R Z4767 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1483,Z6079,Z1483,Z1483⟩,⟨(R u113 Z2532 113),Z7128,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩,⟨⟨(R Z588 u44 44),(R Z4999 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1811,Z6448,Z1811,Z1811⟩,⟨(R u113 Z2744 113),Z7585,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3762⟩,⟨⟨(R u15 Z738 15),(R (R Z5409 u86 86) u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z2038 40),Z6671,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3071,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4583,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5857 u120 120),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6990 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u40 Z360 40),(R (R Z4835 u72 72) u120 120),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u26 Z1517 26),Z6135,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2549 49),Z7295,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3589⟩,⟨⟨(R u15 Z622 15),(R Z5054 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1837 40),Z6500,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u40 Z2862 40),Z7649,(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3813⟩,⟨⟨(R u15 Z763 15),(R Z5471 u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2109,Z6727,Z2109,Z2109⟩,(R u108 Z3111 108),Z4120⟩⟩,⟨⟨⟨Z141,(R Z4710 u120 120),Z141,Z141⟩,⟨Z1371,Z5918,Z1371,Z1371⟩,⟨(R u102 Z2389 102),Z7069,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3357⟩,⟨⟨(R u65 Z449 65),(R (R Z4880 u72 72) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6244,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2623 113),Z7417,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3645⟩,⟨⟨Z686,Z5155,Z686,Z686⟩,⟨(R Z1896 u38 38),Z6556,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R Z7695 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5650 u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6806,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u127 Z3164 127),(R Z4264 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4356 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1071 u86 86) u87 87),Z5775,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6889,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3226⟩,⟨⟨(R u65 Z221 65),(R (R Z4748 u72 72) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1439 96),(R Z6024 u118 118),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2514 49),Z7114,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u79 Z544 79),(R Z4947 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1770,(R Z6343 u118 118),Z1770,Z1770⟩,⟨(R Z2694 u120 120),Z7478,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3722⟩,⟨⟨Z719,(R Z5362 u86 86),Z719,Z719⟩,⟨(R u40 Z1983 40),Z6619,(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R u63 Z3035 63),(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4468,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1273,(R Z5829 u120 120),Z1273,Z1273⟩,⟨Z2326,Z6959,Z2326,Z2326⟩,(R u127 Z3255 127)⟩,⟨⟨(R u102 Z291 102),(R (R Z4791 u72 72) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1494 u95 95),Z6092,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2536 113),Z7136,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3506⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨Z1815,Z6460,Z1815,Z1815⟩,⟨(R Z2774 u38 38),(R Z7595 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3767⟩,⟨⟨(R u79 Z744 79),(R Z5413 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z2048 40),(R Z6695 u118 118),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3086,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4676,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5863 u120 120),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u106 Z2375 106),(R Z6999 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u40 Z371 40),(R Z4844 u72 72),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u96 Z1529 96),Z6147,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2570 113),Z7331,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3595⟩,⟨⟨(R u79 Z645 79),(R Z5084 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 Z1852 108),Z6520,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u40 Z2873 40),(R Z7658 u118 118),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3826⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5505 u87 87),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u106 Z2116 106),Z6737,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3119,Z4138⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4722 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1389 u95 95),Z5960,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u102 Z2394 102),Z7078,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3378⟩,⟨⟨Z459,(R Z4893 u72 72),Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6260,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z7423,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3661⟩,⟨⟨Z691,Z5179,Z691,Z691⟩,⟨(R u102 Z1905 102),(R Z6564 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,Z7727,Z2965,Z2965⟩,Z3874⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z5671,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2180 106),Z6820,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3177,(R Z4296 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22261 ok22261)
