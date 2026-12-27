import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s38365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 6936723450620822208532) (lf 90117)) (node (lf 2214830105) (lf 131954482479200) (lf 8707809066472044118084) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 963886874261880876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 945860937054306354) (lf 1941733) (lf 1941733))) (node (node (lf 92368171745412) (lf 3318163) (lf 846767993437601828) (lf 92368171745412)) (node (lf 1053944579064422562) (lf 981863890047156240) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15906611341) (lf 8855392024062220468288) (lf 15906611341) (lf 15906611341)) (node (lf 16040943791) (lf 122610043633734) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 95668450738200) (lf 6936741474914936373286) (lf 1204243)) (node (lf 102816619585683) (lf 7600815248872875294748) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509879316) (lf 1098983321566609416) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105529) (lf 7748299118475156291592) (lf 2105529) (lf 2105529))) (node (node (lf 14698127515) (lf 138549404860460) (lf 1098997068280528946) (lf 14698127515)) (node (lf 1531963) (lf 8855220874082240544808) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 122607894986788) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 747674506507878412) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3440955) (lf 972875385979420692) (lf 1204363)) (node (lf 417827) (lf 702640713149677584) (lf 972892981789605962) (lf 417827)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 105015709139000) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3342701) (lf 846774590507466788) (lf 13624369291)) (node (lf 7315365933) (lf 819747494782369816) (lf 7315365933) (lf 7315365933)) (node (lf 999912930287337614) (lf 9298122896727891165262) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 115455096930384) (lf 7852679251) (lf 7852679251))) (node (node (lf 1220629) (lf 878297595318222876) (lf 8117450189224807006246) (lf 1220629)) (node (lf 3422855189) (lf 6715398554930970476572) (lf 3422855189) (lf 3422855189)) (node (lf 119311307415701) (lf 1004418175020449804) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298289549712696230074) (lf 6936723444023752441864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 1135002774548742190) (lf 8117459206319666413624) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 8855364989270316662824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 115461539381284) (lf 14832853149) (lf 14832853149)) (node (lf 17249050865) (lf 765688907835981836) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 846758099175309332) (lf 10000343173)) (node (lf 100617059360903) (lf 954842291477250064) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436399685) (lf 9298122879135705120814) (lf 5436399685) (lf 5436399685)) (node (lf 15906726091) (lf 122608163618876) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537279629) (lf 3539325) (lf 1062950674377408548) (lf 10537279629)) (node (lf 1071961176664260750) (lf 138546786959384) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 1080983764853325914) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980549875) (lf 1004423677276291154) (lf 16980549875) (lf 16980549875))) (node (node (lf 954848892909928580) (lf 878297596123529256) (lf 972880885014036522) (lf 954848892909928580)) (node (lf 65424633258023) (lf 8043708243428550230044) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 860285395295158292) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067180221) (lf 7231952413996934955016) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6936696433977169445004) (lf 1135009371618508858) (lf 9003074058645175894072) (lf 6936696433977169445004)) (node (lf 4362575917) (lf 927837185984806956) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600452128) (lf 860288695038050342) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195149) (lf 8707709956493916209164) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 9002920916466635718676) (lf 13355901063)) (node (lf 31338833158153) (lf 8855274904083629555728) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 9298113876334496874550) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 945863686705791044) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 864780748316999696) (lf 1062958370958917668) (lf 1187857)) (node (lf 4362444817) (lf 113256140750872) (lf 4362444817) (lf 4362444817)) (node (lf 8929206034056162730178) (lf 1004403881100640264) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 1098999263142862940) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188937) (lf 107214597963820) (lf 9002839868166017318962) (lf 31338296188937)) (node (lf 1515577) (lf 9298239962830412316700) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 118760074805268) (lf 51133398212635) (lf 51133398212635)) (node (lf 9335178535360133824700) (lf 118756383260680) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319067) (lf 963886881576763476) (lf 972892980850081852) (lf 1319067)) (node (lf 1135012671898730652) (lf 954865381221548076) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892547) (lf 118758665084970) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 747678904554389524) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 9002758786880050085908) (lf 155659)) (node (lf 2214797329) (lf 756683904919994384) (lf 1098997069488488516) (lf 2214797329)) (node (lf 1153027620231151800) (lf 1135023662652096556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1004423675128807474) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3473761) (lf 1062940778772611108) (lf 1006739467)) (node (lf 3020251173) (lf 9298239956233342550032) (lf 3020251173) (lf 3020251173)) (node (lf 129757137682572) (lf 9298122889031309770816) (lf 129757137682572) (lf 129757137682572)) (node (lf 8855513644349823500462) (lf 1098987168514957382) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570453523) (lf 105564055535640) (lf 7231952430489609371686) (lf 5570453523)) (node (lf 837769598262853778) (lf 8855193845887406506012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771155) (lf 666609717040283660) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389615707) (lf 747672307484622856) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 837765199141748782) (lf 972880885953560632) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 819747497601056808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 122608163455012) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 882782497342259212) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3375425) (lf 7231952420594004721684) (lf 1597587)) (node (lf 3020234789) (lf 6715371526736136437776) (lf 120960775323728) (lf 3020234789)) (node (lf 1630279) (lf 7600923345159537033262) (lf 1630279) (lf 1630279)) (node (lf 1892521) (lf 118760075100216) (lf 1892521) (lf 1892521))) (node (node (lf 15944059559947) (lf 3506545) (lf 945853783786012708) (lf 15944059559947)) (node (lf 59926403915789) (lf 92365419511832) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223439) (lf 1135020364117311566) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 14967046224) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946361877) (lf 878307490923020316) (lf 1098997067475222566) (lf 1946361877)) (node (lf 4094107669) (lf 8855220867485170778140) (lf 4094107669) (lf 4094107669)) (node (lf 134705007206549) (lf 1004423672578670604) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366109) (lf 972868788104249352) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 878307492667850806) (lf 9002920936257845018680) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 8855392010868080934952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 14496292900) (lf 139103053717661) (lf 139103053717661)) (node (lf 17248952513) (lf 8707664920497642422284) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 8707709960891962720276) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1134986279256424464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1477224662940811272) (lf 9298239972726016966702) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16846250187) (lf 990896933999181884) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 107212047581200) (lf 909830483788398628) (lf 3154255887)) (node (lf 4362461229) (lf 1080959575597105176) (lf 4362461229) (lf 4362461229)) (node (lf 102158438002440724053245970) (lf 105013293342740) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547861) (lf 1098993765584724050) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 927848736896958504) (lf 972885283060613162) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 7896161312436369653788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 1004403881905946644) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 9002839845076273135624) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414155484147122316) (lf 981890282822516800) (lf 8707746011679214305340) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 1080959575597105196) (lf 68723839311917) (lf 68723839311917)) (node (lf 843877) (lf 1004423674323501094) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 8707745985290935238668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677795335) (lf 3359063) (lf 1098959680724140052) (lf 1677795335)) (node (lf 11342766217) (lf 8043645186436697161744) (lf 11342766217) (lf 11342766217)) (node (lf 129207314800843) (lf 7822284280641524072506) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 122610043617348) (lf 16980517101) (lf 16980517101))) (node (node (lf 44531361882121) (lf 954870333050617872) (lf 115454224498724) (lf 44531361882121)) (node (lf 7583834153) (lf 116554675683352) (lf 7583834153) (lf 7583834153)) (node (lf 8929206034056095482002) (lf 1004413776705437704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896665) (lf 630578717038575624) (lf 16577896665) (lf 16577896665))) (node (node (lf 10330428896601853558792) (lf 105564055535660) (lf 9002857882564526833714) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 864783491727196200) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139091) (lf 1004423673115541524) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 990910674404868104) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 1080980471888609364) (lf 9003002003250161090620) (lf 1826977)) (node (lf 532543) (lf 927847081589604396) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1098971775352168490) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 846758097832935444) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 8707628896098669903892) (lf 1138821)) (node (lf 6509830161) (lf 954842291477086224) (lf 118760544010310) (lf 6509830161)) (node (lf 565315) (lf 119853210615852) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3162467) (lf 891806189405683748) (lf 5033517067)) (node (lf 24741897609229) (lf 864776894657298456) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 1080969471202164800) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 1004418179181199434) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013707411) (lf 117660831105048) (lf 9002839861568947552294) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 864776894657429532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 122604942032908) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 846751500763168776) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 927848737299611694) (lf 882806687403638840) (lf 15944730714125)) (node (lf 103916399648923) (lf 7600923341861002149928) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718556701) (lf 108864469516324) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 1062926485121433612) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 7748461254658811691028) (lf 2483101701)) (node (lf 1368103) (lf 756683908678221840) (lf 1098997070428012626) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 864786792409727022) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131956832239784) (lf 1062972119954849848) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 9887652997286160605194) (lf 3252619) (lf 846777889042399268) (lf 9887652997286160605194)) (node (lf 61026049810471) (lf 102258474057752) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412305) (lf 9298140914424935563348) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 129757338239056) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704458261) (lf 107212853477404) (lf 7231952432688632627242) (lf 5704458261)) (node (lf 7852204053) (lf 7822257242551085383708) (lf 7852204053) (lf 7852204053)) (node (lf 9003002018649834406036) (lf 1099000914021089292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672658419804) (lf 765686708812726280) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 107214598307894) (lf 1098979471933440056) (lf 88521223348365)) (node (lf 35738222026781) (lf 981877084186689576) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 129755190755364) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 828739302619283468) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 972885281584218132) (lf 4765048839)) (node (lf 2751782949) (lf 7600842263873569800208) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 864791190456238134) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 891820491177246788) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956871) (lf 878294295977984016) (lf 1062952873400696868) (lf 9731956871)) (node (lf 3154452497) (lf 954865381221548056) (lf 3154452497) (lf 3154452497)) (node (lf 133605092925651) (lf 120959097626716) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798647) (lf 129756869156972) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642899) (lf 92369916264488) (lf 1062968270724628522) (lf 14429642899)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 891794096455729172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527069) (lf 8707709954294892953608) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270351) (lf 1080969474624847936) (lf 8707755018878469062716) (lf 270351)) (node (lf 8389107741) (lf 927841584031383596) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1004400584847409194) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 118756651696140) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751602697) (lf 3539287) (lf 990910675210174484) (lf 2751602697)) (node (lf 32438747504683) (lf 8043708236831480463376) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906463941) (lf 954865382027067450) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 1062957271447494724) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 107212048171024) (lf 134148203872292) (lf 79724190736521)) (node (lf 11216124835161132335144) (lf 119853210615832) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 51132995624981) (lf 1004418174752014344) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577667257) (lf 8707493781512778776584) (lf 16577667257) (lf 16577667257))) (node (node (lf 1946378259) (lf 113262784528428) (lf 972886383109128242) (lf 1946378259)) (node (lf 4362543129) (lf 981877083783659560) (lf 4362543129) (lf 4362543129)) (node (lf 138003407855771) (lf 1099000914557960212) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 666609713080860684) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 117660831187030) (lf 909834882237677636) (lf 1826971)) (node (lf 1581247) (lf 105559559241772) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 1004406082942500914) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 81369229459476) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 7231925398996240449556) (lf 1138823)) (node (lf 12953329809) (lf 702640709660016656) (lf 9002956972751445442630) (lf 12953329809)) (node (lf 1614019) (lf 138546787385388) (lf 1614019) (lf 1614019)) (node (lf 1892519) (lf 882806688410271800) (lf 1892519) (lf 1892519))) (node (node (lf 13624254603) (lf 3178861) (lf 990885382684229668) (lf 13624254603)) (node (lf 4094009381) (lf 1080949679992307736) (lf 4094009381) (lf 4094009381)) (node (lf 131405532717255) (lf 954876377143345230) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 1004423676739420234) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 878294296783290396) (lf 8117414160427787976742) (lf 12013756563)) (node (lf 7852204083) (lf 981870486713892892) (lf 7852204083) (lf 7852204083)) (node (lf 121510599237829) (lf 1004413776973873164) (lf 121510599237829) (lf 121510599237829)) (node (lf 16846315707) (lf 1062924286098178056) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 95668451147822) (lf 9002893914660080746552) (lf 51131384569877)) (node (lf 138001394393243) (lf 864783493874843688) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853205) (lf 111057050353700) (lf 14832853205) (lf 14832853205)) (node (lf 8657969249) (lf 6789167508031340363788) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 9002839851673342902292) (lf 2483200005)) (node (lf 100617059377319) (lf 819734300642869264) (lf 1099008065946943596) (lf 100617059377319)) (node (lf 963883583311200390) (lf 9298086850338686091310) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 882810542942093372) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 3375485) (lf 101160438923300) (lf 9731940491)) (node (lf 131403384971407) (lf 117653515894808) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 981902372954128470) (lf 7583965201) (lf 7583965201)) (node (lf 9224480056519836713138) (lf 118761349439570) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 92369915838504) (lf 9002839863767970807850) (lf 85771907383428)) (node (lf 7852040213) (lf 864776896805077020) (lf 7852040213) (lf 7852040213)) (node (lf 1761367) (lf 860278798225293332) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 801715505831755784) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386137229) (lf 864793393975787578) (lf 1062968271664152632) (lf 103914386137229)) (node (lf 8389107771) (lf 9298239969427482083368) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 134148203995172) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 7231970430594467725324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 972886381095862292) (lf 13355786375)) (node (lf 2751782921) (lf 7084369458605781860368) (lf 2751782921) (lf 2751782921)) (node (lf 12175328519691862294538) (lf 7896161326730020814902) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314407980) (lf 107757508788287) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 1062957271447273508) (lf 13892706443)) (node (lf 7583686673) (lf 981890277923356696) (lf 7583686673) (lf 7583686673)) (node (lf 133604958691475) (lf 105012487553032) (lf 133604958691475) (lf 133604958691475)) (node (lf 2023639) (lf 134154915053663) (lf 2023639) (lf 2023639))) (node (node (lf 963870385950048390) (lf 1135014319756378152) (lf 828760193340211250) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 8855419025868775440412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384981) (lf 122605479264276) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345131228) (lf 8117450172732132589576) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778267) (lf 113260637192270) (lf 118759872921660) (lf 778267)) (node (lf 139100906021021) (lf 100062001020972) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 882810541734133802) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 990910674673303564) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92918464454789) (lf 3490139) (lf 9003001981259928535060) (lf 92918464454789)) (node (lf 102816082649227) (lf 954842292282884112) (lf 102816082649227) (lf 102816082649227)) (node (lf 15906463885) (lf 9298086860234290741312) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 945864779774967878) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 107212852920344) (lf 129756868476964) (lf 79724123619464)) (node (lf 1466419) (lf 756690502258327580) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 990866691188293640) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007257) (lf 6567707497755597504520) (lf 2007257) (lf 2007257))) (node (node (lf 6107389979) (lf 10939531308) (lf 1062947375842721842) (lf 6107389979)) (node (lf 12953526455) (lf 7084333443002902364200) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 122606955348004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 666609716033650700) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 119859854442586) (lf 1062957271447371844) (lf 1564815)) (node (lf 1581121) (lf 981897974504865836) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1004411580500721714) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 1062930883167944724) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 7453232284685629177876) (lf 155653)) (node (lf 2214830097) (lf 138549404860512) (lf 9002956971651933814852) (lf 2214830097)) (node (lf 106115557171361) (lf 981901273039798316) (lf 106115557171361) (lf 106115557171361)) (node (lf 2007269) (lf 118760075051058) (lf 2007269) (lf 2007269))) (node (node (lf 92368641532038) (lf 3375457) (lf 91264834125860) (lf 92368641532038)) (node (lf 1053937981793255562) (lf 9298140877041540218896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129757137682628) (lf 9298113881832055013440) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040911055) (lf 1004423676470984774) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 107214061027352) (lf 6789203551122010554406) (lf 1812111379)) (node (lf 133603213631667) (lf 7822176177757792567324) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509764628) (lf 1098953083654496264) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1777849) (lf 972858892499451912) (lf 1777849) (lf 1777849))) (node (node (lf 12550627475) (lf 138551552344108) (lf 9003001997752602951730) (lf 12550627475)) (node (lf 33539064487979) (lf 9297942731852075089960) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555816989) (lf 103358321360932) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 765688905285795852) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3506491) (lf 8707664924895688933396) (lf 1335435)) (node (lf 1368227) (lf 8855139796094808195088) (lf 1098997069891141706) (lf 1368227)) (node (lf 11953940565910645915652) (lf 9297978763947629002798) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 122607895183416) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3285391) (lf 882803388063301668) (lf 13624500363)) (node (lf 7315234829) (lf 864783491727163416) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770998050958) (lf 981897974907617358) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 122609640030288) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677893651) (lf 878301993364799516) (lf 118758396526630) (lf 1677893651)) (node (lf 7852154917) (lf 7084333436405832597532) (lf 7852154917) (lf 7852154917)) (node (lf 134704738771093) (lf 118760074739724) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 7231871349203642138632) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 1135014320159031342) (lf 8707755016679445807160) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 9298086847040151207976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766813) (lf 115455096930340) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050817) (lf 972870987395973132) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 7748479269057321205780) (lf 13221568645)) (node (lf 127005875364007) (lf 963849490866208784) (lf 127005875364007) (lf 127005875364007)) (node (lf 4765294601) (lf 981880382721572910) (lf 4765294601) (lf 4765294601)) (node (lf 15906726059) (lf 1004418178241675324) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3359103) (lf 1098979471933243428) (lf 10537246853)) (node (lf 1071961176664227982) (lf 864786790262095896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 1135026961187078234) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662549) (lf 1062964968028889170) (lf 16443662549) (lf 16443662549))) (node (node (lf 116558702747780) (lf 878301994170105896) (lf 8117414162626811232298) (lf 116558702747780)) (node (lf 93694038668630720082395158) (lf 927827291588378652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 1004400583371014164) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067049149) (lf 7305739390291907379208) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117288054694580748428) (lf 927848738507571264) (lf 882808886426894396) (lf 8117288054694580748428)) (node (lf 4362575901) (lf 954858784151683116) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450695200) (lf 1004403883113906214) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 9002857861673805905932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 945837291111841812) (lf 13356032135)) (node (lf 3825541129) (lf 7600923328666862616592) (lf 3825541129) (lf 3825541129)) (node (lf 15772377291) (lf 963870382258569270) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 945863680263340100) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973581) (lf 878307490117713936) (lf 1098987168514752548) (lf 1140973581)) (node (lf 7583834157) (lf 1080977167783411736) (lf 7583834157) (lf 7583834157)) (node (lf 8043744303020015894674) (lf 882780300131205128) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 1099000919389798492) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 102265520603180) (lf 846774591849726002) (lf 84626873552489231146975240)) (node (lf 4362543159) (lf 783718697226567720) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961242) (lf 118757188689940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 1098953083654373384) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319063) (lf 981901280086278228) (lf 990910677894529084) (lf 1319063)) (node (lf 1135012671898730652) (lf 102261024309292) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 122610043404330) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 765693303332306964) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 6567806583544469602324) (lf 286739)) (node (lf 4362346521) (lf 79167790186512) (lf 8707854102468317904964) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 117654187327532) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547845) (lf 1062972119552196658) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3490145) (lf 828755793682972708) (lf 2885787659)) (node (lf 4094009387) (lf 756690501989793816) (lf 4094009387) (lf 4094009387)) (node (lf 1062970471896088716) (lf 981890278326222912) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385))) (node (node (lf 82814444134824463330082835) (lf 107215269134360) (lf 7305739406784581795878) (lf 82814444134824463330082835)) (node (lf 1089973376620322978) (lf 783712100156801052) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311307530389) (lf 1004384090159480844) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615675) (lf 765686706262540296) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 864786796906020910) (lf 8707709980683172020280) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 8855256902879259574312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 107764957872164) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 891789696731217932) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7305739396888977145876) (lf 7158066364012550996100)) (node (lf 3020201989) (lf 7084306408210998558736) (lf 129756868477008) (lf 3020201989)) (node (lf 5839118407) (lf 7822284274044454305838) (lf 5839118407) (lf 5839118407)) (node (lf 1974501) (lf 118759604609080) (lf 1974501) (lf 1974501))) (node (node (lf 24740957921293) (lf 3178869) (lf 118759201587236) (lf 24740957921293)) (node (lf 59927477723149) (lf 1080956277062172696) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965263) (lf 963886874932985940) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 120952655151184) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 927848736091652124) (lf 6789203553321033809962) (lf 46731190542357)) (node (lf 7852236857) (lf 7822239228152575868956) (lf 7852236857) (lf 7852236857)) (node (lf 134704470204565) (lf 1062972117002059788) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366077) (lf 9002758780282980319240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186389) (lf 954870335600754742) (lf 118759604486200) (lf 103914386186389)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 14967046180) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 9002812825677532119052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3244363) (lf 9002857866071852417044) (lf 1105927)) (node (lf 8486322021408760414342) (lf 6715398548333900709904) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 180324605132808) (lf 7822257256844736544822) (lf 180324605132808) (lf 180324605132808)) (node (lf 16846250155) (lf 1062954528037240892) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 103359462211620) (lf 5301739535)) (node (lf 3154485265) (lf 864791188308672536) (lf 3154485265) (lf 3154485265)) (node (lf 102158438020455122562727954) (lf 107764958093380) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461525) (lf 1099000918718709842) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838659603) (lf 954870334661230632) (lf 891806190077001770) (lf 5838659603)) (node (lf 101717107957927) (lf 8043735265026314502172) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 882810540257738772) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653533) (lf 846751502105542664) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615890572) (lf 981891934036115520) (lf 891816085681651772) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 1135002771930857516) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1098983323579875366) (lf 876645) (lf 876645)) (node (lf 3424531) (lf 972886380558991372) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1677795333) (lf 3424599) (lf 972892978165727252) (lf 1677795333)) (node (lf 12416524425) (lf 864770299735310352) (lf 12416524425) (lf 12416524425)) (node (lf 129206509461643) (lf 8855301948771138011194) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484325) (lf 990899676537126980) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957261) (lf 963877532305375248) (lf 14496170020) (lf 5435957261)) (node (lf 7583637521) (lf 1080980466318344216) (lf 7583637521) (lf 7583637521)) (node (lf 1744981) (lf 74773166686216) (lf 1744981) (lf 1744981)) (node (lf 16577896633) (lf 6272523563778688778248) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330428900450345598984) (lf 105557613084716) (lf 882803388868755506) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 927833887449907240) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 1062972117538930708) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 1062968268442927112) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 1135023667417153620) (lf 9003074060844199149628) (lf 1269911)) (node (lf 516155) (lf 954868679756480556) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1099000916034355242) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 882786895388770324) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 9002776801278559600660) (lf 1204357)) (node (lf 6510092321) (lf 79171279847440) (lf 1098987168514834502) (lf 6510092321)) (node (lf 581699) (lf 1080983764853276716) (lf 581699) (lf 581699)) (node (lf 1958119) (lf 860290895269298232) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 3228003) (lf 93463857414180) (lf 9597722763)) (node (lf 59926403964965) (lf 954848888546885656) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 1135012667535917120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8657969233) (lf 118760813355082) (lf 8657969233) (lf 8657969233))) (node (node (lf 14161191059) (lf 13087014936) (lf 7231970444888118886438) (lf 14161191059)) (node (lf 4094107699) (lf 927827290380140572) (lf 4094107699) (lf 4094107699)) (node (lf 134704470319301) (lf 1004396184787566604) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599003) (lf 891787497707962376) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069837) (lf 963877534318641198) (lf 7748515317645549535288) (lf 51129237069837)) (node (lf 138001394393267) (lf 7822284270745919422504) (lf 138001394393267) (lf 138001394393267)) (node (lf 12839492374438441861204) (lf 108858027065380) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067569) (lf 1098955282677268492) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 972878684514353172) (lf 1409392645)) (node (lf 30239724216359) (lf 8855193839290336739344) (lf 8707854110164899299410) (lf 30239724216359)) (node (lf 127008023109831) (lf 8855301942174068244526) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1098983324787834936) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 882806686598234148) (lf 9887652997285959254020)) (node (lf 91277957943849737030778894) (lf 105557411594264) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 1080980466318442580) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 134153237332048) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704491029) (lf 1080953531236483100) (lf 828755795293700138) (lf 5704491029)) (node (lf 4093943829) (lf 8855274910680699322396) (lf 4093943829) (lf 4093943829)) (node (lf 9002984002601856041108) (lf 105013292859412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672658419772) (lf 972870987127537672) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638229) (lf 1080963977066709046) (lf 972892980581646392) (lf 103914654638229)) (node (lf 68723839311931) (lf 8855419032465845207080) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 129749620613156) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 972878683977482252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 8117450179329202356244) (lf 9597689991)) (node (lf 31338833174565) (lf 7822203192758487072784) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519692063694914) (lf 8855301946572114755638) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930605) (lf 891820484734795844) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745239183) (lf 89619861700624) (lf 1098981670956531748) (lf 11745239183)) (node (lf 7583686697) (lf 927847081589604376) (lf 7583686697) (lf 7583686697)) (node (lf 118211795902611) (lf 134153237332063) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 129756868477023) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 107213658783784) (lf 1098997067743658026) (lf 12282159239)) (node (lf 100617327796375) (lf 963856088607408156) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1004411578487455764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664527037) (lf 882780299124572168) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 778273) (lf 1080971125838446656) (lf 972888582803505212) (lf 778273)) (node (lf 68723570745373) (lf 954863182198259756) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 860288695306485802) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 990868890010124300) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2751668233) (lf 3359067) (lf 1062968269248233492) (lf 2751668233)) (node (lf 90068884532267570048622626) (lf 927820694518611984) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13624713357) (lf 7822347334334842257472) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 1098986074036666436) (lf 7584210991) (lf 7584210991))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 118761349333028) (lf 88520417976457)) (node (lf 11216124825265393434640) (lf 1135026961187029016) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 64327135158341) (lf 118760074706952) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105589) (lf 666607514057605128) (lf 2105589) (lf 2105589))) (node (node (lf 1946378251) (lf 116561319460908) (lf 9002902918560800620594) (lf 1946378251)) (node (lf 3825541145) (lf 92365419544616) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675210) (lf 105014500835364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 6272559594774731063308) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 1080981571400237142) (lf 972888583340376132) (lf 1237135)) (node (lf 1564859) (lf 1080969471201902636) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 882810542271004722) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 945837291111481364) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 7305712375291212873748) (lf 1204359)) (node (lf 303139) (lf 6420169578360718196752) (lf 990910678565617734) (lf 303139)) (node (lf 1630403) (lf 1135039055815114796) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004410481391730744) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3244397) (lf 1062942977795899428) (lf 11476787339)) (node (lf 3020201997) (lf 1134992876326060056) (lf 3020201997) (lf 3020201997)) (node (lf 113813078204559) (lf 9298113889528636407886) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 1062972121162809418) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161240211) (lf 89620667007004) (lf 8707709970787567370278) (lf 14161240211)) (node (lf 4094058533) (lf 85768349777948) (lf 4094058533) (lf 4094058533)) (node (lf 134705007239381) (lf 76972189941772) (lf 134705007239381) (lf 134705007239381)) (node (lf 16846250203) (lf 1098953083654012936) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 107214061436974) (lf 891813886658396216) (lf 51131384569869)) (node (lf 102816351084699) (lf 8855301938875533361192) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766869) (lf 122609103093796) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657969217) (lf 6936741460621285212172) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 7231970434992514236436) (lf 4630683653)) (node (lf 96218610196615) (lf 837748699420786704) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177349128326) (lf 8043735274921919152174) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 882808887433527356) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246859) (lf 3391869) (lf 945857082320945188) (lf 10537246859)) (node (lf 131403384938639) (lf 119852807585816) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 9298140915524447191126) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 122610043732050) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 92363473387560) (lf 7231970447087142141994) (lf 954848892909928580)) (node (lf 11363716799950966112276) (lf 8855301932278463594524) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12617996332616565440534) (lf 1004393986301149204) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105067245789) (lf 972875385174114312) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 878307492936286266) (lf 1098997068683182136) (lf 121506572181645)) (node (lf 33539064438813) (lf 819750793317302316) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 134155384815652) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 7305757406889440149516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 8117459186528457113620) (lf 11208351879)) (node (lf 31338833174537) (lf 8855256889685120040976) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 8043735279319965663286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590572) (lf 107764957970500) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 1098986069003108388) (lf 11745222791)) (node (lf 4362444841) (lf 105559559241752) (lf 4362444841) (lf 4362444841)) (node (lf 133605361377491) (lf 74773166325768) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023607) (lf 134155385634932) (lf 2023607) (lf 2023607))) (node (node (lf 31337759301653) (lf 95668450738220) (lf 972878686527619122) (lf 31337759301653)) (node (lf 9076653869361651925142) (lf 9298140883638609985564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376788) (lf 945860935041040404) (lf 14564376788) (lf 14564376788)) (node (lf 9445872513900345131196) (lf 891787498379329544) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188431) (lf 113262784675918) (lf 990895278289190972) (lf 188431)) (node (lf 139101174472861) (lf 1080963973643681836) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876131) (lf 1004413778987139114) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 1062968268711362572) (lf 3391773) (lf 3391773)))) (node (node (node (lf 756683911430455428) (lf 3178845) (lf 9003074038853966594068) (lf 756683911430455428)) (node (lf 129205167055019) (lf 8855391997673941401616) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611397) (lf 7896161332227578953792) (lf 15906611397) (lf 15906611397)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 87970662170764) (lf 107213658325016) (lf 134154915053604) (lf 87970662170764)) (node (lf 3959873587) (lf 6420223628153316507676) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 1004423672310235144) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007225) (lf 6789068426640514777096) (lf 2007225) (lf 2007225))) (node (node (lf 10537361555) (lf 13087014956) (lf 1098976173398556722) (lf 10537361555)) (node (lf 12416639145) (lf 7600842277067709333544) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 105015306240036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 972858892767887372) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 1080983768276009050) (lf 1098986069003206724) (lf 1826959)) (node (lf 4362575929) (lf 113256140750892) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 1004413779524010034) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 1098959680723779604) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 972868788909555732) (lf 286725)) (node (lf 4362346525) (lf 138551552344160) (lf 990910678431400004) (lf 4362346525)) (node (lf 141300197728441) (lf 116554675683372) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876165) (lf 118759201955890) (lf 1876165) (lf 1876165))) (node (node (lf 92368641532036) (lf 3408225) (lf 945847186716147748) (lf 92368641532036)) (node (lf 1053944578863022218) (lf 1080943082923098128) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120959836651660) (lf 963875879816708160) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040911023) (lf 1062958370959122502) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422724115) (lf 100066497314840) (lf 6936777503711955402790) (lf 3422724115)) (node (lf 133602945163411) (lf 7895963154052764991516) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510599237843) (lf 1099000913752653832) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153056760913395896) (lf 8117233999950018412552) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698111123) (lf 819750800632234030) (lf 9003074055346641010738) (lf 14698111123)) (node (lf 94902964506261946789871642) (lf 7084369471799921393704) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605909) (lf 105015977410596) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023647) (lf 828739301008506892) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3522875) (lf 9002812830075578630164) (lf 1597579)) (node (lf 1400995) (lf 756683905188560912) (lf 118761349333072) (lf 1400995)) (node (lf 14295801989) (lf 7084387489496965791790) (lf 14295801989) (lf 14295801989)) (node (lf 1974503) (lf 945857083193573432) (lf 1974503) (lf 1974503))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 891810587452260388) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 927833887449874456) (lf 33538124849165) (lf 33538124849165)) (node (lf 1071978770998018190) (lf 9298140911126400680014) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 14497079376) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 837759151358033948) (lf 1062940778772955174) (lf 46730922074131)) (node (lf 7852154901) (lf 7895990175650529263644) (lf 7852154901) (lf 7852154901)) (node (lf 134705007206597) (lf 118756651819020) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732084845) (lf 7305658325498614562824) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663780156267462668) (lf 878304194132918326) (lf 9002902921859335503928) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 8043735271623384268840) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 122609640030244) (lf 16980353237) (lf 16980353237)) (node (lf 2105585) (lf 8707628891700623392780) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 972880883537641492) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 79171280011280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436399625) (lf 1080959575597514798) (lf 5436399625) (lf 5436399625)) (node (lf 16040943819) (lf 118760075132988) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3383707) (lf 882808885621522468) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 954858784151683096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63227757748243) (lf 9298239996915272777818) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549861) (lf 1062972121699680338) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 864783498371137576) (lf 8707709972986590625834) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8855364982673246896156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 860288693830090772) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719085) (lf 828737103596027912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414157133615939732) (lf 954870336271843392) (lf 972885284268572732) (lf 8117414157133615939732)) (node (lf 8389140541) (lf 963865983540641836) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095471648) (lf 882796792805621798) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 882782498147827724) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 118757188567060) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 7822284257551779889168) (lf 101716168335497) (lf 101716168335497)) (node (lf 14698504331) (lf 981884780768084022) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091621) (lf 1004418178778546244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973577) (lf 927831143100301328) (lf 111056043720740) (lf 1140973577)) (node (lf 7583670289) (lf 1135020364117164056) (lf 7583670289) (lf 7583670289)) (node (lf 8929188018558074372242) (lf 891787499385962504) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 1099008059235991647) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 107214866432044) (lf 972880885550907442) (lf 10330320810210796666888)) (node (lf 3825655849) (lf 819747494782402600) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357895706) (lf 122610043224084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 972892977360420872) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 116559172075604) (lf 1062968271932588092) (lf 1319055)) (node (lf 138551150198940) (lf 1080966172666970156) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990891) (lf 1004423674591936554) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 801722100888141844) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 6936741465019331723284) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 783705503086870544) (lf 9003002007648207601732) (lf 6509830169)) (node (lf 1153027620231151776) (lf 1080981565829988396) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 1098983324385181746) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3514795) (lf 846770192460890148) (lf 5033271307)) (node (lf 3020251149) (lf 85764859985944) (lf 3020251149) (lf 3020251149)) (node (lf 129757137633420) (lf 8855419045659984740416) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211053) (lf 111057050402890) (lf 7584211053) (lf 7584211053))) (node (node (lf 10134659219) (lf 113262784528408) (lf 828753596270444582) (lf 10134659219)) (node (lf 1089971177395601554) (lf 819740897712635932) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785989) (lf 105012755988492) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 801715503818375176) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 9002857885863061717048) (lf 8043618171440365453450)) (node (lf 94905178124557991190806554) (lf 7822257249148155150376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767837) (lf 107758515421220) (lf 53332555767837) (lf 53332555767837)) (node (lf 1827007) (lf 76971182948364) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1089541) (lf 3440961) (lf 7453313349478921994260) (lf 1089541)) (node (lf 6778363941) (lf 7600815242275805528080) (lf 134154915053648) (lf 6778363941)) (node (lf 5302181895) (lf 7896071250339426730030) (lf 5302181895) (lf 5302181895)) (node (lf 1876137) (lf 122610043519032) (lf 1876137) (lf 1876137))) (node (node (lf 9887580933094851559428) (lf 3277173) (lf 990889780730806308) (lf 9887580933094851559428)) (node (lf 1433647) (lf 95660598984728) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 981901273442500692) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 122610311200848) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893637) (lf 954870333855924252) (lf 6936777505910978658346) (lf 1677893637)) (node (lf 3825508373) (lf 819740900531290140) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406084) (lf 1098983321835044876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329235005) (lf 6789167505832317108232) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 963877534855512118) (lf 990893079265935416) (lf 121506572230805)) (node (lf 4362575931) (lf 963862685677174824) (lf 4362575931) (lf 4362575931)) (node (lf 1135028616763703452) (lf 120959097602084) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3187075) (lf 6936804511016068513804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 882786896194338836) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 6862972500923845558288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 180325276237832) (lf 7822284278442500816950) (lf 180325276237832) (lf 180325276237832)) (node (lf 15772246187) (lf 1098983325056270396) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 118759872757796) (lf 5301985295)) (node (lf 7583686701) (lf 100062001020952) (lf 7583686701) (lf 7583686701)) (node (lf 102158438020456222074355730) (lf 115461539487826) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135041812513980628) (lf 120960775348316) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838921751) (lf 963877533915988008) (lf 118758664962090) (lf 5838921751)) (node (lf 135802102669491) (lf 954848889352650780) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 882786897200971796) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653501) (lf 972880882732335112) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270363) (lf 105564055797824) (lf 972886383780216892) (lf 270363)) (node (lf 4094009373) (lf 837769590141796396) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 1098969576328912934) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 8707754992490189996044) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3473751) (lf 8117513229723985657876) (lf 22541666230281)) (node (lf 101166412513416) (lf 8855301925681393827856) (lf 101166412513416) (lf 101166412513416)) (node (lf 8634058124478159274122) (lf 9298023806540972556346) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 1004423676336767044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5435957257) (lf 981891930814890000) (lf 120952453726244) (lf 5435957257)) (node (lf 7583834129) (lf 117654187327512) (lf 7583834129) (lf 7583834129)) (node (lf 51132995625029) (lf 122604673957896) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023641) (lf 6936606350433440595976) (lf 2023641) (lf 2023641))) (node (node (lf 10330428900450345582600) (lf 107215269134380) (lf 972885283597484082) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 954855485616783400) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139083) (lf 1098983322371915796) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 1098997065461956616) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 981902379597906006) (lf 891820483728162884) (lf 1269903)) (node (lf 516151) (lf 963875879145439276) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 860288695843356722) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 891794094777729044) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 6789203541226405904404) (lf 1335429)) (node (lf 10805813393) (lf 1080943082922508304) (lf 972892981521170502) (lf 10805813393)) (node (lf 614467) (lf 1135026961187029036) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 1004406083345154104) (lf 2023655) (lf 2023655))) (node (node (lf 10403029131) (lf 3260771) (lf 945849385739436068) (lf 10403029131)) (node (lf 59927477723179) (lf 981870486713761816) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 9298239982621621616704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 118760812568650) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013723795) (lf 131952334995480) (lf 7305757421183091310630) (lf 12013723795)) (node (lf 3825623077) (lf 954848888547016732) (lf 3825623077) (lf 3825623077)) (node (lf 117112149942421) (lf 1004403881369075724) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 74772159692808) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 981880387217866798) (lf 972885284000137272) (lf 33537050976269)) (node (lf 103916399583387) (lf 7896071247040891846696) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839366271999406669852) (lf 122608834625572) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8658067553) (lf 6936723446222775697420) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 8117396136133673811988) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 9297915697060171284496) (lf 9003002015344788996178) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 9298023799943902789678) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449976939) (lf 1098979471933562936) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652997286160605188) (lf 3187075) (lf 891813885987192868) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 113254932512792) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096337) (lf 1135023662652194900) (lf 7584096337) (lf 7584096337)) (node (lf 16846315699) (lf 134148203995216) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670547) (lf 1080971123422527516) (lf 972878685990748202) (lf 117108525670547)) (node (lf 7852236837) (lf 9297996768450533867548) (lf 7852236837) (lf 7852236837)) (node (lf 9003002017000365523092) (lf 81370236092436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658288700) (lf 8707628889501600137224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 1080971125167358006) (lf 9002956965054864048184) (lf 121506840682645)) (node (lf 4094124077) (lf 1080956277062631464) (lf 4094124077) (lf 4094124077)) (node (lf 778327) (lf 129757338239012) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 8707691942095406694412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 8707745989688981749780) (lf 10134560903)) (node (lf 22542605918217) (lf 783705506442493968) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 9298023804341949300790) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 1004411581708681284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 107212047745040) (lf 107757508788260) (lf 13892722831)) (node (lf 4362461201) (lf 954868679756480536) (lf 4362461201) (lf 4362461201)) (node (lf 133605361361107) (lf 1004379691844468744) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023667) (lf 129757339123820) (lf 2023667) (lf 2023667))) (node (node (lf 14429642887) (lf 1080956280485314600) (lf 9003074050948594499626) (lf 14429642887)) (node (lf 135801968418983) (lf 9298122869240100470812) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1004413777510744084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664395965) (lf 7748515291257270468616) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221207) (lf 1135012670153392192) (lf 8117477222917199183932) (lf 221207)) (node (lf 106115557187741) (lf 963870381587218476) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 1004403883382341674) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 1062926485121794060) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 1098997066267262996) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 8855364976076177129488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611403) (lf 927847082797678656) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 1098986069003329604) (lf 7449731119) (lf 7449731119))) (node (node (lf 720655664502898824) (lf 1080971122617221136) (lf 1062964968028782628) (lf 720655664502898824)) (node (lf 11216124835161132335120) (lf 131948912312344) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 46734814781461) (lf 118756383383560) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248985305) (lf 6124985639985762959368) (lf 17248985305) (lf 17248985305))) (node (node (lf 3959660571) (lf 117660831105068) (lf 9002920932959310135346) (lf 3959660571)) (node (lf 35737953443865) (lf 1080956277062205480) (lf 35737953443865) (lf 35737953443865)) (node (lf 8191345281055680184474) (lf 122606686879780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 6789068428839538032652) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 1135024766928781398) (lf 118760409792580) (lf 1564823)) (node (lf 1564855) (lf 1135012667535654956) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 882803389875388466) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 118757188206612) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 801722102901522452) (lf 1335431)) (node (lf 319523) (lf 7084252365015470014480) (lf 9003002008747719229510) (lf 319523)) (node (lf 1663171) (lf 7084369475098456277038) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004411580903374904) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3260781) (lf 1098971775351734308) (lf 13624270987)) (node (lf 7315234853) (lf 92361929850904) (lf 7315234853) (lf 7315234853)) (node (lf 131405532684431) (lf 963883576398102606) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 1098989367538212938) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 107212853051420) (lf 882796791798988838) (lf 14161436819)) (node (lf 4094058517) (lf 1080949679992438812) (lf 4094058517) (lf 4094058517)) (node (lf 121510599237781) (lf 122604942393356) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846250171) (lf 6567788562548890320904) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 1080959579020197934) (lf 7748524324844804292664) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 9298023796645367906344) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733455517) (lf 6375997476) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657838145) (lf 7231889365801174908940) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 7305757411287486660628) (lf 4630814725)) (node (lf 127005338443943) (lf 864770297587662864) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 954858784957300782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1004413780195098684) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3416479) (lf 118759604289572) (lf 86321394720901)) (node (lf 855780147877691534) (lf 6442811416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078771728) (lf 1080981565830070358) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389566549) (lf 990907379560972370) (lf 8389566549) (lf 8389566549))) (node (node (lf 116558702747794) (lf 107213658357800) (lf 7305757423382114566186) (lf 116558702747794)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 860280997248581652) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245757) (lf 9002812823478508863496) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121508719730837) (lf 107214866743354) (lf 8707854095871248138296) (lf 121508719730837)) (node (lf 68723570860077) (lf 837765192095219756) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 860285396503117862) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 7453331359479384997900) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3293521) (lf 9002902902068126203924) (lf 13355835527)) (node (lf 3825541157) (lf 7084387473004291375120) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 954863183003811894) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314358828) (lf 107758515519556) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 108857020432420) (lf 13892706439)) (node (lf 3020234769) (lf 1080969471201902616) (lf 3020234769) (lf 3020234769)) (node (lf 120410953375891) (lf 1004396184519131144) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 1062972122370768988) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 107214061027372) (lf 8117396152626348228658) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 1080949679992864796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 945837291984273428) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 972886380290555912) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778263) (lf 1080977171206242382) (lf 1062952873400860732) (lf 778263)) (node (lf 105565801365660) (lf 1135007169977434156) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925351) (lf 93464864358442) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 1098997065730392076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79174032212100) (lf 3244381) (lf 801731996492808228) (lf 79174032212100)) (node (lf 129204361715851) (lf 9298113855443775946768) (lf 129204361715851) (lf 129204361715851)) (node (lf 14832672909) (lf 8043735284817523802176) (lf 14832672909) (lf 14832672909)) (node (lf 16175194287) (lf 118760544919622) (lf 16175194287) (lf 16175194287))) (node (node (lf 87970662170760) (lf 10939105304) (lf 1098999263142838308) (lf 87970662170760)) (node (lf 3959840787) (lf 6862945485923151052828) (lf 3959840787) (lf 3959840787)) (node (lf 64327672045589) (lf 1062924286098661384) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443449529) (lf 6936642379230459625480) (lf 16443449529) (lf 16443449529))) (node (node (lf 10537361547) (lf 131952334995500) (lf 9002956961756329164850) (lf 10537361547)) (node (lf 12953526441) (lf 7822203205952626606120) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 122607492284452) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 8707529812508821061644) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 1135026965952036954) (lf 972892981386952772) (lf 8191210140627507527822)) (node (lf 4362543137) (lf 1080977167783411756) (lf 4362543137) (lf 4362543137)) (node (lf 7852564517) (lf 105015306485810) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 6272640663966070390804) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3309867) (lf 8117315071340380995604) (lf 90119)) (node (lf 6509830173) (lf 702640708586242064) (lf 1062968272469459012) (lf 6509830173)) (node (lf 869299194305118368) (lf 1080980466318344236) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 122610043469874) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3440993) (lf 118758396182564) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1134986279256850448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129755929673868) (lf 8855401031261475225664) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040714415) (lf 1098987173548294214) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 107214597963800) (lf 9002812839971183280166) (lf 5570207763)) (node (lf 133603213598867) (lf 756690505747988508) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311307530437) (lf 860268902083624972) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056315) (lf 9002677715489687502856) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 878301994572759086) (lf 846777890384609336) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 7600878305864728363048) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398294557) (lf 103360468844580) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 846753699786424332) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3350935) (lf 6936804515414115024916) (lf 1335443)) (node (lf 1466531) (lf 6420223621556246741008) (lf 990907372917112912) (lf 1466531)) (node (lf 1026937276495052932) (lf 8855274920576303972398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175128745) (lf 1004418177973239864) (lf 16175128745) (lf 16175128745))) (node (node (lf 1155085) (lf 3482023) (lf 97861903990820) (lf 1155085)) (node (lf 59927477723173) (lf 954855485616750616) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 1080977167783559246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 14496292944) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329107) (lf 864780749122306076) (lf 1098969576328790054) (lf 1946329107)) (node (lf 4094107685) (lf 783712103512260636) (lf 4094107685) (lf 4094107685)) (node (lf 121510330671253) (lf 122610043158540) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926889558125) (lf 747672310303211528) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736230924) (lf 864791194952532022) (lf 972888582535069752) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 954855486422417448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 14497079332) (lf 14832803997) (lf 14832803997)) (node (lf 2105537) (lf 9002776796880513089548) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 8117414150532183326740) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 1080943082922672144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5436383241) (lf 1135002771931267118) (lf 5436383241) (lf 5436383241)) (node (lf 16040943787) (lf 122610043551804) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3539327) (lf 891816085010481188) (lf 1171471)) (node (lf 3154485289) (lf 95663954444312) (lf 3154485289) (lf 3154485289)) (node (lf 102158438020456222141603906) (lf 1135039055815114848) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549845) (lf 1098993770618060882) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691192343) (lf 878307491728326696) (lf 882798990822244394) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 9298086840443081441308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 828743701672427540) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719069) (lf 972878683709046792) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615939724) (lf 963877535526600768) (lf 8117450201319434911804) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 95663954444332) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450596896) (lf 122610043371558) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326221) (lf 972885281047347212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3424597) (lf 990873288056635412) (lf 1122313)) (node (lf 12416524455) (lf 7896071233846752313360) (lf 12416524455) (lf 12416524455)) (node (lf 15772246155) (lf 1135007169977778230) (lf 15772246155) (lf 15772246155)) (node (lf 16175177957) (lf 118760409915460) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 927848735286345744) (lf 118760812396580) (lf 1140957193)) (node (lf 4362412049) (lf 981901273039798296) (lf 4362412049) (lf 4362412049)) (node (lf 8929206032956583854226) (lf 1004411577682149384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023669) (lf 1099008066416705644) (lf 2023669) (lf 2023669))) (node (node (lf 10330428900450345598996) (lf 105557411594275) (lf 8117414167024857743410) (lf 10330428900450345598996)) (node (lf 3825655833) (lf 837761893560320040) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 990873288258060308) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 8117513223126915891208) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 116561319559252) (lf 1098997068951617596) (lf 1564833)) (node (lf 138551351550108) (lf 1135009369000722476) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925315) (lf 1062972119015325738) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 828743699055018004) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 972870987932844052) (lf 1106053)) (node (lf 4362346513) (lf 864770297587499024) (lf 9003074065242245660740) (lf 4362346513)) (node (lf 1153027620231119008) (lf 1135024762163740716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986798631) (lf 1098976173398679602) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033385995) (lf 3539297) (lf 882798990016725028) (lf 5033385995)) (node (lf 7315234859) (lf 783712100156669976) (lf 7315234859) (lf 7315234859)) (node (lf 1695823) (lf 9298140903429819285568) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 122609103142986) (lf 8657969261) (lf 8657969261))) (node (node (lf 10403094675) (lf 117658683621400) (lf 972878685722312742) (lf 10403094675)) (node (lf 1089973376418857106) (lf 837755296490553372) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206611) (lf 76972189581324) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599027) (lf 828737101985251336) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 927837191689322542) (lf 7305793459875714990136) (lf 1286173)) (node (lf 103916399648939) (lf 8855274917277769089064) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 122608700391460) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 118756651335692) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 872488965) (lf 3506497) (lf 828743700665794580) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 7822176171160722800656) (lf 1099008059235991632) (lf 88255274378863047984037892)) (node (lf 47834057990151) (lf 8043645202929371578414) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974441) (lf 990893079467360312) (lf 1974441) (lf 1974441))) (node (node (lf 9887652990688889487364) (lf 3309941) (lf 1098976173398310948) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 100059182366744) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 8855419056655101018196) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 129749620613200) (lf 16577880275) (lf 16577880275))) (node (node (lf 46730922074117) (lf 981891931620196380) (lf 6936804527508742930474) (lf 46730922074117)) (node (lf 7852204069) (lf 7084387479601361141788) (lf 7852204069) (lf 7852204069)) (node (lf 8117540287063797563540) (lf 1098955282677751820) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68726792364093) (lf 6936741458422261956616) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 981891933365026870) (lf 1062950674377605176) (lf 103914386186381)) (node (lf 35738222026797) (lf 9298122875837170237480) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 122610311200804) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 7305739392490930634764) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 7748515297854340235284) (lf 4764803079)) (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 180325276221448) (lf 7896071254737473241142) (lf 180325276221448) (lf 180325276221448)) (node (lf 1941613) (lf 1099000917242314812) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 756694357259911184) (lf 990895278289027108) (lf 9731956875)) (node (lf 4362461225) (lf 1080963973643681816) (lf 4362461225) (lf 4362461225)) (node (lf 120410953392339) (lf 14497079391) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 122610312216668) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 981891932425502760) (lf 1062942977796210730) (lf 12282159251)) (node (lf 101717107859607) (lf 8855392004271011168284) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 1004410478975811604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224522429) (lf 8117414143935113560072) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 107215269396544) (lf 8117459208518689669180) (lf 270359)) (node (lf 8389107757) (lf 864791188308672556) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 1099000915765919782) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 972888579582279692) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1677860873) (lf 3490135) (lf 9002956945263654748180) (lf 1677860873)) (node (lf 1400875) (lf 7896134284241535614992) (lf 1400875) (lf 1400875)) (node (lf 14832722117) (lf 8043735281518988918842) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 1062957277017636932) (lf 1957999) (lf 1957999))) (node (node (lf 82209907356971112272592904) (lf 89619862126608) (lf 129749620490276) (lf 82209907356971112272592904)) (node (lf 11215908652483279650832) (lf 1135024762163740696) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 64327672045651) (lf 945830694914506760) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023609) (lf 972854494452875272) (lf 2023609) (lf 2023609))) (node (node (lf 1269787) (lf 113260637044780) (lf 9002893911361545863218) (lf 1269787)) (node (lf 4362543145) (lf 963862685005742120) (lf 4362543145) (lf 4362543145)) (node (lf 138003407855819) (lf 1098959680724262932) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 9003001974662858768392) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 117658683703382) (lf 972886384317087812) (lf 1564827)) (node (lf 516143) (lf 981890277923356716) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 1004403883919212594) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 909808493555646484) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 6936777493816350752788) (lf 1597573)) (node (lf 12953329821) (lf 6198808649475800924176) (lf 8117513257211776352326) (lf 12953329821)) (node (lf 680003) (lf 131948912312364) (lf 680003) (lf 680003)) (node (lf 1892551) (lf 882810542673657912) (lf 1892551) (lf 1892551))) (node (node (lf 11476770955) (lf 3309923) (lf 118758664650788) (lf 11476770955)) (node (lf 59926403964941) (lf 85768349646872) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 8043735292514105196622) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194349) (lf 122610043666506) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 131954482479128) (lf 846767994779959334) (lf 14161207443)) (node (lf 3825623061) (lf 963856087935975452) (lf 3825623061) (lf 3825623061)) (node (lf 134704470319253) (lf 882782499154460684) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 118756382900232) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 981891932828155950) (lf 8117450199120411656248) (lf 51129237020685)) (node (lf 138001394393259) (lf 8043645199630836695080) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492372788973043740) (lf 111063492804644) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067521) (lf 8707610877302113878028) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 8707691946493453205524) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 783705503087034384) (lf 1098999269853921372) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 8855364992568851546158) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742795) (lf 1099000916973879352) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3219847) (lf 909828284765110308) (lf 86321394720907)) (node (lf 131403384971431) (lf 116553870049304) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 9298239993616737894484) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 134155384815696) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 1135014318951071772) (lf 8707691958588081111082) (lf 117108525670533)) (node (lf 7852236821) (lf 7822284264148849655836) (lf 7852236821) (lf 7852236821)) (node (lf 9003002018649834291348) (lf 122605478903828) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852675792889672121417788) (lf 6789203534629336137736) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638221) (lf 1135014320695902262) (lf 990910677626093624) (lf 103914654638221)) (node (lf 4094124061) (lf 1134999473396383784) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 134153237332004) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 9002839847275296391180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 9002893894868871446548) (lf 11208302727)) (node (lf 3825541159) (lf 8855220860888101011472) (lf 3825541159) (lf 3825541159)) (node (lf 12175328513094792527882) (lf 8855364996966898057270) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429734148749317144620) (lf 909834883244310596) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222795) (lf 783715955024183312) (lf 118760409694244) (lf 11745222795)) (node (lf 7583834159) (lf 963875879145439256) (lf 7583834159) (lf 7583834159)) (node (lf 120410819158163) (lf 666607518017028104) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023655) (lf 134154915668084) (lf 2023655) (lf 2023655))) (node (node (lf 14429905047) (lf 1080971124227833896) (lf 6936804531906789441586) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 981870487116922908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 81370236452884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 972885280778911752) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221199) (lf 1135014321366990912) (lf 8707773033276978577468) (lf 221199)) (node (lf 139101174472891) (lf 981884780365135916) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 860290894329774122) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 972892977628856332) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454791) (lf 3440987) (lf 8707854076080038838292) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 8043735258429244735504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832722061) (lf 8855365002464456196160) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 1099000917779185732) (lf 16175194347) (lf 16175194347))) (node (node (lf 720655664502898824) (lf 1135014318145765392) (lf 120960775323684) (lf 720655664502898824)) (node (lf 11216124835160998084624) (lf 138546787385368) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 64327135158293) (lf 122610043125768) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248985273) (lf 6272559592575707807752) (lf 17248985273) (lf 17248985273))) (node (node (lf 6107144219) (lf 119859854393388) (lf 118759201833010) (lf 6107144219)) (node (lf 106115288719529) (lf 1134999473395957800) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 105014769303588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 6936642381429482881036) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 119857706958938) (lf 990899676335702084) (lf 1826967)) (node (lf 1564847) (lf 954876376337989676) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 990873288056274964) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 7748434233061047418900) (lf 1597575)) (node (lf 352291) (lf 7822122127965194256400) (lf 118760812445770) (lf 352291)) (node (lf 1728707) (lf 819750796135940142) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004413779926663224) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3309933) (lf 828760191729549348) (lf 11476885643)) (node (lf 4094009357) (lf 783718697226534936) (lf 4094009357) (lf 4094009357)) (node (lf 1071978770998051014) (lf 8855401038958056620110) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986913395) (lf 1099000918181838922) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 972885282792177702) (lf 7748434236364146507923)) (node (lf 7852236851) (lf 1134992876326191132) (lf 7852236851) (lf 7852236851)) (node (lf 134704738771141) (lf 945832893937762316) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846119099) (lf 6789149491433807593480) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 1080971124630487086) (lf 972886383511781432) (lf 85837127537679366701088780)) (node (lf 138001260044443) (lf 927833888658145320) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353243) (lf 14965932068) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 7305676342096147333132) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 7453331363877431509012) (lf 9463472261)) (node (lf 100616656707719) (lf 927820693310373904) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 8855392014166615818286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 105015977574460) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940485) (lf 3506557) (lf 990893079265738788) (lf 9731940485)) (node (lf 1071961176664260774) (lf 131948911886360) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1135024762163822678) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 990907373118521426) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 116558232961156) (lf 783718705078321192) (lf 846770193803214890) (lf 116558232961156)) (node (lf 31339772796967) (lf 7822347314543632957468) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248573974) (lf 1004396185324437524) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180253) (lf 6936804508817045258248) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719730829) (lf 1080966176089964602) (lf 9003002001051137835064) (lf 121508719730829)) (node (lf 68723570860061) (lf 864786790262095916) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695248) (lf 1004400584578973734) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178765) (lf 846753701128798220) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 972888580119150612) (lf 11208417415)) (node (lf 2751766537) (lf 7822257235954015617040) (lf 2751766537) (lf 2751766537)) (node (lf 15772278987) (lf 8855392018564662329398) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091627) (lf 122608700489796) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892968591) (lf 878304191582781456) (lf 118760543928356) (lf 13892968591)) (node (lf 7583670313) (lf 1135012667535654936) (lf 7583670313) (lf 7583670313)) (node (lf 133605092909203) (lf 860288693024784392) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 1098999268176199772) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 100066497314860) (lf 8707691962986127622194) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 1134992876326617116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1004418175557320724) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 972888579313844232) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 1080977173353726030) (lf 1098981670956695612) (lf 86441664369572614215221262)) (node (lf 138551351550138) (lf 864793387331960876) (lf 138551351550138) (lf 138551351550138)) (node (lf 1990887) (lf 118760074985514) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 9003074034455920082956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756683911430455428) (lf 3277149) (lf 828753594659684388) (lf 756683911430455428)) (node (lf 837765199679471754) (lf 963849491537641488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15906414733) (lf 954868680561950784) (lf 15906414733) (lf 15906414733)) (node (lf 16040943823) (lf 118760544133190) (lf 16040943823) (lf 16040943823))) (node (node (lf 87970662154376) (lf 13086588952) (lf 1099008059235991588) (lf 87970662154376)) (node (lf 92487031319406406267060242) (lf 7084306414808068325404) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327135043605) (lf 1062972116733624328) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105561) (lf 7231790284410349322248) (lf 2105561) (lf 2105561))) (node (node (lf 12550643867) (lf 131954482479148) (lf 1062968271261499442) (lf 12550643867)) (node (lf 105565532897448) (lf 783718700582027304) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 105015708942372) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056415) (lf 9002677717688710758412) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 131952334995552) (lf 8117513256112264724548) (lf 1318945)) (node (lf 8657575993) (lf 1135020364117164076) (lf 8657575993) (lf 8657575993)) (node (lf 6778560549) (lf 97862910869554) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 6789149498030877360148) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p38365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec49a4c17503414d1e27b91fea68b081c9a1c88f03421f8641987e0a6834d0451282e314654d0617082ed16e94cfe38a83a28b8f16c42e344278086109a99ec6790cee17c299dc5b1040e16342e14c879902321c2608c8ca673010403d5235a0f2483427a9234a66f1dcc3bd8758a66b107432685f0a667178400f824a874b0fcc1d2533180ae01ea404c82710114cbe08984e6a65b005c00f807aa6574c8c9935329a1e613b486b532780ae092a992c5b90b761382991c6210c3a1e3a272c41f02261392990c71507494c7e3d1840aa63b107c27247bd91021ef298dc04101014c661ae815301014c5e20d861708754c561118619048d4c4610a83d90b564c421d3c3f3074d4c4e1f98715074d4c460bf81c6a61f1934051828485870fdc161530d87e2085c203530b857e4c2634286810be14c1e10f808b04ed4a6e14b929aa60b49cc3df53038f261cd2980c3f30d521ab41d44807882a18ec40392fca5ff00dc97d52fd843e024413b52fb8bee108a94dc5f70c72104410f808b006e09dc94d8422907b220441e4f6f9ece3dbc2798f58a5f317742ef8720a4bf188c92f52f78266068297ac6010c324b2a979c0d301f54bc61ed92ef8f461032976c79708014bae2d8879909761712974c21908194b9e04592c0a5cb180486c52e38d224352970d2cb0f3e1e3a96fc6ef0e021e3a07fc09104e903e607f81e501f14b7606a80f6a41f4b742fe85f9241d4b7686c85f521b54b6e96d91f90bf648ba96dc5f50bee47ea96cc11d09d10d1e1f68346a5af106c02e80df087d4b561a5925e860b00ac932830506b54b4e2dd9267005605ec0fe480b918a202a968c5b10b8a067c967c885259b22f43ed52cb8e221c3c2f852c984324af606980fca573191434442498446092292fc22324bd103e1f887a706f2103a95bc3f1081d4a9e0bb8564894716f406f84a2a54b1c5c26a8576a54720bc445c88d11154a76022810d00554a5e38681790711226e1f9871d0cee1e3a401c5b907e61c7c3c747bb8d8e1d720e5c6b7023a0c320e4c1c903c2072a3dbc5d1257a196a3d8c7ef0f5b22dc3dd42a78cfa1a6a139c5d70bb617cc3008603217a46e48dd821b054e4a5c19a91890f6e4ae419192a522b620d441c830f0f5a1ec41c0838f1006226c89a863904e60b4c32b47b7a17a180495342a78fea1edc41e82a725464622153c7f50f6e20f43f887b1113618148ca8411217a00f430191bb0c0246e42f9872b054e108c32d929d0c6e469a951c605232a180c30091b925463ecc20890bd007a46ec2f99293084640cc275804503724adc0a052a58c0a4654301860123724a8c7d98411217a00f48dd85f306720cd419190332312456c0888045037205042758422a52f18148ca90bd007a180c8dd8601237217cc2ed85d5045e0a4c94b92a4a58f4abc3f852c590d223143e6529d89fe13e42799033236e46cc089929ca5871ca432d52c1805e03a4057529d8bb2175c27584f325394afe2e892bd913222d444852bb8c6e195a95cc339064640cc088915aa56f10449498423206613cc08991b2a56b03140d481b103f94ace02a8053001e4ab4958c39503f94abe458889aa55b06dc07980c4a54b0a9c19192a522694aae1579134a553063c09d529ba536200a953c29d23714a961429189071e456a951d0bd055200d48dd821b0be6176c2eb841125460ce48ad9033066a0444187918907020e3c89a808b0c7209dc40187ad106a226421186bd0cb54a8e30190bd25430c8c8dd529f8dca055c1ad529da366159c273484990924a6e45a8834a533039c7a3529785260aa489a80971f654a5600c801100f94a4e2fd803b09fe108a948c6990d2e1e3a947c6b50e3e0c3a946c6e502ae154a945c20703be170c3f188c511054a2642488b50f7d4a1e37386f30f1d4a160cb80b4a50719ec34d528183ca078c161878306b9050e33e82c2827b050c009813ca4ff49fc14e829b1de149fe77482a31e31021604b80c4810702140078082a4fb1bb437f878e8cbb1864133834f00be092a32cc65d0b961962087c139021b043c08681fc89471a1c251527b87ee1a1c161527987ee0b023b1c5bd0d0e129a3b0c7610ee21d8a926c227249949de93381fc900316f425147b98f72200293ac8b5109121063d68840a4e722d44014005800a000431c827490c7031401081388f671ecc431480788ae201440352718cb6213e42488b511310af61fb82bc900b1edc42747fb8ff622dc402526f8a4249b23fcc8b50ff149b620c8426a4d7044c2858140a4d322243e4c8a70f91499e0a88155005549960a9814f005510361f8840ca4c71c4c0c08576a4c3180434d525f80c6092a92ec5b908ba128a92dc3d5042e103292cc1110619495e03b80790055495614e829b05123e92929d0f905463e3a928d0ff05463e4a927cbeb076a31a2926c1110d5a0c32925c1e503da071a117c21b045d492611185df06060932922d24724924912921d24324960c4c19390a6a497458c18a90caa4934924869831522d1491e923832b06260c9c857524986320cbc8505241a482274c47182d913194906920899f05aa23d2922d245248f491c18f8335213d491e861831b22c1293616b82ed14994916858915706464632921d15921720c6c8c3524185ae0bb446c523f80b6017c0fe523d808a050291dc2130801) (ReplayFast.packedGroup 6 0x4f329f5c14702d54bbe10c92eea7d308c41ae53e782fe4c4a9f2c17b026a07129f1c5c727c34d8c0b653df8dba1e3a9eec67509254f6e38c83a50d631ac43c753d9842e4f5e3d4840ca7ab016403e53d382ea0ec40d153d18b1e1e5422b53cf8efa0e9a9e6c70b07154f2e3218280a793182c9364fa185363e829e3c5c7089e4f164238888a78721ac29f53c183024e429dfc8bf111616fa9dec21100de4eee2e3936302d54ee615e82c30d020a129dbc06701f94ed620087d502d54ece932835ca76320bc44585c6a75f033424a53ad8976171a9d5c71f0af54ea60b881a0a74f10ac369814d0a7d4dde3389376a74b1c640c1830707514e8e0c585788fcb4b343f248c18fc223029d0c0d501f94e7e7d182a922a14e7602b8248a737208c44585c2a6174c2c22b53998c3209229cbc617093d4dce0d3937302c94e560c08578a72707b407b539188ba15e29bfc20726fd4e3e23080a4a71b1174251538b818203ea9c4c18b0e3e15e29c3c12b03414e160699278a70719ac9c0c6cb0eb14dfe975937da59e068a9bdc0d326d14de69518456a6ef032c24953758ce210ac24a5373a59a1f3a454c8a90b8d1f563ea882ea6e310ac226536f807e4db6961807ea6d705dc38485638982158a454c88b11514da633e9278a6cf1a1c93c53518c324c9a995c7b310754c662e1930b8e6e4bee44a8884a5eb03040e152ed907a1f9a973c51d02794b4610b92b6a587014c02a81fca56b00343f352b38cf61292956c0c5254f006403d528b8f2a163c2e152858cfa0afa412c825111d4a0608e86b7061d48ee05380f885770fdc15d48c7808a4ad2182c3f5060923162d8928a9187006495942c184460b0245ec3f5263122ee1fb930a916f088c99548b5840e4b42459c033250922c62fa92c2915b0b6c9a848078122201a453c22325e922961f492ec9147104497d40ff8c7603fa446c29725cd22062d992a690f3079c94047bb807e4ab22e2c79f0f7509de10f827684eb087c13a445b882a116a22bc5b10b890d261f68348846f087411b4235843a08d21c3c41508ad0d161f6834486870fb41a142ff87d60e1a159c3ef0565088611082fe90670fa491d440187d21002211c4110845132620b84c88863104c21844c7882e131a266c417099915962d98564892716dc24947e390661f8a418c833106120964198824903b20cc40e47d790661f5a0efc88d03bd1f7e44687de90b3223442c4827911a21e23eac88d0fa91fde41387f68f8f209c3e34813904e204a006c88100192176440885c8f8b22043e24897914e229242bc8a710ad211e4538846821722cc08548679166219a40ac8b3102921ae459886a908b22cc4224895917a22ea43ac8bd10e9224646288908f6b23143da4873918a21ca434c8c510d1214e4628852903f231440f4817918a205a449c8a3115921fe451887e90fb22c443e484b9162212a407c8b1101d1f0e45887c290b722dc42d480d916e20323f4c8b50fd11eae45a87aa90bf22d442f476f918e1dba448c8c30edd174644a85d08fd7224c2e847e9912217423f3c8970ba1077e3f481de8fc71fac0ef47cb8fce077a3dac7e303bd042e3e5810a801b1ed400647af8f5e00323d5c7ab00191f6e10385b10b8a221445e87db02ea068445d870b0e6a220c462881f064a0e221c6c3eb07190e161f5838487130fac1c4438b87d60e2a2b1c5b30ac514f62da853c8a7716d429d453f8b6a14fa24bc5b7092d12562db849488ab105422a4459882a1162229c41508a5132e20b84ca8b8716c42e145bf8b6216fa2e0c5b10b814d4e1099352a67f0fcc99f44278832109a98fc3f1263d4c9e1119326a66b089499a532187e64c82988c0c126214cbe20f932ea5cb181497252d58c464b52975c21125d54bf631d92fca5e7086497952d98d6e4b62949c41125254a3e113928ea52f0fac94b52a58b724a920a1c3f7028549be302926ea4c7168c93142bf87ee0afa162c3f70589129e2de84a684ff089413f4283844a0a0a140c225050115ce2dc857288db10742365259844e4962250c5bd0941127e2de849e894b16f4252435987ea0d621aec3f506b90d7e1fa835e89c3107c27043a987e60ea21d1c3f307450e861f983a08497088c12542478446091a126c22304990a1611282848613089c184430d844e0c32274c41f09d1138e20f84e2848b088c122443d883610f22abc5bb0aad15562dd85548aa716ec2a9435787ea0d5a1adc3f506b5496e1f9925a8623089c188430b844e0c2a187c227061d0a1e1128286887f106c21f443b883610ea21bc41b086d10e620d843889cf107c273454f8b76153a2a8c5bb0aa110261f8840888170fc4205440787e2101a9acc67b24b915ee2dc857a8aef16e42bb45758b7215d22bcc5b90af14cce20d9358a64b107c992530f844a4c3a2f7c5ef26654bc610b92f0a51b16ec94641cb844e072a94fc3f5253d1976111865ca6cb059c9b1c8870fa322cc3e842c1848a092c30e82c0a6c3044c0a0535f83f61e3a9aec2bd01b6034c03d47e58fca077a437c88d10dd20664598818a6b7085c20642bb8f1e0aec0fe535980c6188c21f535781b6035c01553558bc2007c12453538b621e742e1535185ba0b7c536534b8f3a1634095933b259e4d2a9a7d34f09ee13cc828534fa0d613fc8fe534d87ee034c0a1534b840a)) (q (ReplayFast.packedGroup 6 0x34e41fa83f7262a099c6798d911afe548c6994d9199e634e41fa83f7262a099ca8a8d911a8a0c846f64d91865a549a680c6030a3e49b2679c3f51a720fdc98a826704d233cc6808d91065e337a6c8ccf31a0217f41fa8d3907ee4c54127826700623644117832f1ba5364668080311b2233cc2fe8d3907ea0fdc30c824d0036003c3fa883d1c2e54a42114e179a72541c72884451cb5364668083f51a720fdc98a826719e61864126800f24de0cbc7144d019a720fd41fb8619049a003c98a82692a0e3644a928d8b24de369a679c3f51a720fdc30c824d001e33cc9378ed70036003c295813e99e733cc69c83f507ee4c541338d8b1c2e39cc92683151be533ce69c83f507ee1864126801b001e4c541348e7d1a0204fc2918cf29cfb541c73e84431d0d54a6275813e9cfb0fd41fb8619049a006c0079507088639f4291813eaa4f0c54a8a8d40aa4b110c66c5523862e54546bd4dd38512540c6e95521a4e609daa81c3f307ea0fdc140950304fd547e5b182d516d154760de813aaa370bb416c8c2aaa331aac08985172639545e1918df2aa2b0fcc1fa83f706160c242ef801b0499544e1f983f51ce6372c6f95511812e0a1aa87c08b015d543632680a3050d542e31d8386aa1321bc29f47b18f6208baa83c3f507ee541631180630499540e2ee8019049954063f687f50fe249d43e292af070e02bc2598656a9ff1504a7ec059087953ee048863b08b153e604680b2a9ef15042ad54f5907a108aa79c47f038553c61f983f529df047435b8310a9db012493754eb87e60fdca6e4d7387e60fdc9e54d399a7235caa74c1b907b9372e356830a9b83022c0594dbd804204fa69ccd391b7a0c541918dc10df6372aa73c7c30fe1532e1f983f1299604f2a00c04928015396302926ca9c70104a6b54e1837648f2a6fc6ab0ea21b32a6ec09704fd13962a084e4a9b71504a6cc6170879535e089813ea9ab182c28f84269a730fcc1fa830b288a1ab469c83391b95534e29594d1809249b2a67c75307bd53363028426a9971b1c1f0424587ea0fdc02b8244a9930f1445254c78bbe10ec35a54c5844a088c15f4a6fa98a12dc2548a6ea98b29fc2568c9c8d6b137c2ab46b18d6a1ac2a61c70b0e6d530681791b1297f0ce485c54bd83d615ea9eec0cd27b9514610880cb28a2171aa5dc0c1042a071a3b3c0cb10da21a442b8883092a1d9ca5454b983161c7c2bb54b78f3e1b1c38254418f2a5102a5ac20d00de12dc9f154b3819e034401554b182ea52be3858388a95b1e542c08456a957080c44188890f6a1f240c880eea953084425b85c6a94f1b4c0a68348a94b0864a51c37d2935528616193b90eea496aa4fc3d3077e2f92a4ec58f0345208640c8820a9371e9c95b5499903a223a284c5090aad4a7604b822525392d1625a84a91689525e25a8cc4a6fb081c0bb858326fa170a1c5c20707155256151829d1f093ed67da829b2181524ea498c150b062c7aa49c5810b1e2c62929d253053a0a6c7ed549182ae155aa47c58115355236106816aa917051c0a48bd4822f046c08b81fca913010c0405487899e153aa42d36302c5520e008801901014eee10693baa6071c242c29302a903082c1e2879706e21002a3fc3f302fe07f2a3ec17f074d51ee3b887190e3a49842f853eb80de4faaa3cc7990ca61c242c08736a80b0a0c33f9404a8ef1a1c06f84a4a8eb03649c75435829a50d2a39d445248951c604b946f8c860a0aa36c2830136025c07d53e787b24f9aa17c5ab0ebd4e8e0bf9320904750bc0c593a3074d0e2e0ba870d0b060e2c41181a283bf053436981df10360d1aa35c0db04820b0a3eec03f01891f2e267855281cb05d41f5820301ca067407180e70f961f440b140e58fba1f643e887b501ca058aa1bc687286d51a615e81f306bd519e037816aa8cb192c1425463834207540b15461825208040d0545f8e121cdaa2ec8230341516e3bd928f06b55166020807ca8af0af413c9264a8ab4b0c03e545386024d5aa28c493289f215c444544d8b4e05ec09a83df0389512e0bd81350385512617d9296a88f162c1069440a87b0534a1e544582220c22a21c1570aa951062e1943fa5f61cd2a1ec5b507d61b4c17d8347103a1dba985c795261550ee9ab82c288cb1194267877b0aed50e620f841d0ae950de06f82c2a86b1b4c1a34465899e15d42a9846524cd50ce0a3940f896e503aa18c4a3261e4d9aa17c465031215e2a16c01b0271509e22e9426a8571af40999078a7874f0c42a5429830a07f2a13c7710eea50962bc942383da2002a10c377256e1dcc3ba9412a83f23040d148238fbe208aa0ec7d10f95506e4608734a833011406247db8b1e1f6aa0bc3eb103e1ed41c4814505f20d6aa0ac1ed0af1504611c82bf057a1e0ca08541384720b0ca08c1f306b94ea6311806308794d9e06f9366824f049c9d4540f86ce4ef2a06c0412803180ca00540b81824b729edc3f327b5502602092c300554db6020936ca80f07b407e54058c9a2002a01c61f08794e463899390a7c3081c09593e126755006295926ca7ff044409f53a3850609fc32693a2a7fb21ac44353fb8256067a43ac87511094fe63ef882ea7ef220c2e353f584820c0401553f38f524ba29f8c17b02fa495a969c0bd25a54f360ba93cca7df05ec0be802aa7db060c0fe53cd877e) (q (ReplayFast.packedGroup 6 0x57be9dc827eabdb04340a055eb88c2036425055e9808204faaf3c6e52885579630986150f1d578e04b809324f1578622b944f0929577e0c0857694e329c425b84ad194529c654084a914e1531e039836d291947be3c1877d0d724cf27aecf5d088e11148f74f5d9eba11047ab4ca780360544a634a7594ea577c25684b9194d577e53a8a7309562a12aeec64508d9576e31e86010be129d625b84b5095229d2aecc26b0105575e2d385a109cd575630d843aaba71e2c3c185bb02aa1554ae8c05d03f9573e11f835cab9b12b463a4eefab9a03b40758eeeab9b3d840738fd0ab97572c810831b1fe9572e199831d2155572610a80d103f9571eae38321067245eaae3d0690646407280dd01b06460c8482e501ba0360ce48b947b184aa1ec403a55c584a233caae1c6b1061d57062de80d503f924461058166921f243c48885f0841f0814107820b140d165e2af8d3d0b2e56fe43e8860ab7b56f4099812915a956f65488131166d56ee33f85f0ab731df440055b7819612cc3388494ab6b025c14255b38eea1df43ac54298b7250a2ad8c2152815102e10b840aab5f05dcad555ad840e0682ad5c20703454f4e10293d2ab530b8c1768a44ab4f07ec0f480faab4b3a7caa38deaab470ce41928d7cab431aac274559f8a3e54faacecd11032e36baa88c55f2a22385aacdc38f24f1566627e8edaab2f13c475d559582220502ac9c1b9283156465da84a91741563e00d830cab1b1b1c1f34dc38b7616f470e93331b85562e04b8282ab130fec4a35587ab0e0c541938df0ab0f385418d8deeab0b325c2c58ca4ab07015ca4455818b7216f404c846caaff06f409e4d139a26551c68c557d86e233160b387d58faa10025b0ce9b0abe3b123f0ccc516c11dbe3f0876eaaf70abc3fe557980420502abbc4c1193133166628583198d379e15482911bcd54c62dc9530aaeb044409c5543837a16e42949542aae7190c14255518a2254caa0ec5bb0b72141caa847e7a83a0592005c55f082a385c42688050f661f9c00584caaae316ec2de8dc726663a02ab7c04104ca54eaab6c5bb0b7a373c9998e8aaa6f16ec2dc9536aad70c8c703556980b24c6aab3cdc926663a0aab2c4ed2a7e39a2ab1c6430cd934f62af8d3caac31ab4aafc111061d525ea4b8cc2aabb16e42de84910abe2d02aadc50b2a6555660a4820d0f2a555e9b285c2aaab18dc43087b3109620ec22c80011145554e31b855f08a5554627193250026175c936554f8a2654d2aa6c5bb0b7a54baaa5c4af195d552628a95329ca30a5c7284b518b722d4465885831969551e2dc85bd2a8b028c326846caa871d542d655418d5a0c3aa9fc5bb0ab52a4e2dc8a92aa7b16ec2dc92d8a91f16ec2dc85bd086e10e42ee801908d949be01e926e993f0124290813e95cf523c5738af10b1e2bca573c5830b122bda549cae715d2160c5494a6f993e54f23e1c5bd0b7629ba3d7c7c30f5d54f62dd85bd193a12ac65e4c9f896a16ec2de84a9193d54ee02b8080aa730abc11a5537822613a2a99c5bb0b7254caa9ac6ab264954ce08984e2a5b3107c96c55318eae06f42d6552f80b210e2a96c581169554ae38f818b074d523e54a948f152d54a62898426a72707849c9552780a208d2a92c6310cf64b7aa89c2911e693be677c8323064a3bca77ccef906723c32a88c5cf0995540604686372a0153fe39486be913b227444986bea9eb214493a87f7113208bc32b824f0d1618c2a78c7130ae553a607480b4a9bf02340575307a60e1e943c75491830215ea983c6d90ab549c60468637070d3a1e31c8297260d37b61a5824a9b6f1b94a484dad811a18dc93883868ffb08d4179880f0ff9368699584229b2f09441174d7b807a17fc2114d4587e60fc4a674d4180761e346bd8d451a820ce47064d7b9a8a0c8c1908d6c9a8b35ec6a28d409a7b042469e4d45862a1bec6a24d7b86420cb437d8dec9a7b1a942654d0d8c0e1b3232dc6390cb530ee30394de80771e3461d803b1afe35ec6c2831f1a79341e449889c80771e346bd8d8b187635fc68683f307e200eca748d3280773434683803b1b2e0c946db4d97913e0fcc1f894eb07be35dc39187531b6217dc31c828f0cb500ee01d83f307e220f41928db707be1d4c4518db09ab753d44574d079ab6368427583f307e2341c6d681bf07c21d546db84ff1a66044c91e4d5b89e634f66d386fd1b6d341e27d8d331b4e01140dc926a987735ec6868c3b1a660fcc1f8831329d23612637c61729fd30ee18b8d7a8f1b341c68694f107e60fd41fb83f10612511418580210bca1ab41438d771a7a0f7c6d08d8b1a6613d43c083f30f1a1de41fb83f107ba06fc9318dad0a6a1d6423c8d970abe31bc61d8271180534f66db8d33066e3612696c7f90469341e17c8d070bfe17f4a894d07aa223a1c69e8d2d1d0e544469e83391a0d34f669e83391ab6548c3818ed6aa0f18e432b4d5b87e60fd419695249a7b0fcc1fa830b29e2356ca918d6d09e61794a838d3d007a33cc128828924dd34b6a918d2ca4df49bc11755259b9638caa91c3f307ea372aa8ac6390cb60efc97e551187e60fd4a22550787e60fdca88526fa9ea1fd2743c2f907e60fd4a2295131cfb0ce46a54e5b855208ba728c6391161385e046855f08b1374e96386569b230b2c1708c329a731efc93a838699e7) (ReplayFast.packedGroup 6 0x8541f3875925ce43fcb40869125c658ccb3956b1871e56d2b57c1af01895a7eb4f82d305d628dab1fc0452c7d5ab655682d315395aae0a393baac6b4b94b1a8f18ac9b17542e9964cad530b640378aacad4f0184b52d3b925620af2ae9d5d5086e006406d95d327720e5415e47fb8ff608d2b4ac0810f161e2400c92c32d2a58c2b51c2af16c55a861a7824aad3f289416c8b62acb701bcb2d569d8e065a62b4dd5e706fd5a6687c869121d55a5eb1880d30d0e1e0c98b801900c24ee41c7835f06fd4e069c08b6cad2b0e549dc56939032529ab48ca0b2d1f0b64556568d97760b6451c568b95660b5c55656899e2e435c22190dea5c73c5497190dd88864372b43c42b17d1210e4348842ad0b018c98b5683888642d2b3dd67b05d22fa42158becacf759ec5b55633a62e10dc2a4824106b954be9e285c6a1ff436486090ff1ff213fc0af8f192a5e0ba412b8be917d642242ac93332c662fb2a97cb6d16d61564a97963316dd5a060a3967f21821a44347965105d259e49dd8bf0aca32da41059650acff0dac1b68b68acfb0e5404f93b8acf710ac5b7567980e62da2b3bca0b05d62a72b3aca9d05d22acab39cbcf05d22d92b38c78b0f120c341858391022a07f2b37c097057959b60f281b7010a0af2b35c215163559a60949667a6ca171ab32c42b0a7d598e55982ed141559860988166acbf171c0989364acbb0f5c187565b80e62892b2cd65905ae0ba45b1565996d20b4c5df565784264ec2b2ac78b0f1206e4087565394820bb45f55651a7622dca208c4112c9f07cc07a564da59203f4b25c0d50d1159269a992a3a54620ca9d8c79d276220cab23c219256d59165e582d9149158fe0dc8862ac770084062562d8b4a1d62b05d60b05b20b5c51e560b977e0bb451b52ed81820f9a6c3cbf51b070bb45244827822e13a2395c6bd17d502d6b1680b50e560a8485888270c5a0a84147908d0baa584404b8283056e420412b86870c0a431430190d30efa1dd43ad8bb917421ca486784772192432c24890c7262e111c02c8f10904f0a84b1d472b8eea58b405a84090efa1cac5f9882707f6180c3ad960b2185209e413862d16e9209e858877508120dbc5f9472b8eea1df4b1d86030eb6209c30186910e5643c264ac5ab0281209e316963c816b180c05a472782622c52392c7c529bd1a7e1758a18882317542e9878b272603d4ae080d30d1102d63be87750eb61a7c20840b1816a0004058469f8c5a0a843ba869f18362dd439583c517e6103410c8abf148e01b40418f1a8d3f1dd4150963d0e561c0c87d44118efa1dd43ad836121a6181486288272c22104413586519e22183e22390ca88230a3c84685d5012e0a0c15b90810eea58fc208840d26b608643ee8f1104b228cc07690ca88231dd4b1f841117720b6c64a44118eea58fc147908d0baa025c14182b72102087434382a30c0a43142088d871b0617cc33786510e4e1ca439290cf08ee4324b2282db26822c241028401105e20a43ef8891034e1a7c30792ed252559165cd8c7704b23c448658491218e590e02c9316ac830b8416e8b9aac7f0b8c172865305be28d49748b9c904f18b43ba8827183658f65bb963705d24ba45fa48278c0a0d843ba87270e521c94b1d8b75104e2fcc2068219157e291c03680831e2122062588bfc904f0b9c1678a471792034c86790c52c7a03e424380fb00ce11440ff821508022afc58e8c17105e4f844138c0711021664609563da19e17cc05384770182432458e8637040a195c200889f105e20f43ef9293034d58ee34890caac7358e451e82e9144958e617582ed16d158de5bb82eb149158b686886032c5a430419590feac6b110c870563388564382b18c0d3057958be44488970d2958b638190f8ac570f1460d562986e22afab13c2d517912f9eb1383c5075a2f9ab13cbdf07722fd2b12c0d32c47085407e562196160b5c588561f822a0c32b0bc3b7075a585ab0ec2150381586e0a493baac332ddcb0c8b6703c205fc206958eac330ecc1df961796d24d6c57c561580b210eab09c6872ba95846b0882a1053e3e42b08cf8705464342b04c5d50ba65822b07c21501e9563e5bb8af907962da26f6c34b2b1e37b2b06c2e717e5527e60d8be5293e0ecc9ad8bf2ac171cac60d5609856e092400c8282ac0f0adc14054ffa1de0a84865549f963a527c60d534181824d049ad8b9b14560b945b447b180621ec20efc5b503bd4f8e10693e2a8f71df4a3d53f5844e4fd2182c5eb0609165e2768596a9d317d4a7f549d805e53a23b3c4ad0ecd51462589450a88f081ca4e542b8f2a511a9f5c20927d5208e38f8822a77b1644a1548b7896e4ef23edc3b90fb5091612288b6abeb57e4afa55db8c26576aad7c5832b5d396e01a8e5aac0b00dc21153838b4a4e0a9bac4ab26e94dae2c3936aabe30a5caf84c3b8a1e30eab01c7a9256d573e0a995ceaa53182ca9446b58dba1ad2a58c3bf2961139628584e4a7a3081c9e853918b3e4e429e0c5a127814bfe20892fe81ff087c07f48338f3a20ca959c0d52565498e2dc9262ac0307840f680faabff0a64144913eabfb03ac0768ee8abf725bc2548978abf30b441658938abef57dc16482cf127157de4a282c712d157d646782c711a557ce113822507be0f9c0bf83a8abe3022c31c82749187025c02980571186)))) (q (q (ReplayFast.packedGroup 6 0x5a8414e828920220ce48aa56a1ac6a06e4b06969f87aa58e434396412d2b175c1bc830b2b8d58d6b1c960d06f258d2b20ca2509662daab1ac775081a07940f085d70ba61df4b1a800f0022004c125830d074a4ee234fd64105be1a7ab20ca1705ca2be2b1cd2d72d3e2dd452382d1179158d63c58775081a4d6c0f28085018a0af400c82c0ac1b22b4b1c8b752c1a291a3edc7950fb558ce21d80db0579584eb6d80632c253e062d3848a816b18b405a443f85c60b945324411851e422a17ac18324ad02d6208843f05ea1dd405a96c117021a1c46196092c6a3e0412b88ad1702034cb7080fb2c6621e45c540b5882210fc17a80b50eea00fcafe88ad170203c407996950c0a2e0434385d52c125b24b2096432dcd58ce17182df25c5581e84f83251fcd57f601f92b72c8e4a9c3dd4411887e0bd405a85d50ba61dd43c184112c664adc0f195fd04da230c15b960705060e3c00c835b049957f6b1987752c8e4b5c343927f2c6a098cb5095fd14655a8613182e5146228b425796e0ac6b5254860563381f222b4347826d056e230a208c43f05ea02d42ea87750822591cb1a826d0c0a5b2453a86872b1658cab4cca1b02522832b36c2e505be28bab1ac6030eea4adcb2392d70d0e58d4b36804514ea42e4b25d0f106623fc2b1ac7752c8e4b5c34385d514ea5b22208c43f05ea104413686050baa5b24b1a96df0d1d58d615b9633ad9e111cb20468f8d1e0b8c17282cd149d4b8e5c884af17313e4602f824a88230bd421f84110eea1e0c30187050c0a2e0434385d32c6658d45c0868721ba4b8c34896a088231dd43c186030e0a18145c08687115a174cb4c84111f224b8c98b8437001e006c2ac813b2c965b2c7848b8b97360d8c5c556cb85c61a44ade8ff0ac9742cc787844721714b8e97190dd0d225644784c26304ae3c227c8c5d52c125b2492f96e8887f0bd421f964a91875b2c7c8443f816a10fc17a803f04d618143c587890102016446196c72dd35904b73c4412dcd592e3819252a76b17542e992f32c9603ea871c20b276942968718fed064a4292b20d64121b15b9e848828f21c15abe04a96aeadcb56d41ea8084ad4f5a9c86c5455a52a00fcb5792950f161e2401f87bb28a95a9e1518f88a1130a8c8704f81a1120a8c7c0407b807e4cc403d52d7ad4e0b9416682df144d22b696b88ad05c60b9451556e381a6100ca9d9694adc343bc1518f8cadbf18142ea80f92b165b3cb639699088e5906147908e887f02d417a843f0c5a5902b6ec59f0eb15b1678b90eb088e435ab4cd2e51e32111c8774b8197020b8c16682df16f159061b083ab0e06175407c96c50d0e034c96480fd03fe5a64b5096d92c8159ee0c583a8970359ec5cd82c917015b6e0318248ac835644b2056a18baa5b24ac882db2d3b31dc2548c90ad13017cb50443f85ea02d42ea85d30e061814b4e82672d12494c21f96c5ab165b5a21fc6872d8a10fab4ec0b52d3a0bd232ec77d0f121dd43c1865d05755b6678b8259210d5a76302969d0e06174c96b96a708065a241bc925f087d5b5e87c828f212d3e4684d828d1f215b5651a96d387ae56d2b37c0d72cdd5b465d482dd14f55b3e78c96cd851e3c2ab65c2a3051e3e0a78dcef91e355b2687796c705460adcac58f8cad8f43bc1479092a1bb3c5486e90d4ad8b4c5c007966cacfb07b4b3e82bcad8721a4b3256bd831606041f256a7ad4e28cc1638a56ad4f0b2c16e8b80ad4b28541658ac8aba701842a4843ca8af0e441875453a8a607cca2b54538f161e243c181fd28a60d7a6c8cc9105923112347cd9114da0b2452b443faba61a3c21f567b85b60b1c6195641976a4ec45cd52d7ac8222b4519443f8d0e1e2c3c4843f25ae0064b5355d38d0e574a347c6870f161e242a495d50032036cb524411842a030420842f5816a1a3c17a862d2cf61dd4b5e96c1ac8e020ab5ecb7517e60b3c5e4868717e60eac5fe8abf06ea5ae460b567b8c5a1dd45ba967b17e6591c60b8a47157e01b41688bc90d0e2ff42588f14acf72dd455f837500e63c3a17ac68f016a59ec17a837d2d795afea1e8c0cad7b0eac5f9806706c20dec5ed8abf028e082c0b587d1105a20cc60b42f5acf61a3c17a80b4a6bb03ac7c7407b8f161e2401f807b11864d7217ad6bd08060fe45ba877d0f121dd41bc8245157e1814381808321f20384b5f82ad01a60bd4b4a8811007e010441e8f8f1fea435c09892fead7f2afc5ed85d70baa174c3c587890d122f2406a82332ce241f417d8be507aa2c740948fe10082043ab5ecb7507562fcc1678bc90d0e2ff45f98361182e5ade10996b6ad7719740fe56b984165ade25493b0ad6b10ac60656b380ae01541af567b8d1e59ec1be96b2abfb57f47c680e71e295ace5ba8703157e01cc78b5697841a171ab3dc62d0d1e2fcc05a8b7505ce0b3c5238bc90d0e181438196892d2e4c5c120925ea1ff02fc015468f816a1dd4b4e90ff0d1e591c3168082aca343c418c90a68d1f0eac31696752cb21a1c03386050c061dd43c196830e0a430486190b32c861a4434790b52ca259ec174855917e22fac27f93e2a1ff5a7487f862d0eea591cb3b969f0d0e29d4b2d8f14a1ff18b405a969d0c0a180c2e990fead070dccb40c37116d14b8e85996831e1d43feb3a87750f061c14b1c965901a61a1c1d5877d01fa) (q (ReplayFast.packedGroup 6 0x9440b98bf5018205c458847ef818201ea365c77d0eea15f42c687590d96301a3e9cb110f321df43ba938317d64f84b3a476f963a10be25493d084830b3c5e4879d0426306c05385d90efa030458e83cb0b1e1004416882f10321f7c9e9944717ca07540b783a5074e02fc17c960906863c845ed80f328a505c61e893d1110a4b3405394472b5e05d45f78bdf2a56582488b40a980f602d43ba8b750152591cb2c868716d62da43cd80a716e6084c0b8842f15f21f4c1208885111e4b34418876f0756069419688328edf2da43be87750eb61b2c1e18b6d02660692217d65901a617642e9878b0f12085405b80bd02f605cc0d783d903fa0bbe7c893b882e71df43ba86c50eb505c6b2c868716d62dcc2578b6904261e6c49d80a7043617642f9877d0cde2ddc0608af92b1e163c9e896c11106221401c8853259a08bcad794470fda2dc40eb816f02e205ccaf084930f561144025842f0af62dbc26e80b921fd02a60548b72834b06940e681a6815301ec05380a9016a2dd40608af904321dbc17747d38efa1dd42be858d27011dbe3ba840d07ae2d9c0ba87990d8a2a74ad981290afa12d445a42ef814e2be43ba8219081a0eac1fc8b7501c2175c2ea85f30ba60f945bb82ef0d12562c06a8b770b1e081c3cc8775081a0eac3be83792ce22a741d4812902de5af40d296c116e21f7c34888bf28bd0bbe10382ad0d0e0bbc5b5880d095e1fbcb608039045d064e2d8876f288d02a61b08b7500f62da4b2c879b0d0e2dac05483ab03260f9c57c8205080220bc4458b73048312bc22b82410b1a1b2c5b6419381a6176410a80b7017a05ec1bf40a996ea2da43cd836103262be410283c3080220bc4458b7316d22be410296590d0e2dac3cd877d0eea12bc05484570afa1d7a120c4af08ae4f442be95b316ed064e3ba934082f71e2c3c4926528fe07f49dc817b048200aa054caf916d258f4ac792a327a101ee05a807b015209440c981cf853a495414d96091f2d064e0e780a904be094412e96390d0e58342eb87750f06291c5fe85b701961f4c20492b70756305c0f1821709622afc58e81291f52064c60d8bdb07ae0d6caaf902e8fa7073c054825f04a2097478e8b1d2c1a291cb1c868717fa305c06585b70fa5455624a84290aa91f4e2588abf0252064c1bc8bda8327080c1f6814702c61f343e987d1102e1ed43e48887069203bc3b2819308ad3c76b1c825f04a258343ba935b24b64bc460d8abf17ca1c2c1d58c171e3a1aeca1586c9180d3c76523868717fa305c2588be5042e175c2e9878b0f120de4b4a8bdb06163c720e7c0a904be0974b1c868705be0bac51f81cf0d3e29143cc84af2cee408e09493e2839f02a416f82eb2c1a1dd49ad925b25e20eac51d96370e1659dc0e78a450d7650ac3648a40839f02a416f82eb04be0944811416d82da073c0b45023ac1a1dd49ad8217256e496cb1c8687147e29142578a3b042e175c2e9878b0f120de4b4a8a3924b23c760d5936d05f63cac78e4fa98406163c9e896c1110e221407387d1259a518a093c1d5034102a630196390d0e583410d85f30efa1dd48118409256e0eac0ff82171f5228945ba8af916e6455401a822f0fda02a4b1b83d70eb24e0c5b3857d16da05d497592cf25ed02a6512915501522dcc3cc8b6b0196590449d83ab0cde163c9e895e1110a4b34093842d0f55408e8118fa926fe2dd27d4c29d24aa0a6cafe838f1fbe0c8c7d4537fa6fe52148115635a7062db2a42c69f153a58e4343960d06c20de45b28147153a04a45b585b7144a0eac0728b6707ae58dc101964116e645549e880e729094dfe811960d07aa57f45ba960d20460f549bf95fd8bae175414e925505360a147ef802106460c3c7d4537fa04658341ed96370f264dfc0908b73153a28941b094b4a6ff5834b4f902386c258e4343960d0efa1dd4206935b0eb607fc8118a2516ea59045b98a9d15f258dc3cc812907a25b0407393e2a0470a6414e829b1f8101eeb0680b50eea01ec20492b72bfa07fc10b963f2046097412f8efb0c060ce47a45023ac7e0eac05396390d0e58342ea902326fe2dd45d08a33176a2aac584829d051212c409496c120225b4c5dc537fac7e0eac05385d50d3e4dfc14e828905ca28b45048a31025212bcb6096d520214dfe34f83ab014e59045b98a9d02525b043629636a04758fcb1c86872c1a5a84b1f80a70d3e408c8aac3ab0efa1dd4512964116e62a7409496c12c6e0f5c3ac8b670afa4dfa03dc0b50c0601ea795c77d0f121dd43c19689057501ee8aa825f04a258e4b1a960d2c7e5b241148f2b163a291c101836106f22f6c03d8abf028e04a40b18f070f9a0c8c40b83429e5758fc2eb81af07aa100c1bc830b00f63be479556c9a2aa097c12896352c7258342eb82df05d65b2c34f84032c7e5b2403d967702523c1c77a8ef907221972b65d6392c1a0f54b644f2b8cba3caab64ca3b2c7e0de451c830b00f60bec77c8f3ca2ab180cb1a963f0baa4554b50d02316e94556b1a963f2c6a1754b509023853a0a24811833906424554b589184a04741ec80883232b6a0e3c81156a1ad4258d4b1c96c92c194dfe0ba937ead931a1c5b585b70d3e2894101964107560d84053837916ca59dc0a3812901ca2d9c1eb963716e65b062c793d1259e069ab50d6352c1a17541ea81b92b6a) (ReplayFast.packedGroup 6 0x29541668a44ac4f2afc16d8adcac33305c603879d27c22c74b0bc2152715582ea4693bb0f9a1d94b615609ac122b729e1d3c3092958261708a14abfb130429e55ed85320a7c7c755d7842a5702ac8c58f07965922ac7c5a90eb9549e25794e7841a05c2436c29b1fa1215e347960a83a3051c21586d30a7e21b443888570fae4dd40e8816aa90b12d45e3868709562fea45ac1d51169518e0f5835ea8af0f04b2b53798f3a4de441950a58f32171a80dd01b2149515680982891ff52f361d68bcca8a70f0c58654478786595aa0fc68f2c16291c9e9d62717e509061208b812cb22fcc1678bc880f7180403d53b595664e7655682d7157d4e0e9c182cd05c62b0a9c1cadd05922b229c0d67d03f94dfe01e842298eb12ac63a439b873607f29b6d3e3277605140a38149189e04c42aa855918994d0617182cd18614b8e10684b502e14a8e3ce93baa4d32c743eac20b02520f0c3ea816ca2f304640fe511781aa445a8a5c4ab096a2fea893c799096a4eea892cab317d62fd45f881310f264f8a88bc09501325704ae984a0a1ff0abc899407b8bb601ea811c79d21c5401e5f8900385ae2f1a7fec15706b93ea628e957e9f2f15f42e04f91896a2912696cd2d0fd93cc600d807c9e572fa41768a3e97670bb45f48bb317d93c763ba9455252a4d6c3ee4ef997a22f545d9c42b2b6d2e5e10b83e4800b18e432b8899114249cc3fb8005045d2e5693480ee971f1844a93407b8c5a01ea5c5c3ab074924ee25c84ab147d08d68c88f450886466a05ad1472296110c79840a9979e0bb451c407b80f602a411a80b4901b0d841bc8bdb157e051c3f7d4c727761f4e3e68765102e0d2211ac2192769073e08c9456816b02a405a823504a2073c05a823504be0974054807b0fa62fcc1678bc90d0e305c5fe8abf09521e74b5c833327c51f4e12f825d05d259643438be901a62fc425787990bae59d43c587890cde1e0c10693bb0b8e076c0a28149110e220c5f6884510a6408c226844f09262c44214842108a208542ab848b022e575a11ac0b504821a1c11a829d16d61f4c5b983ab0fdd1f4e03d80a90482034c05a8235053a2dd43438b6b0fa6019c5b984af0f322da440683fb12762e2c5b483c315f12e2e5b483fb00ce2dcc3cc96750f161e243ba93bb27c6051409081fd039216acb0c493b8efa1dd410a8a9d15f2563c9f09634901b090405a8235053a1a1c5b58b730fdf2da454e96812d711f4e5b984af16d2084c3cc80f5042a2a742e3888f10622be45b482130f325a043b7c3c3080109065c0965916e908d605480b50d0e08d414d82412b223f52120c29b05c61a1c3e98b9082e31e640b842358fde01ec05480b516ea08d41d580d301f61a1c5b584ab16d22a745b9914f2d7258241b0967f10f259ca11ac68716d20ab407085f3101a2be43b78035045e1fb43fa87f90f8a02bc00380f90786090411a86112c864742406cb6916ea03842f98775031e0bbc7e083c52c2e58f49888b668fdf01ec05480e1016a17cc1448b7507161fba403c4af16e51fbe3438b6b0fa712ac7ea476f95f22da41e18fc0871700d40bd950e85df00d4058817ba9ce08ba0b8d62f0b8d02a60b8807b016a02a4144829d0eea591c2ea817b2b161c0c8a84241a28a582488d417382ee507ca2f4171815202d411480b500f602a45c087ef02e605c41448299161209045cd8bb50f3a034c2ec878b0f1202e405f82ef2cfa4ee4a2981fd028a2aac5c593b721c50bbe05f80b9014e17643c5877d0f121dd407e824500ae499401581fd2852060c5d9838b171d090655581e3176a2e043438ba1173605cc0698289053a0a643c180b9048258c49dc838f06be2e2cb5c4241ac1256448a741718d0e0a2414e829905c60b7c0b88b9915fe1e64120820701a6029c2ec878b0efa1e2405c80bf05de08c4b3e93b928a607f45c2814524ce2e54369937d0b8e2e5c443886b0a7a12fc2bd847729710bbe8a79609224909062ea878303c6453cb0495b5071e44941af9179170a0cfc1bf91ae82e72e043438289053a0a648a29609223609440b9959123b905ce8ee817185c64b8a054c17100f602d4054825105de05cc0bd85d50ba61a2406a8775043210341ed8b1d2c8e1e2c3be8789017e4e0c60395ed2c9a04cc9ce8703200905ce17780b5015209440b8877500f6305c10c840d04ba306c3ca8173163a163c12083e5070217542e9868901aa123cac587750432103405f964d273a2afcb2a8129200e3ff423b8807200505ce3ba8219081a17642ea85d30f1619bc92d80b7017a06bc5f281730e161a24ae0926524ce5afc5ed46cb9df23c1c1908f3c85df05c43ba807b0432103417783db01520b4c05a825f04ba1df49c1824116162f1c5e1879927c25ab2177c5d3016a01ec0b880a905a603043ba8219081a0eac128824116162f2c5e3964d273a12d410380a72d82180c19c9126848301ec0b8817b8eea086420680bf2c8e5b8c10c964c82e708643ba964701a63caca504171816a02a412e807b02e22fcc60b82cf179209040b983ab02f620cc58e882f0d96222c9a9424197e60b3c5e4868717fa097c128825d183609041d58833105e222c060876e82e3097c12e82e92cb22fc40b892ed0fa605ee06985d90ba61e2c3c48215016e02f40d783d903fa05ec177417185d259643438be9095e))) (q (ReplayFast.packedGroup 6 0x2ad49b88ab897672abc3d7c23906f609b229ed735155d0e36054971501a61e641568ef9290a5c5c34086850d0e01ec3c1820d214a221c3e8886b071a051c3d78bb306d64eec48880672c46361c39397210d8614f26c3c68701a6588c34287830e4e2f362ac972a976701ec77c82ad290a02a40699717071a051c5d98b112c46019c1b3912697671e644b5c147041a0d9cb3447af828e25bc2f893a7083e106c4b689750a9e0dac2ac93bb122225cc033812b2c4624721c6c20d214a223c418971501a61e6434387830f5e4c241c68967176625acb114bb386e2514cb2b496b80ce0dc4b2b8bcd27c5259e06986810f0608e41bd963106ba21e41ac8145060656d407a806706e24eea1c6c88310a6207c443886b17d22f3c11c837b2e6a58c41ae835917da09bc0a282f906064dd4b328bdf03ae1dac1c647af883e106c4b689611b6e08e41bd897502920dc41368067224d10b620f841b12ea36dc4b041038d861c12054cef92cc61a1c08182ed055a3be4a428213214a1e0c342971700f61a04b978883103e214c21680a9111e20c4795879906d6051cb5c966707560bb43be8775299204c41e18d872ca6563c50c442d9e5608e41bd973506b2504421b8a4305f21ab4181826f08564dd49098a3b2336075c195838482073be43438f2b0f3216c415694852e2e19bc3c1896712d628f410880cb29525144443888311121f4442987c9176656dc216966300de03bc046973501520fb40a387b502ca040ca5580330f5d5cd611c837b1ff95cce0948cc587863312b98c57b17dd2f361d5812128a62f340989481042a05fc0e28bd30b522f72b97d70b05da5cb64b4896d0be15cae26897298aa6153c0aa843aab1f1b04ac75727883e106c2a7572197da511c58b537d844e107c35b85f09df35c5c34086850d0e01ec337878328423be455e8bfb17b25c742db84ab07da051ca5294a306fa29140ff81e3042e01bc065972116364df49e18c0aa6fb155c26884db180a304409581770fcd3be6b8b94210eea1a04342868700f619bc25a94a529460df40ff81e3042e1024b9083ab1df22ad4557971f14162a34065937d27862ae29bec799096a19bc3c1855709b62aec2e3945126fa221c22880a701ce05c4422864f089e10842434ef9a94607fca528799096a171c443888310d6214cb938ef9147e28e49d38a429df3522c3cc88b706ce3be2b93d4a303fe1e6425a85c7110e1f443ba837d08120eac10b81e3294a1e0c2aa85592d4304f4393902f2d420594037972586ce28e2b50c1d5028e2f4458696a117a55c8e18486b8a8430ddca10823910f15c86b0a843b047609b2b8fc8fd11fe17c24b7c96f12e217c2b8ec97912f617c2b8dc03f010114f6369814d0efa1e0c43588190a795a4e19b90faac330c948555365841a04ac9b2933aa76f051c1069692a6974edcb0c4b8b83c2085458e934b0b1a2f94b24830317155c66b41965eae2f19f403d86850c615c5611282232c615c4e3938ab702662a32b88d2670aa914f629e9435097e0be435c5693ad26171ab87d2f102795a4e9dd888704b25a4ab86d2f116395c2e46a88d30be15b7e1678bc2ad8f5b7c5b956bfad7e29128a7d14f2d8d5c262548c28ae0f310425482cf17d15c162548b90aa1310ac0a69508ad135a245b9570389522f42589c4a9162559deb3b8af8ad7b5af41d45701895228fab7fca4105a22db2b3ad67516ed3c6e78d85c0adfb2adc55a93f325e20eac1eb8a8d156204cc0ba8abd2d4312a4103858d2d415bee04d8282973b0b3cb248b7297075bec5c182c9058e2e725c1cc3505b62e0ab7dcbcb16ee0b3c5fa56f9a0a2110482c56f7988e1c9c83256ebadd60b1c5db84a917455bae60c84a917fd5b5e2bd81eb0aad4b160988b02a29f0a748a74c47add65b5a620cbc109522f1a61cc147298d308e61c8c471706308c6208073028e4e9c962948cadeb08340a38b78ade74b34ad656f1819a4f0e0a693c2addf1c240bb88c18e6a23040d0514fa29e0a2487756edadde0b1cb7656ef98620b6c5bf42ff8e160bfab76c2c917314f0e21586d327855bae144829d22a15ba61e29648a6db1e5410685c7111e20c4a40936cadcf562cb71c283013603d2b6fcbc7059e2fc2b6ac1472da71e549dd56cf953a0b3c55656cb89522daa92ac2891e69230e92a88c2a72b04ac0d245a38b464e52b64caad05aa2acab5fcbf105aa2f1a3d7c7af01655ab61c78280a82f1c2ca0b568d82525a32a8fc8172a3d5a869a185c0aa3f207c1a182af05fd2de69b285c0944f2de4513951f05b60b1c527551f947a0b3c51b4a2796f2289451382c914552de65bc82dd05ce0b445df4b79aa3e0b841658b78ad3f1af4834407b8c5601eab4ac12907a24f442c78887110a1f44966816503aa56b2b46c3d12d8150f65bb8b6716ca2dcc5b7870b0f2a50f2b44ca4505a22f1ab3eca0b05a22ab2b3bca1905a22c2ab3aca4905a22f2ab39d6ad05be0b3454f5655acde4ee25dcd65516112a265dc82dd151159c60948131169d1c9e0948726a68b4d1422b4f93a13a0a347c956599102291ab2acb1d05ba288aae3d5c721e23fc419290a69e374b3cad546cb8d963c6a7ccd6551f0a0a247cc565585360a34845564d94460b2c5945641851a3e22b1ec059094158deb469635859a0b94525562fac5e0b9416c8bc6ac5f) (q (ReplayFast.packedGroup 6 0x67c09e812f2b5a06940ea80a702ca019c07c412f811e031c106858d0f324cec44292cd025604bc1b0896717660d9cadd837112da25a45df888310a6221c433807b0efa0c4c1958501097e455493b8be90d0619fc2f886c10606409293bc3ef0f3212bc06693dd118a11440b781772e614556047868b018e09043c195cf00f61e2c3be87890eea05140a4835b06ba361c18193231b6e4fdc2f84f2b841a1df4ad681a503aa05bc0538165074e019c32396e292cf05d41db92f6833f023c063962110e204ac66283d10d7a0f9c09e90450df2412a097c79926762214966858d0256083405493e126ca019c0ea923b033d031e04780a9294a08649a180c72716594a063c08f015252944b384af0eea591c1b083792b52051c3cc934325e23cacaab812f24b60834b2c8219081a19bc2e393bb1106019c42991550ab2031a8aac9670f3256a49b193b72879031e33787832e4e49dc06381f322a949de3c5878901ea02f40d780b724ed555e10681310b16555a9a1c08f015252949a18966acb3256c1698938a687023c05494a50f321dd4b23836106f256a40a393430252083425a9666aca72dac1698bc0ac8b08549c5c0d5271558de26a845d0ae5577e0bb8beeab772eec16b8bceab532eec1698b64ab1f011409c54c98c7a19b2a42c2d717815176111822706b1511e323958aa81f1df43ba85a50eb94fde33f95d4a6c72f141698b6ea69708042e18887110a1f449668127824e059a9a1caf905a62c2a795cb7705a62f2a77ccbef0b42577a6c3cbc505ae2fb2662cbf505ae2f2a5d9cbdf05ae2ef24bdd4b1077e05d4a2e496796e60b4c5e3489785ae2c2a438cbc305ae2faa42bcb7725e22be228bc20d02524d942c6933b03aa4d0a097cbc305a62db2054c68b011e1df43ba866f0f06215cb1c969129460df40ff81e3042e1024b17897b07561e6425a85c7110e221444487d1259a225c05488710292145cb1b835b025e1ab418183e502521a540b2864f2d521d6451d857d2691145e047868b2c72215cb4894a32c5e1e6425a821712d625ea097c08f0eea1a2cb1c88572d2202a44388149294607fcb17837d0f3212d42e3888310a6221c3e8821712f6078c03d878b0efa1e243c1835b06ba089c991812f0cfe04a40b296a9146e28fc06693748153023c3ba868b2c72215cb48962f01520df4a51821712f6078c3c185590e0a154ca5b85170a1e59142c7812920e121c65e282d91485069e34195ba8153023c3ba868b2c72215cb4887830152528c1be81ff03c6085c204962f07561e644bd858d02564cec44388850fa24b34ad681a702ea21c40ea936502ca039c51d83672c6e0c0c1ad4871811e1a2c42b96392946085c4bd962f01525a443cc887112ce58dca45836726c925ee58582d91431259e438808f0eea1a2cb1c88572d2258bc1be94a3042e078c03d878b0efa1e243c1835b06ba089c991812f0c8e18f42ad84b5027a5bda438c08f0eea1a2cb1c88572d2202a4b17879906fa1024a51821703fe01ec25a85c7110e1f444389637028e259c4bd86830cfe5c2a4bdc3ab2d41259e25a82d900de204458548718d16023c42b963929461dd4b17837d096a102410b81e300f61e2c3be87890f06573c1ad835d044e4c8c097867f2baa36dc08e965d2c8a02a4b488727027a1b34b4f412fae1617c416c895c81532f0c16c8a40811f01ec34386850cfa5c5c054897d12fe4c240478871025e303455f8c170cfa52945f9820b0d0e2ff43ce84a90b8e221c4358967274e2f6a438d7170152023c03d867d157e19f4a528bf3182e1e746038871181a034c4be897f26121dd43c1814912f62f6c1b59365163a08549a5497b84720dec1ac86ad0ab61c12438c67d294a2fcc60380d30d0e1e0cb9a8abf17b6051c1b594a517e62afc5fe8c170f3a4d9458e84a927761d9e0339622811f19f4054807b011e2afc33e8c170cfa291c104897d12fe4c243438bfd0d0a19bcb2c812f181a0524065842b0ece125429f88530eca4fda097c7831799023e33e80a9157e04bc054867d0d0e305cb2c8bfd0d0a023c606842b086e4842097c0a90cfa2afc2ad808fae2e02a433e8a47182e1a1cb2c8c070f065cd45ed80a90cfa1a1c5fe9717049e0ab4337808f025e306a408c58d02561704178d36302c904be0a38211281e04c41b3879d16f22fcc2c6970c811f01bc0a383ed0422032c2db87952da651442e3836b110e220c44482f10fa21ed43e4881102ca023c07787c5025604bc059481da0a241642218f028faf0dc41c647af87a22c4229ec4d52bbd0e36105973281535c5c03d8ef901522fc4ad48abd0f361a14340971d0d0e2fec3c1838d181610dc0a4842b0a7a019c3d78bd906d607423d7c23906f60d643568371216a438c19a91a48a7b0524105868717f61ebc5ec836b0da65994438881d10621f5ca1a8401063a24421c6c79b12f625e434286870f065cd45e68ca717b2051c1b5838d00ce01e492b90e3075604fc3ea8b1b2cd63caa1c6cc050416034cb118b1b02563312054c0a92e2a0ab477c94852e2e1a04342868700f61e0c1c68ab304264294443886b0a7a361c03c88ff156a5c7c9d38ab9179a329c92b813f06c62eccb2b8a8d07560854795c0b702fa07026c3cab30a7a034cb118a8d17670d8ca23453d8426429444388450d0e1e0c29e8bb300ce) (ReplayFast.packedGroup 6 0x2dd4b23880d17fa1a0ca92480d86f22f6c1198073182e12a440647e78152076c55f897f12fa023c5e4807b0eea1e0cb1c8a4704124f4c064806f29460df40f18217182e102458e85b1096e2154341867f0be21b0c3828559181a05243f38bdb075616c4104836702525a540728c1b07ae2f923f3cbc907de573c1ae835b24922f9409481750fcd21565238c17096e2afca5181e300de2f24337878317fa21545ed93c3181a15647b085551717184cb0a485597fa291c60b84b7157e528c0f1837d00de1e2c3be87890eea1e0cae7835d2baa4c8c34492b90c7a215478e807d0086121a42acf611eb61564b5a453b9e4e097c84141db81522afc603967d26762fcc29d8855182e2f6c1b5879d03b6591458e4855982e2ff45ed836b028e301c105879d0952597a29dc0a9157e301cb3e933b17e6023c120807b1716305a224c42b02924ebc42a87d1108a21ac0b2844909ea14ea5c5c37b180e2afc105897f12fa2f243ba866f0f061e745c58c0d0ab61c14309943d17fa19fc2f886c118360dc4aab543d895210acb3585c697170dec603897f12fa1e2c3be87890eea1e0c7fe9323287a19fc06a85f106e209a45c580fca87b1dd43c587890efa1e0c1bd8ffd26464a7cae795d50d12579c6db85e50c8e18f408e84e717fa1be4a1e877d0eea0eac3ad952b293d4cee04780a917921dd4b2394a506c20de45ba8bdb04664cec60b54e78c2618c299dc147026208340b387cd0fa2205c443834906861d9417d933b29cd59f60548c07157e023c3ba9639148e4f4ca51837d042e305c2048b1d075659ce2c6812b041201bc25b85c1102222140ea96f2ac5b2fa4254962cacd7513c9d75669896e5c02b32c01d08755976b8396ca978b2fb45b782cf17894f0e06684a9278559665b98b6316d65b2cb785653ab8e1b2c222901a8edf08143b7562d977e2fa45f696f1179d58865dd8b6505a228e2afccbbb059e2d92aefc22304d956eeadd85f12bee256aaddc95d059e24f25cecaf916d22d8c2c683c3173956a612f8f28aaaf162cb7454e7963a496c5f254858bbe1794344412782520f0c100812708014fa69f48b6c998b04ac10583cb0b222294093c82d105e1f443ef8126976701ec33b86792e16023c6628bb29487290c5b782d117892ece33c8677011e01ecb858bb32679512e1e18832a8870dc4b2b543d86e25ae2a17c88f1062520228bc79d06e2145aa0bc41f083636dc4ba540b963a502c5ed540f8cd2120a892c3c3075a2c3a1c6cb1d07860e34b2481490afa160c2c68c0d18264494603540b828e0e329fbc35b06b2054c12453e9adbe2faa93bc77d0eea49da9dbc7952aad4dd63ca81290b1e4d2a9b6c1f301f94d96b6d8db6a6c725844af933ca68703042d380f901f65804a2581c3008252ca97bc1f301f549de334962ca2ab454c87d912904a25a8a892c77d099e36dc2b9861b08ba4ae2803d6c91415145e1e185169e572ef41d68bbe9df313442a94d8783c21032662c95d05a224f25d9d5f912b5230633487588ecf039cb4a45a38b2223020edcc0717b6051c9b2419fadfe2f0a063d67d153902a604780c72d16023c05480c7294a59ca097d48517d1031e04780c7200e04bc25a877d0eea19bc0cf81db0b521b1c3ac864f29cd076e047868b018e09040cf81db06c23314803820d025e12d43cc85c7111e20c44418853015208543c1948106ce56ecae7938b011e031c5df878317d2575406693751b0e1564a2141db811e031c6629007041a04bc25a87990b8e223c41880a9042a52049c5808f018e2efc0cf9007041a04bc25a87990b8e220c42980a90cde1e0c5f480cd275e4dd42148d870ab21554af381f30ece4db20cfc08f018e21c4803820d0d1604bc25a87990b8e220c44387d1015208542d8866f0262067c77c837106ce2efcadd81db02ca019c30994e70c9e3cac1ec8bb328162efc1f7877d17d24ae406685a30f6a05e45f74f2b8efa1dd4a1741db86c2023c34580c704821e0cae79007041a04bc25a87990b8e220c40580a9042a19bc0ed814502920d6c1ae8d8704620acc13793e7250236dc9c595d49df3067c04780c710e204c4803820d0d16090409784b50f32171c44387d101521e2c3be87890eea1e0c9f1816700ce05140a381492b76361c1bd95cf06b60d7499193112b624a0421d8db6833f023c06388710262401c106812f096a1e642e3888f1062221444a888710ce1f4444180a9042a1df4662858b0d7a5204280896912da12fc0cf836106ce56ec795816500ce3be41d58be728fa191cb734ef9a6063be2795c08f018e331410685b10f06076c0ea915517662f9ca0b419f811e031c4388131200e33142c5820d0d16090409784b50f32171c44388670d7a140425f888f1062520405482150f06555c8929559028e019c6c395bb1b6e0decae793a12ba904be04780c7200e04bc04780c72c4208343cc868b048219bc3c18129033e1b1ca0784b5075625ac2e395bb110e22141bd87d1259a52dc2ac8d8729ce052432781672b660dc42be859b2bbe56b20cfc08f018e5884094820d0f3202a43378783198a0f9c2c783d10b864d2c4438883110a0d841b883670fa2202c9668bbf2b7656b40eb817702ea2fbc5d9952b1e5609bc0f193e9056504be04780c72c42401c1068799015221c4095858d2676221c44287d1259a))))) (q (q (q (ReplayFast.packedGroup 6 0x42c2a84c2130b8d0ace13782b2a93f5424176949eabf34fa40154b95972a115aae6c1112b1d56ee16b8a1aaa5f04742735213a1ba0cbc8fd921308863d8aa84d50918a554ae16c8b22aa4b00fc03e4a4b94b2292c52d550985b23072a4fc2d51841292e16b8a4a950b2a14a9282ed2a112a16a4f8a84aa4b324416a8c44aa130b6461854c78b3213a429954a7ab9a29aaa4fca5505ae29aaa4acf17088a437aa45d2812ac214baa36d2b703c60d7297bcf6125ee46aaa34c85706bd502e3be87832dad501e20e8419090d4fe68d591950882467a570c4b509562b829f4c78b0f1204548bc42f5830e0bd29f3c79b080109961ad826506bd4f4ea97844ca763089c08c9256a717178c2f48688a70345ec18d90f0a2c7432c8b1832323bd0d0e0a38342a6fb0354250406581a201929b6d5c90271134e2698552a6cb084c103820d15213da69028f690886486a9b1c61100154cee904832322d93d767ae8f6123ea110c90852f782be4192958c61b086d49de0f1964ea4ab573c1825155ae4e5c4259ac3ad07860f1459a501183c64db27dacadb04022ce27bec2072d813d6e088923c9e3b08141e1876f27f2067226cc77d0f0617ac35c84d900552ece3c5877d0f121dd45d94c41812a024c0fe4c238f161e2415b82b927012fde3c587890eca5bec9584be3946212a45164bd582320e441844bd180ba10ea5e6d2551e312f16323828297830beca1a4bb9813e07f25d9d323049929462548a50973b5c246184b79853a4512589c4a913852a260998a9694870784a03496f92ba1d5c8a7495dabfe432c1459092918b07b41d448698b3215ca42bc1e325ed21562c68b788d3f062c34f47ef8b0605dc46247e78b3252e23e9cfe3051e3fe23b2c64705011cd614e829b1ef91a7e2cc92a4870b081c0ba90a5104a0e1233cd2f111f116762ce82a1051644da2ced12f051e462a29ec28f21191126a4a8fb4871b1df43ba875b09021d721a2c29d05124042181c59d0a79067e46882e512ad05a61128223044e51a20b3c69f1771031e54482df05ca28d2054d66d2da1023e054862f015219e433d8677011e01ec3ba8783018e059c0b496c72c8e0de41b08bfb178e5c745b98bd9179a08cc60594a70da6542440d416982ce2af40b380c7011e1dd40b496472d8d05a60b3808f2d8e059c06380a9011e067c602807327e60de41b0867b07561df43ba866f17f62f1c5ec80cd0262051c11981690f9a1f3c4058817259a0acc1a1826f05f20bec5f1925b07520f5c58d816f183208042c881a0833f2dcc0b3c0c7015219e433d8677011e01ec3ba866f0f06059c0cf8aad2d9e5c7c55a8ab3179a591c1bc8ab927862aba0cfc0a90cf219ec33b808f00f61dd43378783041a0c0cb23965d033e2f345e28437068a01ccb41814923364a8cb4343038f0601ec05486770cf619e4106808f0cde0d84181965d033e2f345e28149068a01cc9dd948d25461d943e696c317d10d165b48b6316d61e74a1e430386c20de405493f30756086433c867b0cee023c03d83032bf631041a285eb0d864d0c93b8b1326ea5baa1a2c4a912dd0c0e1a2838d060608cc0a380730fdd0c0e1a2838d028e19e433d8783060601cc3618bcd2da649dc611438d8cf219ec3c1970317a24d8c0398bcd2916582c5ea43458cf219ec3378783127224f45b2965916de2f3499e4167818e02a433d808f0efa1dd43378167155a5b3c54e8ab5156e2acc06696fd09524fccb23837915820eac1b08aaf0f2a162c35e82330b7e221c44188851032202c44a82b30e6a09bc3b5870b0e120d145588abb05f25af20b3c0c7015219e433b808f00f61dd43c181672c8e067c224838d2cfe57e45e7438d811e02a433c824700f619dc0cf867b2cba4fa43378783071a1f4c03982cf179e58b41198131194e3ffcaf48f1e8fa708345b48b650f3a051cb8c4449a7ee4df435687050ab64d947fe4167818e11241bf8219011e02a433c8449048e0d84106867b0cee1f4c3f387030df651b48aa880d2e06051c09881670f9a205c6208233210e0c8c1a1480da1d6094489147e7841a5b2c5b28131028e2de49db858d10ad1f4e5b68bc317ee2f4c11980730952051c9dd87d3291911261b0820d015219e433d8677011e19bc1bc93e92cba0e3438187e7059e01cc5f484491ec22fb4b0a969a8fcf2da45ce9557276208545c183ad28da4f9c5b3438d96c62efc03981310f3a4f8a181c95d12b64cf20cfd5bb2e59031e047968901522ecc04780c70cf219ec3378783060658840a3838d033e2f3452196590da6531c1b687cd102e21a41a493a704662f021c6c08f2c42051c1068a27015219ec3ba965b2cd20e34408836125a259da1c6c20d144e596cb3496d3102259d497896768607023c0548bb3144e19e433b807b0eea1e0c207837927ee078c10b840926fa0c0c356835d07ca1c14b6d86971b6e56cc0edc5a50ab502a604780a917922afc0ed87e7101a215460b94a517e60e345ed836b0f3a5914a05438da94a2fcc3ce8f1d06e24e2c1c64f1d8f3a08541b8838c90ab52945f98855182d216642c882e90ab2ff406685b704160fbc337878309521e74a1e85c7181a220c2ac8853275e10a42aa95e70a9e05140f98bdb099e1ed41b58c13254605dc0339623163920363f380a9157e023c5e4807b0f161df43c487750482) (q (ReplayFast.packedGroup 6 0x3ae42a68cdb08464a4c27584f91ac64cbc7668041022615ac01580d903fa06d49b04cdb80b2176c2ec883524ea373474a83391ac601040898461005520de2eb85d30b6616c441b8cdb19ca00f46878cef09ca150466b843d09fe4a4c00d883b263a21fc282885b19f1343e2d985b51b3120de2d985b5106e364c01e8d0f1cf2366627986a11c1e228a687c3391aa2142ca71485b8e52164a41bc5d32c8653f42a08d0f1b4620dc27f8d5d0c5a55a241bc03d0ba653f42a08059114620fc41b87f710b6366468f8e5b0672093c98d8d5c9b3300fc03e85b70b62038469ac6910979343e02c85db0bb217cc2d985af0b6a13cc35084c70f66555441d842325264bfc016803d1a6a343c01d8d990132126c03e802b01e6043267ec6010be6174c2d985b51d0a36cc67e8ed329fa00f42a08ec309e61a842118e0fa656131a6f4c093013220026e6c5b70b6618dc2294db9849e02026b7c08d08a9334e76c8cd31ade36e4381832d1c6934be0cb859490f749d443d4d03822600aa669ce7519a65ccc6814cd399a634bc0758db9053600f42ff85b70b62110476c8e892ad2185ca7e824f0a8208bc76487f50f8a20f442e80af084612f404684ed0d223a7477084751dc9334e0208cd30b5e110476c8e892ad2106c02c96430c2e574ca7e826904d601f406a8ffd1b9a49ec71a80f3222e4a7408681fd1bd2495c9d882af130a0cfc7075733888e39d673a94ed1db15cc63d1840888b318dc22c4d978bfe365ab97c08b07160abc2e58274a7fb42949fe853ea6f3084c9bc523f8d821b140d346cf87ea1b6c3c743498d9e1e0c1a4823105853e9e31586250be13e4e7c9829b05123e9a851d23f04994066851833906464062b96c6e10aa95cae1cb9464a1473fac19290a2ae1719f40a1970b057d5c86358830aae330e5c1f256bbad76050ab8bc2bf24f2036c12557118032035c1258142ae1b01b4365520b885632925a3c42b168d480635986af0f1d415682a920b09e24802b85c0d70509048e0918074ae134c5c30b8bd100c6050ab83c61904955c1635486a70f1d5c0e10183d30156068ab1bc7172c6d5bfe38a83a8a87f1e941534e2d8f2a162c35e870b287e16fa714ce2d1c5207f236bc6d70daa17c2b7ec7a72c8d519e1049466a75b1e649d656f78f3e1d629d6c21127595bce1ed93f2ac3b0854b0e8757038515362a680610879546e36c85548fab0dc43ea54e5808e5392529d51b14a55bae320846cadd3187c3c752b1a7520b0c34392b0adcf5314015935700ae0b0a162c22305895b8e00a801d00fd568629b95a10a5d5b8620e84190bce1764336848289c31aac270443fadc210fc17682e1180d5b86b708a64a49f493c1e083ad17c15b8653d82e3148110fe5f5843f190159962f19664adbf177c5e856db8ba6177433656d780fe014c02c84a4ada310dc21e805d100105ce10183d3015605cab67c63f0cd9596e41688291032207cb2d8346ad9716a43b056c98b4a1d82b63c77d0ee21a6ab61c62b0c4a4b2ab60c6170c615af612f8e5aad6b2bec58482d715fd5a8e20d96a299270dd41b48acc98632ce4649858919152dfe6188b7e8a2306ec28845f78c9e17dab05c2092c153be636e8ef8ad531b6cb9a53af8cea4eba653c6dd194d396e2fc8e5a86071c5c1814ffd8dca3ff2a8ac6232db51ad60a886b4a7470f649d154f58bf253d214ac2952a291196a1c8464ac271874b0956878d2e5a1ab51c61b0be10bc610682f0ad43004c00d8080acbf0aacb2f569f8c265a76302863085570a841558f8705263e6a155c2a905555a6e00a801d01015a5663f8b370b0631f28a8c61b0932585243ec0572d1520e62c9887d1071201e4038b74987f0b3c1748c3e9fb745447ed539f8c3a091a627c149189d30c661882cf05d231125bfcb7f17313e965558aa305ae2a7a152c2a51f492156103812b10a90aae14b82ab211945469cf9097052e3e3a403c80716d53f6e8a88fdb052243e20b5c07302d5542e048950aa13b2ccc5f95095a13a423c2799094a56b014495a4b7d96fa2e4c16b8ba8ad1b40a481c84f320615a2e30e8248a327464c27f84f52369464e8cc84f723251446022851126c15a26b769689058e0b6c5ce568989525c145bdc2c916f55a1e30996838c0218c2618cc9105a630c25bfcbb505ae2dfab3fd67f2d06274c169898cad070ba4167899eacff255c4a082d7128d1ec602687b0acfb58c434455139e8e42f412a910e9de33bc4a898f18a73f0a4c9cf5677856e2f12afccff502be42f2a97c2272bf14d967c484431f15483e35b952e8bef17dc9074fd5adc20a747ea829b2dc13ed6461808e952f2a5c9b28fb4acbf3f048a2829121a12cceb2f8b1d075e2ccab3ac7830c365ca4958506da0da13cc829566d82ee160cad64c75ad3a12d463a55279386242c4e99527139d27ee499858313f559ae164836b184101ae035816aacbf0f1c1d88be487170a441c54a97a6ca082c1028a96823b047429953cd8efa060c9f483a8904b4f4441293ccacbb42f4190915aacb707541c456598b361d62b27c3c52d711d9e1068766ac5b4a046db549f80a208da3b3c7672d194e1e2c893869497527c5255621876e0ee459e55ff866641a261ec2d91879546ea8d95ff1901582e1058201143957fe16a8c3e94a7299453d82d714a5455e81391570642) (ReplayFast.packedGroup 6 0x33e42da85b10b3e32fa6ccc59b0d7a334a6b3c1850312078420d802b017e4b7465ed2572d8129fe24f937d0cf629fc25c8cbc9a13127c250877d282933e62b985750efa508a2a1c5b70b62334c2cd85431b5922e60c593aa8a8702742cf87130ae615e40f785b50b6216dc64e84db0a861c4c4ed89d90b5e1bfc3ac95db0f1d166e04e85b70b6a16c445c8d0919f2327464c8ca9099e166ca784cf98b6a16c467c8d09117202740e785b10ab227944f38cb519a21c4c0d384db1aa3167c2b94d098b6616d42d88d51197122e62d985b11a1222e46a8c559195922e668485b70b6222e42ac8c989173073c04e8d090b6222e4400849f03da106c2a08cd10aea34d62cc89e491730274684877d1172133c43448b98cf61df43c181cf013a34243b687690b6227944f38cb3034e12e426d8a79281615cca48857b0d72035421a857d169a07840c4818b05f254bc63894b1017e0efc40f92dd1172109c39b864f090d347e26d81a69a1316d42d88cf9995616d42d8809d0b6e32740e78cd71002127c06e94d899af16d42d889ef0b6e32742d98cb913e21df40d384d510d1334624f88010a8210cc0f680a10af5332ea05849e81431c5c38d85f0813b16dc2da85b10142117464e80a108ba118c04e81cf19a616dc2d785b113b2156437f8c991996334466b8ce59d7e13cc27b8e6b29da359a66bc41d19c9332e2db85b1014211742ac8c990dfe2764231841d039e334c2d784f909de13f466b8ccb1cc633962b784db1b3133363d0878e8e5b035425240a1813a046c20e81cf19a616dc2d985af0b62156457889f7194632b422f87030dfe028464583f1035a19ec3178fa717624804358929f18ca0db471284ef1c5d06b62d885b30b6e328c66084b915020354a52863129ce06b2050ccd3013a046c2ac85b30b6232b438185b7194611844fb8af1083a1cb454080d5199a02841b88e2e8143073c66984f909de13f466b8e631a9a150408984a50142394a66bc42729da335c6ae84450a823542666c5b30b62156465689f719ca1af4661472d8b6202742d989f715e2107466981dd0ed2038425c806f198233346728cc30e5a438c1ba862f176133963d286692d861d62666ccf9036b18bc041411b8b6616d42d88cb8813b16cc2da85b1013a32e42db85b50b62117464e409d88de027423a8e711b6616cc2d8811b013a11bc6d98d35083a073c2db85b30b62328c33d862f0c4a16c42d989f70be2332c2d985af0b622ec437f870315e21ac470c929f06da31920d6c6170949046e3488cc0814316cc2d894e7198212e42228a8124ae338a04ec4471b6634d40da809d014211b40f6841d035a150408d84a50cf616cc2d88cc113ee073c2208ccc835b36cc69a81b5013a028423681ed03d610740e78cd31a1212942a384330ab216c42d989f703de16bc6568d1f09fe13cc0d68d5c836b36cc20e81cf19a616dc2d985af0b62078c0f281e713ee328c6728d09094a151c2198559195a13fc2798d5d036a347e97085ac9a131e0c24c855699cb073c6d985b70b6616c465181e50a82129433d89f7083a069c35a8cc12bd611042238ccd89723394540925729cd02766d985b70b6616c46518ccd0a8202740fc878b094902766d98ccd0a0a15142a0841d19a616cc2d785b103fa02744fb8cad09fe16bc22084471aa233940899408999b34246d98d35083a073c66985b70b6616bc2d884771b4613cc6668d1f13ee328c6b784611b72155c933804124ee33bc0748a809b73152424d81fc9b4714742d985b11959342666985fb08ee368c27984c70f6620ec9498423006e34226d1ccd31aba0ce46d14db399a616dc2d8859f08ba166464c8dad8d7a32a26ccd5e50be1364e00a80270275363600895789adf185436e85f09a6b118c2db85b30b62117c6514d1780864f5267ec0490a2a49b266dc04724d9116e2db85b3012218ec22d41cf8c0a073a43dcdcd10f6139242dc4372c2a33d42a08cee906f1af46d645f3837257320e7c1cf19a515ae2db85b31add13962d985b110b5131e2d985b50d42131a0e7c6010ad639c46c684e51ca611147338ce3039e1fb43fa87f124ea21749578dcd1cae17cc68b829d106e12e432c87291b3120de2db85b11a6917ce2db85b101d634d20e7c6011ce2363466585d70b5e17cc68b83391cb6353419a8323049e010466d8e3b1bea5a840418055039e4db22f9c6011ce2363466585db0bb2175c2d7803f067235342f98e6b0b26398c285811326c24c740d881a90a8a3104a0445938b6616d435084ef0b2656fc26345f383764b9a2c9c5b30b621ca4277859289cb15ac6c685f30ad6139473186011ce2363441b8ce31b2633f468b4d9988ee39aa6c9c0310d4216cc2da80e90552364c3f687f510be1f142668009015d364e72d832f0646093c12a8e191bea4b546e24cfd866a38ec0dc958f02220c8c6fa48378d4218047388d8d1996176c2ec85b30b5e16d4b218059008233f468b8d930056040426688611096373472b849b106e04326c9c0590172549204cc099005533f602086a10b6616d4154803519b61fb43fa885f0f8a131c26684eb0012040495480b289cb15ac6c684e51ccd336e0208db91cb520de079952489cb175c27285f3867235322b5c5db0bb2175c2f985d30b5e111c2208cfd106e33d473f8ccf1b52590c02c803d1a1e))) (q (ReplayFast.packedGroup 6 0x6142d985b10b6a32e402e81d316a604c40ec8cbf24c65464664886883b31c8c2da85b1030a01740e98b530b6632e4275843b0d9a1aa49e041d38b6a16c442d8c8507e204ac0c784eb0d761db40ec81d30ed204f44348555197d21a62da85b113de27c42d98cb90b5e1c4c91f86cf0f1e318c37583671a8d216e095818f0b6a16c44f789f10b6632e4275876d0b5e07640e9876910b632fc389923f027a0dc46648d470dd61e3a42dc6bb0aab0f4442d44e78c2e53f20c2c4eb030a07cc0fc80d50aaa01742d985af0b622a0425c8cc10cf65c1437c86d900ba154c2738013279219ec2a1862f2dad15a63bd854b03b915562aa845d093e10cc20d818503f216bc02e970501ba03540f984eb0db21e3c38d86dd0df2154c2b484852a4a150a2aac18503e601743c1849d0df2155242dc59128364e1a36ec60b24da00542f8454f8c065a8a299c683086612920c2c185039f1be402e418580ba16cc2da8185039e19fc34385330d3a1ab435581ad09323a5475c8e0502121334430884b08b615ac6f0958b1a4914ce3c1972700ba14cc30181a6839f061402e85af100212940e784330a66180c20e817c8a6716cc2d889f6830b061492e41cfae0a1aac35381f50aa5061621d805d039e1aac3c197270cfe1a0c0c285f08877180c02e41cf8f0614cc0d641858d0e19ec2d889ff13320b344bc41558bbe178c2198452813b0614015405d82aa02740e785b70b6a16c402e8c9d13b2276c21d85490a9e15442138599099e166e370849b8142126c2f884630ae5154673f844519e9153e04e85b10b6e017421d85490b6a32740aa81cf290e1554936842703c607cc02380f71a4a33d40748a728937136c2a7443b8b6216dc02e85b5193a027430b849b0876153e36e9728887716c42db805d13b627642da8c9d02aa02740e78cd3087602842f8800f0936153c23188688a9f16c42db8c9924da3ae42798e66893710ec0078155013a073c25f84cf24da216c2238e6688a7069c24f84a508d207ccb9685f080bb126c0aa805d09b6133c20f809d039e114c2a4926d08ba00540d3849e8a93399c2208e7e88a7055422e805d0866126c0aa84db099e107c04e81cf0b6e16cc2a4926d002a00b402381a7014217c4400863303da15e423d8e951a4a36a47698453055253d22a4c4a300ba10cc24d854b02aa107c04e81cf0b5e333c733844719ea151c40081e501aa15243d2862f0f1e5b8c05045498b6218c4a518a848a8f1dd433d94e704d61c1202ec155013a11742a3805d0c2e53f42a1405d82aa11742a381cf0c2e01722a3c5b50b6229fa02ec43d001e01749368cd71001126e0aa845d0935150e733844719e9126e2da85b1093605540e78cd31b46150c2bd81ed1002335c35e8caa8a8705542da85b1093627bc4f881cf0efa4e5c050454183d607ccadc857a8937055404e81ad09361e0c299c77d093252f42a9449b82aa126c0f9925c893702740d681550aa61dec92e81dd83da126c2bd41ad8aa2153c0f987830949055666981cf013a07742a081dd013a055409085310a6611bc2d985b10b6a32e42db8ca303ba027436c855303e6073c40084a30cf606b20aac5b30b62077404e85b519721b64578855302aa13ac9468c6513ee16dc65189f919a63ae46b184c710c2212c2a18e67088e33d41b38041010209ac71545438b6e16cc2129267010e118422a8e948a8316cc2d88cad1d7213cc27b8e6729a2358a21ac67b2d861e3a0eec5b70b6616c465181dd01aa037c5408c430b6216cc1658c1083bb16dc2d985b11946150440085b5197207742a58433086a27dc20f81cf0b5e117c23085f10d66137c01585430f4a18bc3c786cf17620fdc6798c650466310a2a1c5b10b66330431884b9150202fc2d885b313ee495c07c45418b6616c42db8ca3039e19ec34381ad9982310c0d682d7191507762d885b313ee16dc65185b51972107c04e81cf03ba12943c1867b198212e45408e7f2bd6539c222915500f233d20eec5b10b6627dc2db8ca30b6a32e404e81cf03e65cb42aa87830dba127c0bec45f0be102762db85b30b6a16c404e85431972328c0be8541093e4df433d8a81097233020bec09d0b6e16cc2d88543194627dc2da8cb913f2166c0e78cd30b5e347c2a3843302fa20040f681e503f2035454084b91982077467292cb199907762db85b30b62328c27581dd0a9249b402381c308f61e9494145498a92398c27f8d5c8a9313cc6a641dd8b6616c454094ed15e201bc317808319de13cc671417d8b62150c2d9809d0b6a32e42db8ca31a3e15242a389f713f2073c3be878b0cf6069c24e8cc10d7212e45408d672b824fa40ee8b5702fa32f4ad841dd8b6616c42a185b7194619ec0e781dd0ed22bc43eb81ad1915359e2d981dd0ed216c410a821916ae322c3eb8af099cb16cc2d88b5709d6330c2d6859119c9347e24f84a10f0607cc2ab4a0383da15ea2a1c543013a073c2da85b11b32359c20f8db31b7232fc5018d1e9b73150c04e8db90b3e34226dccd670b3613aca7b4db38b6a16c4400849f03da15049c88cbe9acf36642a1809d039e16c46d18ccb0836359c4008cd103da280c6d6c7130af5359e04e877d0af6150c6cc8da3199619ec21a8cf9039e16c46d684b90b3e2a1c5018d669b5b02742a1867b1b3233e42d8859f198d353627b8d4c9b47) (q (ReplayFast.packedGroup 6 0x1e9c3b4454384fe026c5dc4541a3265a32299c78310fa0d7228dc6290c5a17c2284c4852dd61232262d01922de0c8482b42c5844a0b12261c67d0f1d126e1fa814f22f2119636d835a887717e46e98e5a870700d439287f485fb10ec1f982fd261e53ac24342fd887639bc1f983f507ee376417e828f177a2eec1c1944509350e0e1c18e3907ea0fdc5dd83f3177a352c232849b85f637ca232c78107e61de41fa83f707e253bca918e611ce60f7c1ee84f70eb216a45e1438387ee0fcc5de83f1177e1e043bc83ab07660e0c5e58df32a461d6a21dc3f307ee0fc421d8d731bb20bf41458f2a88a700840088138887738e46c58d451ce639f41f983f5288a545a17eccf3055e376213bc7a50d35087e33a96f083bb087c04587aa801b00346d7410b843a4ad2006c10b001a119473684731d32114c2de8ead02963a0c248847f1dba1a445fe414b8b7616f408d410b88ca39b4006847f01671e243bb869a801b00342328e6c801b16f40ee8cfb08a6590c741800d1d5a34a474c81fb03d2124407580fb0b7a28fa006c1dd19f634a401a8453001a010c2de96431d06104c127821b0b721144aa384711bca3b74756808b0bf218e424d868b2a0e226444f92730f8a09dc05780b301c205d43e1807f14e2012c38687ab0aca10ec17e814b0986042c43b449baa8e37942388edd0c7217e4694808b03ba33ec01a8453001a3ab430285bd2c863a0c209824f043616ec2dc863114ea17742ef860d0c3203842368dc9015e008402887bf09d229bc3d587e9098a3b02006cd29093639b40068e9908e23b7472d87f1255e551c6f286390bf2114c32b86911d5900360ee8cfb093639b400685fd1dc65354767400d9a5202340ee8cfb093639b401a8453043608bc284800d06723b8a284cd6929da3b3a006c7f52a9a3a0c2098509087600340288dc90a1f09a4ac14509a81a35a224dcd29006a114c2ff822f0fea20f4211849b1dc61be4767449b89fe13cc7678d692ab63b020eecd2903ba3b8c2fe849b1d32097caa38de5071603a4756449b83ba3b8c2fe8d2904be023401a8453045e1fd43e2846981ce02ba0eecd29006a114c10d825f01ce077474184130c06142474c808d08d239b4057849b0f7e1eac21d94d31ad11426aa38de5071617fc2fc8e6d08e23b720eec25f093600d422985bb0b7a4ccc6e485091d32551c6f282af03b9142628484691cd9142604684150b7a16ec9998dc90836039c12f849b006a114c10d954f1d8202bc3df87c524e61eac3fa972f08760424b5e8de51ad2382476e86430a56185c35686dc893716ec2de804d009e559a234c5bb0b7a110c08d8e8288cb16f47568441088e3a0cb218cfa88a7114c1448de488a71e240fd85bb0b7a114c14d8d2928e20b0c23f93331cda3ab42208e8288a70a7476e443b820e0414704953d1d8110ce35084ca83eb07d481284f3203d07d627f84f522f9077604581dd0b9617243fd827483bb08bc0ec87ed0b9a49cc13a41d99a5a08ba0e7d515035b037cb42418983c64ada0c2c6c90d8617c20aac3f70d0a1e3a08dc617086d02760c4809c813300fc04c405d80ba073c0aa405d8236061421d805d24da003c98b405d8b62046c2db843b13b627642da8c9d0b66328c02e851f0a4a133c212849b08ca1b840f587ca830b10ec2db85b10236276c4ec85b5193a16cc651805d039e05542a884272a5214942cd948682ab046c2a196430a91046e21d81550236061402e94270e8e1664366417d8432101a08dc155023606143ba85b30b6227e44fb87a5198210ec25c8a8101aa14cc0be8800830b061402e86ab0bda17ac2eb81550ef21dd43b985b30b6a16c465c81ad0aa607ac0f181f302a22bc4400846103b21b0c2d985af0b6232b475c8cf5084e502473384f51ac507662d985b100ce01bc2a18a8108e649da0d6c1550dea01720c2c05d0d5605543ba877108ba127c0ee880082ab01740c281d902aa1aac35381f5035a150437c8552835b01742d985b1035907d602e8155030a16cc2d8845d035b1b0c65641558a1207640c2805d0b6206b40fa81550a36279421d81a708ba33420aac43b03b206b40fa8509030a16bc2d88d3502a907d620f841d0836332a0aac1a702aa114c05085f108d220040fc85690f1d06b628481d9030a01742d985af0b6227e465689f70a1e146c0d684330876069c2f886d90aa607cc0fa88010c921e3a284c05d03b2142421985550b6216cc2a789f7030a32b436189f908be180c2f845098b6606142d8854f195a017436181d90a9e16cc0c285b1195a10ec2aa89f713f201740d384a503e6117c2f886e10a125cb22aac5b10b66153c4fb89f903b201742aa876d1a3e127c35581a68edb153c2d981850b6232b402e86c30a9e15542d885b313ee27e40d3876c8aab017430585548edb16c42a785b303b210cc4fb89f900ba200406a8a810972330430185f10cc24a0a2a7c1d9030a01742d8845d19f2342420f86ab099e10cc4f2854f284a1c6c05086dd0aab181c241454f80ba19fc2a741d983b206142d885b5195627bc4f885b3197201743b6963708ba33e428984830c0e069ca1185548edb16cc2d885b5197211742d985b10b6a32e430b8d088ed30de42054555814217c4234857883b316d42d88185195616cc2cc8cb883a7062c38f83a4830b06142da85b115da) (ReplayFast.packedGroup 6 0x12c47cb8887108a1f4431789cf13fa270c47184b1128e27f44e1841b083e4dc44e38db7135230e448545a382661af42d14d6391c6274c172896c9ac31af43984d51883a107c3898d5093fb1a1c4fe4d5d93761c2445c89ca9a9b272c6a5892893fb106c20e80df094d24ae00f801700f9188e31182e7059e2362311c8d105aa250227bc62312564f644fe84f7003e106400b841b0ab63da4317808089ef27f420d841f1b6e1b64b93855703d6078c0e286f909ed281620d841d0cf6129a27bc01f0832106c20f84f7140a4874221862f26363dba27bc419083e471c27b8f6f0c5e1c0c2f791972242096cac44a058836107c27992170882489a27bc41f083247fc014920d09ee57a482949fd9a9617ac2ec85e70832178420e89fd13f21614502866909160304478971d25e20b844e749fd9a96106420e858b0afe27f4334848b018223b44bb82e125e2272a495c92b0c4524de33d849e925724c420c841d1256162ca078936925724c420d8029002e04ec6a692b3125612a420c91f7083e419c27a92269a9b23e400f8419002e233403e806f1a9a35747ac84f51e09357627884ed1dfd353620c841f1e023d9c27d8f549a970604a1c4d478832106c8e391cf08863d3a4f4c8e312da0b2c4c64623925a188c4f489c51a8e0b844b949e9a7b2030447489e905ca25ca4f0c41b083e051c0a489e09a8f0304474476381be1d8a4f0c9ab1b6e27825c5c3352155188e0148017027e072230fd03f208e157c821443586f210221a9c3790db60d6c0f1840e83ff553421a83f703fe2e2c30f87a50f1e188c1a94d23abda433230fc61f1a4658546a2d25f286d188e5c58d450c962e2c6a294c50836188a6a2d285039e49e2311c623290651ec1424b0996220b9c50c488180b25c6a1cfd1b121e20c9c8ef4353a69a020a0ffc0830c2e53f421a9643286e4d4467780df26ce1a1cb6094830baa0a140ab860107ee553402c806708523494b8d835303fe0e7c44082df05d227bc5f84881885210d4b6086010c2e53f4b21943726a233bc06f93670d0e520c2ea828500b25534692971b07ee055c1a9839f042a589c5848881182d2c26033837316122fcc929870308912c261b982db0f3a49a21cfc21500ce35145558b9b176a2c243ce87d486a757041a9839f25be0d6a6a2c06703fe35144f78b729a8b220425a8fd49a6b4124868833923d50c7618e83350fcd0c7618e8ffb063e3f9218ec31d066e42ba696d4372baa0b0a694c74b0e7e1e3a692c219081d10d621a80829a47187c37294fc9a3f47d491684ff20c9342610385832689340e06a80fa99f72c2cac88bc699eb163c103930a99df187c36c94fc886b553402c841b19de33d43d28b8b0d361bb438186f90c2e590cb2394fd01aa29bc2ac86412e365a6c7d380fb03ce085498384350d6251ec67cc3e1248933d602c8cf499df01646778cf584820fc410c971b2c02215cae0964299df016420d87a517161a6c30b964329fa0354537864119dd2e2e33d8b8a99df1e94b8d969b10ae03ec7d38c2b03ce1acc35344c5a03213124a2c955127e0b5c4a24b8586e20d9c5c24ce58c7a18fc3c74ad595aa1032671d0751fea0c8c8104cd7865e0c9c8f34cd3856a4fb4ab94cd1a6ba43aa667c2e914c90e6e98485f10c8649e21a9c35307353336b388133153132de5a78c811966564465b4ccb88ea14da664c63d0c864e12440c88119220b7c5cc488185b60b8c5da4859948e220460b449790b2125a5d4d72b080a1e3a511ca2305aa2ca2567cacf06ce2ea265ed0d721e613d47fa4cb982a230aa269c6d909a511ae06c846a99171b0436285f097530d8c56e4a7b94f62ea41738c80990b0bac1768b9298c70f446364acf959e0dc46294c3f8db60d7a615c6d90aa52ee661f8c2b05a632025d8c2c302862d4e03d94c895db14a4abf4a818c862a0256ac1e505852b16a638536950b153c56a4a81aae60a0404d82c288d711ac4004a7fa5024a7a539c0d3058529be06a867b100128fe334869a93ef190cada44358f3e10d24f7c4b5214a221c42284b5089927961d582992c21227e44f8a2500e6282a44fc07100de2a72262c4c521b5159e2b3920e90430ee417d9449104250d243ec62b0dad21de125931500b649e2434c0412a75216e02b826901011fee19183350672405a3f3c7e706420ccc8b447e7a0960c6c81247e384720b0a3e5c175077e068a3e1d62d253d1db62ea85e50d991c9613591aa8d931b247688da70e4a348ca758ddf19e63a94002c2930bf20944157869100091c963648ed11b4e0aa401a876d19e60fcc1fb82511cb61fb43fa92730f8a1d1c6ef950d29f23a4a364cda70e4a39141f983f1299e1b2476b476d8e4a39141f983f1031e0f723a3c2af2be11c963a387251ac20c74a918e028ed32cd4b108b2e8e8f1c946b083371dad1c966d383f307ea511418d8e028dbb13e4b0246c987e60fd419c83231ac2511470146a78b764f7a2e6c0d32c2d133e26787e68b931ac418845af821a04fa2d4c0411a05166e1f681470fc515a6679825919b1153e2a78a110ad22a9c16e8ab68ad315a43178aea8ad32adc2a782e5142115963d484088a9f0864207854e8aab1ea4b2345519a6e568c6dd454f956e154457582df0a9d154655b8551294a19f406982c326a24b222a8cac5058e153ea528aa68a93)))) (q (q (ReplayFast.packedGroup 6 0x24a420f841d05d622e44e5817713ae273c3ca83d1040e16249a2812912150bae0388173033e0aec4dd89d7125227f44e180250bce273c3ed84af13a60a149bd42bb8432528c00f80d305760b0c2f08d2504950aee10c8775081a0aec61182190eea591c3c18029003e103c381972702b10aee06983f7003e0af415d8d2505810aee3ba82672c8d067e0b98071033e354497783d7004a179c142938501a64ee43d19647043200a40c6865c833f05cc49489cf033e27f44e182070c9e12a433489d3034319c40b8419f883210740cf89c50b4a120a0cfd407014e273c20c841d090605cc494859f139605dc2c6896d040e27f44e184a9079a3c6a0b9c5cd00e305cc3908071033e0aec175842d042e0684a51893c8343085c0d082e52946255a22bc7fb0fcd10b619e85eb00520c340d085ab0b4e17ac2ec86cd002e093c014932d085a04fcb8642eb83420aec49a89310f3224c4a1988f885770cf415d82eb0c5e2462175c7a90bce085c92d96032e16099c2f742bb8f52007c2f385e1049e092c6e2801f0bc2093c125814303ca580c00b85eb00520c340d088f9265a04e403686fb0d95067e03881730e42067c15d88f908ae0baa2a4c3510495115e1bc890685d7085c2ec85e72c0619b4175442d8bd617642f385e12e3e0b9448b42eb804a179c98681bf07aa0a1446188fe857719e40cfc1a1033e0aec996842d06f20baa216c017005236a409c891900da0dcc77d8f0f06660ce479f87551e910bae9788922833f068415d932d033e260c4db8959045201b41b983791e1d0aeea108da71245067e0d0932d057601b448c893d12860de410b9603033d0aee2ec80250bce0bac48c893d1286085c1bc85492c0606fc1ea866d0576255a175c37305ba17ac014891d12c20de42a48f0f037a0f5477d830f06423cda15dc2850ca63bc2038c1730e420aec0d0820313fa17ac2ec85e70bc201c44b889830b6e032c175942112c25c7425893d1111e10b42cd88fe885b107420f817702ea25dc45c896485d7068403889830afa0bac0d0893d13fa25c406585b7040617ac2ec85e70bc2039c075971d0f2a4f44443888f0fa24cb4b8f842d04ba4f844b9859912ee05dc2cd89612c36505a216c41b1e2610ac61c842c85d724f44fe89710196260c10185eb0bb2179c2f0971d09621e545ca806d11fd01c60d089fd05d601c416e895280e302ac101857d08ae032c258857b00e201bc47d457b972a0b743ca895888af0b744a442eb8c5e063c0128017018a17642f3866d280d0aee0b987210342063c0128017018a15ec17582bb06f21e8c2f58029003e00942f385e1061a092c67a93b9050a0794461875708190aee055818f057615f44fe85eb005200942f39421061a33d414285a508ae35a44b742eb8342063c15d857b06fa25fc175893c8af7063c15d8025002e03140d089fd0f4617ac2ec80250bce178420e841f256e10240f083ab07ae1d5c3a1857b050a230c4b8897f12ee5c74b8f84b30f3205dc0948d08857700942f382bb2c0615940f283d7050a4da215dc5eb0052179c15d9421061a33d46d142bb8f4600942f3841d083e1c2420683d70e860a1415d8a0326d11c2633e83f703ca07a46a681430f1e0d442f744578406276c4de891313ce16dc06583eb02ea10bc3f293fa885f106c20f8147029226c46db89f0834323c422b88f50f5236e401285e7002e235406281a1050a4da40f2840d11861d5c1f241a188ae23d400f85e10342221421793d70aca07940a18d9906fa1592217cdb9119a27f447383d7085e23da0d0cdb9119a23541e6841f083a22e44768177040e15f49668895034256ac6ec88f70f2a1c24151873688af36e4466820713fa239c2be8799095e115c44292cd112a23546e488df079a107c20e88b911da05dc103857d034251e46ef4dc98f32081c2be8175077606846e48ddf91ee37662d288e9025623226e4c653298536e66b382170bce1e9ca5185ef1b72371692d970a9b731e9c2d585d9004a179c92d935b11aa19b414281bf1185359e10b840e8e4305cc6b392f11b4e36bc6a583f70bd6007c01285e70bc25b8433e87a924b60a14390970b24f2092c1a8935e9b6715644a34daf842e526a6d4c21707b64c7a6d3c2172945368e133970a9acf009400b80c51acd36661bc824a929f253c2c189529b1717642f086309b0f18bc4da4d69896212ec4ef4d67883a10642424d63a1fa42b418c90be9a9b00942f3877d0e2a0a1493c42bb8052007c01285e70bc25c2c142818d04964da40f281fb03e64adc1a882ba9a8f107420f94f099eb1e8c1eb8d87264124b649685910b1e279a496c92d0b1624c24a3c6d92e4d05ce4b68d63139e107420c8d6711c627f44e184b102e6122c0538025002e107c062818f1a96272c4a389d71a8e271427b857f037233d482a907709ea48ca6a3c419083e1b1c3b081b90a6933d62588211019600942f385c111121f2407782a1053a0a3c0338d4707b20a1484c49479a96272c05389fd138612c410880cb0f2a16044a38b9482e70844327866912da275c3ca8d4d110a22540b989291a96272c2c08cf482e7163c0b94d4da7a252b46a64cf5879e517a0b9c2110f2a115c44292cd083a107c1e9970302e633d40b789cb0e0e15ea6b3cd6311c6359c4a3c0710c5e251a6b3cd63139e238c10889fd1386) (q (ReplayFast.packedGroup 6 0x4ef24b9c3670bd600a41868361126213ac2ec86cd002e04ec4db89230d7a04ac81283151ff525c61b38373128524c64b88172925f24c42bf858d125d24c6498858713f125c61eb973092df1dec3ae496d8f2a0f249a992fb28bd259683484f3209924d6094966c925b01bc46d4929841a599a297c4a9096a277a1f4c93107d223c40bb852f0f6924463d1964690cb3f8c8058323202521861ea87e690270524488481181a61f8a3f7c67528791cc620d89fd256659fa2dac5b50b6627b2297c0cb019214ba1dfc3bf26910bae20d841f0292051c17546a58836107c4c38db71325165e2c182070f2a5bba1f4c3e907de01c44cd452f93b627f44cd44c385da0b640388902864b1f7cb3642918db61c12116c08d006a17fc148863b0846548441a422b85120a6c7d1422183e21e3a084c10909ea0884115831b045a0c8419183250a5e130c3f786fb2065130e0148017098641d2297c2210642165c20c841d083e4144297905f20d641c42af84ed1259165e27a822104560c6c116832106460c940148017083e04e40dc86a50b2e0a6c7eb46a5802e00a409c81b909ea107414d8fce8b2f005c014813909ea0884115831b045a0c841918325037210642cb829b1f8d165e27a822104560c6c116832106460c9400b8029027206e409f84eb084620d442f8d3d05363f62192c0290832005c20e841f238a47848f391d3208a04fc275852923c6368469e422185f213d40148419002e107420f90d721ce43cc11090cd079a0f3c18f95cb0b2e43ec87b8529027d088608490bd0052005c11086fb21f60c947fa84c3837a04e2110c811083e43cc20e90e71b56106486b85d9004a179c36490f70e6234f449688612aaa14b442590f929f61d4c84b86eb0dee19b4a37972b0985042601285e70832107420f831906260c5c18a90cd1fea435c87390f321f6204408486a50fde43dc3988d3d10ca2184aaa8813109643e4a7d909728de0a14038838106c608823f7c5290fdd235612e8257210d21d636d83588fcf05fc1d04709a556443a2dfc5bf237113d643a84f511aa1c2433c841b088209ac8cf47098e4a19e227ac875125219e400f8017083601f404080e1049e1c243f390df0bfe00f42f787f50f8a20f427a94df1f9513d620f841b242a00a421184eb09ea538482c47e78cf2005c00f808104d2093c43a80250bce110489190eb00a218442ff803d03b20ab4157828322991c2600f80170cf201f41b087e707561c223f3c8751252107487391d30bfe00f412e822f0fea20f421184eb0fde1f9a43ac41921ae24a443a893524120c6c19091c515da414249ac41910ea0c8c86b48758832435c494916d126a482419c9051066a47140de8874926b1064494893520a2435c33c85eb0052007c00b830d065a46541bd8080926b17ac01485d9002e14a464a86cc925717fc93749298832106c49490d721be11048754929925200a420c8017083a107c49591f323fa157c49a892d0a5e04e46a58976927b49d470b492d93c6351c6a5892d13d524d620f841923fa00a400b84eb09e204fc828470982fa1c22495c679002e007c040824f0836107c2ff803d045e1fd441e842309da485422092249253106420d920524361104914490b925619e2216c5eb0bb213ac366842c91f30cd4199907491c71e9c97448dfa542456a46ac679003e005c04048758832005c8b6957520a120460148419002e107c2759329197a05040de90f68fdf00a400b951c8fcf107420f922109ea417a39bc0310e6d1f9631b829d0e6f17e46e9822e8e63107420f90e70abe43ca390c7a708111c261fd81728d97253421589488cf3106c20c8f5c8cbb5b6412895a88bdf17fc11745bf87f647922d1c77b0ee21c1227bc611293d10b620c841f269e482483a84f524610bae4db8db713e905e61f683ef130d05ce4e7841b085a10749be89c3095201c44c680cd0cea16c40b989d707de107c6a8817909ee272c4948583040e170444188530f6a125421582eb138d13de6a88025083216ac060850882f305cc4eb8d51139610b40b7817702f224a44dd85ab07b252ea216c07113d10aee20e841f1b5905ce03889e902e60aec327940682e705cc06089288577273c3ca817312520aec2d185ef1a96272c2c0842d277e1cc2216c42d138a0aec4e785a30bde05cc4948d4b139616046d989c70832107c35d85350242242c106955906564c2a216c4eb139e05cc49485ef1a96272c2c085a3085a274c3ca82bb0b7e221444a8737075613da2f7c9cf0f2a05cc49482bb0afa169c4e28d610afa168c4e78795277d168e21689d3139e2c4c2bdc41b083a24da216c68b083a10b420d937d00e226343399526885b01c4345924085d736dc4d4814712150aee20e841f0e1635720b9c2eb139e1e540b982bb139636cc4e38071131a0fbc3f7814912150bae038898d0836107406480cd11c64df44e142bb82e6273c20d841d083e22e42cc857328721df40f684a7138626ec1df858f031e1c8c20d841d07c21f6c8e7849123a905ce4e782070f2a107420f89c502e622e44dd819f82ea0efc38585a282e727144e7858f040e063c39180290832005c20d841f139616b40b989c71b6e26a4485813b028e04ac82d90530882110c40841738b1e081c3ca936b10ea170a038c071057627f44e189cf095201c40b9819f0576) (ReplayFast.packedGroup 6 0xbec83e825901023c320c5c227044a218448f818b025224020c5c227044a2184132933f1342107c48f83d10212062c4ca441f923e0f441138027002a240409c81290ff63fa2132c227044a218448f8109132a05dc013801507560f5c4d0895b0b12240409c946102521f7c45f82650d7621944cc8795051e517a132c109132a089c1128861123e062e2cb89988213062c0844095802e03541fa81570dca0994ae093b1012a03ea20ec61904d24c9a20dc3a50742192cac544198ab2546a1ffc6e90dea1e3a168c28f2af501fe021807e8577005c38c871d1f4d042e308810a82f3161c2c8858d198505ce7df91db032e410209fc207040a080c5354109844e089438f83a880e32e9c5818b932b222eaa014ca7b190a333c51740259e4244542219112803f08ec0324017802e04244898029004a04fca2b82d0802f005c0148109003e01c40b983ff0f3205e40a38149059a1a920bcc02902f2529415d4179804a04fc9dd817908171e9c381964687ff007c038802902120b344cd401f80520b8c0844017827e00a408480250cf2251c033840b002e1e6c1e0842f21c5005e4858679002e007c1ff440b921619e409f80170052009400f891328ae0ffe0b994a501010aee08482cd05ca0b8c03888d8827f042425a841a805323fc27a82bb07fe279c2058017005213d415d83ff027e14ba205c017005213d415d83ff027e042425c840b004a106420f842d11d10ffe08483ff083712e420588f087ff36cc4f88109004a007c00b841b083a17642bd808100fa4df44ed842b03a20ffc8cd42bb89ea04240128799096a08342e388870fa2176415d948d1b6605244ba45d9804a106438188db08864642297c131004a106420f9063205e1bf44b2442d8df21c0c2a043ff86f626c215dc1090f3200949dd93e302622782084c2bb0c5e005c1ff85eb0a5e00a4186810908361074216806700de23d437c870326fa594c46d89df027e10ac6d989f2885b0ffc29789b5028e0aec00f80170af601f4a52842d02e516d6220901a87ff16d415d41098a5e17ac014830d021219e415d802504d6456a15dc52f0bb20aec6c583ff002e007c31143ff8f4a007c2f0824b004a106c959934d0bce05cc16789871322266c3ce84a92d560ffa2f3c01f002e179cb23462380fe15ee33c80250832106c3818f410c463d0a15dc5d9003e14bc2f0824b12ae250c15d88d10cea12b42bd89488ceb009447d814728ce08243e8888712a60094b6992a30b8225640b9857d25e2351c4a7891885774d344a08017003e020433c88fb028e106c9598949019a19d42db83ed004a254ca46820d09524f0cb6987cd0fa24a8c4a689590f6a221c0b985592de605bc2e0894b057624ba329c675278517662ec88db004a106422184452321176603385d88a5f14bc1bd8017003e179e04085d98e0619e20bcc07302f110be0128149085e515c4ba452f8ca6362c32985d90836107c6db852f0d960bac9aa89fd0bcd1b2e0f98a050836107c6db85e7a65a009420d85e711f6234436588cc8bcf009420d82e711d623242f388e68a5f194c00f8017010223b407c841b004a0bac9aa937b0cfa08c423292b30f4a1b6c20f8db707ea14bc47b878f1b86110c67048f7873a27dc34d48ed802e007c04090108bcf01cc2f348db804a106420d918f088e466a329c62f0ca523360378f428ca717643298a01119a277c4fe82c9133d233625485d90ca60094a2b442d9402009420d841d085a4a8a398c79d116d179e2158f428bb317642f386538c5e25fa2f3c1730f4e01c42f3462388823d122ecc1730f4e01c42ec85e7a6aa062417545d980e205cca52862f133e0b2c47a452f804a106420d918f1e8242cc12f86ca898709a4318442da6fa14ba1fec58d12cd0b4603882cd12050096012836107fa01c40b987a72c8e232448184c305a2245c31788fa87fb0ff4311802505ce23ea1fec3fd004a23221ffc8fb059e240a1fec3f90c461cc41ff83fd004a17ac2ec85e70bc2106c20f88fb121a244c131836909524f4c483842b0859188e01288ff05c616d63178916885b36dc4874025804a0d84b7e85b48817106c20e84ab096a4df44ed417980de2342012c0250bb21784318802502f24d541b087a5081605cc95b81e305d625c2205c0250c4605e61b88070804b05e41b0802500e20dac038840b0bd600a411c842c804b00940bc85eb00520c3c1a985b586e205ca216c30f10e900960bc8361085a05cc1b3801f0bc2093401285e7050e005c03e89a5125a261c2da85d90bce36a410b89b72c06258433689b504e2194c79a45b58052005c491813902523bdc1578ef4885b0dac46d82d5130d102e6c382ed11b50fa62d285c482f30dc41b081730f4e05e420442eb8db60d720bcc36102e61e9c205807102f224741b989191242529416588cc82f3107c20e88b9083601c40b9836112621e9c205842d02f236dc2da83ab040204a4b7e88ed02ee0fa417589a3130623dc1f780c901561f663da87d9033923b64cb88ed059625da1f4c20102ee1624a3087d9259a22144b9842f07d125ce3ca85c282f30eac4b98367040205e44db89ab135e261c2c48db30b6605dc1b989ad28c2250c0a487d9294a1ed406488da92e70d9c491440b87aa102a216c3611262107c20d89731b6e00a427580170276156c216498d8b5a))) (q (ReplayFast.packedGroup 6 0x22fe00b92870c960612432c7290cb1218615b8fb490570a6c14e8fc88ff70a6c14e8fde8fcf394468394e882130424243422183de08823f1c227044630fa1fec20707f9007e03b801e85a70b4c4a2431d87560c723efc7132cb11ed601e8d968683308c1a043058bda0c1237ad5f3018909c62f682708bdf00f42f744d38ab2134a374c79d2a1110d63d384348ad357142b446dd8cfa1f8a365c5fb0db91a9604b972a88d719fc235405d80ba355a33cc05d1cb919d602e8cea8c47017475545eb80ba37fa2f3c05d1bb9178e02e8d9c8bb7017468d45d980ba3aba26cc05d1d190fb602e8ea0877b017475a43af80ba3a9a1d1c017055a05a49ab43a18bda13621a0c64717ed0c1636f9254824f0dc409342ab87a24dd20efc3ed03bd09c636f830483130eb4b104109891a168423640c5844a0d040b483a3031209c484680c502120a7415540c5818a0e844be40c586820ebc2f580c4875f031408492f10327064c0b488d305b225f21d1c169044e0894084933f0746237416589628747089c1128109267e258c06280c1068217621d0c0c5021205a416b92f112d10d5e06a88008683031408492f10682089c1128109267e0d5c1e0896286af0eb41a0c227044a042499f89b9076a25a2169c169059e0b4c4e842b18bb6269a062c0c503120a2c1448622831305a4084818911a64bbc152c9690d4a57da0c4c16901c20b64afa862f12f903160848169018a1e8c977840906fa57d2062c0c5044e0894084933f12d20ebc896908d004e005419081390bcd0316113822502124cfc0628189068226e20c4c227044a042499f8169054a0b2c46e40c582120314977822503120eec846810902d20b24166829d13a20aae3349144854b4bbc0844189818a05a40c482cd126506260b493f30592249a062c225021205a40118015018a0aac0c488cb05b224cc1588669044a0a9484d42b182120894334965e83130eec2ec4109856204242f1818906ae249c2c789cc86af0d5c1a0c2c902d10ac61de83570bd60d5c0c4819382d20b2416588e0821304241ab818902d2064c16489b883270ef41ab8169044a09c48a182b103264512158c22506ae0ef40b48271053a42320c9c4810bb104261ab8169059208941de835704461b2c0848675077a0d5c112819316f242320c9c2af02d104261138225074205fc0538189124e178c08489c90b1219e44d3816f07461c1c1de816907de088c2409167228644644e6834105621e540c946cb877a17641ab43bd8bc60d5c0c48227044a0f241e983bd0fce249a2f1c35702d2062416489d486af178c1ab81690d4b18bc16b897c8c4705a41118225211a0abc84045e782d2088c112900d055e40022f1c18912d1176e113822306f621d21abc18904cb57dc0b4418982d2089c0138223044a005431181890bce24e44c0823304ca218448d835707a204a409c900084cb179c0b481890c4624e411982270446258c13282fb220906262ed93f30312178a2f3c5e70c46176c9f9816912aa0b1c4be4679844e088c11283a307421deca314675a2024204149911a8c4752942ed45eb818217622f3c2cd02d1178e0b489b3059a257a2edc42f0a5f0df4390442fabea05a21abc5ed0bb617a42f1971e858b176c2f1863084cb09941dc83cf12c509964c083b51381062ea4c8bc082d3062c2f581692e2a10bc16284b10bce23ca0b4c52f031605a411182252e2a4a1415e88cf11e60794a5188e105c6234a0b4c52f0316088c11294c5250a05a4132895482d3062c1ab94c50f0605a41128223057a079431194a3134d188e0c585eb06ae089411192850c4627443cc94331211188e1128223057a0794a5143578bd6062c31182ed07020fe42f38357298a1e0c0b489b32cae0dac48a462383160bb41138223044a531494282bd0efa23144df42c5858a088c112928513b917ae0c5852f12a2179c4ff8223044a5c5415e88ef03ca0bb4a5189cc8bcf088c11292848a5f062c1118225250a14ba2f0d6ff07b914be2ed85e3049e18c2217c18b058a14bc21788ee8a5f062c16284bb0966276227ad0a721720c5c7f8442f895e23921d8c9fb13fd0ebe1d7891b0762258a1d7c3af078e24921dec96913aa0ef44dc435792fa27441d789be858b037c34382c484cb0b94047418b86ae09944ad818b1316089417188c30cd226721abc2650a5e256c0c5898b044e088c21782e111ae591442b898f12022664b5c836106d60d5a217c99912b6062c4c5891f134210bc1f18109132a162427a864f12d913d64ad8265044a230a132c5e70a5e062c4c589990f3a13d4966882b04ca100227ac4f51332247c053842f0a5e062c2f045e78316262c10589008bc356bc4ca810907b910be297895b044a176421785e105122de22f0c2250a7b14f486845d9844a15ec2cbcf87051a42322bdc28905363e6a217c52f12b6062c4c5842f05c62672297c95b03160f044c5442f885e247c27ac95b0316262c06082e111ad10be4ad8225090219a44d089990b1e433c144914286af0d5c4c2441fa3d2433c191916684cb062c4c583711201062e4ad818b127e529446b862f05ca26720c5c189130a062c4c4841f049e09920c4c379044e088c1ac83570ee6062220fc2fb083d10b6104806d02c5107e11383650452427a132c93f0452062c4c48227003a088c00a8379130a) (q (ReplayFast.packedGroup 6 0xddca9a8da486ef13844b8959883bf032c228953512c5032e27085b90196077c2c5858502622bc20efc4e1019615f40f881e90e1a070c0608401038e077c1bb856102622bda2b0c3db02622b6a1bbc2e10262284a0efc4e1019615f40f881e90e1a070c06081c7075616e42de857f03be2a0c1ed832d14d229c4b2b41df88020b842bf84e10b7204c456c81c70b720f6c57940cb8afa07c40f4870d0386030420081c706ee25d41bb84e10afa07c40f4870d0386030420081c70abe15841ea882101960f6c11494a31755032e2dd85bd18f631cc5328339065a0c8411482110196077c5c98c4d06f638dca9a8e2690430eac1968321106620a440f929705c229f41ec8a5e87ab29e465a83db07a90dde270857d03e207a438681c30182030c05d8401038e16e44b98a79195a0cb4114855f174e0ddc1eac2e118fd0dde2dd8cab0b7232b41ea8c71104231741bb8305264a389a4b9c57d03e207a438681c3018210042dc858114ee08a45d282e1294631f2270c57d03e207a438681c3018210042dc85bd12e613846af8d3712ee35542af8cad192e29dc2588d5892ef551c23c8d3f052635aa4bac5b914ee32c41ed82e118f9138638685bb0b7254f4270895292e715f40f881e90e1a070c06185bb0b7225cc6af84e11027204c6b2497389de13b46b88d651a02353a4b8c70d102613f427884fb1d96507473b48139ae213bc27c8d5f283a353a386c1c7080206e4a9f8d27053636aa36ec4f91cc9100640984010e1a161436e81c70afa1dfc3bb81e903e2070c06180c1148a30644bb83db17e20bb460b86690eb254d46af84fb1d76340473248138dba071ca99897107b625dc5f888131c4e0dc455e497188021c342c286dd1831204e3818eba8e1b1b742dc8c108dbb10040e385b90b1615fc36e8c1507b62fba36ec4010afe071c1d585b90b7a2fe4b5b85b906e22aea200c5b9180625c460481c7180a0eac2be81fb0b7607a40f883d907b62f846008beb0e1a084c3ce840117a6204c0e180c114820bb416a8c0717860b9c36e8b6c9027071c1d583db17d616ec6008c050f3a0f645f0870d042610045e9857d0f121dfc0fb87770f0a0484409835b05f2558494b8759103e19a44148c0710660b5c1b78bc328262db2409c5bb18020d84419882d0fa2204c55b49718b0230124b0c7031b561bec4b041c78b72071c4b8897312ea30242c08c0292eb162c2bf8c1492e7071c4b989711c8225d42c5857f0eee07a42dc83c1081a323a4bac1e9038e25cc4b88e410eee25d42c083c1081a320a4bac5b9079e32c24b8c97312ea25dc4b88e4092ef16ec2dc8c0b182213046024971838e25d41e7897092eb25cc2be81e903e20714a998ea292e7071c2be81e903e20714a9994bb12ca25cc721897712ea30141e78cb492ef16e460883cf198525d62de8585195212b4543497383e215f4a5d81c712ca16ec2dc85bd12e6328cabb8c9c92e7071c0f8857d297625944b984ad14f125ce4b289710b7216f42c28a7092e316ec2dc8cbf1986130465a49658b7a25942bf8581193612c453e49658b7216f44b284b12b09259653b858b1505071e2be81e903e20714a9981c729761dfc3bb85bd0ebe11e4334847f14ea25924b6c5b90b7a552c64b49658b7239047478e5f1d46367c2af84ed0532300a200c6d306c60becb2d8400852f25944b695471bce36d414b8d7892db2d84154896292cf38f46fd81b9064235524b2cd2b1a223484149855f1a25258e6cd855f1b492586ab58eda92b7391c6d583351db5256674b855f1d7515462dd85b92a6654f427085509253052449449579c0e0c846d549559d960ce46d2495392a235c469b83231a852546ad18e11064236ea4a7c5372a6e14b24a6c5a50d8e4cda4a5c795116d199e33086670be12526331866b0dad251e00892a6928b12c42598cb29287307461082e317751c963928f60885f0fc43d49200836f06dc0424193885e18bc0c9493182d2089c1118931055e41fc888832322050ac61b383710561250619c9014927f1c4cb6e490592120d8c48249338db21c12498c227044a44ac84583232271064e0c982c5003a00541be807d2bbd16d637d826c898b16d426249258f2a171a0c0c5a103022492497c6030d9924b6300866c80c30184ae845a7842a03042d389010385249e051864d0505249610a92f49247037401549218b72167c94393370f1d247ea8a891d89465a1203fc05900fd24667b59207088e48aa48bd1231e52111c88f406580ca00aa489c6190446180c37992872e0a186e32585f089871864261439b8c365ba200bc0170735243e00b8c8a921b005ca1d487d802e21f22d4c0170b51146e00b851a830b005c0c24099802e0262050c0170141242e00b8d6e813b005c04e4907802e5b9a481c01725a5240600b93ee91ff005cb6146d7802e1b5a47dc017276523de00b923e91eb005c7d348f3802e54ba17ac01705e923c600b93f091df005c9d841a7802e069a476c017268523ae00b91ee91d3005caed48e7802e52ca472c0172539238600b930891bb005ca3d48db802e4fd246cc0172811235e00b933c9177005c45d48a7802e229a469c01725c1234600b92ca919f005c93248cd802e499a465c01724ad00ae00b802a8be3005c2f848c987725122462c8c505123e82462d093051a3e323fdc7fb24a1) (ReplayFast.packedGroup 6 0x1e240558523065e34144348dce845302ac05987890a46032c2758e370bf6204c67080411b020c8c9bf83351bde20fc70a95750f8e1fdc2f9818f1a2a20841278229010603840584821853617ba409c4430ed91e26055857d0f1214d4a9e8951019654f46a48d710632350a3f4c15f1a091e2637c80b28edb052c6ca80b30296032c70e80ab065a354c19785231d151cde2dd85bd08711c361978d7c83430c6418a8dba816702cc3c280cb0eee1c140fb835d03421b766d585f7249a0c54703469586ce31420d0c0cb03e207ec0fb81e91c5102ce0598269034112be14e825f0e6d040e67b84431cd102ce30c84af0c62088c0818667016517de1968d64895f180c2fb41a184620684ab84103819602ac3bb878502051006020813886971004727831b1c21032e25780cb04ce1c0c37d878903f625841a59445262a566c4ad45f7815615f42eb8605129d12be37d84ae8b0b15f43bf8777118112be055857d0e0612bc29845619a0a1ca467f45518c3218c229bc5bb0b7a2d1c5aa452d8e0636aa065c6fb0195138e0cb8a9489c3157c7474377867a0c3208dc6430ea619b2065c0cb06ee046c055857d0e0614b408995a7008a030409c440186460cd46f8411b8196046c21487032bb23d721bbc0cb0afa02ac38185368197032c08d8703034333dc2228ea88197032c23f81fb03d203ecaec411b82961c0c74040cb8b7616f40d080cb02363a2a065c1a1080202ac06583770296354c2908e8089631164004843286ef16ec2de811b1ca9032e06580ab084206842be832306ee1c0c29643778b7616f4a9e811b1bf106860658401052e12c43818413015615f4296894f097e54f434e81a10c220c8c6df41a18bfa02ac27581a126fe0c8c6fb41a18bfa086c41a87e90646068431b863906ee551c6e844b18802032c14b8413043602ac275857d1b9e3b9c73b86110bee4dfc41a8703129e1a743f486370c72569214bc0ab052e35ac2908ed4852f02ac209821b0eee1dfc2be87590b7616e42de85f9096214842838d711a76357c39486110d420a5c9058cba852f357c2af8d552a8e11cc14b8d3e89631ddc3bf857d0eb23b6c20985b90b7a1ca46e38d650c22552475d86a10962482c4ac954708e6378c14bc2970c721eda258c5bb0b7a32fc65084a91d51032e20080ab09d636ec6ba8db51a6e17d4065821d0962138c6cd84e1082a1fa445594e889c736ec6da8729019617d4aa38d7909c6523c6ca44e3896208742098611051e1eda270c5bb0b7a183430884371b2912c631b86391b36551c6bc440182421004257d53d12a5100609080ab0afa1c0c29843778b7616e46fd92d91d2106862dd85b91c164b6476240cb8d3a1a84a9b8da4815702ac37c81a10b72032c3bb81e908024adcb4a81fb03ee07c4714837106ed100637d80aa86ef06840658a92838f09ec1ee41a18156068427881c70df2182ca688d64838f55940d0c0ab2a6a032c0d08e6509f604f46af41a1815654d430581a129a2357a0d0c0ab2a6a567cacb417980920502055c1790afa1dfc3bb85bb0b7216f43ac81a12dd611c401084e30156071c76584ed1ced071e27786dc81571ddc3bf857d02f21d640d084790cd207ec0f485b90156300c65782e501f629da055c0cb0eee1dfc2be81790eb219a40d085bd08f2071c0fd81e90b06326460280ab128a0dda1ead59d1a6d02ae0fd81e91a3a02ac1bbc0fb14f1071e0fd81e9169e2c5417280fb143d05e60658179038e2d420bcc5b902f20ddc2bf858516bd0dde2dc817916b6162c5ab41a1819616e40d0837708020f5425784b102f216343348cc0896316e42548b56895f15fc2c2858716be19a45ae43d587aa161c2dc85bd16821634651440183420ddc2dc85bd0802161c2c684ab194510060d08377019612ac1eac5b90b7a2d0c2bf8b4086ef0ddc75195331d6e13f4409437789de3ada0d0c0cb03d216e40e38b510cd206841bb8b4f162a0b8cb4a82df29462c0a1bbc0cb038e2d44334864f0b720ddc2c1820712da32bc3cc88a90b7216f464b86710f321a521bbc0cb038e2d443348cb3180a16e4656855f05c65a541bb94a505ca29e21bbcc05174e08a42a88da483bf12ac64c41a18196071c0d08b50838f032c2dc81c72a5a2d320e3c5b90b1e162465641a181963a7c0e38d1903422d340cb813d1aa9071e6cd8339064635547ad8dfa834319a432785b90b7a071c2c18207192e25b40d08cae838f19a406585bd169e2cfc2578e8e8197032c0e381df1d3e138419c8d9a83bf071c06584e10afa07c40f4870d0386100423c81df0afa07c40f4870d0386071c3bb877f08f21d641bb80c11b6a367c6dd872912ca0f520efc3392b4a0a4c77341c7819613842be81f103d21c340e19535038e13c427d8e9108e639920e3c57d03e207a438681c3038e032c1d581df08f21d4c6868d9b0d5a259a0efc57d03e207a438681c3038e54d427080c1080216f40ef83d512ea1584410829d16c256043b68eb107b629942588c728ac31be46d543d58afa07c40f4870d0386030420083d5038d077e2be81f103d21c340e181c7019610041d587230eda56046cd8e9b0526376cb5889668197032c2a881df01961584228857d03e207a438681c3018216e42de8963192e29dc2588d9e83bf032c2b084e10b7232b42af81df0aa225522b0c4e109e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e220bcc05704d24e620a5c3cb26f1050696392ba8207177c2eb8630816705dc68440ab8cc21a6a006c179016635940a580ab001a06f40a0957f0452149c39b81031d0105060a58141015600340598e071aca04440de8400816702cc76d83391b55052e0a580b38df602ca0a5c14b1db605e638180b2829702cc0a587031c8d052e19a852d016702cc0a58e3702f2385419a8d8082f302cc0a58e37028237bc055800d1b020ce46a48111037a068470d852702f1068605981a11c621ddc0f492b703f63754055800d029638dc6c083391a9206f42dc85bb028237bc96c8e2709e607dc68a929b07020f720fbc0b31b0208b40a08def029638dc19c8d49022202ac0fb800c845b02cc6c0877703d24adc055800d029638dc19c8d49037a0f9a0d0c77703d24adc05981fb1baa02ac006814b1c6e360419c8d49037a1d5c23a953108f606841f08e1f09d6386c68a8381045907ee059814b1c6e360419c8d49028237bc1c780ab001a06f43bb81e9256e0f720fbc5a529c107c60108284829702cc0f881fb03ee07a437c8e28828302cc0a0831f063636ec37d8d808283050419080b31b02050409082f912a61bf44ab414185f202cc0a0814b1a92254c37e8d648453003ca16414b815600340de954302960c8c9738eda834302ac240800c829702ac00681bd015600349738daa828305041a58d88828302cc70a86fd1c8d032e28e95e8816702ac00682290296032c6dd832b1b1206f497382290165032e114814b03420444065832f064e55b472780b3015600340de851d2bd205046828049088639da0d0c1a10e1a3842114c6f9045236ac19383610f0a07dc36e835b0156003414b87551c8d0a5e35680ab001a24bc2948d6484530cb46d540cb819608a42fb80cb1b5608a637c814b829636ec1988d3682970cb443440cb86c21e140fb823106ba0874055800d0b72554406581a1045214740a594ed052e0cbc1938ecb1c223a2c73b8e4f082e0444a2286110bfe06f4a98830d071e16b4773869d1bd61c8c31c82930f6d0a5e06581a101560034aa88da51b7635f46c7832b022251142798d8929c20e041c795311a2235e494d8db484530d843c281f704620d7406587770e09032e1b080ab001a4934aa195871afa0c4c6c440b39b560cbc76d40ab815615f40fd81e903e216e42de80b30452147c290829707aa109423f8471038603dc29b84e101962b9c2c28a751d1e34742af84e289c314dc2be81f1016602ac114852103d2109423f81c308e20f5414b814b19ce33a466a84e119d914de05980ab04521484212847107aa35544558d58819715f40f880b3015608a429081e9084a11fc0e1847107aa052c065815f1c3a387c68a8e2309c3065caae4425852e02cc05582290a42032c212853709c233fa29bc3d5019602cc05582290a3e148414b84250ac21a8429b84eb107e53a445787c50efe1db46aa954708e634fc685888d1ab11dfe1ea86a1015608a414b84eb19d2551c2398cdd0fce33523b6c0cb02be387caa384731baa34544468e228ac338dc3f48d708a6f109414b80b3015608a4290851f0196158427087291c6e057c6b844e19ad6057c7184425816602ac114851f0eee1dfc2be875907aa07a4290850703e216e42de8ae703860304239842510261ca45b08a711d611096114857d03e202cc055852103d216e457381c308e60f542de8ae515ee2bcc25484e087ab02cc05582290a42032c14b85070a3e052c2be877f0eee16ec2de8e7b1abe389c678815f07aa10943ac8ae508562bba212c0b3015608a429085071abe032c713829719e2057c0f4857d03f607c423f81c31a4203dc751819701d2281a1eac0b3015608a429085071abe032c713829719e2057c28f8ecb03d215f40f885b90e461ca457394f31d890a5e05980ab0452141c14b8da5052e1db4410883f07a90a5e05580b30452148428f814b019614dc46080ab016608a4212885b0a0e148428f8d5f11520a5a460c0b3015608a428f80cb06720cb471b483f816602ac114851f0eee1dfc2be864f0eb214840a580cb0b7616e42de855f194a32ec21585379c3a3a2c1988d5287ab02cc05582290a3e1ddc3bf857d1042193c3ac876d016602ac1148521029615f40f481f11b2a366c23981c307aa14da410c229104211c441f8d9b107e367c455c55f045207a423f81fb0b7216f407d8a70915320fc11480b30156148469b483f845202cc05585210a3e032c41f8d4910d30cbc6b8483f8afa07c405980ab045214840f4847f038611c428f814b107e065c19c8e8b1d3e557475b483f867234c2410c0b3015608a4290851f01963b9c6b583311c611db6114876d10421ca441f847f1b6920fe41087290eda02cc05582290a42052c2be81e903e2070c41f8d9b1b2a0f54aae8d9e907f08a42388db490431db405980ab0452147c6dd476d8eda02cc05582290a4211fc4098729067235aa409c22908e602cc055851f029616e42de8e8b1d6e3a7c2af849114e2328c060858f2ab91db605980ab0452147c06585bd0eda18bcad38a751c460cbc75b4789a4ea217ca88476dab4e020a114c0b301561e2429182291cee032c70d832f1b1d08a6114876d0882367a114c229016602ac3c4852309d617fc9bf883f0fee204c2f7832f062a0c9c7088e4f0be60a6c69848138452093c12982610166) (ReplayFast.packedGroup 6 0x34e44d149a1871e54324b2c62f14e90a1ea6682871fe241943ffc51f0aeb0cbc8344287931201dcb2194cd00860a1c68085130a4a259423f80f108e603cc4d081eb0aea41647fa907120d641cc82f829d0ffd26867fa90590d9241c4835907320be07f414e84910abe57ec04e8bf892cb2624134826b10ae1e1e31794a505d62b3c3c38c74920b0a247b942b1856224123ffc4910abe2fe23c3c37115c10a1e3c389a10ffe0cbc1434957822a07f2402c0f3017203c403b8269299a1814021822529d6232c4ab95ef05ea07f408a84d714e60e8447044d7a9d6562ca238964850f03844c48269049e533427596431fee3fe47f68fe11a661a4410e80510c220b447f18225050e3dc407880b908e603cc4658fef022e12c47f94287844a038412780a7054612243fe80a32a8a193415688cb09ae0a1a3ffc9a10f0e2624134824f2c86533423f8471065e3fdc7f68f711fc23fbc04688050ffe13dc5c7833f055a3f941578fe30c865ab41958fe8934f0a7c1468fe91fc6269632196ac900b124440284550abe3fd42838ff2934700d4a6f49a181c2262412796431ff641744d0847f08e23dfc83080350536124404680af0f7e1f1493a87f5070e172c11749a1931209a4804964320ba18440288ffb0f0e038412794cd20f61a44002829d20261ff411282ad1342028caa2950d1196135e26b94b89343262412780e120f61a4413490092c86417430880511ff60a743fe82ad000a404c1128d6d0f0e01dca668043091203c4079958b288e255c4b2c64b07a91e1e4c48269299a590c23d850d08fa146423790730d2225923bcc7870ef21c124cfc6d92e51266e0c28296932702ac2f849899312020a4b2d059200a41cc82f907520d63dec308821d054625924c4d489003a53341a58229299a522400e805700a6260c4c9847f131211f44cd87010dde1bec302801904ee03cc4cf969f048207bc1f88560933f1c044cec69b188e023a4cdd6fd048218943d2869b01561e0c0c287049313264c23f948901c2590c4c4805300ae260c4cd969f0dfe1c0c476964712e9266e37f87032c8e1a6cb44808e8cef0b6c1638c28815719dc0554277a8de0a0c5e285dd04ee18c24ccd0bd132f09448874993a912014c07d821900ae260c1209489003a53341a5822900a603ec10c81e700ae260c00c86250f4a264c34d847b0cd2198433383e7030a1cdc2fb8531132b1c0c9224993ad0e26465e28fb4931f4a94236498b883253324c4d4cd010626247f890650a3e1c0c834832f205d2626a44801d299a0d2c1144987a1d648b41919176930b42e4128910c9307050cb4f82c292ff25fcb21948900aa546c02b8067084248444068983130a10ac5cf4985ac864844a448057101a019c210844f0856211c5d18b0111124f424c1cb05175a2ebc22793c527a1260612b825d210525fea44801d299a0d2c0414977a97255124bacc7516fe0b3c17484a9186d25ce19c904092e30ce48f345718bee0c32189c4ab16850886324846c83df07bca44805500a6590ca66951b0a620c4c2b882208e5f43bc876872f219525b66078bff179630643298bdc92cf02842bc49658c6e10542fa86a1257e4aea425c01d0032230c141827f0bba0fcc00447eb87e60aec1c045d1adfa0902258c5f50c6e10542af86a10fd6174442587b30961042e87990f90c6e041c20a90871f1e43ec04680330d4217d4085496399c60ce4190918092c32584196831520392586817832122b1256e7c290bf032e3f9a4acc3dd2b96459486683152311255e07d847d017214c408b802a830f061c0c1802a9227181442180431225210e33d94e688972eb4021860510b6108403386ed0e0622f40418b8908962e7c95994e71225112e21593a71086112a4aac4a917222e8c5528b012b220d841b582eb170d254e5f184ad096e2e7a234c02f08d12546941894f88f229ba374c4b50dd103de47380f6928b08542de49138e5a5b5a476c8ed096a12ac518872d173d23b65da8a3309521cb45d048e59216455246ed3350c86121a46cc279030e4f3c93c48d3871e4a02463c05f00b607f2460c041021d22fe45f88c120de13e482748c189da13bc82b48bfa0da41e2457c71507ae1d72455c67b1002128cb7d43518c32107434c88dd0be21b7c1c0434f87e20d441a787851153027c0fe48a781e603c40fd81fc9137180445396ce8c370fc41a986cf0bee186a434d5f91e2d10be85f847d21650036006842e80c30034030483f801a4dba413c00d12250e6e006839a9043003445f43ff801a0ffa409c00d2e411fa60068cd28fcf0034672478f801a34a23c2c00d175116be00685ae8a8700342a145c9801a17220aac00d02a9126e006849a8eff0034ae14777801a5aea3b6c00d18811cde00692008e1b0034b8246fd801a428a367c00d0d9d1b7600695c88d630034af245f7801a1ac22dec00d28fd16ee00688e4822f003408b45b9801a23622c2c00d27b5158600692c28a6f0034463452d801a4c8a122c00d0489138e00692de89c300344694425801a4a1a20bc00d25210f86006889a87ab003493e410f801a043a086c00d02190e06006878e83fb00340fe434b842a23b2189c00d2402209a14bc6d70e0908b6855833f210d07ee00681a9021d07de251940483d31a442574009801a191c45f40038012000c05741a1924e)) (q (ReplayFast.packedGroup 6 0x1e042bc4033801609aca44870308fe181428780531306006413b87a51339002e28794cd0c0a002c127948900a6260c019847f08fa11cc083851f0a0e020c06080f309ae174400d801d00321bfc34d877d0f1623ac04785730ac216741c8818c820f002c2878998820b533430286310f4a02ac4cd40b1a16a0944885404ba8de3e62019c00b049e143ca448053130600640198f9928de1122019d6430016093ca4480551316012c28780010242010c085847b08e208dc83f90b51f0a42e44ad90b7043a104c01980eb0162124404687bf0f5649d4083810506ba115211bc339050e34044cb410b8016093c287948900a6260c00d801900025334021810b06720c8414385130a4a122411b85dd0bbe185423688bd29720c34a8691592256457c0029102850f0944888410bac86143c00094cd216a0a1c85f85250a1a1464237810b21cd0a1e005824f217243047c280eb0a1e41fca44805313060064000857d116612243df823724e617743a382832115002e000812100161aec143847308de11c4224833929820b4485f8f8512b6430405886910f8e228443242d18d76048419c94c101d63e12143c00b000252fc143800b0a1e0004a66964305a210c419c90b6886310c419c907e886310c423f8611043a0ce427590c1217e42f42588507217510c6248841302420ce483f8f8512b6087402886110066023407580ad0f7e210493a87ab0862115408381050a720d762ae90bb25b2427a143c00b0002533428c828685a30ce485a4287867242f2005c50f00020484a6696430c0a010c005847308de11c41438d010a2610cc16886290876132c29586f30d8e1b9c4b295fb2c8e266c03b88572c02169c233864900560d741f3811f074e0c2a295c6ad2cb9132e112864d030910ee2388473024244347d8919b217246bc0288611006617e40ec8961055e1ab499a913288675334021847108e6143cb21948900a601544c1898b046e185445e884b085f2dcc5b28b6b16de194c5b14287a18646c48df8fb70ff6470407581970bf20bba11bd489003a0064237847108e6533430286310f4a1a6caee88d7254a5804041400b8086002c8d88d012355002e00094cd0016149423d847d218647047db91a9007217e415495011cb5002e021800b235234048d3400b8002533427596430086002c11b8d010a260a1c85a919d23423ebc01c829b020e023407580af0f121efa143c4911f660ddc85e4237a34a430c1438fb680170004b2194cd084211fc2198491046e002c28f8507218647048da8691053a17e4427400b801654a48dd4237885e08dc8de4433a16a468c11bc0390d221f92005c491236646e4aa9869124ea42f414e85f911324aea000c043299a26241358001001608da143c49106ed08de11b90391a0240ca11bc5210a5646ea005c001131209aca668067001640bc2908724801700044c4826b049e53340058237050e149c237902c850f40d429091b6846f08dc8168fe708e611c439a8f75135a40da11bc5210a2a42f42be91a708e611c41688fb3135a46e2005c001131209aca66800b1fce148485e400b80022624135824f299a17f40bd800b046e148429391b6846f3dd423e9034801700044c4826b299a002c11690330a2a46ca116d4ed0a0e40c2005c989049e17f40bd821b000209a413594cd09d6590c00594ed1ffe40ac7ba861108fe12c481b400b9312093c2fe817b000209a413594cd09d6590c005847f1f65002e10d919f221e08b48dc40019312533414385210a4e14ac28a800b046e10cc21d832f0001116605c88ca800348dc12792310abe48e4348829d0bf24aec44c88a124ea1fdc22c8001045d10eea668287087614ac290922c88770cbc0054433846e002ca6682870a2a14ac29385211312093cb21847f08660cbc9164433865e3f7414d817b01d60ddc2e589a309221efc90c893d24390dde14d89a8846f002c197823685a3230c4bb930e846f533414385150a561484918800b299a0a1c2958521131209a412784eb244644a423984710ff63f74916923901d6396c00286910fda1fd48a984cb0875002ea6682870a56148487d9643299a0a1c29090df299a26241438521001608dc134824f210e439c028861108e243ac66890f924a61a443fe82d106560c641569097219a2684855423788e6439a005d4cd050e145429585270a42262413484eb2c86002c87d90f721be11fc87990f9210e0874116c6110961002ea6682870a423e3c14387ff299a14542938521131209a412784eb2c86002c87b90df082a08b487a90850c6e0a8c2fa8729043a184445887b711321a7435187f9215213dc0888376845b1a8487c90870c6e17d49b1400b850e1ffca6685150a4e14844c48269049e13acb2190f721be43cc843855f00a2184400585cb1c2e21444268cd10f721f1c3d98237171e10cc11682ad055e000c84b89a51a45002e3088051011a157c350800b0c6618ec8758cd1212e124422a8851109a1ee43e387b3046e2e3c219822d055a000cb568d228fff5334295852121f505ee14d817a850f262414387fe935305ec2e589a8909f4aec42795528997217c3e280a30006132a4d6c6911cb626ae96388648b9f17e42fe907a8997173c31984cb0aba11b23ffc9ab1fe21ffca6649aba0ca2624143c28712c905ee075803502f6268a4d4c0eb011a) (q (ReplayFast.packedGroup 6 0x584478890cb088e11148628183218d15e62bb829d05363f047a8857723ba111c22291c923a2060e0238063030515de30c80c528de190c3008019013e0a042f892490e320e92298c4cb0ae614c404a930d252a51bc3ee96108a63132c04a809d053a0a6c29885738c5e507a298d30d252a51bc3ee8fc08a333ef47dd84911f7d13a65bd8b9089130cc48694183ab16025c2ee818304fd025604e84e9211a0a3c14690d11f0e11fc86280950ca10fa622290c6812b1224274809d211a0a347c3828f21a211fc86290cb012a110428c90c6812b0274274908d02f24204157828d1f0e122486583e901e605f414790d108fe43146c2844f0882431c86696430c2e139cae991172b8202544778943067e4282244c4e9013a42341468f87051e434423f90c509121434788448989d20274846828d1f0e0a3c868847f218a432c244852b8882431a274c09d05120a742bd914508fe44ec2748f2f088e44fa274c4e9013a0a242bd829d228a11fc89d895d0a56110428c913c8a5711fc89d86011bae110489e91412c86139c36c86ff0df21f9c23c866d071a0d5a274c09d051215ec14e914508fe44ec2748f2f0a1b111c4ae44e9853a027414491450af611fc89d895d0912110489e43e9813a0fa4846828f051a43447c390cb08fe431422384411e2207fc86343e9813a0a2414e857b228a257423f913b088e110479781ff2279027622780c505320a2c1fd82a1053e0fa484d8f8309d205f4286847f211e18a46bb9093088e11047859091212e03cc078803f00ee590c63784e72ba61be488b95c10ab2240c84a8481013a5a5484c4519929e590a286c29f05160a641f48f830542426c849847f211e111c2208f0b03fe4242274c29f05160a641f48f830542426c849847f211e1104848848909af111c785448980b254921f4c44f07f6031426b946f1ae6190c04d828109d205f41f4850d0c5e1222286c7150cca1b5c20b448997060f4cb0b8b23058e12221f4c4e902fa135c321828128de00840089471053e113c1fd82990a1a1c5498881391ee20fa4ade450d970218b433644e9899618bc2744507818a189c30086990b0a17c2274c4d70c861a3cb98892c89af2794ac5864b288e135a0c1c0c5005609340c183010835135e15082991b620f5487c44d589362b3a265ca270aca4b5a227c44f05320a2c150829f21164304a388f84895b0444015448995fe0b2457d4467889e097412b8263210205e4788444fa1620a2414e829b225e462ca388fac8867014cb1e4399873204c40998a06873328440948a1e86bb0304ac6400b842a05fc0e140018086533400081210a1e002c00e818d00ee5294219835d1a021494363844f0392169c10a81c307be0e6437a444f8d861b1ca52836102420f9c21d895908975504185814f05d510ee31480c5030a0fcc17a871d00120e9a1aec433003a0634a5280770c5e0414005850f00025334021843b02420d744b48ab30b4e04a4588443b86ba023c5398371273910ce00e818d294a18bc005850f0002048421d963108660b4463a837115c24e0c55f4433800200740c6847d0172030423994a50c5218bc082800b06c2143ca6686050086340428986c70dce563406280a111f62b3c225832d0865112e1b08c750d2216fa21dc629299a0894a7588050012061210fd22b053a43aa085caaf155a2ad410f8ab8820f042c083435d865a0cc49284287919a155a0f7c09d0aed0416082818d803a25941434105803a529423f801d08f6002c28780010242533442b960106c20bac31781050cc658740c681ee846f079c0fc80fa83df0d843028629030a1b5c28d879f11a21c142e2850707ba1ae41f9838f2cfa17da0c6c225044e178406241058c0a04142f4862f0cd90416b008605069608dc1b083e70c5e5b3c33685e50c860e9c1859242803b002c1b0850f2c86533430280670842522400e801b00a601544c1835d08fe5a1c04180e106965bf407d81e7020a147c37686ff05d6063433487eb07c61724922418d83de0632082c361299a041430a94b70c4a5b6a1aed4cd0876146428f835d00160d8404196fd291200741a580e10c0a143c02989832c8601544c586ff05d607bcb638759089e2554225444f86de2e741638373156507bea7381ee88770d740058361010652240709643003a143c08286130c4a2354476435d80160d8404196fd299a522400e834b0a1e014c4c1806708420d740828615089e189438287910875113ea6686c712fd07be63a88ed19260da425a81ee814302842b9443b952e4f1c5bf44338e5e43b487290e92196157c0cc8b5a86bb002c1ae80008863027c4774391822a0562143c00b00020a1c1aed4cd0a3e0b46196833121e10a1e19690ea846f215c1b0878683df12a462b418d889e2a5c4238889159e42945bf403392ea23b2005c00b04d600cc041410bacd212b45fd4107ae022912019c00b0e06143c005826b29120154029803301f6086437d81e7299a00744c180192c86262c00d8001020e11ec12087010c0a143c135948900a6260c00c82771f6a1a6a083c605024214c43778701020e18c405585f109aa1acc23684170911041e2ef86250d6213a42b787132d9e1222019c00b04d65224b2180551316006c0008121299a181423e847301e61c0c01986312d3e1bec37787010bbe14c40f784e90ac2) (ReplayFast.packedGroup 6 0x3e2a295c0250a1a0a7c0408f8d2c2215e4062828f0a1f50dc53a418d831a143ca1b4519804a143414f8f8d0a32111c7744519804a143414f8f8d2c2215e404083f7018a14ac33e85310a3114ae062828f0a3350dcb2184411f15143601280810a3250dc865852b1e22143453a452bac86063486384412189146601285792c2202041fb80c5056e0a3c2988f110a1b0094b0880812196111c22290c5218e132e238829989465c22147c6010c8614aa012c08105320a2414e829b004a3f048a28097051e034c265934d058657bc03d94e705ea09b438191e485eb1df4062803f01e601dc17a88f30749132e14e8299004a0a6c7e080810996472428791dd1ea211cc22284a32d0a4742265c50d04d247740ff844123a1115e00081ff12250a3e14e8299004a0a6c7e08081051e50dc26591c90002115a265d437099614367a8844723b9132eb2191d108824772147c28f08af3d4426591dc851f00fc1349330830711cc48e405f812e14dc0d8805f0b75009614c808107ee03140c18643051e19f428c89f70c021a6422b934d028650dc23f81ed03ca161428385f1107e185c012825112a6143222bc6990c02025c4fb867d0c860fdc06282b50c320d442f8870d0bee16140f58a430a6e115a2bbd18d0672409a28cc081051e19f40c1864305360a640628577269a5c2c0a194371f2a09e40f681e504a24f5c30086990a0e16142f886150c2e200cb758519145a0b845c8457781020a3c0c1829905363efc33e83f7018a14c47768447088a3ee47dd8471123914c6300864304d20d44a41828488cf04442b8428f8306190c04080c5051e034c233849b0c0214ae26b866c8937031424d446781020a3c06981830c860a6c14c80c50c0219b426b82c30eea1df447086c11f861d742d585a5027a119a26bc3f7056e186420d43e9817e19ac01583070be10d364b991de851f060c321829901020d3423f828f286e1354300866d07d209b426b82c301b64c5c53a850da3963d2c22191c289af1bec1c644d5818a113c24dcbb1058619ac47086c10719113e06d952488371b5c270434d85360a64040828f286e0d321f4d687115a1e8c56a434d94ea3efa147c1830c8602041fb80c5056e180444d866d09c60f5436b88270f3e1c1213fc47903ed060e14c82890af611fc89d808126ce257422384411e5e590c89e4095a9921874487838c8103025422784d501020fc49f993d70f524f640f081832c220a3ca23958b012e09fc04283e10836004c1a68570851f060c22785970306113c29e418389aa02049eb81e527e6060c2278697051e249ca38946f1002006498b83e9053e3e3477484451f150fa678883e921950a3e26a808127e6060c227857912ba11fc29886270a550206227809501025844286844f051e02062278095010251c423f895d0a62126c14584d704d607fc22090908937113c040847f28e214c44ae849b0a57111c788449b889e0204a38847f0a62257404a826b03fe14aa040c4d5089e15e4a3785770936004400c8081144d135622780950ba218042e584d50af211fc29885e10c262574313c28b09ad184e22780950ba2172c2f08f110c0213542bc847f0c1e14c22f0c60104d6576431892ef2db5135626a92ef2ac5174622780952c221744286c28b0542426c6d8850c8ba3113c147d611012a3614868828f0a1a42322e5c095089e172c14585d128e21c0c84b45d1812a2e0413580f9283d172e04a844f0e0643322dfc70d0be1060e04a826b089e289c0c196110af2251ca37459785160a8484d45798b2e0a2c14f8f8289d319dc2744531a18a0a2c847444f812a0a64144829d053614c42278289053202542bc94710e0645022bcc2990af651bc0088019010209ac07c4081810203e2227c29b053a0a2414c8095089e14c68a28e4b1f821436a23958b0c96138a265c44723ca4724a7680471a0234d2227c28905320254265850d28e211fc4ae913b089e09ac2238f2e8a1b0a6c14c857b124e51bc2bb809b1f2a094426a869709363efc400895289ab0df496b44cb85120a6404a8a27283e09ac133849b0af63cbc23f850d2275126e34b946f0c862a0404f850688cf0ce47bb444f85120a7414c91452c72060c9ec8f2f0cd2120412f80ed146a450c518858f142d060e01f92d727b24ab204ec21901f5025604a81832b16192ca23849b013a36141ea90cc8307132c04a8927013a126c864818302fa119c22780c50a6251c4a23958b012e03cc07890d106ae177486596150d22431c24884e9119618bc26a4531812a126cb08946f0c86004400c809f0502020429885788b3b521447445798306025424d961128de026c07d82150c02190c1408927013a113cab187150af24314a66847b0b8915e6b088421090a1d442d290d31b1a0cc47f4449b812a027414e849b2b16192ca23947129d60f548f2449b8936132e07c818289370a740c1817d012a249c04e8467018a132ca759471288e562c04b80f301e2475c1ab85dd0c9609fc8ee961523a21244274807711960bd41ea849b022e106c0fe8cb90721132e14d829d012a02747e0946f0c86004400c809f0502020426585318d2e141a265c183053a027414d8fc1012a18043218927089e558c14d8fbf09964df47dd800108823ee2265c29b018a185c487832f1f85060e04a809d0a62132c13685790aee)))) (q (q (ReplayFast.packedGroup 6 0x3e2183d25305c718bc16680250756029c05f80b9119a0c1c033826904d601dc07980f111963ff431686d909a649b443c8557152e10a4b218d2d280a4e0c1718847082227bc425966b0c26314c2c6814726e521e62d48d41022d0c1e43c8559017e18b438180b90c5e0b34012841d148622843be83dd04da59dc3a183a9082256541a2815f2706238411d83070055228631686ed0c5213841ea83e30e3b1c6438e851a90f302e431782cd017e233434286d92a3618b4012841d148621e41ee88a10df60f9cad9847d0af122863ba826d0e0a5a14b3b9301034d21e636c84e107cd1a1630b972c87c30fcc1c083e10d0915e6b62829d1231113e2bc8443089e15e42219365053a3f32436d0d70882437a146c28d0dd611044624585807e5abc94a858490cb21b4875485b95962b5c561865315a5213e1b3878886ab0d549c1483f8fce19b2166c169059a20fa425d3832cd6184c0958b3a859312a463a82c9186d211e9a08d90908302dc48143978c960e5a41fc1690592274214dc71f2cf50a36146828905363e7a415c025118611241c7836706a61e22208c411226e0a248604411853a1042402c03f2d5e20fa3ffc7350d9d1ff633586630ba11fee514836714111fa64a988c48fcb4a7c9d446eb8dd60a2414d8f9c872f0e5c14047dd88c220020f3c1e703f203d23e9c7a107cd1e26b1a87888f7359c46668aea8f6f5a9417282cd14191e4653f928c8f0f1e1cb5281292c991e2652d82cb18411e1e17282cd2d311d46030843c889f0a6c84441c3842a070a1aacacf06ce0dc422742e385c60d5459d42e385c60b345914743979a0a74b66461d8e861872122c7a10ea21d0412247518cfa0ab40b483f70cbe1e8433287410e9f17441c047358ef60e4c1ad46f5804a1bd43d1874107ee0afc93c805b04951bd6b6d8b532e2d0b7e37a82dd05be28520e2c01903891cbeb0390c28e4b1e7c36746f594120b94555452d8cfa0ab40b483f70f4a1b5c1c0424b8a5a092a375d641211d0a367c5828d21211b8e4828f7089f713ec45f46df917e13fc91a46a381d603b477482891dd51a5634a8ada8c7f18fc342c7190be1071600781c48cef1a9c37085f08ca3338c4b1961921f50bd617a84488c930e5c1ef44d18d72045c26881588c774e941d486278e3a17c20c1c1831ed518763a783808c273204575836b18bd183e30784fb09fa4662307d19709fe46fa2f0d05b20a6110c78245d18dc61b7c2f845cb94ea3f521a2c3450fa516f653a914e8b7719241c045978d820f9a2c2c7bb0ac25492178c2f12d2d15ee35282ad02d20f9c1ee879f04f611f44878758886310c44ab457990565a9a151c7351ee20a8c7fc45498dd61bdc1c0453d85323e62298ca81057d14ae32185f0874301dc03c82ad02d209e41c788cb0742329c2ad450f94e61df43c1807700f2034c156816907ee59bc07988cb11e6045c35c450da6ce141e53a88c489ab0a6c7ba422b84563e3c1469096899742cc85f84fb1fcd130e156816907ee190c15b829e813f0e5404f957289371d043a6838087a70f4c56f444f859a307220ec1e703f203f21ddcf2d2266111c89840a59196239c05243a596760eec635435585922ca217ac62f05310a863108548853f106c3364299959e025417182e506ce296204ac09505c658220c1c15f20e5025650782e515b902061188cf30bee0d543f385f080cb092c48088cf03f9009614f8081004a01940c19437012a29d42278142838b006c48340958102060c032829f012a14c404b80d3269a5954161807b0d0a0bd43184183853e019401f885a80cb00940c18065038a143c0404025812a0094a7f40658102060ca1b829f012a14c404b8025018a034c9a690111486595416184cb0efa01ec47083a50d6e539c13687032d8a59d40238064838b025414f802501020a641508f112196111c22290c5038a431a14ccf1921de111c22290d921c20716239829883070254040829f004a07141508f112196111c22290c50306431a0e2cf1921de111c22290d925ca438487c804724da15649d44095853e020404a850d09aa020404a9437053e11fc01281c50cfa1a64942934d02865c2456a864313ee07b428390dd0517254c16d82dd294e12a453141c5812a0a7c01280810a1a50dc23f849b01b64c5c53a90dc818707b40f281c4812b0a7c04080950186180426140c380ae54949bd80f30839025614f847f004a02043008619012a1a6428c80c31e22183c86240c38d32020433e83f70c320314333870d0bee1cdc14f86692bc6180423f8025051614f49ec852b018607b40f2805b056a00ac2c29095289a493a29ec29f010219f4af194190639025614f847f004a02041fb809511360f54b624531804a165c29e452b8cfa03149b4801713ee05fc2c24519818a034c00b867d26f6290c2c289f68a1b034c24d439181a60fdc05e817f274616f446d88c7119a0e4202fc09700be506204ac0c500f618f404a441d8cfa578c01f890707ee03143f488cf0839132e062965505861df403d83a5060e238214fc4cb004a15e4b08808107ee031407c829f0cfa14c49a6429f853e0094b0884cb0102034c07d80f9013a15e4062828f286e0b0c63a968705c609ac43c83c1159e42c214fc02521960a7c7c644cb8a1a0a7c012961101023e3428c8f89031a3ba429584450996) (q (ReplayFast.packedGroup 6 0x25604a9447188d0b2e00e8a9f0596282216dc7bb1009087e10f82e105ba2a8a10fc01d141e0b6c5044095810a0074b1c8a270f521a6a042c62f003a02141a88267286e1c0c53a821e810b18b4314835107ee18bc00e8193004a021446180950dda0bd46d385cb0d0e0f5427097188af315646c642f5810a18bc00e85cb012a1bb40428351003a1a1ca0982f4812b494c042c35107ee18bc00e80250b0a09b404282c9053a16f2042c0951b4e0214012801d06a20fdc2c28578810b00741a8804708e602142518965229d02561a88025003a0fdc2c2826d047218bc04a859705920a642084597804a00741a883f70b0a18b431481930306564c0dc95e31b1a1dd4340899a8af70fdc16182bf07aa035cb95454587ee079c15f450f871e0c2c2f295b4886309ec1c785d106bd0d4600e862f283e0fc4012835129461e9c94a81e50b0a230c2e58397124e2f142538cef07010d4600e862f283e0fc4012837d0f6e0d44461839724a60f54415876486a318bc00e941f0f6e0df4314802504da09dc0c18117084d09deac985f300320d4c1264065842e580a00fc10504d90076012801f003a0194300824517020fdc13b42458c020fc4b7e87a70dde1f9c122866c84ef3324336874d048b1d04358863080cb007c1228277003a0fa41fb806511860094a41828dae560f54929427780ca230c00e801f004a2e041cb83f10a1e5bf2122c06501f10076032801f004a00741fb80d32e2a4d3433e82770c02332497980f901f60d44122821507c509dea1f801d80ca00743d28065003e10c200ec0f9003e07fc959801d0c02520c13b828c886303e434d9483132106bea23914e80cb009400f8065035e10c41f483f7068a4e12287c3e909c510c60d783f700ca00949bd867d068b1a9427142a787e2025c1a241af80ca1bbc012801f054e2e0420283f1086206bc274c7412d0e0e02218c0650dde009400f82a7170210141f881af0753180441f4345a88e1e12153c1af004a007c032847f0e061bbc34b8699018219a44a883e50fd65a6cb328f5c835f06bc0328703188d06be03280250d4a53aca2384e280cb5bf41a280d307ee007c132802507520a9c10a80b7035e02f403282c3269a0fa2032c619118e01921d4c0d30c023324b4382c3270a1a94296828e854f0d1401282a7003e034c1f482c3004a4e1435280bf2a760ea21f4c07b29cd0ea61fb82c307aa1864b4e8578854f1f4c15343a18c4a1fac27083e286ab5c6c2134345803e2e040608265004a1e94055887d068a1a5c33487eb07c50d1600f8b810f4a254427480b90c5609dc8a784a92dd90c16078810d11950b361d487190c4d007ea52801e834b4b3c0d241058c321bf205ad0dd051202d2025c3e107bd007e012862f059a007c3008305068a09a413586290096034cb18943714e62ec400b811b07d204143ab83a1261e1212025c62f003e0c141a2826b0c5210c437c86ff0dda09a430082cd004a08dc42b87e705d619b428d829f06aa1d042ce8f99009657acb568c6f0d7110c630082cd004a08ac1f4c6432ac6046c36b874d0e090d1607c8305803e180431782cd004a0c141fb80d3199219b43a687530e821ac400b834504d2143a1a2c01f004a18043178305199219b43a683f70e821ac405c80c1017e0b3452183dd068a1c0c136823b059200ac1f4863a868b009400f86010c5e0c14664866d0ea60b34069874d0dae03041ee870504ce58c41c7847f1eba34b41148650860b007c31782cd004a0c1413592ed068a1bb431492ed0e821d4c07880f308fe01dc0538601018202e433188cb0a36151443c829f0f1a1ae21a2c0250ea61d3430082cd0e0a198c36b4305803e18bc16683450e0609b4118889b19e60f54474859d01aa11e405f80b909420c14a824345803e11fca3896c505123ccc8a484472299045ea75811685931a9404b967707a90a761fb93670d0e079e35283d4830721a414e81832371045e352944707a9007e31782cd004a079c00f862d022e09a446182c9286e29cc00088e124a61be42ad83a107ba4c3c7c042c989ce230c4938fd526fa0b220fdc2b704d9045e07c801f8c5e0b3401280c10172007c13480f301e2232c31681fb07ee29ccb18811708621e0c3be88e10b2e1ae20fdc01f0c5e0b3405c88cb03ce139c07880f3018200940fd83450a8b0f74a2393cc868b0b3401288a10e5a53ac164914e83f7311c10f94050591007e05c80c1017e18bc1668025003e07ec1fb862d0e06228413683dd11c20adc11d93a5005507ee00f80c1017e18bc166802527061c0c136823119e622843be83dd288e1d0c208815f068a17cc1d481e103da07ea213c7430822057c1a243078fc2163c2c08b58803f079c3178629060e034c958862d0172030405f82cd004a404400f802b0a8a0f744708427274915163178629060e03040129385084f15ec2bc4307817215e42398c47043e2f141ab82c885c71e0c3ba87048593211c25a82c883cf18bc166802505c608540609645060e079c134826b11e2590c4618ffd0c5a1b6437c842707ee034c53988e103fa1df435a83a10a8a5c8a213c3550891079e18382e301820854012927703ce03d406988c306820e5c1ea430785c6030492942e38c5e0b3401282e3060e184c461862d0ab2109c3148237090e2284051933522a21ad4465461385c6) (ReplayFast.packedGroup 6 0x3040f680d104ee03e2132cd03256622049d0400b849e0fe413283f9001a0b1c16496490afa002cb0b80c107be492a164cabd17b23064602820b028e1e5c098957c8017093cb24857d2c2e0304068800b263603e2163c37506d22aba132c26506950b0637c86c908490a9e389838085471df43af4299a5662fa2146cac107962a32145c3c507862c7a144d1d91e9a11148e6425399e60a2412d825319b10a266798cdf04aa35fa130c26104a63ca2140d679156509fe34c8601269a186428c4277a6360702138cc7918aa32243298c3484571e5498c421f90b62b6a0f3c0c12726070a0dbc6d70fd506d6a4a90ea83073ccc223914882874c5c21b800f0ab249b208dc2250c56189437683d507c2192c14040c787ea17c42e885f727ed02d6325838080f75c44140402d87820f341e78b3c804b197c33288d10e9d00760798304801b007403d800d005a4b5c4568025016a0de4b4386f4816b0094016801d001a01ec45692d70f4e4adc0f2968724f10096016801d001a009403d88ad0f4e4b5c1fb86010326190cab186d709d10216b2582d10ae900b6012801d001a00b404283f70b0a1434012808507ee0074016807b001a161494a862904d250dc0c6826b0c02064c3219563023655cc2f886d70eae0f5c1c783d906b20a64284869f087e04f4265860f09a90216016826b003a0034a0f83f1004a01ec300808504d21edca51858503c63e64175884e813f082451040958eda564a042c0852ac500b6006807b003a025404f837d04da00b49b380b50a1900b6006807b013e0fc41be826d1136528c0f281e303c2369c3d38629012a180400e81930f6e060c7cc81b5018e1be437683d51f261f9c4748b530f0e0cbc34e8723271e0d9c3c481432b9e09c401681b729da04f437584eb0bf6356c35f41b780f6269c37140c7801a01ec44d87a70c0200740c980c7027a08a44cd824d0c7a1b3a0dac00d003a141a0c1c00d003a01ec012847f04ee031c37c878728aa060c144832f0775060e7798feb088e3fc2063c00d003a1edc43482890f0e403a04fc095001a01ec00e868f26ce18a406382670e060af45e8809f0a19031e006801d0d1e0254a08853d00f6003400e868f04da02549b380b5ad0a11fc53a80b4813f11fc7ae4095801a01ec300801d032600946b986432ac6046c36b862909c2021426b868704da0dec3818095001a007453a8864812b58fc2878650810b4f2c1eb941e801b003400e81b4801b003438180c6801b18bc04f807b0d32021495b81e526d202540f183f1001a1a5c300801d032623143518f9906e61fec33081430bee23d20aad72903e62002063c09f001a08aa04fc07b010a1804321802507e2031c0aa809f08061ddc04d972b0a59050e2e8835a818f02140aa9603004a00740c9807b03ca050c30c862f0c861a5c34c8601018e5cac30d971082ab01ec3218025010a0fc400e8193072e045e43e8416810b01ec0128117001a18bc0aa9367010a23120aac643018e1d0432440c78c0214b2054c9270909003603d8699003a064c012800d036e031c0c180a8818f185430c80c68153009400e81b707ee18bc05481e6818f031c0aa41e78c5e01ec34b81b708fe0fdc0068025053a1514b8482c9010a02d20dbc025003a045c31783f10152009400e807b001a045c317847928e2064c23f81b70c2e060a0dbc07b0d2e007405a849f12a60b741638a5114a9060e1f886970d32180438186ed256e13843f58b96822f00743178a26818f1a9494240a9807e4a9c16d400d8c5e007403d847f004a02a423c83f10d2e1a640c980831eba185cb1f800d256e103c37d86ef0fd6204c328400d8326078c0f28801086e199c0068c2a8153009400e862f00f61a5c51395e307ee0b6c23f8f5d2e12037c13f9366809718ac3d286250dde012a042c01d051501ee042801d0326009403d80c7022e060c46180a90dde0de41f481af87ee1e14008801900425c1c48640a9815201ec0128085018e045c00e818305be1124041927f02be0a8ca7687a7256e085c46183f707d215ec1ea844f0c325cac03185790879060e08b87a7018e0fdc03d8085003a064c012867d0c561894461861b2e220a320acc2852e161864b884117818e0fdc03d8085003a064c012960d0cfa18ac31287a524a61bb4025c4e10095031e03d8085003a025404188c3010a0074b1c862b144e0fc4012839724fe01cc92983d51086254c7ea40a980f6494a04ac01d05960b741638a0c80f7021404a81170e06311c012801d2c7e1bbc37d83f70326025c35284e300f619f434088e1056e0ae445695b52dca52842018379071e0f5c007801302ce0d0426886b9018e056405484db1319045e04a83f7010a007401281170f4e4adc0d782df036e564c16d8183084e1bb435283e9070106de042801d004a025408b87a7256e06bc16f81e507ee006404b966f06aa0b042f983528307021400e8025012a045c3d392b7035e0b7c1fb959305b6060a0d7c1e50f4e064c31586250cfa4da40a1861b036e003cb834117812a0fdc042801d004a583410f867d0106578cac9818303ce109a04ac085003a009451380950dde1c0c1538c46812b021400e96390106289c1f886250c561ea40538193004a0eac95b82172506025437681170e8610441318953059606bc037815f09c228c450b8f7d1469))) (q (ReplayFast.packedGroup 6 0x15d411b960110ae10040ff824b01aa51dc2528b7f02f214cc25a8acf0162194a125c46d0302188463a83710c420c4c094902b088240a2065c1ff0a12032c7d481110a7900ce1cb85190065015e02b817910c2092a019c3970a12020c01981ff0e5a1e0c3ba94e70c061c122cfc6012d0e5b043964249830a243c2d640338a1200cc63a83710c4100ce041803329060e0c284848d0afa31d42ba846d06aa04242cf831307860922019c1ff01c21424019463b8c8a193431d42a78f460a9a1cbc3970816020c1cb969b2d420fc4b008219290616e43d383790a5a16ee37d86508ae319142dd452d87e2023c2b8439786c20e0c284806706fe1b6c1cb80832d36520cb50960110ae14b40ff865381c223b4329964528ee5ad45bf8fa50c2612d43e88b9b105a512a329cc750c4257740c083130faa1a4c3ce8bb489bb1374615439786fe1b6c1c1850901065a6ca4196a12c02215c29681ff072e189e047872c872f1c0c1bf81ff2bce134404196a129061bec3808c750c42189c1cb82e9030259c4b7c439799960e5a324c08f0c774e14120435fa51e0d7a313c2212bba1b3a310cae115c612a457a4613825205b2296c3f50a590e0e1c1840b0c25186e3fe85ca8817102c0414613870614240ff80830e06134411b960110ae100437c835926fa038424380338c025a1c318861914e600ca307d6811539071604781c504811006b5084010105174618f8335214d172e047878e88034c6c36e84008a5b55bc296835e84971b3c125438388ae121c0419601046e0e0c10c87a7013a3494b7e80cf0df65a6cb5096870b7215c43284383810607fc9be800d01c214242e5968714e600cc89191f521d63f4490f8383087d172e28486010aa116f6270849b018914b6020852d2ae916760898400823b044408e45078f4e1b6c28345998c96191c2a4459786de0dcc542458587ea1b6c3f3457b8f3e1d720cad1db1fa6065483345799a8a51da1b4c5dd0baa0da22bac5dd0baa18c228cd6fd01050926b24824905d2146465b40d181a22dfa2aacbb916f914f604782412c1a51dc243853d2709151e3c185458efa1ae40d3453da61e074caa240d1acae0342296c2150b710c4e5a2831316b90b4e20182d28a3332445ae8af5198a331a286c1a70949142600580828a0f0de4a36405faa06017a278c7a50fd513a61069660802f100c00b428b87824492016c02d0515136e34b859c89ab100c45d42f7801a0bda179c00d05e5134e103928a89a3244c00044cb81ae2362259c7a3115d113e2088666889312cc9bb443f801a1ed2213c15109a51046005819288075c540c943e98c420e021f0c7830a8d0eee2758ccc87430ee4716408f801a023a199c333066a40e21cbc3550bca2b121b4c5e511b90d6604294c086ab121c23683518b321232093c797024d0d3e0ba9460869b0cd418f90ac8683097c7b0431d86b65174467430589e213ec90142f59e8a097c85c42e191ae1b3a16fd45d11f50b2e8ca8f470886467a164c7370aa50a8634a837106c62b32140c90f0e0909de08c81fc84e309c4875831522ed09c6436831522e211048b640b185920b2c22080b084932edc5548ba71732331458341898312318a10fc8cd0aa5056691a86df268e22fa08dc81306390346138821f0f2a5b4cb558c4e8017002c3d0800d01a1002e005934d287e18bc1248158804b5a1430b8ffd086d002e3d2800b0c5e0a0498a400b8f4a003413b862f001a002c54e8b63004a15545b482a10f4a1a5c1248b6506d638848d5910d023643fa150c7a50016003415092830c5e2dac2548b728543002c006862f16ee0a841248b64854318bc006800b153a00942aa8b6906d62dcc00680250aaa002c5b484a92b222dacb228af884cb19dc1c041af91fe138a012c02505c208641328267035d09961188cf300ae290c463402585c2099c1708223001600345b9826516ee0dfc30c80250cfa0b7a132c00d00162da454e83612b222be410a82652c9e2daa0d7c21927e60b84111939905424dec33e80d3069e06ba012c3f50f42009434d42e18c5e4d3416fc2e105be0fd4006800b12721bbc3158625011e1382170c00b001a2ddc16f83610f4a0de45b48249078a2dcc94196b716d50b7e006800b16c62d941bf82190e061bec312826516d62dcc32984a916de267c0e5898685170a2c3d78bf485b70b3c787825920fd0b4633e939e859f094412f825d1e3d0b2e859825122110b264c08984858f263c2f84299869a432a146c28d1565002e3d2824f00160a06124827f801a09de047869a849318943158d250db61e941fa86970fce092407c901108fe11e406087e3074223d413f85f7018e0d7c381891f1eb909263d286db07ea1f9c34b86250c56520cb4d88f5036e17dcab996b326f60924b8d946884670f9c4a283de80171e94127800d02b218ac312800b07e24fccb2382190dde1c0c37d8265101a57ec13b80ab011e197420d83e10bee5a841f28651069657a2005c24f02b24d34005800d15662efc5e7836d04660a0414c8703130a3c7c0ff92b30162000422091088533093c006880d1e522fc40ff84a9053109deafd89928017003400587a101a3023c51f400b849e05649a6800b001a0b1c1fc80d082b31e94111931526f619f4a1f8cc924c206dc0ac40d1859e33ec5c1400b80160eac10a824f2c2e) (q (ReplayFast.packedGroup 6 0x3fea19bc35506670ccc86183371fcd032e065839f06560cbc86540cb873e032c85c4327865a0c9c197904a8c2b042418445d18ba223e4b498ff48c1f07e43c588008ba341144b890cc8b932004250868308791426176952a8333128ca8a850880b7127c250805b176505ce0cc81728b775a1425185188ac309ac01941ab836606ac2b0459f80263cc22bbc0d909490c1e25a83068aeb0ddc830456da38624ac8654557805603643ee441f8ee6107ca01453d806201d226ad50504b34d9c12c4439a562036c06f843884b31354b4285d32c6501860d88060833709641288f14833306640cd8f788a673db42798f6487470e8c15e452d89aa545228cd3a9251a5412287cc69076e2cda284c4a1093e0374b4544d5a6ce5a1426a96df057907060f681e50381141e1d1927883130fc41f98769166a062206cc0d9124512a602d84a4838b0714aaf834c88db1dcc4b7434d869a458a225c0111b79107e3bd878304c90c7e18f841e869b17449c0431f869a43f418d918285330a64225831f1715112e8c0831b21f50a668f39165064643320e2c299038a43c419b8ff083e3192c1ce81f10b91102e5df93af17d10f4e00c95728793006ca6c43c791a21d6a16dc09b115109fe009963a84a71db4a0c423582221dfa0a7c235029e2a4211ac3c707a507ae94c8fb2836b2a341b58b0c829f0f2454d4057801618bc312805707ea21d417586db1ffa102c0f581e3029e1d440da867b046a112c4a99212846b002c16d8953046906d63d2800b032613c43bf40578c5e002c0da83f105fa1b2402b86f91c66094c19a8d7e836b18bc0da800d06c906d63d2840b0c5e002c13f8697001a227c0da427f8f4a09fa205c62f0df20022129c25307ee0fc466f8447081611b2225c44b04c6095c79384411e4911b65159657146102d6a7580b52b69119e38a83dc80c304d40d480610055080e1018a12842308441038a06881701bc20542c98d0a17c448582c88897095c1318f2288172a8c16a8a9e84bb09741318f1488031814a6840858bf226ac117405780ae0212130c26122b10e96112882102050e0e1c086b10d110b3e16d82cf1e110c3e30c8876852751ac01542778c0a15420bec17d0835032e19a9186810b02140654261a3620c8c85c41b59e1e3d2419183391e6e119c77d417d8cc62532081c6f30dce1384386892e801300340be800916e606d403883650f4e1b6c3828103113e3c5c196840915da3c0a0dacf47113e002c0da4009801a0984005889f1e8e00241874261801a0984038800906ca1e9c148426184e61544a89417d801a05f4130800b04ed09861498603001a05f431886192a262dcc0dacb75096a46aa004c3830012227c12e8f16801309843d2819304a6180c3738625036a1aa447f85f1125e1f9c0048c46836b1894373860304a6109446b867d036a1ab416793f7273d06d630188d710861aacb3a81b48707002c130c3a5070609821d2cf1704b6421c1c1c6030aa105f60be86c905261bcc006889f1e2e0c9c1968315011e10943868f4d1e063cec1c9955e82fb0a4c081c00b0d92180c37986e729ce0e040068603001618c430c810300e20d940be88750726112a1b7c67325c50c3e7b6832f1e2d0a4e18782e30ef20e0c7a3829306de002c006889e85270e0c8dd8f47236e42f417185a3061e5bdc8dc8729074a002c3d2889f0d9e0a4c15491351f66143c46f43a584e618c430c9513001a2dda1cbc6052d810e0e2d182e3001a01c43d386cf06cb0e0c1b98365155d0e0e54e836716c90dbe2ba86010cda18c430a849a86bf034cb7d430f86be0c3c006827686bf335c866832b21f50d562bb90b0861f0c3c0be800d00e10c3e85e9189066a46ea182c109061d01c6038860e85a70c340e58cb884ef227c7a342498b4a12320e2c3352bfd01560a38c58807f4cec86b40338106002c01f83f1038a00ca01fc0332e360154041803f114e0922125cc1709522ff20e2c1c52e350926019808301e65c6c2b0803f2a7609243d385072dfa10345ea840b0b75092601980832e36002c0e24179818a06e46c940b1801602c41204159aac6126c990411b8f1a042608a827681a32ccc1d2909c819f056445f84fd0609032e5508363154502c60478a72813b16640c2408586e62e12038c37306de2aca02bc37306de0d94565403388ae015c04196fd00ae027406782192c020fc4019969b2d4216e43d383790df614b4ae3405780e2015c019848d01621be40658084816301c4284838303fe123402b836105a600cc041863b290643ac058872d0d061174b22824905c502c60848355027a0cb4832407180ae020c11b960110ae01c401986f908020212038c50900ae1804041885706c207fcb5086310bbe186413882eb0619015e019805701061c0c11b960110ae1be4200835880af00cc8d5838306fe0fd437787010ae21bec058850900661234068948308da04241aa856d127e05e402b880d00e103460ff9477048102c628482d303fe00cc1c180670c82180436b80b101061bfc37c870329065a84b43859f0c6208dcb0088572dd60f544018619080215bca2d871314e6155c08d80d082f313ac09e8d1e816300cc8d583830c82180428482d30dae0dfc041885707ea1804a4196a12d0e167c31884e32dd618641af403388ae0e5c1c1850900ce00cc20580832906) (ReplayFast.packedGroup 6 0xcc13582690046590c00e80cf005a215c20c82372c0218b4005834b01e612142d29563003a00cc13480232c0208dc42b9643083209ac067802d069603cc24285a50c5a52943149631014a136c07d811d059a33e207dc6ed0dfe147428287e7023d03ce31686290016190423a851b254a0b1caa2802108a658c4ad0853525721bfc39b402d90ae106427582eb294a093c005834b090e123412483510afa5514b1888c312da0f9c016856d0c4231d40938312819f08dc31486e70de6009c0c285710fce121a013c6f910ae0baca5283e8803b008c019862d294a09a4135800b014e030400e86e7004e350406785ed018a100c9c584250e7a0d7436640cf8066029c13582690182007437380271a8218b431480cf01e3023c08140cf8066030400e94a52b1a03c40198269003a1b0c36380a704d6030437380271a821be407980232c86529421d800d060a2f9c1389156804f03cc0788033294a01dc03c800b08a6563c09e88c10b3a0b7c01386c70a521e04067818903de39247098e3f060e1a0200ec0c10046590c019826b0039026604c855a803b03cc0788033294a002c07d81790c4231d405c837107ba24c41f988cb003a0424262417981f603cc07880a706b217cc460803b1d660c8c6fe40fb8172031401994a50016032c3108c7506260dc41e183291c26007204cc6d9050d008e019807700f2035401180a701e6026437c86e701f6008401384d7043e139c313413b811e129207dc0230066116401180c10066008c04c80c5019e529404780c5084a1cf41f340cf814e35040dc94ca8133008c053803300ee09ac06780fb0f16183c6a087790e5a02640bc855909cd03ee019826b294a18a401180cf00f201dc07980fb0056046e0b4800d054903ee6f4911705c5033e01180f3014e035408d803301aa01dc01180f30042029c26b80790c5a009c07d872d09ce23342138cef06ae0304019807900ee18b406a80f30042009c05384d701f609a4a1b8629019e1e0435c813a819f00cc03b80f30042029c26b8027294a002c00e84e1285216b4067869a81f71e0c47985448047023c019960110ae08dc06a80fb042a008c013872d09ce109c16b85e509be32e437f813d023d0b5e1ab813b88be146a011c03304d609a442b82eb294a01dc03c8067004600ac112813b118625e44af88fd0cce25a40a3836b224d04ee019807900ee008c01580d501f60854135826910ae0baca52864f027611741b7800b05ae0ec4336836b0ced0dbe0b489cd12120dbc33d43b1818a0eac16b867d07625922158c2b112610fa60b4822505621c2216bc2d702d104ee019807900ee008c01580c50bd2002c24287571259008e06a80fb042a215cb0080330c5a01dc03c826b004611acaf5846128ea155c36b84e7090e12142e886f90ab204ec1f483288ba31dd43828c3b0aa516f617e892b0075047e013811f0bee146a151c7750545106e300841a89db13b46bd441f806a08ba02fc2b500bd0fa60478d730b7a08941f4849b0ba2190c112946f2df6006420f84a68ba310e43b145bd8c8622acab144a9aa0a12a41264543801a2c2457c4467a4ee03d406985428387070c37787010fce18b4314800b125a023c2de42898b561d820e1c0f9294a070c02280c1027204f411484270cca5b24016870329b20a220e1c1c30e0617420e1d4a50dde1ad40e1808f0935070e37786bf2726070c047861c8387070c23396f68d7f03041ee8715011e138a35ac3e7018203e2352c00d17e2400c60b469f896a2c721f4c74d0e820fa2342c77d0d4a4e12244c00d0d3e2c42145c28b09121a12354c00b0d511aae006800b27691a6e006869a8d5300340478beb180e29cc16b8bc28c2b24fc11087588b7f1dd43be875a8a770e3c30a419b833614ea2ccc60b0dee16642df439b873610f2351c44722dd192600586488d3f225c58e45918b2216342c58b1e8d3721c4603463b8446018c01545919832164458d42f585ea18ec57c46898d1216f234ac0c511a215ea349cf631e2a0c8c79c468f9e6603fc7af44f592c213d2342cbdf076e2c42340c68106c630c2340cc67165a1624632466587ce0f742d287152ded197ea49865e84070804101464796e22dcc2c08b7687d3198c13243b5811e507c1fb838085eb0f341da8afc841f083c548425d84ba0bd2104c20901dd091e123939f25f20fa20dbc62b036d13eea39832880b71d8c02d44dd8cca15f427d43cf879e2f9a153c3f1054d05460a884dc8573191c15c44ad844e12b2295c2250a5519f60c9800b13fd19ee0c9800b13a119de0c9800b136519b60c9800b1229199e0c9800b12f9135e0138878848b529412243918446135a05bc0b70721029603c80a489df1e7c49041438c2e050a0dbc7a5036d10c61128430896313bc2584081844e0202332c4210dbd13ee21084fa8cbf306460885891635194e5fa8d831835193649d88588c8b00345e58a4905b2306a13ac2c30a6207b4990408b8116370498282748c770edc5b34489879a0a2c1da8b2e879f0f041da83cf18d904de09b813500550e7e320892c832b003458582d9163905ce0b9819486ab2c4458e82ed14310afe04782bf283d0c2e5228c1705da2fc2108c20d04210466186830b02324c4a15cc2b92df50cde11c8ffc86570b6452e4329866e0c9e193832909123fa2194c32b0652))))) (q (q (q (ReplayFast.packedGroup 6 0x23d4359808108e200fa040c6172da20554164403f8d923d7430b86990d2e18040058193010214ac39b870d0bee00fc06784390b761a9c31f930e807f5b140068f5d0a32197448b8113007e111c299892a81035b140068f5d00160964040865d122e044c0c182af146e003477780ed1eae17bc3f6927308f21a3a040c2590d321a5c30086170a5a14649d484d504ce15342a5808106b5044e34c86972d8a18047ae861723ea00342f787ed24e61a2c0898eef28e2453415780ff08f2487a089c00d0bde1fc440786c905e60abc8a6852b0e1a17dc4c340ad8c16147c66d407584ce09da01cc15709a9001e01c8f3d22f61a8c12280068073001c00e8041007245bc30294ed00020f849ea81930082167c2bb4039800e0074020917b08824f548b94007a2f601d427580071e7a53348b781f5230231bc2209172800f45ec3518007220e01348578255204a45ec08991750072460c23e847b1f56461407482a9024500e6812811322ea10540039107009a42bc12a807509d600e48bd821b29ca3eac074808d032e02b43df87c10f561eb4092853c8227001c089910680eb001c88390af001a094403a892b22dd01d603a90250282073e00e8d168283001c88390af04a200348bd8f3d01da01340a0917502463eac23f91850c6e07a2091c4150072086c04689a30f7e1f043d587ad0245050600391071e7a044e8bd80ed215e094400684731f5611c48c285f90f6204a41774075a15e45ec8b9844122de40942228f3d09a209ac196916080c717e40068141087d00ae020926a800f00ac7d58271000e3cf2015c28100ea383414391730056099ca8a81cf2c260d1493c402b850e45cc0318619087a5a1403a8223215e458494f950509aa025c1969025008a00ac4668113053a30aa143c44522f50a0679e827184d200ca03ac9952301001e003916f088e45ea003c007230a039c857825f00ea09c4122902484e3458419690ae80eb180400682670aa2002c512400781ce42bc12f800d006217e4b5e82ef0fea063c3de87c5107a02bc003807504e24584381918084e342bc018815f204a04f427588a3048a45ba124d725141509162008521230101fe03f84d0846f02c451341ef8f461e84b0641dfadb65a0a0dac64312590656062879f0c5218b41e341898d82146a0bcc00b032623fa0bbc75902d71c44387851a82cf00946db4135ae560ae41c041218bae174c6f6404b8016064c02540cfa86e5c2205cc1770ac501b6546806d163a2c6c0398b1f0f2a12d4b4b88870fa202e40678af918720ba45868d25162103de36d9412819f02e458d8073163e1e540368b1d096a5a5c44788312902529458840b981722c6c50c806d163a01cc58f8795032a0bb40908b108173059c036cb1b00e62c7c3ca808f0016286406787a5017218bc57c806d12965aac0a28543161a10d4367837901e31cd41f240b98c5e05aa013c06d004d01ce07b8af9026a002c50c82e716220fc43d0808f123601cc58b86d911fe0e02039c91b011e04d458d80b901ee2be40058a1905ce2c4403986c702fa2c340bc820d01e21f343e88817110e17042be84b317822c3a0bec8ff0e4905e607b816b86e62be209ac0f715f22c6c05c820d163a429444387d118720ba45868b1106f25bf40b3412788521cb207bc0f7162201cc1f8808f123618b4314817d09c10486a109433161903de3cf837116361e741fc808f123618b4314862f017223441aa96970d9e221c2448b0d10320fdc069814706921382039c073143203dc58882e715f218bc1aa411d828e0d9c27440f781ee2be40398a191636047458e93ad110e1f440ca9421161a0d9c9f5411d81ee18bc57c40f787e201cc0678b1b162a0834047891b01ee04745868c390fa2221c2e0857f163219a408fc71309dd04763d1810f91fe1b3a07bc24f02cd01ce58a8b1b017203dc0058b1d0f32529457c872700e60dcc9f140f79636002c58e87992d2e221c3e88b1105d22be458d800b011e12245398239161a03dc0a384e881f70524a3340f7961a06d41b68b11294a2be2079c033001103c60a4816a819f2c6c05cc69f096e002c50c40a5806603f204cc50b29ad01e6381807900ee086400582c50f4e0de420680a5001a0262052c03300ee086409a81b901ed026610c83f1021e04e406980d5084e10ba03cd70f00ee04841b0800b00f22a745ba8b6d16ee2dcc3c9858b096a24a4b7a8b6f16ca535c946407984320fc400588e3080a04f4019925b0372119c12288c280ef011402080f8805b15c41c1402786e6523200ec03304d601e403b8269294a007400094cd2c8a00b442b82eb004d00b606a8473017217241ab8559084e0b8c015958d0189009e01994a500f218b400e800101aa5334134807704d6215c01683e9004d00b600094cd0ab2139c09d4027804e139c252850d0d860b8a013c4271df2069c2ab40238f3e25243318280803b00cc1358269003a08dc3168629005a009c0788067006609ac1348023003a009c016885705d6590ca528079019e0d6405294d708964ffc04c8270819f002c3108c7506e2003406780f32d6e408c25a814718ad03ce00580f303be32ca079c00b0c42082c1b8813102da1f4441693e7182d033e92393ff066502961ac93ff04c1009e42b82eb294a009c158402d806609ac134801d10ae0baca5280cf0562) (q (ReplayFast.packedGroup 6 0x11bc68084eb208e53a403f418380a240eca6c94db0a72410c26484cd0b0e11bc823405180a207e41388efc80a307e477e85612002066481e81c91fd210fc3f680510c22411481382570ff213dc19f90172a72403419e808f03060f520ccc1f91dfa400481382571fd210fc3f687f904361c840fc8efd03fe06642b9421ba0020ab4a1b8b8f2c8640f20fcc447208106660cc904083ef4034493903e833307dc005800d011e0504239835701b901868208199207607e403084811eee066481d8475207e110481e9643043e07fa0fbc1f72075066623d8061a08207240cc847f1eee088477e8609001a031407c8061091e11c481f80af011a11a43df9275070e1154319861f0be21abc35984172d06093c10d422188fe3ddc23884570002410481f821f849e123c10dc3771fd1080e247837683330664820903b088e110477e862f03fe40f20ccc00d040641040cc84791eee03ac107cf91148d0666101904114ea123c81d800d207e12142519471201a542c42888090fee03fc15790010332093c2f78fe8840740ec00e904103f3111c77e41f7888e007477e41f58a9e04cc545413f827e582c10741f184d6115a0edc3b714b907260e4801d083907261fb83f1283e33cc118862f046d01f600e807c838b242c10f40ed81da291a02ac14900a907061c986ce812b085404a409b83f2026a05cc5870171060e3b88182836b081c101418d803a063208bc00b022d040e3018102816f08544204095844602da01dc03b012906c630b96d083071df40f841738c060e920a7c14f051905661fa861a82af11741ab41538d8e5bda0a1c0490a2a4d82011c6b10045045e00e817302ae190c1af81a901fa078c119866b042a0f7408b8159056e10c208bc1170c860d7c0d481431ae6060c00481570c860d7c0d480fd03c6054c11941a9843203f20abc1b525de06d40b9864306be055c6b981170286060c0a980088307070c1bf4173a8e203e20abc1b501fa07840ab80f882b30b0c12184c282af08943fe866b1ae6050ca3889f7012e02fc1c6815906020a4a08bc01d036a055c0a9811682af055c08b8225051d055e08b968714e5054e1fb81430c86070c13686010721045e32181171259050600e80f8822f4f2c38a89270c8635cc0a08143044a1e7c2bd860107aa1bb4358868902ae045a0a0c1db1ae6172c3a58643044a1e0c37081408287050c3a287390c8608946b986b1121d050e3039562828319ac468826481bb452c12540c380da1644604858f180902be3419396810f030c24081c080ff41a403f80dd20ad01fe83a906900fe3c1c04384731efe03a42388d6d0c0a1bfc0a0905d0286126430b8703207202bc7fd85cf0716404c99a85f70125021e30290690282417404386170c621c0c03f906102a609b20abc49d094626940fb85470032536a0a9c605028241740a1848f0e0640e405793a90ab23feca7283771efd050603f84451e0d02be03f8f070c0a021c127825b0aa24022043c07f1e0e054c7bf80e7005e00340a0907b0d163fec12f85cf2d7a1fd43f887c5101e0bcc15684af071602bc3199013010e0a0a0a9cffb00fe3c1c12f800d0282173c018822f0fe24abc83d868b02a64aec830415382a611cc82b4141828201fc783826320720556381803e828305047bf847f20ae054e06e90688283002c3179069001a03ac51240dd888e01fc78340bb87aa138c004407f9ff600cc03f905720d202ecb21844120b902ee03f905704d2402421f87ed24e60034a1b80bb20f603747bf947120260abc07f847920c1037605d907b04d2123c03f9057201210fc3fa883d049e41a41bb9061088235ec83a905d18de11d426e40bb84d250dc03f9057201210fc3f892af001a17fc834869100c6541c05d407fa0d20074000807f091e093c134826b1ff650dc8049039001a050483d85cf000a0374809841f06520c547bf8007071e53720a0c47f08e215d47bf40dd8fe24abc0068ffb0bf21a4400292bb0177404c493906081270c5400340618392041c0b9806c80af011443185230a3a064c01d8045037206c49f280bb00c2015cb65838d0cd215dc53a85c50e1e1c540e24057807606c40d48193017604dc463851d03724f942dc852100ae00ec08985210a3a120c01d81b1032602ec09b804500c206e49f285230a160374a3b85770126249c3be853728fa054c38184fa81bb29d406e94b90606071206ed5dd04420f52049c193007607940f9809301ba04dc1294135987a32ca092c1bb0ec1048e59d8509143900ee36481231f52048c288813505fa029c01d8141001a1e34092815502ae001c18d8e4c82af13cc4954155826a029c01d878d024a3b1c1918e00824704940aa8edf014e04d4006814105fa01142de84eb09e6048a0aac13505fa0504053803b024a33cc21f87f5107a003402285bd09da13ac27c94d71d8d050612780330ad104d6a7686c880af1c0c02b41258df21b22091d4d71d79029606980a48137026c09a4117893e0ae425041138dfe1bb41d440cf82524b12025c7a706f20a4201fc62f0016020c025803f1eb902060058193022d012e005807f001200fc23f86c90d321a5c0c986250df6138c15d844f08e217dc49b80cf01020de40258298819f3bbc32e8a810fd22892040d70707a60c3a01fc6c90c02002437786990d2e002c0c984e30fce) (ReplayFast.packedGroup 6 0x89c36d86cf11ee23840168482821f1b1c08741698016064c46b415d855a05a44704087831200cc0ae80090df2021a0aec6fb010d00ae015815c83df00ac2cd41bd805652aa072c02b01c906e6015889083671d2439e82368313021c12581b303261c440c441b3810e023c160410f8c06336a04dc4ad0639021e043824b25e2507c317809a810f023c04385ab021e026ca098239266e11b41ec8530810f021c2d5809b0496064c0bb8949050105de3cf8176810f16ac04d87610366177c11e82750586496404341b38b56026c3168694824b083c25b84b9182d043e04d824b032618b431486ef011e090a086d1d921d60cd491640d78cc6185c149409b837207bc14481bd2b66026c125819325e20dfc3cf810f2c19026e144879f25e2092c0f7812507b206f499b8759013656cc0198009021a53b4513848b26ce035c30a410da4f2289a04dc1bd03664c3c04d972b021a006499c8009193e122a0f7c24b25e258340f7808f05520f640c988ff04a2043c12b865085530a240dcc24b25e219a4b06412583720492125c0c10281050e8df90bf06464572046c00d16e6305c1748bf081031e6445a885480bb0034234403d8c06092c2f8403785b2094a015c02b0df20eba015c037077a176c040802b007a0fb4046867909fe144402e408d806e176c23e8080807b13cc01e402b810200dc2ed802b007b11f433c402b81020ef401585d90bea00dc2ed85e3007a108c41a92751b9a11dc26c4081877a00ac2ec86230102023433c84e510fe20ec15c408d806e176c3118081005617641de847310f61362040c3bd09f213f433c83af29da017201bc02b077a176401b86230bc6020419c805c81031ca416b867929da0eba01bc3bd0056176401b83ed075e14142f1808d0cf2020426c8567064617aa040c5f50b6e020415e408d88de13642db927110a21f1c01b83ed006a0aa419c94f9011a017201bc0370cf2050c26c859308de188a0a1c5b724e221343d984c70102178a01bc0371a1d02360c78142810317d4154883680570b6c33c82df00ba16dc2d98081056e023422a88510f8e0ef42fd82bd09e600dc1d783ed001a0b34a7c8675031e00aa15bc2b70bb5020604084d885bf0ef415b808105b6176c26c86790bf613fc15e42db81020adc1de86090bb6136416d847b0c450b6e2d985b10ad621343d9887f05b6017427e8d2e85b7534428a84eb098e0fb2040c2b7077a176c04084710cf1020632085b30b620b6c4968475007e188c040800d0d9613e441a883b10be21fc263859507da065c2b7805d0a16300a16dc72305ae11d431142d78b6616c436584f910710b36046856b251211a215ec56b1092581215bc3bd056e11e4240847f0bce136433c862308b613e493a8835057335ec2f142b7801a51c42db85b308f2128c5fc89f709024e22117c00d04be08ba0fdc64b04a1076e0ed8a1c8053155401482ad0129029657481291699025600580a5012a003460382e916d9025605283f9056e0254354808f044a4e1205bc0b72c1d02560b480a5056e17341fc8a97012a002c00e81fb047200346038c05057a0ae20fdc1c303f50b2600682bd97a60dac55b4109838609b204ac3ab012a0af4084409587f2493c16383ab09960254084c3c1078a302204ac21501a602549d1960f0212232a163c3c3078201b215ec0d314e60af408b85be83f7034c53981fb05790ae69f3882f11161ba215bc0a500160fe434d40a5814a094e0068bc2814b0adc10c94a5014903d61298041008a03d215bc00d17d50ac61db834e855f1cbc152807f0642001a152c32312810a7e0ba838883934a5c1c48175169505760ae815f0fb1008e0e48022853b0724aeb41138392044a0d5c1c903550a660e482da81030724040402d839200b20e1c1c903850a4e0e4841a852307241cd428f839214ea00fc1c9003d0a360e48598813b072404e42478392091a11ac1c90469040e0e4810282e707240b9410983920422143c1c9107d02de0e480b6850707242b841af839206ba140c1c9093504160e4810484e307242a4426583920a7a08fc1c9023d098e0e4882684b707241ff42578392204a12ac1c90fcd094e0e485ae84a307241ea424b83921c32122c1c909c5090e0e484e0821b0724086423783920e020fec1c903f908ce381825c844b072415b88268443163c10393d1259e1f2a10fc32f00fd086e1db80028233046499f40bb839202ea0fdc01d03f507e61ac8dcb09e9052e2c7814a834b04a42c783d10ece134c07581a483ef04a43eb87d503aa019c91d8f1c833305243ce87d6831b004c180831c83074bec39940618392180437986e70c521f9c487883e80a34ea4213863a800701848248fe92082060c001903f0c6e09c40f48efc8007014481d84730005060e80080512076000c820806120923fa42fc800d04a21a440c18efd006208bc3f892af08e64aec81f418380a240ec001904100c24124348800d1fd217e400081f1091e11f42399027208e40fc95d8327113254a493a95532085000e7f48051207601848248f7700063bf40008457091e093c134818d1cb640043f6927324ea1d1c93881f680073fa403090492d7a1fd43e2806120924104446900d1fd20aa42fc80352a0240fc0748003293a1fcc44987ed10be014481d8605208a111481e8617266a1a740c1800f24da))) (q (ReplayFast.packedGroup 6 0x6440b240d5aa0a089426a40c7a7fe0d32049c32f012502ee24f88010362109c06c40b18e3a0942056d3a904d90286006869101d9011e0238001086601f2044c447232901c6317806480d70034803402fa05e01c4814802f1eea01ac239902c80d701c48148605005e3dd466d8071205201ac116903280d700bc7ba8071205201ac03f80ad206501ae03590350abe12fc275845100e240a4302802f1eea1aec350847f206e18dc2fa8729011202c405080bb0d16227432a40bb8c6205dca4b40b1818a064c20882c5003a52940f38664811300bc7ba80712052183430c80b1043a3ffa035c071205200bc23e8f74805f00bc77d806b206e01c48148457003a003431780eb0d22291a017cfe700ce01c4814825f005e17f42fc807f206e11c48168377091e124481596850df209b401f8396805f097c00680e9005e01c4814822f088a05ec3fa87f1205a1f1442e880f255e11c481b86912582527432b865905ee022431a8205079656444528497097901c603884471df501c6006842100e2110412781ff205502c623e8473206a12c4816406b80d60034019824f00e240ba035c06b049e115a038d029088240cc8158c6f0df23f9c2a0892a80d711fc238902f1eea40b400082031fcd01a635d82a506520e3c469879104ae0c243b981150aa50196006807100f62dcc038807b0f4e0194345808f001a01a45b28d25081e0d4c21a86cf2c7228940f2821705f20eac1c99279097601b45b3826f070901a6006807100f62a743d3808f067a0d940358b6f0db208dc034925b0e2a02c2034c071001a0cf403d8a9d06ca01a45b8820d00ca1e645b3808d010e01b417a81290b064d2a046cb7116ee191c9cd88c880d70034047806500e201ec54e820d028e1b4c046881b067a1e9c1b28bc1068e2d9c17c925b19ea02c2034c00d00e201ec54e820d00661e9c032808f00d22dbc0a4806b00120d841bc8b650da6023440d8bc1068e2d9c17c925b03a60f5c058c06d05562dda046c7990d16222c43793ad0b8e14fc5128127100d01ae0328799001a01c403d8a9d0f4e01ac36d86f116ca5bf49688a2500da12ec4b5406b801a01c403d8a9d00d22dbc10687a700ca023c11b8803054e1c1c5b38b7700d6163c036821725a2103c1b080ab03162d92035c3b907d60034038807b153a083403287990b8608ac441868d0d2206e43ed86d300da359c5b24069801a01c403d87a700ca023c36c8803054e2d9c5bb84b500d215641d08b6c80d30194006807100f62a7410680ab110e20643e88883096a023c36c82a716ee1a2c0ef87a710062d9c11b87170e0e00cc004815106c20de41888b65028e0becb6a83b9215601ac8bf951f068e0d0c03485f90da20762032c00d01022dd454e808d16ca051c0058a2516e602c45bb806506c2252a032c081001a02c45bb8b7300e22dd454e800b144a01940d2806c816300340408b7500e202ec0588564817700340408b750cce023c0d740b1801a021c036808100e22dd454e8129011a0d945b28147001628941d583d701ca2d9a046c00d00e202346b3806c811b00340408b75011a2ddc333808f02f90236391818f00e200340408b750f52023c20784350d9e0de40f180f0810301ec038c00d00e2002c1208033018e02340408bf316ea0dd400680b12c4a01b2058c79d03ed0206038800b011a031c05d8241055a003406a82e9010202542ac8b6f0162066403640b180e2002c12080b10c920ad401996228103020406a80710016023406380b10482192415a8033001a583c28b806c8103031c038800b011a03543748885259a12d400680a7018201b4040858d07f64e5206ac00d17e200345b480bb006612d411940c780e2002c0068ab3153a0ba455f40818256163404040bb80e200cc004800b04821924058808f001a1bec05d864b018e56d434287150e3e0e7413b96251eba197c48f8477063d031e0a0807180e25834513811b011e0034a1f803f04a20aeca18810681070d048754071ac1a01c4a1f8a2680e35834006800b02aa020c44f80711e8902ae25a90a480f701ec12780330f4e03540c9808f02424adc0f2819b035218ac31292830cd202ac9ac80c7036e091c16741a9849e0354b1c819b8242023c03d824f0f4e4adc0f184090af21b3c39a9430824301ec12783790af2093c01983790e064c5432e403d8dce0a0c01e40d580f6093c01980d5035101ee3d3807b08120484968800b0326093c019808f017623fc15d83e480f7048400581930c4a093c1bc86ef03360b44122830f09e2192c03d419b8e06093c019865c8243093c01987a70242591c0fd412186f2093c019800d041e1bec0cd93150aa24b24090889f0d25083e00680dc83f729d412e4183924a1e540c141cb829257f208bc117270907160fd851a82e30a840b88ace81eb04f410a80f483571dec36c829080f701ec14241898cbe48a202cc04111ca071402c85a882730104a2c81ab0271054e196821e821f118c050405780ae09fc91e402d8a1256ea00dc1290786000a009c73d0e92004c04786ce80271b1404387550e7a1d4c0a986f90d5a1d24926961f1b960c340e58c2b071e004c00d829124da043c016859f1fb65c4c40e410f988e5c4c00e881c805b1ab4043827f061a1d2439e8227005a1b14170402d8c06043c356808704fe0c343aa87490e7a) (q (ReplayFast.packedGroup 6 0x591a075c3df010e0f7203bc5fd0bf248ba020c7e510e9005618a916a802301040248015001e019404780110c5e01dc053862d0c52019c03c80eb11a21e7c121808d048a09440d58367059503ae36d862d048502be057941e808b1bec0e14011811e00443d3843506a61b3c1c982348023010403280dd04da18640478049008a0054008800f049a18b43d394a303ca49e413180c306d20a5a06ec37d00c9024e049826081a715cc03240bd88be129a058c79f129208da055c629020500fe01f814280e7369c036406780ca019c6d3800d0e4602c41068795017a034c005807301ba2fcc5df80ab110e219c076836106ce2f3c075869b0e5604c42c58501097e59145f481670fde2fb2076c06500ce369c05880bd01a6046c1a5806700ca369c39180ed079e05fc058820d001a02f4069800b01ba2fcc055888310a6221c43387d1096a01cc34d872b0262162c9db850302da0514221829d081503b6391806500ce369c058820d001a02f4069800b01ba2fcc0558885112a221c40a84b500e603c434d872b02620e84981833b17be2fbc17c80ec81e301940338da7016202f406980eb82360d2a06ec72300ca019c6d380b1017a034c039800b02360dc4aab834b0d35034e032800d147a0dc41e296570c5e049205ec79500ca019c6d3808f001a0384a1994a9111e20c4a408bcf06f61b6ca09857281631c8c03280671b4e00345f88371290220b43e880b1148a5afc07d93eb18165aa45ec40b1801601cc3524067801a01b4069806f016206940338bf08163023c032837d0f4e1c84a5181e30e460f943ff80d3017a064c006806d034a2f641b380b10009034e05e800d00da023c3918a4505560d841248371147a1c841a987a703820f9205ec00d00da04a41e8820100ca1c8c0058073294a1a9408d83e70556163c00184d306c20d9c1b8822908a6220c4428bf3179e2efc40592cd0db6026c33983bf28c201045ef81d702de09b438e83a704620aca05dc0650c5e02de032837d015f025c0068125015e025c03280a706f602340a3809d06c2003405b8bf30f3222da05bc09700ca029c1bd808d028e02741b08730815f025c0068a3d015e0f0c1e2806d010e01e2057c097001a28f404e83612cad0236006808d1471029e0069663157d0276006830a812f01940478a7304ce01cc0438065011e29cc9c281171222098c0ca862d038e0e4204ac6c70b4a05da039c08f270a003404a8ac1157a0274039809704f22ac400e80d32c1e023c9c2826f001a01b4057882480e701cc04a800d1582027405b8ab90da6053403294a515662af4109800b157e023c539823d014e53f425a93fd08561cb455a40a7880601940478a73013a003404a8ac10476034c05381372c1e02f406e40a780ca01cc00694a51566029c55e40b7801a2af403294a5156601cc0478a730476034c2018427119602dc053c06d015e0d8c0a5409d801a02545608065294a0074b1280f9029e029c55e800b157e12d403697131ef9025604a8065011e29cc11e93850806007405d809d0385037620185a6817702ec00e92bc8177025403294a5011e29cc11e93851022100c10a80bb04f209f41f1818509f502ee039808f270a100c032808f0176030e058946504a102ee1b38004816b1bfc05886ed016902be0478a73001a03e4af1800b01ba1cb405f8050812b034c07a82ad012a0194039808f14e608f49c280d30806003400e962300da030c09580af01760a340e140bb86ce00ba057c0d32c464e145398403015e5a1440e85e104a2071438b85ac815f034cb11840302ae50c42d680b120e101ce047806510220034a528bcf00e60dc45574073801a023c032881100162f6ca528bcf0f362abc539811701ae02bc04380730f3e01a4094876f07861b1c3ef882f17b20c945eb40af801a023c032881117ba2abca528bcf0416002c5ed80af0176229206bc26700c902ee417888b0dd22f62057c065011e20440069453001a021c1e28bdc811b2f3c1768bda80f300343294033801a086400594a500660de43d3807b153a2dd403c8b6516e602bc3cc820d12d601b4043925b16ce060404640af80164e8406e40a1803a29d2009c6ad00261b32044c52729a1021630b95d280471d5c06281590eae5cc43ab80c50e961cfc011873f011216ac09f8669010a193c128866f159e0a8425a8170811312040a04085811e1cfc128800480d35c4c09e802e80cf1e5c3ea406383aa056cad6403f86c2024c6b1403586ce3132002d1ab00ce3d1c00e8193000a4654a6684570002010c12790bd001a00fc238847308de46e47d991b70bf21a440758035010a0bbc8dd8197280200ba01fc0bb015e19fc0c282e2800b019c7a3801d2356003400291b9007e0492002c0671e8e09cc002826900b301c42a84005a3561a4421080671e8e00740c98273221e42f49fc800500c6185c2739643226a469c22f849908c205cc02c80692375019e8d5808900ce46ac239847f234e46e431b81e92179019e03380a12371019e03381eb001218bc127800d217a3ecc06b8471235605048d38a4709560dda06bc067001218bc04795df03d6093c85e8fb304e646542ff84430716467c06b95632269028603380090c5e46ac0a080a0807300e49d440ef873256f417687b881db16840d0829a81d304f400140d9839a07540eb806f01de) (ReplayFast.packedGroup 6 0x3d4c014815f077e47d474380571f8900ae00a806521aa013c8fc85f904ce46441348f53009a1fc4957800d0046451c32d87f50f8a1fb493a92730062396407081410182543c036805d08ee47c4a8580ff052a4bf4066817504422af40b0802a80bb47dc394812323f5013e01191470076019400a90d504ce46441348f53009a1fb493a86190c5e088c006804f23ee01741cf91f1090a53ec2ae805f0182197a02fc00d012619142c0962e80bb023c3318292809f008c8a38065002a4354133919104d23d4c02687f50f8a11d424091f11f8a024402e40238076019400a82670c5e013c3009563004602a2027c03b124e120c01d8927090e013c0dd92e723e9013e032801521aa099c04291908077019400a90d504ce46441348f53009a18643178223011e00ec8fa804f016a019404784870146030a027c6010141013603e832f0bf247ec03091f88077023c93c81f303ca451c00a806504d23d4c02691ed009e104ca3b8097055a43540188267232218bc00687ed24e603fc8fa86f923f6017c01480110a0e04040ee8fc500760cd48e1405f801a024c5058ab5022e2af2026c08f009a079493c801500ca08e404b82691ea6099c8c8800d019e00a402f8fc501ce0922067c08f03ca49e404b801500ca09a47a98267232243540068a0b01ce3f1402f8085865a4132026c04d010a47d2026c08f009a49e400a8065047609a413391910c5e088c0fe80cf2862061c1ca8011080e00a405340cfad0a0052026c1ad002b0194127808f001a447486a8115055a50dc16181e503e6036c00a80c50df609ac96d8f53009a00c40ec8611262e47b200ad0d523220cb48268011019e005208ac11502471be48fa4115822a464486a832f23f50456032862f02120df4a0f4109803a16d408440f38892513c97540e5801a04ba06cc115184a0cac08a8c6a815351c405440d18b2e2a9c1b88b92819f04442568299074501ee3cf807a816703743904055801a2ab201bc131151100a67a9815f2099009e005819311fe0b02012c0f307f22a1406880e3004a00a402a8b4902924eb444387d1004e2c0c3cc83f9150a00dca198b2a80ab03441fc8a85013e03cc0128029027a04a402a4037a84200da02ac0e300ca12ec1fc8a8505b2094c297942100aa4eb444388850fa24b340b283ab001a039c7be819d02ea049c1eb8c08805304f41fc802915090096068813d01e60fe4542802500532d340948029005e165c1b38ba718ba508409a402986fa00a45d3402581a20094059852f00522c0a059c02501a214bc014813d16da033c06c402581e60fe454280d1004a0f5c00680671811009607184bb0f3204f41fc8a85004a01bca549433110e2cac42283790f8610a422640258756038c36c87a701660de43e1929f004a0be49d68883103e039414f8707046e1a1c01b40e5801a2f82059c0e307f22a1409580b3189604a41b38be1005e0b7409140b38756038c25d87990db20fe45428129016603946308c5b011e0a9a072c3f9150a04a41d58367028e0392095c4bb0ecd049e625812906ce051c216802f02470df45c640f3801a290203dc2e30e0a168c0589336805301ec01440c580ca18bc07980c5015d03ce032801d00c2070a062c703002d027e0da8211013d02863218264802f0374079862d29460794b7e81930f4e048c06285dd0bca190431e86630cc2161412a801719de1b6425380a1001a1914033810a82471804aef96fd1b4e528c06281e103ca1774320863d0cc61984091847b1002259c53a800d0311048e3d392b703ca1804aef80c50bba190431e825510021b6421b8f5c818b01843d3829680c3180c31780610dce1bcc14340ad89ce02b2030c62f0ea6031403041218d7a1c2c1dc942a82371b5435c402d805a048a08bc6710f325142016c02d144504565268c2705aa2982081c103096e12e457a4103942a12d450940f98e2e1c6c28d40f58b3e04e2071c00d0125011e239804681b30f3400140b7841a170c96782b08127305c55f809317e60dc405b4093812601b4068cda700c9024e0498a4700ca52940684093957e024c2c18c130b1e306c38980f500ca023c33380b10129024e03280d90756038c5f980930e41038e1fd80b681b3038407a8065011e03640a2814702922f6c606809308ca5aa42138559283e012c3d387210ffe550206cc0e1040e01940478093024a01bc2e08887110a222444787d1259a1f2406c81650346038c0de81ef07de2f6c07b8bc881eb019460380f90126034439094a51b4e0eac5238abf2ce601b2068cbf32c5202da049c36106fa024c5f940b787f2024c07c8c07023601b42c18c1301ea02dc04b8115022e133c068965681eb024c1fc811b00da160c609857d011e507c07a815717fa5ae41d588230205046e0438c1b0b02304c08d824b283d046e0438c1b00ca02dc04b8115148e045c19b8bdb157e01bcb6a4117822a303421c938d233610ac5fe4115a71a193207cc58d0b1603e40364093ac92024cb15410387f203445f280870766306a07cc0871835024eb248087058d01fe13080932ca1001e1578007065e01fa067c0cf03e902e605c876b0395029e07a80a680d703d4035407d806208ba010c0210319010e021807c81eb025c3554081849e0202078c3e52972197a03fc31906623f92003c07f000e0c5c15740ed8066)))) (q (q (ReplayFast.packedGroup 6 0x7940f9846502090046006801100e2026404b86f9008602ec37f840925a23ea4aba80b1007d010e031804300ce02ba04bc0710035002e1eb800a80e7003403940938006032a048c00b07b601b2046c003127d02165638367183d01ee38180798df253b41ac800d008d01c6043802702790026038800880eb01c4071406380e2024a027c07101390136038808c808f01c4063404580e201d2021c071017d00ee038820e806f01c4564403580e200da019c071188900c60388c48805301c406e807a804f005c04a8064804701c4070401b80e201e403380a6802b0084032862f002a01bc07182ed00ca028404780bd011a051c071800d010e0214005879f02520d9c07581630e2a1f3406088170db20d245f680df03a22fa200ac015010e2ce403882ed16b9005600583ab096e510c00d800b0756019400b84b700de021c04280030f3e04a40118613296a1f3c3e88799259a221c49a85c10afa1d6400a81791919008e00b800b0756000c065857d0b82221c44287d1259a018c0b2402180ca18bc053401b810e0034036400b80ca000c00b819480071b1c001801700160a8c055806480171b9c04781b280071b04362802300161d5400d86c7010e04f400183bb010e1b1c05182e52e25002e3aa80b30052009c043809f003604c436086c5004205a40ae807f0cde1d542be86c70d7612241e183b718ea00c42e0888711061f44435886710a621cc08e8501097e002c6198c25183a30a407995b708a210a445c8db7185e02e4616400b897e17044418853027a032416c800b012231dc24a93dd085211446db88b9190d00c601086c50d8205740b486a48053009c36086c5004205a40ae807f0cde15f400d80870d7600a4244809f02620f0c019804718ea033c027804d0f3217044b580cd110e220c02295e110ce214c2148501092612fc22888b91b6e00d401840298eaa02ca013c087004e00ec1e68072804f1b04362802102d20574043802715320b64547402787861b04362802102d21d5401380b315b9009e1e686c10d8a00840ae968e80431d5439d82712e621b1439d879f046e025c36787550d82021c145811904f6034a00dc01b0f3e009c36380250d9e008400d802704e2010a013c6c7004a1b04362815d02d21a6a011c169004d006e38a86c7004a021c00d80c50a1d006e36380870e7a03a43638025010e006c40f88290e2a1cf401180291066034431780da80371cf43638025010e035c00d402580e2009206bc7130e2a1cf438386c7010e04f401480c50006028c06b81c9062e1bec8c384bb02f2038a014c13d0051035e56881291661006e63f8b4d027a006c57440c5875a0f0c59840bd86f603da041c5d5010502c62be80f0807b1bcc01e40838bba035a01ac4c10069005e0418071125a190c08980172db6180431880c5001a028406c80c726ce0964134800925ee029a041c06501ce023c0584009841e00242108f5c80a71b64041404384b60012015c02b2359000600081cf0086014c09d405f80be01fc05e40afad1e01ca014d5bd0a1e000a005c00b0051027e005809e80f7002c057402580160092016c02d00f5039e016816a81cb00b407c40e18016040a04ec00b0139034e00580d2816300b4058408d8016023204ac02d012902ae01680aa80f3002c03c40db801603ba06cc00b057d00f6016803c81af00b408740cf8016076a065c02d02ed031e0058124818700b438e40c180160ed205fc00b0c8902d601685768153002c4b240a58016041a051c00b07310286005941e813700b428d4097805a1b5a048c00b14950216005960a810700b48aa407f805a069a03ec00b149101de0058a4480e7002c5054061801628ea02fc02d0be101760058a1a80af002c51b404f8016293a026c00b14c5011e0058a6c808b002c52c403b8016281a01bc00b14ad00d60058a668067002c5354031801629a2016c00b032500ae876832d20cd00a60168a5301b204cc10d4021859200d4542401f861a0b4c1e4400b812e002c0a0401d80120d62005c00b001a01940478093003e01ac00e804500421cb407284ab00523d7497b8421001100a6006800b0126007c04780210e5a0394255801d00ca011437c807f06b217cc065402180ca0424006800b0126007c00e86a5096a0194022806b011e5a14a82823f275237a4372802900424bda014c0110135008637c801f00160074352800d012612d4032804506b1007e00e8219148600cc03295df01fa03b43b9891111c602fc06088e707ca008400f4023806e029200ac08f023d00260048015009250040118521018d008ea00810c80130054004940129da48b406b80288013005401180088053001419790ea801300a4a76802b08ae0022015c0290056011c136402b828203d41368029a9da012406286fb03e200348758077130e55d42f9818f1dde0bbc7e84023802a093c22b825d0e06020a00ac01500ca435402791f90bf2008c8a3803b04ce46441348f53009a1fc4957800d0c5e024c32d802b283e58bc01491f70b1e01ca014c03b00ca18bc015941f0046451c00a90d504ce46441348f53009a1fd43e28031001a00a40c7930d1b8206fc7e240298afa0034032862f012600ac01d801504ce58bc86a804f23f217e48c882691ea601343f892af0046451c32d87ed24e601b410393d1110a4b34006806d2d22) (q (ReplayFast.packedGroup 4 0x1aeca45857d2881001e00e80750f260204001837d001e528c0f081e3033e04a41298007010a119417c928112f615f42c48c43254a020c04d400f8fb612ec007401d801a2ef200cc0810a5e000a009c00d179500460068bbe801f12d401a4009801a2f1a003c005002200ba001c00d16c50006014802d00f6003c02280090652001c00193a900024a34615803903e6078c1474001801e0024022800700061adc00f8605001201140078003275224cc3d3800100b208e4035886902a60012007c00327525a143028059008a0354020928d0d5a144c03f920f01ca0b02001c04500f2181402c80450c320024000800f0032023c160803d01ca127c01d92f70c0a016411c8003008a00240358daf0e420d4c0118ae7002614940154019811e181402c800f008a186400482c1007a030c02d80a903f1003e022800d0842003ca3b80a50039003e0008009008a181402c803f05c6186400684a9049a0294007801925ee014c085403f85c6012c05e80d28013181401f800900b100fe014802d800209b403240098802181467e8089009253b4a008267005a0024b4280ad00a2146419b893326ce09e43d383df09f50026a76940104ce0b8c01f804929da000408880b5001100fea00860504ce53b42d18cfd0002046c04d80090c32117c02f876303da) (ReplayFast.packedGroup 3 0x13c023806d0f3225ac02680bd0001002615680d2800f5084000400584f60002001d2790003000c008800500020f5c009806700a9001600180190021000e001800d05da015a001c3f9006a000c00a8030800700cc01b8797006a50bca54400180aa002403a80810006005c000801d0f3200340098093012215f405b4001801a02040018da7003a01d43c9870b0102000c04f8007164e017425d852f29460eac0f1812104a64eb4443888311121f4440f87c900021564592806f01f605241788317066204b417f94af030618e40eb808b0411000600e8b270242094c040800306fa027c385800506ce2c84232804b0002))) (q (ReplayFast.packedGroup 2 0x254005802507fa2ac2004c0010f4e10241d58075001a00043cc87a7002e25ac49a8bdd011a2f5a002c00d000201d41be8da700062af460c802700d20d9c5ec82d9000d000e014800100ea1c8c6d387a70e42528c1f281e501860b640478003046e001436a809a8003019403a808f00120084006801b010e) (q (ReplayFast.packedGroup 1 0x1e6400b8093001615f405b8060800b0034001807300ce01f2001c06500ea0004006800509760df46d3806d0006005c16c93ad000e221496680091582) (ReplayFast.packedGroup 0 0x65000a01d4000800d1b4e01b4001807300ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38365 : (runProg 6 (evenMask 217) (s38365,get4 s38365 0) p38365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h76 h82 h86 h88 h90 h100 h102 h104 h112 h116 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7057,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z4712 u112 112),Z7757,(R u15 Z759 15)⟩,⟨Z1629,(R Z5397 u86 86),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6426,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3756,(R Z7177 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1071 u86 86),(R Z4894 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1970 102),Z5735,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2847 127),(R Z6584 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z406,(R Z4062 u76 76),Z7296,Z406⟩,⟨Z1273,Z5065,Z1273,Z1273⟩,⟨(R Z2159 u44 44),Z6026,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6742,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4310 u86 86),(R Z7626 u44 44),(R u79 Z648 79)⟩,⟨Z1447,Z5219,Z1447,Z1447⟩,⟨Z2351,(R Z6188 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R Z6901 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7102 u44 44),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4764 u112 112),(R Z7803 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,Z5440,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6466 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R Z7216 u82 82),(R u65 Z238 65)⟩,⟨(R u24 Z1091 24),(R Z4924 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2025 u104 104),Z5827,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6631 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z459,Z4132,Z7358,Z459⟩,⟨(R u26 Z1296 26),Z5089,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2177,Z6080,Z2177,Z2177⟩,⟨Z3175,Z6768,Z3175,Z3175⟩⟩,⟨⟨Z694,Z4366,Z7656,Z694⟩,⟨Z1494,Z5289,Z1494,Z1494⟩,⟨(R u102 Z2383 102),(R Z6210 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3292 127),(R Z6939 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R Z7121 u104 104),(R u65 Z63 65)⟩,⟨Z960,(R Z4792 u86 86),Z960,Z960⟩,⟨(R u36 Z1819 36),Z5498,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2732 113),(R Z6508 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3879,(R Z7236 u82 82),(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),(R (R Z4951 u76 76) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2084,(R Z5863 u112 112),Z2084,Z2084⟩,⟨(R u124 Z2992 124),Z6660,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z510 u90 90),Z4196,(R Z7439 u44 44),(R Z510 u90 90)⟩,⟨Z1356,Z5167,Z1356,Z1356⟩,⟨Z2217,Z6118,Z2217,Z2217⟩,⟨Z3212,Z6819,Z3212,Z3212⟩⟩,⟨⟨Z718,Z4510,Z7687,Z718⟩,⟨(R u26 Z1511 26),(R Z5319 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2476 u44 44),Z6246,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3373,Z6990,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,Z7151,(R u65 Z129 65)⟩,⟨Z984,Z4846,Z984,Z984⟩,⟨(R u102 Z1901 102),Z5637,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2782 102),Z6546,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z353,Z4006,(R Z7263 u82 82),Z353⟩,⟨(R u24 Z1196 24),(R (R Z5032 u76 76) u112 112),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2130,Z5984,Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z6699,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z582,(R Z4264 u86 86),Z7577,Z582⟩,⟨Z1394,Z5191,Z1394,Z1394⟩,⟨Z2304,(R Z6150 u44 44),Z2304,Z2304⟩,⟨Z3228,(R (R Z6864 u44 44) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z742 79),Z4652,(R Z7718 u44 44),(R u79 Z742 79)⟩,⟨(R Z1549 u90 90),(R Z5356 u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6331 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7037 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,Z7067,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z4734 u76 76),(R Z7762 u44 44),(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),(R Z5402 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2573 113),Z6436,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R Z7186 u82 82),(R u1 Z195 1)⟩,⟨(R u24 Z1077 24),Z4902,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5742,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2855,Z6599,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z426 1),(R Z4078 u76 76),Z7333,(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),Z5070,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2165,Z6031,Z2165,Z2165⟩,⟨(R u63 Z3127 63),(R Z6748 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4322,(R Z7638 u44 44),(R u79 Z659 79)⟩,⟨Z1470,(R Z5243 u112 112),Z1470,Z1470⟩,⟨Z2358,(R Z6192 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z6907 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7108,(R u65 Z32 65)⟩,⟨(R u26 Z875 26),Z4771,(R (R Z7823 u44 44) u104 104),(R u26 Z875 26)⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨(R u124 (R u116 Z2682 116) 124),(R Z6474 u44 44),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩⟩,⟨⟨Z249,Z3831,(R Z7221 u82 82),Z249⟩,⟨Z1095,(R (R Z4933 u76 76) u112 112),Z1095,Z1095⟩,⟨(R u36 Z2035 36),(R Z5834 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2943 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z471 26),Z4148,(R Z7391 u44 44),(R u26 Z471 26)⟩,⟨(R u26 Z1300 26),Z5099,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2181,Z6088,Z2181,Z2181⟩,⟨Z3194,(R Z6774 u44 44),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4428,Z7666,Z702⟩,⟨Z1499,Z5295,Z1499,Z1499⟩,⟨Z2393,(R (R Z6215 u44 44) u82 82),Z2393,Z2393⟩,⟨(R u127 Z3299 127),Z6969,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,Z7126,(R u65 Z70 65)⟩,⟨Z966,(R Z4798 u86 86),Z966,Z966⟩,⟨(R (R u36 Z1840 36) u44 44),Z5507,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2743 113),Z6518,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3976 u76 76),(R Z7240 u82 82),(R u15 Z308 15)⟩,⟨(R u24 Z1184 24),(R Z4963 u76 76),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2107,Z5883,Z2107,Z2107⟩,⟨(R u124 Z3005 124),Z6671,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4224,(R Z7448 u44 44),(R u15 Z519 15)⟩,⟨Z1366,Z5172,Z1366,Z1366⟩,⟨Z2224,Z6124,Z2224,Z2224⟩,⟨Z3216,Z6828,Z3216,Z3216⟩⟩,⟨⟨Z722,Z4534,Z7695,Z722⟩,⟨Z1515,(R Z5324 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2509 49),Z6280,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,Z6999,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3716,(R Z7157 u104 104),(R u36 Z150 36)⟩,⟨(R u116 Z1006 116),Z4854,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1911,Z5656,Z1911,Z1911⟩,⟨(R u102 Z2793 102),(R Z6552 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z366,Z4024,(R (R Z7272 u82 82) u104 104),Z366⟩,⟨(R u24 Z1200 24),(R (R Z5038 u76 76) u112 112),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2135,Z6000,Z2135,Z2135⟩,⟨(R u124 Z3100 124),(R Z6714 u82 82),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4270 u86 86),Z7587,(R Z589 u44 44)⟩,⟨Z1399,(R Z5197 u86 86),Z1399,Z1399⟩,⟨Z2327,Z6156,Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R Z6874 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4664,Z7729,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5365 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z6347,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7042 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7080,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z4744 u76 76),(R (R Z7777 u44 44) u104 104),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5408 u86 86) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R Z7193 u82 82),(R u1 Z213 1)⟩,⟨Z1082,(R Z4910 u76 76),Z1082,Z1082⟩,⟨Z1978,(R Z5747 u112 112),Z1978,Z1978⟩,⟨(R u24 Z2875 24),Z6608,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4100 u76 76),Z7342,(R u65 Z440 65)⟩,⟨Z1287,(R Z5077 u86 86),Z1287,Z1287⟩,⟨Z2169,(R Z6036 u82 82),Z2169,Z2169⟩,⟨(R u127 Z3152 127),(R Z6753 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,Z4340,(R Z7645 u104 104),Z676⟩,⟨Z1479,Z5260,Z1479,Z1479⟩,⟨Z2367,(R Z6198 u82 82),Z2367,Z2367⟩,⟨Z3264,(R Z6915 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z7112,(R u1 Z38 1)⟩,⟨Z917,(R Z4780 u112 112),(R Z7836 u44 44),Z917⟩,⟨Z1791,(R Z5460 u112 112),Z1791,Z1791⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6488,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3854,(R Z7227 u82 82),(R Z271 u38 38)⟩,⟨Z1142,(R (R Z4940 u76 76) u86 86),Z1142,Z1142⟩,⟨Z2039,Z5846,Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z6648 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4176 u112 112),Z7424,(R u26 Z475 26)⟩,⟨(R u26 Z1304 26),Z5131,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2185,Z6100,Z2185,Z2185⟩,⟨Z3198,(R Z6786 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z708,(R Z4456 u112 112),(R Z7672 u104 104),Z708⟩,⟨Z1503,(R Z5303 u112 112),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3322,(R Z6975 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R Z7132 u44 44),(R u1 Z104 1)⟩,⟨(R u24 Z971 24),Z4805,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1871,(R Z5604 u112 112),Z1871,Z1871⟩,⟨Z2762,Z6534,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z331 79),Z3984,(R Z7246 u82 82),(R u79 Z331 79)⟩,⟨(R u24 Z1188 24),(R Z4995 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2112,Z5939,Z2112,Z2112⟩,⟨(R u63 Z3036 63),(R Z6682 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4238 u112 112),(R Z7481 u44 44),(R u79 Z551 79)⟩,⟨Z1376,Z5177,Z1376,Z1376⟩,⟨Z2237,Z6135,Z2237,Z2237⟩,⟨Z3220,Z6837,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z728 15),Z4542,Z7703,(R u15 Z728 15)⟩,⟨(R u26 Z1519 26),(R Z5344 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2524 49),Z6300,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7017 u44 44) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3724,(R Z7163 u44 44),(R u36 Z160 36)⟩,⟨Z1025,Z4878,Z1025,Z1025⟩,⟨(R u102 Z1956 102),(R Z5689 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),Z6563,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,(R Z4036 u112 112),(R (R Z7277 u82 82) u104 104),Z380⟩,⟨(R u24 Z1204 24),(R (R Z5047 u76 76) u112 112),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2143,Z6008,Z2143,Z2143⟩,⟨(R u124 Z3107 124),Z6729,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4284 u86 86),(R Z7600 u44 44),(R u15 Z619 15)⟩,⟨(R u26 Z1406 26),(R Z5203 u86 86),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2340,Z6168,Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R Z6884 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4680 u112 112),(R Z7741 u104 104),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5369 u86 86) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z6408,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R (R Z7046 u82 82) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7097,(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z4752 u86 86),Z7786,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5414 u86 86) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6455,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R Z7198 u82 82),(R u65 Z227 65)⟩,⟨(R u24 Z1087 24),(R Z4918 u76 76),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2015,(R Z5819 u112 112),Z2015,Z2015⟩,⟨(R u116 Z2896 116),Z6616,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z449 65),Z4124,Z7349,(R u65 Z449 65)⟩,⟨(R u26 Z1292 26),(R Z5083 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2173,Z6072,Z2173,Z2173⟩,⟨(R u127 Z3163 127),(R Z6762 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,(R Z4354 u112 112),Z7651,Z690⟩,⟨Z1483,(R Z5264 u112 112),Z1483,Z1483⟩,⟨(R u102 Z2379 102),(R Z6203 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3272 63),Z6934,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7117,(R u1 Z43 1)⟩,⟨Z948,(R Z4786 u86 86),(R Z7848 u44 44),Z948⟩,⟨(R Z1813 u100 100),Z5487,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2707 49),Z6494,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3873,(R (R Z7231 u82 82) u104 104),(R u102 Z277 102)⟩,⟨Z1171,(R (R Z4946 u76 76) u86 86),Z1171,Z1171⟩,⟨(R u36 Z2049 36),(R Z5853 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2961,(R Z6655 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4190 u86 86),Z7433,(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1308 26),(R Z5144 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨Z3208,(R Z6811 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z714,Z4470,(R Z7680 u44 44),Z714⟩,⟨(R u26 Z1507 26),Z5311,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,Z6982,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7140 u44 44),(R u65 Z118 65)⟩,⟨(R u24 Z976 24),Z4827,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1896 u38 38),Z5632,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6541 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3992,(R Z7255 u82 82),(R u79 Z341 79)⟩,⟨(R u24 Z1192 24),(R Z5007 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2119,(R Z5962 u82 82),Z2119,Z2119⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6687 u44 44),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4252,(R Z7571 u104 104),(R Z562 u76 76)⟩,⟨Z1389,Z5184,Z1389,Z1389⟩,⟨(R u124 Z2271 124),(R Z6144 u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3224,Z6844,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z734 15),(R Z4634 u112 112),(R (R Z7713 u44 44) u104 104),(R u15 Z734 15)⟩,⟨Z1536,(R (R Z5348 u86 86) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2528 113),Z6310,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R Z7027 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z179,Z3739,Z7169,Z179⟩,⟨Z1063,(R Z4885 u112 112),Z1063,Z1063⟩,⟨(R u102 Z1960 102),Z5731,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),Z6579,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4052 u76 76),(R (R Z7285 u44 44) u82 82),(R (R Z402 u88 88) u104 104)⟩,⟨Z1235,(R Z5057 u86 86),Z1235,Z1235⟩,⟨Z2153,Z6015,Z2153,Z2153⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6735,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4298 u86 86) u112 112),(R Z7616 u104 104),(R u15 Z634 15)⟩,⟨(R u124 Z1427 124),Z5211,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2345,(R Z6176 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z6894 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4696 u112 112),(R Z7752 u104 104),(R u79 Z754 79)⟩,⟨Z1606,(R Z5392 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z6416,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z7051 u82 82),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7060,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4718 u112 112),Z7758,(R u15 Z760 15)⟩,⟨Z1644,(R Z5398 u86 86),Z1644,Z1644⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6430 u44 44),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3758,(R (R Z7181 u82 82) u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),Z4897,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5737,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2849 127),Z6588,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4064 u76 76),Z7320,(R u1 Z411 1)⟩,⟨Z1274,Z5066,Z1274,Z1274⟩,⟨(R Z2162 u44 44),Z6027,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z6743 u44 44),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4312 u86 86),Z7629,(R u79 Z656 79)⟩,⟨Z1452,Z5221,Z1452,Z1452⟩,⟨Z2352,(R Z6189 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z6902 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,Z7105,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4765,(R Z7811 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1737 u38 38),Z5442,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6468 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7217 u82 82),(R u65 Z239 65)⟩,⟨(R u24 Z1092 24),(R Z4926 u76 76),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2027 u104 104),(R Z5828 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6632 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u26 Z462 26),Z4140,(R (R Z7378 u44 44) u104 104),(R u26 Z462 26)⟩,⟨(R u26 Z1297 26),Z5091,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2178,(R Z6082 u44 44),Z2178,Z2178⟩,⟨Z3177,Z6769,Z3177,Z3177⟩⟩,⟨⟨Z695,Z4368,Z7658,Z695⟩,⟨Z1495,Z5291,Z1495,Z1495⟩,⟨Z2384,(R Z6211 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3294 127),(R Z6941 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,Z7122,(R u65 Z65 65)⟩,⟨Z961,(R Z4793 u86 86),Z961,Z961⟩,⟨(R u36 Z1822 36),(R Z5499 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2733 113),Z6512,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3880,(R Z7237 u82 82),(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),(R Z4955 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2096,(R Z5865 u112 112),Z2096,Z2096⟩,⟨(R u124 Z2994 124),Z6667,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4204,Z7440,(R (R Z511 u76 76) u90 90)⟩,⟨Z1362,(R Z5168 u112 112),Z1362,Z1362⟩,⟨Z2218,Z6120,Z2218,Z2218⟩,⟨Z3213,Z6820,Z3213,Z3213⟩⟩,⟨⟨Z719,Z4524,(R Z7690 u104 104),Z719⟩,⟨(R u26 Z1512 26),(R Z5320 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2477 u44 44),Z6248,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3375,Z6991,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z7152 u104 104),(R u65 Z130 65)⟩,⟨(R u24 Z987 24),Z4851,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1905 102),(R Z5639 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),Z6547,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u24 Z356 24),Z4008,(R Z7264 u82 82),(R u24 Z356 24)⟩,⟨(R u24 Z1197 24),(R Z5033 u76 76),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2131,Z5991,Z2131,Z2131⟩,⟨(R u127 Z3062 127),Z6700,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,(R Z4266 u86 86),(R Z7581 u104 104),Z586⟩,⟨(R u26 Z1395 26),(R Z5193 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2318,(R Z6151 u44 44),Z2318,Z2318⟩,⟨Z3229,(R Z6868 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z743 79),Z4656,(R Z7723 u44 44),(R u79 Z743 79)⟩,⟨(R Z1550 u86 86),(R (R Z5359 u86 86) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2533 113),(R Z6332 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7038 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z7069,(R u1 Z15 1)⟩,⟨(R u15 Z764 15),(R (R Z4735 u76 76) u86 86),Z7764,(R u15 Z764 15)⟩,⟨Z1655,(R (R Z5404 u86 86) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2575 113),Z6444,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R Z7190 u82 82),(R u1 Z200 1)⟩,⟨(R u24 Z1078 24),(R Z4904 u76 76),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1975 102),(R Z5743 u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2859,Z6600,Z2859,Z2859⟩⟩,⟨⟨Z429,(R Z4080 u76 76),Z7334,Z429⟩,⟨(R Z1283 u90 90),(R Z5073 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2166,Z6032,Z2166,Z2166⟩,⟨(R u63 Z3128 63),(R Z6749 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4326,Z7641,(R u79 Z660 79)⟩,⟨Z1471,Z5244,Z1471,Z1471⟩,⟨Z2360,(R Z6194 u82 82),Z2360,Z2360⟩,⟨(R u127 Z3261 127),(R Z6908 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7109,(R u65 Z34 65)⟩,⟨(R u26 Z881 26),Z4773,(R (R Z7825 u44 44) u104 104),(R u26 Z881 26)⟩,⟨(R u36 Z1770 36),Z5457,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z6475 u44 44),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩⟩,⟨⟨Z261,Z3842,(R (R Z7222 u44 44) u82 82),Z261⟩,⟨Z1096,(R Z4934 u76 76),Z1096,Z1096⟩,⟨(R u36 Z2036 36),(R Z5839 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),(R Z6639 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z472,Z4160,Z7411,Z472⟩,⟨(R u26 Z1301 26),Z5120,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2182,Z6096,Z2182,Z2182⟩,⟨Z3195,Z6778,Z3195,Z3195⟩⟩,⟨⟨Z703,Z4444,(R (R Z7668 u44 44) u104 104),Z703⟩,⟨Z1500,Z5297,Z1500,Z1500⟩,⟨(R u102 Z2394 102),(R (R Z6216 u44 44) u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3317,Z6970,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7127,Z88⟩,⟨Z967,Z4800,Z967,Z967⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z5591,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u113 Z2744 113),Z6526,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3978,(R (R Z7241 u82 82) u104 104),(R u15 Z309 15)⟩,⟨(R u24 Z1185 24),(R Z4980 u76 76),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2108,Z5915,Z2108,Z2108⟩,⟨Z3008,Z6672,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z525 15),Z4228,(R Z7454 u104 104),(R u15 Z525 15)⟩,⟨Z1369,Z5173,Z1369,Z1369⟩,⟨Z2229,Z6130,Z2229,Z2229⟩,⟨Z3217,(R Z6832 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z723,Z4536,(R Z7698 u104 104),Z723⟩,⟨Z1516,(R Z5326 u86 86),Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6290,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3405,(R Z7004 u44 44),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3719,(R Z7158 u44 44),(R u36 Z156 36)⟩,⟨(R u116 Z1016 116),(R Z4855 u112 112),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1913,Z5660,Z1913,Z1913⟩,⟨(R u102 Z2796 102),Z6555,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u24 Z369 24),Z4028,(R (R (R Z7273 u44 44) u82 82) u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1201 24),(R Z5039 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2136,(R Z6003 u104 104),Z2136,Z2136⟩,⟨(R u124 Z3101 124),Z6716,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4271 u86 86),(R Z7590 u104 104),(R Z590 u44 44)⟩,⟨Z1400,(R Z5200 u86 86),Z1400,Z1400⟩,⟨Z2328,Z6164,Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R Z6876 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4672,Z7732,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5366 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6348,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R Z7043 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7081,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R (R Z4747 u76 76) u112 112),(R Z7781 u104 104),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5409 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6450,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R (R Z7195 u82 82) u104 104),(R u65 Z221 65)⟩,⟨Z1083,(R Z4914 u76 76),Z1083,Z1083⟩,⟨Z2001,(R Z5749 u112 112),Z2001,Z2001⟩,⟨(R u24 Z2879 24),(R Z6610 u44 44),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4108 u76 76) u112 112),Z7343,(R u65 Z441 65)⟩,⟨(R u26 Z1289 26),(R Z5080 u86 86),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2170,Z6044,Z2170,Z2170⟩,⟨(R u127 Z3153 127),(R Z6755 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z680,Z4348,Z7646,Z680⟩,⟨Z1480,Z5261,Z1480,Z1480⟩,⟨(R Z2369 u38 38),(R Z6199 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3266 63),(R Z6916 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7113 u44 44),(R u1 Z40 1)⟩,⟨Z922,Z4781,Z7838,Z922⟩,⟨Z1808,Z5461,Z1808,Z1808⟩,⟨Z2700,Z6490,Z2700,Z2700⟩⟩,⟨⟨(R Z272 u38 38),Z3861,(R Z7228 u82 82),(R Z272 u38 38)⟩,⟨Z1155,(R (R Z4941 u76 76) u86 86),Z1155,Z1155⟩,⟨Z2040,(R Z5847 u112 112),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6650 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4178,(R Z7427 u104 104),(R u26 Z478 26)⟩,⟨(R u26 Z1305 26),Z5135,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2186,(R Z6102 u82 82),Z2186,Z2186⟩,⟨Z3199,(R Z6788 u44 44),Z3199,Z3199⟩⟩,⟨⟨Z709,Z4458,(R Z7673 u44 44),Z709⟩,⟨Z1504,Z5304,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6227 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z6977 u44 44),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7133,(R u65 Z115 65)⟩,⟨Z972,Z4806,Z972,Z972⟩,⟨(R Z1892 u38 38),Z5605,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2768,Z6535,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),(R Z3986 u86 86),(R Z7247 u82 82),(R u79 Z334 79)⟩,⟨(R u24 Z1189 24),(R Z5004 u76 76),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2113,Z5951,Z2113,Z2113⟩,⟨(R u63 Z3037 63),(R Z6683 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4240 u112 112),(R Z7482 u44 44),(R u79 Z555 79)⟩,⟨Z1381,(R Z5179 u112 112),Z1381,Z1381⟩,⟨Z2238,Z6136,Z2238,Z2238⟩,⟨Z3221,(R Z6841 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z730 15),Z4544,(R Z7707 u44 44),(R u15 Z730 15)⟩,⟨Z1520,(R Z5345 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2525 113),Z6302,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3436,(R Z7018 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3733,(R Z7165 u44 44),(R u36 Z161 36)⟩,⟨Z1045,(R Z4879 u112 112),Z1045,Z1045⟩,⟨(R u102 Z1957 102),Z5725,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),Z6566,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z390,Z4038,(R (R Z7278 u44 44) u82 82),Z390⟩,⟨(R u24 Z1205 24),(R Z5050 u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2144,(R Z6010 u44 44),Z2144,Z2144⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6731 u82 82),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4288 u86 86),Z7604,(R u15 Z620 15)⟩,⟨(R u26 Z1408 26),(R (R Z5204 u86 86) u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2342,(R Z6170 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3249 127),Z6886,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4684,(R Z7743 u44 44),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5370 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6410,Z2541,Z2541⟩,⟨Z3493,(R Z7047 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7098,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4753,(R Z7787 u44 44),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5416 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6456,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R Z7200 u82 82),(R u65 Z232 65)⟩,⟨(R u24 Z1088 24),(R Z4920 u76 76),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2016,Z5822,Z2016,Z2016⟩,⟨(R (R Z2909 u88 88) u104 104),Z6624,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4126 u86 86),Z7351,(R u65 Z450 65)⟩,⟨(R u26 Z1293 26),(R (R Z5084 u86 86) u112 112),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2174,(R Z6075 u104 104),Z2174,Z2174⟩,⟨(R u127 Z3164 127),(R Z6763 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,(R Z4356 u112 112),(R Z7653 u104 104),Z691⟩,⟨Z1490,Z5265,Z1490,Z1490⟩,⟨Z2380,(R Z6204 u82 82),Z2380,Z2380⟩,⟨(R u63 Z3273 63),Z6935,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7118,(R u1 Z44 1)⟩,⟨Z949,(R Z4787 u86 86),Z949,Z949⟩,⟨(R Z1814 u100 100),Z5489,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),Z6495,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R Z7232 u82 82),(R u102 Z282 102)⟩,⟨Z1174,(R (R Z4947 u76 76) u86 86),Z1174,Z1174⟩,⟨Z2050,Z5856,Z2050,Z2050⟩,⟨Z2965,(R Z6656 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),(R Z4191 u86 86),Z7434,(R Z507 u76 76)⟩,⟨(R u26 Z1311 26),Z5145,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2211 u44 44),Z6108,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3209,(R Z6813 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z715,Z4472,(R Z7681 u44 44),Z715⟩,⟨Z1508,(R Z5314 u86 86),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,Z7141,(R u65 Z126 65)⟩,⟨Z978,Z4835,Z978,Z978⟩,⟨Z1897,Z5633,Z1897,Z1897⟩,⟨(R Z2778 u38 38),(R Z6542 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z4000,(R Z7256 u82 82),(R u79 Z343 79)⟩,⟨(R u24 Z1193 24),(R (R Z5008 u76 76) u112 112),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2121,(R Z5963 u82 82),Z2121,Z2121⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6688 u44 44),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z568,(R Z4254 u86 86),(R Z7573 u44 44),Z568⟩,⟨Z1390,Z5186,Z1390,Z1390⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6146,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3225,(R Z6849 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z735 15),(R Z4636 u112 112),(R Z7714 u104 104),(R u15 Z735 15)⟩,⟨Z1542,(R Z5349 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2529 113),Z6320,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R Z7029 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3742,Z7172,(R Z188 u76 76)⟩,⟨Z1064,Z4886,Z1064,Z1064⟩,⟨(R u102 Z1967 102),Z5732,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4056 u76 76),(R (R Z7286 u44 44) u82 82),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1236 26),Z5058,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2154,Z6016,Z2154,Z2154⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6736,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4300 u86 86) u112 112),(R Z7617 u104 104),(R u79 Z645 79)⟩,⟨(R u124 Z1429 124),Z5214,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,(R Z6182 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z6896 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4698,(R Z7753 u104 104),(R u79 Z755 79)⟩,⟨(R u24 Z1617 24),(R (R Z5393 u86 86) u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2549 49),Z6420,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7052 u82 82),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R Z7063 u44 44),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R Z4720 u112 112),(R Z7759 u44 44),(R u15 Z761 15)⟩,⟨Z1645,(R (R Z5399 u86 86) u112 112),Z1645,Z1645⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6431 u44 44),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3759,(R Z7182 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R Z4898 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5739 u112 112),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2850 127),Z6595,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4070 u76 76),Z7321,(R u1 Z414 1)⟩,⟨Z1277,Z5067,Z1277,Z1277⟩,⟨Z2163,Z6028,Z2163,Z2163⟩,⟨(R u124 Z3120 124),Z6744,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4318,Z7632,(R u79 Z657 79)⟩,⟨Z1468,Z5236,Z1468,Z1468⟩,⟨Z2354,(R Z6190 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3258 127),(R Z6905 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,Z7106,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4768 u86 86),(R (R Z7818 u44 44) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1756 102),Z5443,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u124 (R u116 Z2678 116) 124),Z6471,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩⟩,⟨⟨Z244,Z3829,(R Z7218 u82 82),Z244⟩,⟨Z1093,(R Z4929 u76 76),Z1093,Z1093⟩,⟨(R Z2028 u104 104),Z5831,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z6634 u44 44) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,Z4142,(R Z7381 u104 104),Z463⟩,⟨(R u26 Z1298 26),Z5096,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2179,(R Z6083 u44 44),Z2179,Z2179⟩,⟨Z3182,Z6770,Z3182,Z3182⟩⟩,⟨⟨Z696,Z4424,Z7659,Z696⟩,⟨Z1496,Z5293,Z1496,Z1496⟩,⟨(R u102 Z2391 102),(R Z6212 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6944,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R Z7123 u44 44),(R u65 Z66 65)⟩,⟨Z964,(R (R Z4795 u86 86) u112 112),Z964,Z964⟩,⟨(R u36 Z1825 36),(R Z5503 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2738 113),(R Z6514 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R Z7238 u82 82),(R Z294 u86 86)⟩,⟨Z1181,(R Z4959 u76 76),Z1181,Z1181⟩,⟨Z2099,Z5867,Z2099,Z2099⟩,⟨(R u124 Z3002 124),Z6668,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z512,Z4210,Z7442,Z512⟩,⟨Z1363,Z5169,Z1363,Z1363⟩,⟨Z2219,Z6122,Z2219,Z2219⟩,⟨Z3214,(R Z6822 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z720,Z4528,(R Z7692 u44 44),Z720⟩,⟨(R u26 Z1513 26),(R Z5321 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2478,Z6255,Z2478,Z2478⟩,⟨Z3378,(R Z6994 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R (R Z7153 u44 44) u104 104),Z139⟩,⟨Z1004,Z4852,Z1004,Z1004⟩,⟨(R u102 Z1906 102),(R Z5643 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2790,Z6548,Z2790,Z2790⟩⟩,⟨⟨(R u24 Z359 24),Z4018,(R (R Z7265 u82 82) u104 104),(R u24 Z359 24)⟩,⟨(R u24 Z1198 24),(R Z5035 u76 76),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2133,Z5995,Z2133,Z2133⟩,⟨(R u127 Z3063 127),Z6711,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4268 u86 86),(R Z7583 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1396 26),(R Z5195 u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2319,(R Z6152 u44 44),Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R Z6869 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4658 u112 112),(R Z7725 u44 44),(R u79 Z744 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5360 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),Z6336,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7040 u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7071,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z4736 u76 76),Z7765,(R u15 Z765 15)⟩,⟨(R Z1656 u88 88),(R Z5405 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,Z6446,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z201 1),Z3763,(R Z7191 u82 82),(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),(R (R Z4905 u76 76) u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5744,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u24 Z2863 24),(R Z6603 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4092 u76 76),(R Z7336 u104 104),(R u65 Z434 65)⟩,⟨(R Z1285 u90 90),(R Z5075 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2167,(R Z6034 u82 82),Z2167,Z2167⟩,⟨(R u63 Z3140 63),(R Z6751 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,Z4328,Z7642,Z669⟩,⟨Z1473,Z5251,Z1473,Z1473⟩,⟨Z2361,(R Z6195 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3262 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7110,Z35⟩,⟨(R u26 Z882 26),Z4776,(R (R Z7826 u44 44) u104 104),(R u26 Z882 26)⟩,⟨(R u36 Z1772 36),Z5458,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u124 (R u116 Z2688 116) 124),(R Z6476 u44 44),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩⟩,⟨⟨(R Z269 u38 38),Z3847,(R Z7223 u82 82),(R Z269 u38 38)⟩,⟨Z1129,(R (R Z4937 u76 76) u86 86),Z1129,Z1129⟩,⟨(R u36 Z2037 36),(R Z5843 u112 112),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2947 113),(R Z6640 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z473 26),Z4164,Z7412,(R u26 Z473 26)⟩,⟨(R u26 Z1302 26),(R Z5123 u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2183,Z6098,Z2183,Z2183⟩,⟨Z3196,Z6781,Z3196,Z3196⟩⟩,⟨⟨Z704,Z4448,(R Z7669 u104 104),Z704⟩,⟨(R u26 Z1501 26),(R Z5299 u112 112),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2397 u112 112),(R Z6218 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3318,Z6971,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R Z7130 u104 104),(R u1 Z91 1)⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z5601,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u113 Z2745 113),Z6530,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R (R Z7243 u44 44) u82 82),(R u15 Z320 15)⟩,⟨(R u24 Z1186 24),(R (R Z4987 u76 76) u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2109,Z5931,Z2109,Z2109⟩,⟨(R Z3016 u90 90),(R Z6675 u44 44),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),Z4232,(R (R Z7469 u44 44) u104 104),(R u15 Z531 15)⟩,⟨Z1371,(R Z5174 u112 112),Z1371,Z1371⟩,⟨Z2230,Z6131,Z2230,Z2230⟩,⟨Z3218,(R Z6834 u44 44),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z726 15),(R Z4538 u112 112),(R Z7700 u44 44),(R u15 Z726 15)⟩,⟨(R u26 Z1517 26),(R Z5340 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2514 49),Z6291,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,Z7007,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3721,Z7159,Z158⟩,⟨(R (R Z1017 u82 82) u88 88),Z4856,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1923,Z5662,Z1923,Z1923⟩,⟨(R Z2801 u86 86),Z6556,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u24 Z372 24),Z4032,(R (R Z7274 u82 82) u104 104),(R u24 Z372 24)⟩,⟨(R u24 Z1202 24),(R (R Z5043 u76 76) u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2141,(R Z6004 u104 104),Z2141,Z2141⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6720,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4272 u86 86),(R Z7592 u44 44),(R Z591 u44 44)⟩,⟨Z1402,(R Z5201 u86 86),Z1402,Z1402⟩,⟨Z2329,Z6166,Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z6877 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R Z7734 u104 104),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5367 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),Z6402,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z7044 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7095,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),(R Z4748 u76 76),(R Z7782 u44 44),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5411 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6452,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R Z7196 u82 82),(R u65 Z225 65)⟩,⟨Z1085,(R Z4916 u76 76),Z1085,Z1085⟩,⟨Z2002,Z5751,Z2002,Z2002⟩,⟨(R Z2880 u52 52),(R Z6611 u44 44),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4110 u76 76),Z7344,(R u65 Z446 65)⟩,⟨(R u26 Z1290 26),(R Z5081 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2171,Z6056,Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4350,(R Z7647 u44 44),Z688⟩,⟨Z1481,Z5262,Z1481,Z1481⟩,⟨(R Z2370 u38 38),(R Z6200 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3267 63),Z6921,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7114,(R u1 Z41 1)⟩,⟨Z940,Z4783,Z7839,Z940⟩,⟨Z1809,Z5463,Z1809,Z1809⟩,⟨(R u49 Z2701 49),Z6491,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3866,(R Z7229 u82 82),(R Z273 u38 38)⟩,⟨Z1167,(R (R Z4944 u76 76) u86 86),Z1167,Z1167⟩,⟨(R u36 Z2047 36),(R Z5849 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2956 113),(R Z6651 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z492,Z4180,(R Z7429 u44 44),Z492⟩,⟨(R u26 Z1306 26),Z5137,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2187,(R Z6103 u82 82),Z2187,Z2187⟩,⟨Z3200,Z6791,Z3200,Z3200⟩⟩,⟨⟨Z710,Z4460,Z7677,Z710⟩,⟨(R u26 Z1505 26),(R Z5307 u112 112),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,Z7135,(R u65 Z116 65)⟩,⟨Z973,(R Z4809 u112 112),Z973,Z973⟩,⟨(R Z1893 u38 38),Z5607,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),Z6536,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3988 u86 86),(R (R Z7250 u82 82) u104 104),(R u79 Z335 79)⟩,⟨(R u24 Z1190 24),(R Z5005 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2115,Z5956,Z2115,Z2115⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6684 u44 44),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4242,Z7488,(R u79 Z556 79)⟩,⟨Z1382,Z5182,Z1382,Z1382⟩,⟨Z2240,Z6140,Z2240,Z2240⟩,⟨Z3222,Z6842,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z731 15),Z4550,Z7708,(R u15 Z731 15)⟩,⟨Z1529,(R Z5346 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2526 113),Z6304,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,(R Z7020 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z162,Z3735,(R Z7166 u44 44),Z162⟩,⟨Z1046,Z4880,Z1046,Z1046⟩,⟨(R u102 Z1958 102),(R Z5728 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),Z6567,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4040,(R Z7281 u82 82),(R Z400 u88 88)⟩,⟨(R u24 Z1206 24),(R (R Z5051 u76 76) u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2145,(R Z6011 u44 44),Z2145,Z2145⟩,⟨(R u124 Z3109 124),Z6732,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4292 u86 86),Z7611,(R u15 Z621 15)⟩,⟨Z1411,(R Z5205 u86 86),Z1411,Z1411⟩,⟨Z2343,(R Z6172 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z6889,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4692,(R (R Z7749 u44 44) u104 104),(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5372 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6411,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R (R Z7048 u44 44) u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7100 u104 104),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4757,Z7793,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6460,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R Z7201 u82 82),(R u65 Z233 65)⟩,⟨(R u24 Z1089 24),(R (R Z4921 u76 76) u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2022,(R Z5824 u112 112),Z2022,Z2022⟩,⟨Z2912,Z6627,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),(R Z4128 u86 86),(R Z7355 u104 104),(R u65 Z452 65)⟩,⟨(R u26 Z1294 26),(R Z5085 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2175,(R Z6076 u104 104),Z2175,Z2175⟩,⟨(R u127 Z3165 127),Z6766,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,Z4358,Z7654,Z692⟩,⟨Z1491,Z5267,Z1491,Z1491⟩,⟨Z2381,(R (R Z6207 u82 82) u104 104),Z2381,Z2381⟩,⟨(R u63 Z3274 63),Z6936,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,Z7119,(R u1 Z45 1)⟩,⟨Z950,(R Z4788 u86 86),Z950,Z950⟩,⟨(R Z1815 u100 100),(R Z5490 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2727 113),Z6504,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3875,(R (R Z7233 u44 44) u82 82),Z284⟩,⟨(R Z1176 u88 88),(R (R (R Z4948 u76 76) u86 86) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2054 u38 38),(R Z5857 u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u26 Z2984 26),Z6658,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4192 u86 86),Z7435,(R (R Z508 u76 76) u90 90)⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨(R Z2212 u44 44),Z6110,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3210,Z6817,Z3210,Z3210⟩⟩,⟨⟨Z716,(R Z4500 u112 112),Z7683,Z716⟩,⟨Z1509,(R Z5315 u86 86),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6242,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,Z6984,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,Z7144,(R u65 Z127 65)⟩,⟨(R u24 Z981 24),Z4838,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1899 102),(R Z5634 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2779 u38 38),(R Z6543 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z4002,(R (R Z7258 u82 82) u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1194 24),(R Z5009 u76 76),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2122,Z5972,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6696,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z573,(R Z4256 u86 86),Z7574,Z573⟩,⟨Z1392,(R Z5187 u112 112),Z1392,Z1392⟩,⟨Z2295,Z6147,Z2295,Z2295⟩,⟨Z3226,(R Z6851 u44 44),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z737 15),Z4638,(R Z7716 u104 104),(R u15 Z737 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5351 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2530 113),(R Z6323 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,(R Z7030 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3745,(R Z7175 u82 82),(R (R Z189 u76 76) u100 100)⟩,⟨Z1065,Z4888,Z1065,Z1065⟩,⟨(R u102 Z1968 102),Z5733,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2841 127),(R Z6582 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4058 u76 76) u86 86),(R Z7289 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1241 26),Z5061,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2155,Z6023,Z2155,Z2155⟩,⟨(R u124 Z3113 124),Z6737,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4302 u86 86),Z7622,(R u79 Z646 79)⟩,⟨(R u124 Z1438 124),Z5215,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2348,(R Z6184 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3254 127),Z6899,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4708,(R Z7754 u44 44),(R u79 Z757 79)⟩,⟨(R u24 Z1623 24),(R Z5394 u86 86),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2550 49),(R Z6422 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3501,Z7053,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3524,Z7064,(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R Z4733 u76 76),(R Z7761 u44 44),(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),(R Z5400 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6432 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z194,Z3760,(R (R Z7183 u44 44) u82 82),Z194⟩,⟨Z1075,(R Z4900 u112 112),Z1075,Z1075⟩,⟨(R (R u102 Z1973 102) u104 104),Z5740,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6598,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4072 u76 76),Z7331,(R u1 Z415 1)⟩,⟨Z1280,(R Z5069 u112 112),Z1280,Z1280⟩,⟨Z2164,Z6030,Z2164,Z2164⟩,⟨Z3124,Z6747,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),Z4320,(R Z7636 u104 104),(R u79 Z658 79)⟩,⟨Z1469,Z5239,Z1469,Z1469⟩,⟨Z2355,(R Z6191 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R Z6906 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7107,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4769,(R Z7819 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1762 u100 100),Z5451,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2680 116),Z6472,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z247,Z3830,(R (R Z7220 u82 82) u104 104),Z247⟩,⟨Z1094,(R Z4930 u76 76),Z1094,Z1094⟩,⟨Z2029,(R Z5832 u112 112),Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R (R Z6635 u44 44) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z465 26),Z4146,(R Z7382 u104 104),(R u26 Z465 26)⟩,⟨(R u26 Z1299 26),(R Z5098 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2180,(R Z6084 u44 44),Z2180,Z2180⟩,⟨Z3188,(R Z6772 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z697,Z4426,(R Z7662 u44 44),Z697⟩,⟨Z1497,(R Z5294 u112 112),Z1497,Z1497⟩,⟨(R u102 Z2392 102),(R (R Z6214 u44 44) u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6945,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z7124,(R u65 Z68 65)⟩,⟨Z965,(R Z4796 u86 86),Z965,Z965⟩,⟨(R u36 Z1831 36),(R Z5505 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2739 113),(R Z6516 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3886,(R Z7239 u82 82),Z300⟩,⟨(R u24 Z1183 24),(R (R Z4962 u76 76) u112 112),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2104,(R Z5870 u112 112),Z2104,Z2104⟩,⟨(R u124 Z3003 124),Z6670,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4212,(R Z7446 u104 104),(R u15 Z518 15)⟩,⟨Z1364,Z5171,Z1364,Z1364⟩,⟨Z2223,Z6123,Z2223,Z2223⟩,⟨Z3215,(R Z6824 u44 44),Z3215,Z3215⟩⟩,⟨⟨Z721,Z4532,Z7693,Z721⟩,⟨Z1514,(R (R Z5323 u86 86) u112 112),Z1514,Z1514⟩,⟨(R Z2479 u44 44),(R Z6276 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3380,(R Z6996 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7154 u104 104),Z141⟩,⟨(R u116 Z1005 116),Z4853,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u102 Z1907 102),(R Z5649 u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2791 102),(R Z6551 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u24 Z365 24),Z4020,(R (R Z7267 u44 44) u82 82),(R u24 Z365 24)⟩,⟨(R u24 Z1199 24),(R Z5037 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2134,Z5996,Z2134,Z2134⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6712,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4269 u86 86),Z7584,(R Z588 u44 44)⟩,⟨(R u26 Z1397 26),(R Z5196 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2326,Z6155,Z2326,Z2326⟩,⟨(R u63 Z3234 63),Z6870,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4660 u112 112),(R Z7726 u44 44),(R u79 Z745 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5362 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),Z6344,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z7041 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z7077 u44 44),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z4740 u76 76),Z7768,(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),(R Z5407 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2609 49),Z6447,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3764,(R Z7192 u82 82),(R u1 Z212 1)⟩,⟨(R u24 Z1080 24),(R Z4906 u76 76),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R u24 Z2874 24),(R Z6604 u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4098 u76 76),(R Z7338 u44 44),(R u65 Z437 65)⟩,⟨(R Z1286 u90 90),(R Z5076 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2168,(R Z6035 u82 82),Z2168,Z2168⟩,⟨(R u127 Z3151 127),(R Z6752 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4338,Z7643,Z671⟩,⟨Z1478,Z5255,Z1478,Z1478⟩,⟨Z2364,(R Z6196 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7111 u104 104),(R u1 Z36 1)⟩,⟨Z887,Z4777,(R Z7832 u104 104),Z887⟩,⟨Z1783,Z5459,Z1783,Z1783⟩,⟨(R u124 (R u116 Z2691 116) 124),Z6479,(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩⟩,⟨⟨(R Z270 u38 38),Z3848,(R Z7226 u82 82),(R Z270 u38 38)⟩,⟨(R u24 Z1130 24),(R (R Z4939 u76 76) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2038,Z5844,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z6647 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z474,Z4172,Z7423,Z474⟩,⟨(R u26 Z1303 26),Z5127,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2184,Z6099,Z2184,Z2184⟩,⟨Z3197,Z6782,Z3197,Z3197⟩⟩,⟨⟨Z705,Z4452,(R Z7671 u104 104),Z705⟩,⟨Z1502,Z5302,Z1502,Z1502⟩,⟨Z2401,(R Z6220 u82 82),Z2401,Z2401⟩,⟨Z3321,Z6973,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,Z7131,(R u1 Z92 1)⟩,⟨Z970,Z4802,Z970,Z970⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z5602,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2753,Z6532,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z328 79),Z3982,(R Z7244 u82 82),(R u79 Z328 79)⟩,⟨(R u24 Z1187 24),(R Z4988 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2110,(R Z5935 u44 44),Z2110,Z2110⟩,⟨Z3018,(R Z6676 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4236,(R Z7472 u104 104),(R u79 Z550 79)⟩,⟨Z1375,Z5175,Z1375,Z1375⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨Z3219,Z6835,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),(R Z4540 u112 112),Z7701,(R u15 Z727 15)⟩,⟨(R u26 Z1518 26),(R Z5341 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2518 49),Z6292,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,(R Z7011 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3722,Z7162,(R u36 Z159 36)⟩,⟨Z1023,Z4877,Z1023,Z1023⟩,⟨(R u102 Z1955 102),Z5688,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,Z6562,Z2806,Z2806⟩⟩,⟨⟨Z375,(R Z4034 u112 112),(R (R Z7276 u82 82) u104 104),Z375⟩,⟨(R u24 Z1203 24),(R Z5046 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2142,Z6007,Z2142,Z2142⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z6726 u44 44),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z618,(R Z4282 u86 86),Z7596,Z618⟩,⟨(R u26 Z1405 26),(R Z5202 u86 86),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2338,Z6167,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z6880,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4678 u112 112),(R Z7736 u44 44),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5368 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z6404,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3489,(R Z7045 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7096,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4751,Z7783,(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5412 u86 86) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6454,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R (R Z7197 u44 44) u82 82),(R u65 Z226 65)⟩,⟨Z1086,(R (R Z4917 u76 76) u112 112),Z1086,Z1086⟩,⟨Z2003,Z5818,Z2003,Z2003⟩,⟨(R u116 Z2886 116),(R Z6612 u44 44),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4112 u76 76),(R Z7346 u104 104),(R u65 Z447 65)⟩,⟨(R u26 Z1291 26),(R Z5082 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2172,Z6063,Z2172,Z2172⟩,⟨(R u127 Z3162 127),(R (R Z6759 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4352,Z7648,Z689⟩,⟨Z1482,Z5263,Z1482,Z1482⟩,⟨(R Z2373 u38 38),(R Z6202 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3268 63),Z6930,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7116,(R u1 Z42 1)⟩,⟨Z941,(R Z4784 u86 86),(R Z7845 u44 44),Z941⟩,⟨(R Z1812 u100 100),Z5485,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2706 49),Z6492,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3868,(R Z7230 u82 82),Z275⟩,⟨Z1168,(R (R Z4945 u76 76) u86 86),Z1168,Z1168⟩,⟨(R u36 Z2048 36),Z5851,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2958 113),(R Z6652 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z503,Z4188,Z7432,Z503⟩,⟨(R u26 Z1307 26),Z5141,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2188,(R Z6104 u82 82),Z2188,Z2188⟩,⟨Z3201,Z6806,Z3201,Z3201⟩⟩,⟨⟨Z711,Z4468,(R Z7678 u44 44),Z711⟩,⟨(R u26 Z1506 26),(R Z5309 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,Z6981,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7136,(R u65 Z117 65)⟩,⟨(R u24 Z975 24),Z4810,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1894 u38 38),Z5629,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2776 u38 38),Z6539,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3990,(R (R Z7252 u44 44) u82 82),(R u79 Z340 79)⟩,⟨(R u24 Z1191 24),(R Z5006 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2116,Z5959,Z2116,Z2116⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6686 u44 44),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4244,Z7567,(R u79 Z557 79)⟩,⟨Z1388,(R Z5183 u112 112),Z1388,Z1388⟩,⟨Z2241,(R Z6143 u104 104),Z2241,Z2241⟩,⟨Z3223,(R Z6843 u44 44),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z732 15),Z4552,Z7710,(R u15 Z732 15)⟩,⟨Z1530,(R Z5347 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6306,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3439,(R Z7022 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z173,Z3737,Z7168,Z173⟩,⟨Z1048,Z4884,Z1048,Z1048⟩,⟨(R u102 Z1959 102),Z5729,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2834 127),Z6568,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4048,(R (R Z7283 u44 44) u82 82),(R Z401 u104 104)⟩,⟨(R u24 Z1208 24),(R (R Z5053 u76 76) u112 112),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2146,(R Z6012 u44 44),Z2146,Z2146⟩,⟨(R u124 Z3110 124),Z6733,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4296 u86 86),(R (R Z7613 u44 44) u104 104),(R u15 Z622 15)⟩,⟨Z1425,(R Z5207 u86 86),Z1425,Z1425⟩,⟨Z2344,(R Z6174 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z6890,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4694 u112 112),(R Z7750 u104 104),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5390 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R Z7049 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7101,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4761,(R (R Z7798 u44 44) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5439 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6464,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R Z7215 u82 82),(R u65 Z237 65)⟩,⟨(R u24 Z1090 24),(R Z4922 u76 76),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2024 u104 104),Z5825,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2914 49),Z6628,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z455,Z4130,(R Z7357 u44 44),Z455⟩,⟨(R u26 Z1295 26),(R Z5087 u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2176,Z6079,Z2176,Z2176⟩,⟨(R u127 Z3166 127),Z6767,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,Z4360,(R Z7655 u44 44),Z693⟩,⟨Z1493,(R Z5288 u112 112),Z1493,Z1493⟩,⟨(R u102 Z2382 102),(R (R Z6208 u82 82) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6937,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7120,(R u65 Z62 65)⟩,⟨Z951,(R Z4791 u86 86),Z951,Z951⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z6506 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3878,(R Z7234 u82 82),(R u102 Z286 102)⟩,⟨(R Z1177 u88 88),(R (R Z4949 u76 76) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,(R Z5859 u112 112),Z2083,Z2083⟩,⟨(R Z2986 u60 60),Z6659,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4194,(R Z7437 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1343,Z5165,Z1343,Z1343⟩,⟨(R Z2214 u44 44),Z6112,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,Z6818,Z3211,Z3211⟩⟩,⟨⟨Z717,Z4502,Z7684,Z717⟩,⟨Z1510,(R Z5316 u86 86),Z1510,Z1510⟩,⟨(R Z2475 u44 44),Z6244,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3372,(R Z6985 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R Z7147 u44 44),(R u65 Z128 65)⟩,⟨(R u24 Z982 24),Z4842,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1900 102),Z5635,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2781,(R Z6544 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z346 79),Z4004,(R (R Z7260 u44 44) u82 82),(R u79 Z346 79)⟩,⟨(R u24 Z1195 24),(R Z5011 u76 76),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2125,Z5982,Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6698,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,(R Z4262 u86 86),Z7576,Z579⟩,⟨Z1393,(R Z5189 u112 112),Z1393,Z1393⟩,⟨Z2300,Z6148,Z2300,Z2300⟩,⟨Z3227,(R Z6858 u44 44),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),Z4640,(R Z7717 u104 104),(R u15 Z741 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5352 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6330 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7036,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3746,(R Z7176 u82 82),(R Z190 u100 100)⟩,⟨(R Z1070 u86 86),(R Z4890 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1969 102),(R Z5734 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2846 127),(R Z6583 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4060 u76 76) u86 86),(R Z7292 u82 82),(R (R Z405 u88 88) u104 104)⟩,⟨Z1261,Z5062,Z1261,Z1261⟩,⟨Z2156,Z6024,Z2156,Z2156⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6738,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4304 u86 86),(R Z7625 u44 44),(R u79 Z647 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5218 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2349,(R Z6186 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3255 127),Z6900,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,(R Z4710 u112 112),Z7755,Z758⟩,⟨(R u24 Z1624 24),(R Z5396 u86 86),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2551 49),(R Z6423 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,Z7056,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38365 ok38365)
