import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37318 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506487) (lf 891816085010481188) (lf 90117)) (node (lf 352291) (lf 136352529055822) (lf 352291) (lf 352291)) (node (lf 35738221912093) (lf 9298140890235679752232) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676933) (lf 747672308155727880) (lf 15906676933) (lf 15906676933))) (node (node (lf 11275411590) (lf 3342697) (lf 909820588183650346) (lf 11275411590)) (node (lf 129204361732267) (lf 837764092583575568) (lf 129204361732267) (lf 129204361732267)) (node (lf 7047159817) (lf 981880383795314734) (lf 7047159817) (lf 7047159817)) (node (lf 7449731119) (lf 8560235080896750436360) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 13087146000) (lf 1062970465587003440) (lf 12013723795)) (node (lf 62126769446959) (lf 1134999473395925016) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530437) (lf 891817738707189768) (lf 119311307530437) (lf 119311307530437)) (node (lf 8255135803) (lf 101164465455116) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 7969903270327254335548) (lf 12550627467)) (node (lf 1515577) (lf 9150368772665060474908) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716436) (lf 909834881834975295) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3318163) (lf 8117450179329202356244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3260741) (lf 1044943972181000228) (lf 1204363)) (node (lf 100616656707719) (lf 1135024764781297750) (lf 100616656707719) (lf 100616656707719)) (node (lf 138551150084252) (lf 7822257251347178405932) (lf 138551150084252) (lf 138551150084252)) (node (lf 9076870068535266164902) (lf 891787497708060680) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3424633) (lf 8560172049193664806954) (lf 11476885643)) (node (lf 24741897609229) (lf 95665028186128) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663117) (lf 9298276005921082507318) (lf 1663117) (lf 1663117)) (node (lf 16577880243) (lf 7231790286609372577804) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 117660831105048) (lf 8560199075189475590194) (lf 83418980732527781374738436)) (node (lf 3959840787) (lf 100059853537304) (lf 3959840787) (lf 3959840787)) (node (lf 65426780905495) (lf 882810540257738772) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672121417788) (lf 115458116829196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86322065875085) (lf 954863187500105782) (lf 7969885260326791331908) (lf 86322065875085)) (node (lf 8120639513) (lf 954848888547295260) (lf 8120639513) (lf 8120639513)) (node (lf 2072797) (lf 14094426194) (lf 2072797) (lf 2072797)) (node (lf 3375385) (lf 8560280123490093989908) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 14764703780) (lf 9463472261)) (node (lf 26940786663433) (lf 100059182202896) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 8043735273822407524396) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 7305739390291907379208) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 3408255) (lf 1044936275599491120) (lf 95118293049477)) (node (lf 130304812884139) (lf 138546787123216) (lf 130304812884139) (lf 130304812884139)) (node (lf 12322920488879339913230) (lf 1135023662652096576) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880247) (lf 9395535884) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 107212853329948) (lf 7969876246530466807864) (lf 12282159251)) (node (lf 4094058517) (lf 116555749425176) (lf 4094058517) (lf 4094058517)) (node (lf 1777753) (lf 882810541734133802) (lf 1777753) (lf 1777753)) (node (lf 1056879) (lf 945837291111481364) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939724) (lf 981886984287633466) (lf 111063962566726) (lf 8117414157133615939724)) (node (lf 94905178124558541550665754) (lf 783718698434543656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752254075040) (lf 6936606350433440595976) (lf 140752254075040) (lf 140752254075040)) (node (lf 3490079) (lf 828755793682972708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8707709970787567370278) (lf 13355835527)) (node (lf 128104447402121) (lf 981870486713761808) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912860231) (lf 9297996778346138517550) (lf 6912860231) (lf 6912860231)) (node (lf 68727060930605) (lf 7969876220142187741192) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175837705) (lf 100066497314832) (lf 13153894448) (lf 26939175837705)) (node (lf 96218744414351) (lf 774704900767711256) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 963886876006727764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775325369) (lf 891789696731316236) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107210772) (lf 783720904101576748) (lf 8707836081472738623544) (lf 84628054252200188107210772)) (node (lf 93694038668630720082395158) (lf 9150341751067296202780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 882810542271004722) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 1044916484390125588) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 7516741696) (lf 127556905664586) (lf 1564827)) (node (lf 9224227824150619963546) (lf 963862685005905960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 8707529810309797806088) (lf 1892515) (lf 1892515)) (node (lf 3309867) (lf 129749620228132) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 1062952873400696868) (lf 155659)) (node (lf 1466531) (lf 963886881576763476) (lf 1466531) (lf 1466531)) (node (lf 8389107757) (lf 6862972516317008347180) (lf 8389107757) (lf 8389107757)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535))) (node (node (lf 1812045835) (lf 3342701) (lf 1062942977795948586) (lf 1812045835)) (node (lf 129205167055019) (lf 963864884028997648) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979639883) (lf 100060793143350) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946225) (lf 8707836055084459556872) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161436819) (lf 107212852920344) (lf 15838576688) (lf 14161436819)) (node (lf 62125695672361) (lf 954857684640038936) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237829) (lf 860280996711710732) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980598971) (lf 8560136003903971360780) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 954858789453594670) (lf 8117540273311982485564) (lf 1286173)) (node (lf 8120639543) (lf 837755296893321244) (lf 8120639543) (lf 8120639543)) (node (lf 1567320846287667228) (lf 13154902084) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3178765) (lf 7969885233938512265236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 1044946171204288548) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1117012567442522202) (lf 127005875298439) (lf 127005875298439)) (node (lf 516143) (lf 954857684640202796) (lf 516143) (lf 516143)) (node (lf 8121032745) (lf 990866690986606600) (lf 8121032745) (lf 8121032745))) (node (node (lf 1155085) (lf 3539321) (lf 8707755008982864412714) (lf 1155085)) (node (lf 59926403964941) (lf 954863182198259728) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810629) (lf 1135009369000771642) (lf 1810629) (lf 1810629)) (node (lf 1126035163082014898) (lf 765688905285795852) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 954848892909928580) (lf 136352529055768) (lf 120958225186866) (lf 954848892909928580)) (node (lf 133603213631667) (lf 1135007169977434136) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038389123694614) (lf 105015306240036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067049149) (lf 8707854071681992327180) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88521223348365) (lf 100066497790006) (lf 108864805060676) (lf 88521223348365)) (node (lf 66524279021593) (lf 981870488190664732) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832803997) (lf 1062970471157170268) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 127553281785876) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 6936741474914936373286) (lf 13221601413)) (node (lf 31339370061861) (lf 116553869885456) (lf 31339370061861) (lf 31339370061861)) (node (lf 1614019) (lf 9150548925446248644652) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 8560117987306438590472) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907278172292) (lf 3539327) (lf 891816085010481200) (lf 774704907278172292)) (node (lf 129754989961386) (lf 981901273039798288) (lf 129754989961386) (lf 129754989961386)) (node (lf 102157552558725185994768402) (lf 1135026961187029056) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 91268860657676) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 107764488110136) (lf 14429905047)) (node (lf 3825508373) (lf 1135024762163740696) (lf 3825508373) (lf 3825508373)) (node (lf 8120901719) (lf 105015306240048) (lf 8120901719) (lf 8120901719)) (node (lf 2105595) (lf 1062930883167944724) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 1116999922454822970) (lf 8117540278809540624454) (lf 270359)) (node (lf 103916399648923) (lf 819747495453573160) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 8559919828922833928200) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 972870983906312228) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3178845) (lf 8707745999584586399782) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 783718697226534928) (lf 127554691580040) (lf 127554691580040)) (node (lf 117661100425350) (lf 981880382318706734) (lf 117661100425350) (lf 117661100425350)) (node (lf 13429788193594314358828) (lf 107761266884616) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10035244966473436872716) (lf 4295254032) (lf 990900775847247920) (lf 10035244966473436872716)) (node (lf 855780147877691534) (lf 954848888546885656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076883) (lf 1117009263874408532) (lf 51133264076883) (lf 51133264076883)) (node (lf 136904835801273) (lf 990868890009862156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 94568939257900) (lf 127555697705016) (lf 1269787)) (node (lf 101717107957927) (lf 774704902110019612) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 11945893938) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969217) (lf 7231952420594004721684) (lf 8657969217) (lf 8657969217))) (node (node (lf 855771900466610318) (lf 138546787123235) (lf 120960372670546) (lf 855771900466610318)) (node (lf 35738222026797) (lf 1134999473396121640) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 74770012209160) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 11945787428) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 972885277557686308) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1117009268907638868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100906021037) (lf 9297942734051098345516) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577798375) (lf 7305676339897124077576) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885902347) (lf 3441009) (lf 7231952432688632627242) (lf 2885902347)) (node (lf 8633913990596238000266) (lf 1135001672419213328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094792527882) (lf 1116992771199598646) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 120955406614536) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 46730922074131) (lf 107214597963800) (lf 101167015591986) (lf 46730922074131)) (node (lf 35737416572945) (lf 1135001672419213336) (lf 35737416572945) (lf 35737416572945)) (node (lf 990910679573217476) (lf 882810539720867852) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16846250171) (lf 8560172032700990390284) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 1116988373152940067) (lf 8560280145480326545468) (lf 51129237020685)) (node (lf 31339772715033) (lf 9297996768450533867548) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 1062958376529264710) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 8560199058696801173524) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3490121) (lf 1044950569250865188) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 138549404860528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738222010417) (lf 1116987273641459756) (lf 35738222010417) (lf 35738222010417)) (node (lf 136355080093924) (lf 6789203534629336137736) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 24740957921293) (lf 3391869) (lf 8707908131370195288106) (lf 24740957921293)) (node (lf 33538393350157) (lf 102262098051088) (lf 33538393350157) (lf 33538393350157)) (node (lf 1810573) (lf 9298276008120105762874) (lf 1810573) (lf 1810573)) (node (lf 8121147479) (lf 882782497342259212) (lf 8121147479) (lf 8121147479))) (node (node (lf 116558702747780) (lf 783715955829489692) (lf 7231970454783723536440) (lf 116558702747780)) (node (lf 1089973376620322978) (lf 116553870213144) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415303) (lf 120959097602084) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606910172) (lf 129751768203276) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121508719763613) (lf 1135014320695902262) (lf 118760409858116) (lf 121508719763613)) (node (lf 136351858475176) (lf 6715389554328785485864) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 15570821224) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 846767993437601828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 909818389160394790) (lf 2617319431)) (node (lf 57728185999397) (lf 136347495104528) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 9298276000423524368428) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 7305757404690416893960) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 10938941456) (lf 1062952873400696880) (lf 3154255887)) (node (lf 1433647) (lf 117655261069328) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 981901273039798350) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259417176) (lf 7305676342096147333132) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 31337759285257) (lf 1135014318951071772) (lf 8560181064089500958776) (lf 31337759285257)) (node (lf 1387139474911428628) (lf 6420223628153316507676) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 5973385241) (lf 107764957872176) (lf 5973385241) (lf 5973385241)) (node (lf 2056439) (lf 8117315071340380995604) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 13086867520) (lf 8707854103567829532742) (lf 188431)) (node (lf 138001394393243) (lf 837761894902612008) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 666607514862911496) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 97859890708516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3318163) (lf 111061815083046) (lf 1677860873)) (node (lf 1400875) (lf 954855485616750608) (lf 1400875) (lf 1400875)) (node (lf 7047012421) (lf 954858784151945262) (lf 7047012421) (lf 7047012421)) (node (lf 16980484325) (lf 8117459179931387346952) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 10939383824) (lf 972888576092618800) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 774711497837576216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 1135024762163953750) (lf 51132995624981) (lf 51132995624981)) (node (lf 1121531562716496056) (lf 6936777489418304241676) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3959644179) (lf 963864889196724268) (lf 8560172059089269456956) (lf 3959644179)) (node (lf 135802102669479) (lf 774704905331245084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241050) (lf 891817741928415288) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162371) (lf 8117396136133673811988) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 116559171977294) (lf 120960775323736) (lf 2214797329)) (node (lf 4094124061) (lf 92366493564968) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 891787497707962376) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 909828284765110308) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 13153894436) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 981902379597906006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 138551150198956) (lf 819749697698054188) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040911015) (lf 93467615510536) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3539313) (lf 101166478721066) (lf 10403029131)) (node (lf 33538393350187) (lf 95662746484752) (lf 33538393350187) (lf 33538393350187)) (node (lf 1053962173196812426) (lf 9298113876334496874550) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132188991536) (lf 666609713080860684) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1677893637) (lf 10939383832) (lf 7969876243231931924530) (lf 1677893637)) (node (lf 91882494649641645491191848) (lf 954858784151683096) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 990909030104334484) (lf 105013292859412) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727732019293) (lf 8560181039900245147660) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 127555966140476) (lf 85837127663781805736280084)) (node (lf 4362543129) (lf 981870486714056732) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766813) (lf 1062960575552520266) (lf 139103053766813) (lf 139103053766813)) (node (lf 3457297) (lf 8117540251321749930004) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 1062968266563715108) (lf 4630618117)) (node (lf 31338833174565) (lf 85763786211344) (lf 31338833174565) (lf 31338833174565)) (node (lf 96718788228421268288241696) (lf 94565516820524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136355080077480) (lf 8560090965708674318344) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 9887652997286160605188) (lf 3506557) (lf 11945787440) (lf 9887652997286160605188)) (node (lf 59927477723173) (lf 117653516058640) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906611341) (lf 963886874261880896) (lf 15906611341) (lf 15906611341)) (node (lf 16712130791) (lf 972854491231846412) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 8707709980683172020280) (lf 5838675991)) (node (lf 4094107699) (lf 138546787123224) (lf 4094107699) (lf 4094107699)) (node (lf 972895731106496662) (lf 11140587558) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548160517701820) (lf 828743699055018004) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 121508719730829) (lf 107214866595898) (lf 127556503011396) (lf 121508719730829)) (node (lf 32439015923739) (lf 7895981175048344272936) (lf 32439015923739) (lf 32439015923739)) (node (lf 2105565) (lf 5460866824533992112136) (lf 2105565) (lf 2105565)) (node (lf 3359007) (lf 1044926379994693668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 97867675353126) (lf 10134560903)) (node (lf 57727649128457) (lf 783712100156669968) (lf 57727649128457) (lf 57727649128457)) (node (lf 15369543813) (lf 837765193437495342) (lf 15369543813) (lf 15369543813)) (node (lf 1941613) (lf 8707709954294892953608) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 107212852920336) (lf 972885277557686320) (lf 11745222791)) (node (lf 25841409253391) (lf 136347495825424) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 1117010363385823310) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 801717702841729036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48932092911641) (lf 92369916117032) (lf 7969939296925250109496) (lf 48932092911641)) (node (lf 31339772698647) (lf 7822176177757792567324) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043093) (lf 129755190755376) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023615) (lf 828743699055116308) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 119857706909760) (lf 129755660517446) (lf 1319055)) (node (lf 138001260044443) (lf 837761897184313384) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 7748299118475156291592) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 108856349163556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92368171745412) (lf 3309923) (lf 828755793683021866) (lf 92368171745412)) (node (lf 90068884478223274941366282) (lf 1116985074618007568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047012361) (lf 954858786031042606) (lf 7047012361) (lf 7047012361)) (node (lf 1135037413930598572) (lf 8560199052099731406856) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10134659219) (lf 117660831105040) (lf 1044953867785797680) (lf 10134659219)) (node (lf 35737416622121) (lf 92364211552280) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 105012487553032) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615731) (lf 7231952416195958210572) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 107213927350316) (lf 8117459208518689669180) (lf 12550643867)) (node (lf 9076653869361651925158) (lf 783712101364776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 990896933999181884) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227907) (lf 103364025614356) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 119857706909774) (lf 127558113624156) (lf 1319069)) (node (lf 68723570860061) (lf 9298113868637915480104) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 990866690986508296) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 1044936275599491108) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 972880879511109668) (lf 155653)) (node (lf 417827) (lf 138549404860494) (lf 417827) (lf 417827)) (node (lf 68723839311917) (lf 1116985074618597416) (lf 68723839311917) (lf 68723839311917)) (node (lf 129757943210180) (lf 6789149491433807593480) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 11275411588) (lf 3178861) (lf 945849385739485226) (lf 11275411588)) (node (lf 102815948431499) (lf 94562295316496) (lf 102815948431499) (lf 102815948431499)) (node (lf 1477237858288320520) (lf 1116988373153480750) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16040943791) (lf 115457848393736) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 136352529055760) (lf 14764703792) (lf 14161207443)) (node (lf 62125695688721) (lf 783720896249823256) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530389) (lf 1062954524547579912) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980599027) (lf 7231970430594467725324) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 837765199141748782) (lf 8560199080687033729084) (lf 14698111115)) (node (lf 4362543159) (lf 9297942725255005323292) (lf 4362543159) (lf 4362543159)) (node (lf 1567303803656110108) (lf 909834889686761540) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3350935) (lf 8560172037099036901396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1062958370958917668) (lf 1335435)) (node (lf 127005875314855) (lf 1135024766928781398) (lf 127005875314855) (lf 127005875314855)) (node (lf 532543) (lf 837764096207568940) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 909801896485978120) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3449251) (lf 8707746001783609655338) (lf 13624369291)) (node (lf 59926403964965) (lf 1116988373152940048) (lf 59926403964965) (lf 59926403964965)) (node (lf 13624713357) (lf 954865381221597242) (lf 13624713357) (lf 13624713357)) (node (lf 16846315731) (lf 8559955859918876213260) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 119859854393368) (lf 111062620389426) (lf 117108525670547)) (node (lf 7718002739) (lf 954863182198259736) (lf 7718002739) (lf 7718002739)) (node (lf 103366625961301253300994070) (lf 1062954525352886292) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050138345532) (lf 8560262104693537964044) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 103914386186389) (lf 954870335600754742) (lf 8117459212916736180292) (lf 103914386186389)) (node (lf 35737953443865) (lf 954848890426392604) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810589) (lf 14093639762) (lf 1810589) (lf 1810589)) (node (lf 3408153) (lf 8707854076080038838292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3440975) (lf 1062977062656868388) (lf 10000343173)) (node (lf 57727649128487) (lf 102258473893904) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 954857686519414828) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 7748461248061741924360) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246853) (lf 3441023) (lf 1062950674377408560) (lf 10537246853)) (node (lf 130303739125901) (lf 116553870327824) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 117655261069376) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 747674507178983436) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 954852741669879836) (lf 8117450199120411656248) (lf 14429642899)) (node (lf 3422855189) (lf 1117009263874179096) (lf 3422855189) (lf 3422855189)) (node (lf 5973401685) (lf 891817740988891178) (lf 5973401685) (lf 5973401685)) (node (lf 1007735) (lf 972858889278357524) (lf 1007735) (lf 1007735))) (node (node (lf 8117414155484147122316) (lf 102265521045562) (lf 8117513257211776352326) (lf 8117414155484147122316)) (node (lf 94905178124558541550600218) (lf 783718699374067752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 7231754255613330292744) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 846770192460890148) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 103365233573926) (lf 11208417415)) (node (lf 128105521160329) (lf 85769423388688) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181895) (lf 95662746632238) (lf 5302181895) (lf 5302181895)) (node (lf 13429734148749317144620) (lf 8117450172732132589576) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 26940249612301) (lf 107214597963792) (lf 909835981346619440) (lf 26940249612301)) (node (lf 131403384971431) (lf 819740897712504856) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 9150548947436481200212) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303956185305) (lf 909804095509233676) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054252196339615170568) (lf 819749701120606252) (lf 118759604551736) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 9297915703657241051164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 891817741525762098) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 9932505108) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 13087146048) (lf 129755928952906) (lf 1237135)) (node (lf 9224227823600260169882) (lf 981877083783823400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 81372987424776) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 393252) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548875) (lf 3506491) (lf 12616957988) (lf 548875)) (node (lf 88255274378863047984037892) (lf 981901280086278228) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 783720897457799212) (lf 8389107741) (lf 8389107741)) (node (lf 7986798663) (lf 91268592222216) (lf 7986798663) (lf 7986798663))) (node (node (lf 2885787659) (lf 3285391) (lf 6936777505910978658346) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 981879282806915088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081278475) (lf 954863182198341686) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856913457) (lf 118756383326216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 94568939094040) (lf 6936804531906789441586) (lf 7748434236364146507923)) (node (lf 35737416605713) (lf 963864884028997656) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 105012756086796) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846315739) (lf 8707709956493916209164) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069837) (lf 963865988708352046) (lf 8560262131081817030716) (lf 51129237069837)) (node (lf 35737953558569) (lf 7822257242551085383708) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853205) (lf 13154115652) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 8117459186528457113620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1062960569982205988) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1135026963804553306) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564859) (lf 963864884029161516) (lf 1564859) (lf 1564859)) (node (lf 108807751488355205487820840) (lf 1044909887320358920) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 15944059559947) (lf 3187075) (lf 111062083518506) (lf 15944059559947)) (node (lf 33538393350181) (lf 100063074762768) (lf 33538393350181) (lf 33538393350181)) (node (lf 1941701) (lf 954865381221711930) (lf 1941701) (lf 1941701)) (node (lf 2023543) (lf 76969035464716) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747794) (lf 138549404860440) (lf 8707908135768241799218) (lf 116558702747794)) (node (lf 133602945163411) (lf 102258876825624) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 105015708942372) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 120955675049996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638229) (lf 107214598438966) (lf 115461874925636) (lf 103914654638229)) (node (lf 136901614297257) (lf 1134992876326748188) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053717661) (lf 14765514844) (lf 139103053717661) (lf 139103053717661)) (node (lf 3522841) (lf 129752305074196) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 828753594659766310) (lf 13221666949)) (node (lf 26940786647049) (lf 117653515730960) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 981879284283686956) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 8707691939896383438856) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 10939293712) (lf 972880879511109680) (lf 1171471)) (node (lf 129753983303820) (lf 116555749425168) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438002440724053245970) (lf 136347495825472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440295481) (lf 765688905688498188) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963870385950048390) (lf 981874339434151964) (lf 7748524324844804292664) (lf 963870385950048390)) (node (lf 4093943829) (lf 136347495825432) (lf 4093943829) (lf 4093943829)) (node (lf 5973401625) (lf 105015708942384) (lf 5973401625) (lf 5973401625)) (node (lf 2105591) (lf 9932406804) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 1135009371618508858) (lf 8560262136579375169606) (lf 270351)) (node (lf 138001394393267) (lf 819747498674798632) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 8707493781512778776584) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 1044928579017981988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3244381) (lf 107763280150566) (lf 1122313)) (node (lf 1044936279962468488) (lf 819747494782369808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 126457193447558) (lf 95665028333614) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484331) (lf 7453376393276635529224) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035244966473436872712) (lf 10939269136) (lf 1044943972181000240) (lf 10035244966473436872712)) (node (lf 1071961176664260774) (lf 85769423388696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 1135023662652325972) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315186392) (lf 1044912086343614476) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1946378259) (lf 107213926957100) (lf 129754720993336) (lf 1946378259)) (node (lf 101717107957911) (lf 774704903049543708) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 12819251250) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050873) (lf 7453313349478921994260) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214830105) (lf 138549404860480) (lf 127557442535506) (lf 2214830105)) (node (lf 35738222026781) (lf 954855485617061928) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 828737101985251336) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 846777889042399268) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 990899676335603748) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 1135023665269669972) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 139100906021021) (lf 819749694476828716) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 7453250292487068925960) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033385995) (lf 3457393) (lf 7305739408983605051434) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 819750793317302288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328519691862294538) (lf 1135007169977516086) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577312605488510992432) (lf 8707908112678497615880) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1946329107) (lf 107214866432024) (lf 7231970451485188653106) (lf 1946329107)) (node (lf 62126769446953) (lf 837765192095219736) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117540287063797563540) (lf 1062954524816015372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846119099) (lf 8707745985290935238668) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 1116988376039227438) (lf 8707854098070271393852) (lf 51131384569877)) (node (lf 66524279136297) (lf 85767141982236) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 13289119814) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375377) (lf 111060607123476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 1062964968028782628) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 138551552344176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35737953509409) (lf 1135001672419377196) (lf 35737953509409) (lf 35737953509409)) (node (lf 1117020816129425576) (lf 7231925392399170682888) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 828760191729549360) (lf 9887652990688889487364)) (node (lf 59927477755949) (lf 1135009369000722448) (lf 59927477755949) (lf 59927477755949)) (node (lf 1941645) (lf 116553870327872) (lf 1941645) (lf 1941645)) (node (lf 8121147447) (lf 891789696731217932) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 819744752848519196) (lf 7305757431078695960632) (lf 1237015)) (node (lf 1089971177395601554) (lf 117653516058648) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441649815) (lf 129755190755364) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910140) (lf 765693303332306964) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103914386137229) (lf 102265520652346) (lf 8560280149878373056580) (lf 103914386137229)) (node (lf 16644513960) (lf 6862963506918730334248) (lf 16644513960) (lf 16644513960)) (node (lf 778319) (lf 15570108511) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 891803990382395428) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1044926379994775590) (lf 4764803079)) (node (lf 57727112224777) (lf 138546786795536) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910645915652) (lf 819750793988456494) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 7969840191345168711688) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 4496490512) (lf 12616958000) (lf 5301739535)) (node (lf 26941189349415) (lf 1135024762163740688) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211795902611) (lf 116555749425230) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259417144) (lf 8560054939110678544396) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 48929945329673) (lf 819747502097350696) (lf 8707755016679445807160) (lf 48929945329673)) (node (lf 1387141674337337364) (lf 6862945485923151052828) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 66526426865689) (lf 108864469516336) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056431) (lf 8707610881700160389140) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 116561319460928) (lf 120959567364166) (lf 86441664369572614215221262)) (node (lf 102816351084699) (lf 7822257249148155150376) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 6567707497755597504520) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 101158828245028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 8707908129171172032550) (lf 2751602697)) (node (lf 32438747504683) (lf 963862685005709328) (lf 32438747504683) (lf 32438747504683)) (node (lf 4765294601) (lf 95665028448302) (lf 4765294601) (lf 4765294601)) (node (lf 139104127590573) (lf 8560181037701221892104) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422773267) (lf 13086867472) (lf 13556596784) (lf 3422773267)) (node (lf 35737416622125) (lf 819747494782369816) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 9298276023513268551766) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302006923448) (lf 8560090967907697573900) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 6107389979) (lf 963877534184423468) (lf 8707746011679214305340) (lf 6107389979)) (node (lf 100617327796375) (lf 9150359765465805717532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820175514) (lf 12819300408) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3187075) (lf 8707691946493453205524) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 116561319460942) (lf 127557845188696) (lf 4362346521)) (node (lf 8389107771) (lf 1116985074618318888) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 909801896485879816) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 945857082320945188) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 945864778902454308) (lf 1204359)) (node (lf 100617059377319) (lf 117658683834454) (lf 100617059377319) (lf 100617059377319)) (node (lf 138551150198940) (lf 9150404810258172526636) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 828737101985349640) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3252619) (lf 8707709972986590625834) (lf 11476770955)) (node (lf 26941055131661) (lf 954858784151683088) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663173) (lf 963870383332311094) (lf 1663173) (lf 1663173)) (node (lf 7986896979) (lf 666609713886167052) (lf 7986896979) (lf 7986896979))) (node (node (lf 46730922074117) (lf 13086867480) (lf 107764085456946) (lf 46730922074117)) (node (lf 91882494582086001678942224) (lf 95665028186136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990910679573102740) (lf 105013292957716) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 68726792364093) (lf 8707754992490189996044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 107214598045750) (lf 129754989428796) (lf 85837127663781805736280076)) (node (lf 8120705081) (lf 85769423683612) (lf 8120705081) (lf 8120705081)) (node (lf 1810645) (lf 13556596799) (lf 1810645) (lf 1810645)) (node (lf 3490065) (lf 8560262109091584475156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 14496235556) (lf 2483200005)) (node (lf 22542605918217) (lf 92361661284368) (lf 22542605918217) (lf 22542605918217)) (node (lf 96718788228421268288176160) (lf 1116987273641574444) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 97865662087176) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 3539325) (lf 882806686598234160) (lf 95118293049483)) (node (lf 59926403915789) (lf 119852807749648) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970471896088716) (lf 981901273039798336) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712130775) (lf 990868890009763852) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 89620667170844) (lf 103366441533496) (lf 3691175955)) (node (lf 3825623077) (lf 116553870327832) (lf 3825623077) (lf 3825623077)) (node (lf 1108004270019068054) (lf 12819152934) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060608667254972) (lf 846758097832935444) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 6936696433977169445004) (lf 954865386523361338) (lf 129755526299716) (lf 6936696433977169445004)) (node (lf 67623924949035) (lf 774711502401011752) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810593) (lf 630578717038575624) (lf 1810593) (lf 1810593)) (node (lf 3408159) (lf 1062940778772611108) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 6936804525309719674918) (lf 11208302727)) (node (lf 57728185999369) (lf 837755296490422288) (lf 57728185999369) (lf 57728185999369)) (node (lf 1026937276495052932) (lf 7896044228741662457902) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930667) (lf 103363220307976) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95667109314694) (lf 94568939094032) (lf 990899676335603760) (lf 95667109314694)) (node (lf 91277957943850287122169870) (lf 138546787516432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092909203) (lf 1135024762163740750) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070709319761976) (lf 828739301008605196) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 48932092846089) (lf 92364211773480) (lf 8117513249515194957880) (lf 48932092846089)) (node (lf 30239992635415) (lf 7895963154052764991516) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 1564720) (lf 16711885015) (lf 16711885015)) (node (lf 1958079) (lf 846758097833033748) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 119859854393408) (lf 115462277578826) (lf 1564833)) (node (lf 7010609527555859234970) (lf 9150422822457658785832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 7969660047360073564168) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 118753161773092) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9195012228) (lf 3342691) (lf 846770192460939306) (lf 9195012228)) (node (lf 90068884532266470469812234) (lf 1134999473395925008) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7047159877) (lf 9298113871936450363438) (lf 7047159877) (lf 7047159877)) (node (lf 1957999) (lf 8707773004689676255240) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 119857706909712) (lf 1062968266563715120) (lf 10403094675)) (node (lf 26941189333009) (lf 954855485616750616) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 105012487651336) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615723) (lf 7305739392490930634764) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 1116987276527599660) (lf 8560181066288524214332) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 783712102304301084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 12819333180) (lf 51133398294557) (lf 51133398294557)) (node (lf 3252619) (lf 7305793440084505690132) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 119859854393422) (lf 129757136912476) (lf 1335331)) (node (lf 4362575917) (lf 963862686750916648) (lf 4362575917) (lf 4362575917)) (node (lf 6778560549) (lf 1044909887320260616) (lf 6778560549) (lf 6778560549)) (node (lf 3359031) (lf 1062950674377408548) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 990895278289027108) (lf 286725)) (node (lf 1368227) (lf 138551552344142) (lf 1368227) (lf 1368227)) (node (lf 68723839311901) (lf 1134999473396514856) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892455) (lf 7453232278088559411208) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3244397) (lf 972870983906361386) (lf 1138699)) (node (lf 129205167038635) (lf 94563234840592) (lf 129205167038635) (lf 129205167038635)) (node (lf 1477237858288304136) (lf 1135002771931398190) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16040911023) (lf 8117540244724680163336) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 138549404860432) (lf 1062977062656868400) (lf 12013756563)) (node (lf 35737416605737) (lf 819749693805658136) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 12818907144) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 7305757406889440149516) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 95668450885678) (lf 7969939299124273365052) (lf 14698373275)) (node (lf 3825655849) (lf 819740898383806492) (lf 3825655849) (lf 3825655849)) (node (lf 1567320846287716380) (lf 990899682979577924) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3342661) (lf 13288128548) (lf 1335443)) (node (lf 100617059360903) (lf 119857707090010) (lf 100617059360903) (lf 100617059360903)) (node (lf 516155) (lf 9297996777246626889772) (lf 516155) (lf 516155)) (node (lf 8121098345) (lf 945830694041813000) (lf 8121098345) (lf 8121098345))) (node (node (lf 13624500363) (lf 3473785) (lf 107763548586026) (lf 13624500363)) (node (lf 33538124898317) (lf 1135002771930857488) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906611403) (lf 102262098100282) (lf 15906611403) (lf 15906611403)) (node (lf 16846315699) (lf 8707529812508821061644) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 10939662360) (lf 115460666966066) (lf 117108525670533)) (node (lf 92487031319406406267060242) (lf 100063074762776) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 103367511432038939215151126) (lf 12819005460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498287898684) (lf 8707836057283482812428) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 121506572230805) (lf 981884785264377910) (lf 8560181070686570725444) (lf 121506572230805)) (node (lf 66524816023593) (lf 9150539909450900865052) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353181) (lf 14497079384) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 120956211920916) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 15570108452) (lf 13221568645)) (node (lf 31338833174537) (lf 4295163920) (lf 31338833174537) (lf 31338833174537)) (node (lf 614467) (lf 9150539918246993887276) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 7969822176946659196936) (lf 7181262891) (lf 7181262891))) (node (node (lf 11610988677) (lf 3473791) (lf 12348489776) (lf 11610988677)) (node (lf 130304812884109) (lf 7516831760) (lf 130304812884109) (lf 130304812884109)) (node (lf 50033618231379) (lf 1135024762163740736) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 6936723446222775697420) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 954870333855924252) (lf 8560172056890246201400) (lf 12282159239)) (node (lf 4094107685) (lf 1135023662652096536) (lf 4094107685) (lf 4094107685)) (node (lf 66526426882133) (lf 1062954526829281322) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 990873288056274964) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615890572) (lf 107214866874426) (lf 8560235114981610897478) (lf 8117414157133615890572)) (node (lf 94905178124557991190806554) (lf 783718701655769128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942181) (lf 7305541231908302716936) (lf 942181) (lf 942181)) (node (lf 3277089) (lf 882798990016725028) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 7305793449980110340134) (lf 13355901063)) (node (lf 101166412513416) (lf 1134992876326060048) (lf 101166412513416) (lf 101166412513416)) (node (lf 98531217821735768159698950) (lf 954858784151830574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314407980) (lf 8560172030501967134728) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10035172900632860393480) (lf 102265520603152) (lf 945864778902454320) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 837755296490422296) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 9298122900026426048596) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956185273) (lf 945832893065068556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84628054252200188107210760) (lf 878301994438541356) (lf 120958627840056) (lf 84628054252200188107210760)) (node (lf 93696104730989123407855638) (lf 6715389547731715719196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 909832140035276850) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 97866467393556) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 136350381572160) (lf 118761349382226) (lf 1564823)) (node (lf 1548349) (lf 92366493450280) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 747672307484622856) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 1044932977064558628) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 891820483057057828) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 116559172206676) (lf 1368103) (lf 1368103)) (node (lf 68723570745373) (lf 783720900679024684) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 765686706665242632) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3375473) (lf 97867943788586) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 94565516541968) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12175328519692063694914) (lf 963870381587300406) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695729) (lf 8560280116893024223240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 107213926793240) (lf 7305739413381651562546) (lf 1220629)) (node (lf 62126769446957) (lf 94565516541976) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 860285394758287372) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315707) (lf 7305793435686459179020) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129505521677) (lf 981880387217866798) (lf 8707836083671761879100) (lf 51129505521677)) (node (lf 35737953558553) (lf 837755300114546716) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810651) (lf 909835989198389318) (lf 1810651) (lf 1810651)) (node (lf 3260685) (lf 8560181044298291658772) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3375433) (lf 13556596772) (lf 872488965)) (node (lf 8486322024707362447522) (lf 1135026965952036954) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564855) (lf 981879282807078956) (lf 1564855) (lf 1564855)) (node (lf 136904835915945) (lf 1062924286098276360) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 15944059559941) (lf 3219847) (lf 8560262121186212380714) (lf 15944059559941)) (node (lf 26941055082509) (lf 1135007169977434128) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613965) (lf 954865383100809274) (lf 1613965) (lf 1613965)) (node (lf 8121147507) (lf 828739301008506892) (lf 8121147507) (lf 8121147507))) (node (node (lf 116558232961156) (lf 138551552344088) (lf 127555295051826) (lf 116558232961156)) (node (lf 133603213598867) (lf 1135009369000722456) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415315) (lf 105015977410596) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224522429) (lf 8707908114877520871436) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682645) (lf 1116999922186387510) (lf 8117540277710028996676) (lf 121506840682645)) (node (lf 12416630952) (lf 9298275991627431346204) (lf 12416630952) (lf 12416630952)) (node (lf 16980353181) (lf 14764728412) (lf 16980353181) (lf 16980353181)) (node (lf 3375389) (lf 91262686642212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882786900221427845) (lf 3227987) (lf 846767993437683750) (lf 882786900221427845)) (node (lf 57727649128485) (lf 119852807421968) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 1116987273641852972) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 101164197019656) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973579) (lf 10939383875) (lf 990895278289027120) (lf 1140973579)) (node (lf 1062952877763674252) (lf 1117009263874179088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102158438020455122562727954) (lf 138546787516480) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621024313) (lf 6789167508031340363788) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 48929945346069) (lf 1116999920441557020) (lf 7969885253729721565240) (lf 48929945346069)) (node (lf 1387141674337452068) (lf 138546787516440) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 66526426882073) (lf 105015977410608) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105583) (lf 6936723450620822208532) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 1135014320964337722) (lf 118760544075846) (lf 221207)) (node (lf 103916399583387) (lf 9150404808059149271080) (lf 103916399583387) (lf 103916399583387)) (node (lf 876611) (lf 76974940848136) (lf 876611) (lf 876611)) (node (lf 3260709) (lf 1062942977795899428) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1140924423) (lf 3277149) (lf 8707755006783841157158) (lf 1140924423)) (node (lf 1044936279962468488) (lf 837761893560287248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 1116988373153087534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639725) (lf 7748524298456525225992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035244966473436856328) (lf 4496818192) (lf 1062958370958917680) (lf 10035244966473436856328)) (node (lf 1071961176664260750) (lf 1116978477548142616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369429) (lf 9298276022413756923988) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315186360) (lf 1062926485121531916) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959660571) (lf 94568939372588) (lf 7305793462074738245692) (lf 3959660571)) (node (lf 135802102669491) (lf 7822194192156302082076) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126020867820241098) (lf 11946156082) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105597) (lf 7748461254658811691028) (lf 2105597) (lf 2105597))) (node (node (lf 2214830097) (lf 138546787147840) (lf 129756465823826) (lf 2214830097)) (node (lf 68723839311931) (lf 963862685006020648) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 846751500763168776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 882806686598234148) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1044942872669356068) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1135023667417153620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100905906333) (lf 7822239236948668891180) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257831) (lf 8560054936911655288840) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033517067) (lf 3482023) (lf 7453313361573549899818) (lf 5033517067)) (node (lf 1417261) (lf 837765192095219728) (lf 1417261) (lf 1417261)) (node (lf 15772377291) (lf 954863182198456374) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323242032) (lf 127552476479496) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1946361877) (lf 10939269144) (lf 103366038880306) (lf 1946361877)) (node (lf 62125695639569) (lf 95661806960664) (lf 62125695639569) (lf 62125695639569)) (node (lf 990910679573217428) (lf 12818939916) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298289549712696230074) (lf 107761535320076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 1116988373153112110) (lf 120958896275516) (lf 51131384569869)) (node (lf 66524279136281) (lf 954848888547180572) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 13288333382) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 8117513229723985657876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 14093533220) (lf 1409392645)) (node (lf 1384489) (lf 1135043456478969976) (lf 1384489) (lf 1384489)) (node (lf 96716463925156082222497824) (lf 954857684640317484) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108541542568) (lf 7305712368694143107080) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887652997286160605194) (lf 3441021) (lf 846774590507466800) (lf 9887652997286160605194)) (node (lf 59926672416781) (lf 5235015696) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832672909) (lf 7516831808) (lf 14832672909) (lf 14832672909)) (node (lf 7986667575) (lf 909804095509135372) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910035) (lf 878301993364799516) (lf 7969840217733447778360) (lf 1677910035)) (node (lf 1089973376418857106) (lf 7516717080) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804250415255) (lf 1564708) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606779068) (lf 81367081975828) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506572181645) (lf 107214866481210) (lf 120959433146436) (lf 121506572181645)) (node (lf 1531963) (lf 774711499179786280) (lf 1531963) (lf 1531963)) (node (lf 1810649) (lf 15839256684) (lf 1810649) (lf 1810649)) (node (lf 3490077) (lf 945847186716147748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 11140464678) (lf 4765048839)) (node (lf 31339370061833) (lf 756690501989793808) (lf 31339370061833) (lf 31339370061833)) (node (lf 15369674949) (lf 819750797209681966) (lf 15369674949) (lf 15369674949)) (node (lf 15772246187) (lf 8117414143935113560072) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 13086425104) (lf 891820483057057840) (lf 5301985295)) (node (lf 26941189316623) (lf 119854284357648) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605361361107) (lf 1117009263874179150) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070710259286072) (lf 8707628891700623392780) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 48932092846101) (lf 837761900606865448) (lf 108863999754296) (lf 48932092846101)) (node (lf 1499191) (lf 756690503600504860) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 111063492804656) (lf 8120901657) (lf 8120901657)) (node (lf 2056383) (lf 91269397528596) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 117658683621440) (lf 8707908146763358076998) (lf 1319067)) (node (lf 138001260109995) (lf 7896044225443127574568) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 7231790284410349322248) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 103358119936036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751668233) (lf 3162467) (lf 127554489745446) (lf 2751668233)) (node (lf 90067113590792198824411146) (lf 981877083783626768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047159879) (lf 1116988373153202222) (lf 7047159879) (lf 7047159879)) (node (lf 15906676909) (lf 8707754990291166740488) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570256915) (lf 116561319460880) (lf 14093533232) (lf 5570256915)) (node (lf 26941189365777) (lf 837761893560287256) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133264076869) (lf 1135026961187209306) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058409375531192) (lf 97865930522636) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10537361555) (lf 981879287706239020) (lf 107764756545596) (lf 10537361555)) (node (lf 135801968418983) (lf 9297933718055750565916) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020317460381850) (lf 12348809272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))) (node (node (lf 4362346513) (lf 117658683621454) (lf 129756868477016) (lf 4362346513)) (node (lf 33539064438813) (lf 1134999473396236328) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 945830694041714696) (lf 7047258149) (lf 7047258149)) (node (lf 3375413) (lf 972878680487821348) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 972886377069330468) (lf 1335431)) (node (lf 96218610196615) (lf 117660831318102) (lf 96218610196615) (lf 96218610196615)) (node (lf 1135011022429847708) (lf 9297978762848117375020) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781927) (lf 846751500763267080) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3375481) (lf 103365502009386) (lf 11476787339)) (node (lf 59926672416811) (lf 963865983540641808) (lf 59926672416811) (lf 59926672416811)) (node (lf 1810635) (lf 1116992771199991862) (lf 1810635) (lf 1810635)) (node (lf 7718199347) (lf 6789068428839538032652) (lf 7718199347) (lf 7718199347))) (node (node (lf 5704458261) (lf 116561319460888) (lf 7969885250431186681906) (lf 5704458261)) (node (lf 1466419) (lf 1116988373152940056) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 860285395295158292) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553852) (lf 108861046964236) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 85837127663780156267462668) (lf 100066497511478) (lf 7453376426261984362564) (lf 85837127663780156267462668)) (node (lf 3825541145) (lf 1116978477548437532) (lf 3825541145) (lf 3825541145)) (node (lf 16980353237) (lf 13557555274) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 8707836061681529323540) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 1044956066809085988) (lf 4630683653)) (node (lf 57727112241189) (lf 94560952975376) (lf 57727112241189) (lf 57727112241189)) (node (lf 96718788228421268019740704) (lf 1135001672419491884) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 6936804508817045258248) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 3359103) (lf 891813885987192880) (lf 10537246859)) (node (lf 59927477723149) (lf 7516717072) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920488879339946054) (lf 116555749425216) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130743) (lf 1044912086343516172) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175943) (lf 107212853215260) (lf 7305793459875714990136) (lf 3691175943)) (node (lf 3825623061) (lf 138546787237912) (lf 3825623061) (lf 3825623061)) (node (lf 1108004270018969750) (lf 11140849702) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056891) (lf 882786895388770324) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 954870335869190202) (lf 7969903275824812474438) (lf 8117288054694580748428)) (node (lf 94902964506261946789871642) (lf 9150359772062875484200) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2105561) (lf 6272523563778688778248) (lf 2105561) (lf 2105561)) (node (lf 3440927) (lf 11140382756) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 101166210285606) (lf 13355786375)) (node (lf 101716168335497) (lf 85766202163216) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 837765195719196718) (lf 1630279) (lf 1630279)) (node (lf 68726792478765) (lf 7305793433487435923464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175854093) (lf 107213926793232) (lf 1044942872669356080) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 1135043453861691408) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 138546787516494) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775456473) (lf 846753699786522636) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84626873552489231146975240) (lf 963862690173468712) (lf 115461069619256) (lf 84626873552489231146975240)) (node (lf 65424633258023) (lf 8043537106642709839900) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885013) (lf 778288) (lf 16711885013) (lf 16711885013)) (node (lf 1153058960071049406) (lf 972858889278455828) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1269911) (lf 7516717091) (lf 118760812511306) (lf 1269911)) (node (lf 9224227824150620029098) (lf 92364211748904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 8117233999950018412552) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 120952453464100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92368171745412) (lf 3211625) (lf 882798990016774186) (lf 92368171745412)) (node (lf 102816082665643) (lf 783720896249823248) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973254153) (lf 963865985285799982) (lf 5973254153) (lf 5973254153)) (node (lf 7584211023) (lf 111059801817096) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 119859854393360) (lf 14496235568) (lf 12013707411)) (node (lf 62125695688745) (lf 92366493253656) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544200349672429731860) (lf 860290892048072712) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8389615707) (lf 8560117989505461846028) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 1116999921515298860) (lf 8707755018878469062716) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 7822203199355556839452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 12617244732) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 7748515297854340235284) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 10939662414) (lf 129757942218856) (lf 303139)) (node (lf 4362575901) (lf 9298122875837170237480) (lf 4362575901) (lf 4362575901)) (node (lf 15906709733) (lf 1062924286098178056) (lf 15906709733) (lf 15906709733)) (node (lf 3408183) (lf 12348489764) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 1044938474622779428) (lf 90119)) (node (lf 1400995) (lf 963886879429279828) (lf 1400995) (lf 1400995)) (node (lf 4094009373) (lf 9298275998224501112872) (lf 4094009373) (lf 4094009373)) (node (lf 7047274567) (lf 8560036922513145774088) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3260781) (lf 990885382684278826) (lf 1006739467)) (node (lf 102816082649227) (lf 954857684640038928) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663051) (lf 9298276001523035996206) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 8560262102494514708488) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161240211) (lf 138551552344080) (lf 15570108464) (lf 14161240211)) (node (lf 26941055115281) (lf 94562295316504) (lf 26941055115281) (lf 26941055115281)) (node (lf 117112149942421) (lf 9127583752) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 7969840193544191967244) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 95668451000366) (lf 115461338054716) (lf 8043618171440365453450)) (node (lf 3825655833) (lf 819740901605031964) (lf 3825655833) (lf 3825655833)) (node (lf 12839492372788973043740) (lf 1062957277017636932) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3293449) (lf 7748524305053594992660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3162439) (lf 990902974870536228) (lf 1597587)) (node (lf 127005875364007) (lf 119859854573658) (lf 127005875364007) (lf 127005875364007)) (node (lf 516151) (lf 94563235004460) (lf 516151) (lf 516151)) (node (lf 7584161833) (lf 972852292208689160) (lf 7584161833) (lf 7584161833))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 8560181056392919564330) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 100059853537296) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906463885) (lf 1116994970222854202) (lf 15906463885) (lf 15906463885)) (node (lf 16309182643) (lf 81373255860236) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 13087146008) (lf 118759201898546) (lf 85771907383428)) (node (lf 102816619585683) (lf 1116992771199516696) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 12818186276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067180221) (lf 118756651761676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 981891933365026870) (lf 8707755023276515573828) (lf 103914386186381)) (node (lf 66524816023577) (lf 963856089681149980) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353237) (lf 14496292952) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 8707908119275567382548) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 15838576676) (lf 10000375941)) (node (lf 57727112241161) (lf 5234688016) (lf 57727112241161) (lf 57727112241161)) (node (lf 680003) (lf 963864885774172204) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 8117396129536604045320) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119757) (lf 3506559) (lf 882808885621522480) (lf 11611119757)) (node (lf 103365704237196) (lf 138546787237904) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438020456222141603906) (lf 119854284357696) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577650871) (lf 7453232280287582666764) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 963859940924637212) (lf 8707746009480191049784) (lf 14429642887)) (node (lf 4094107669) (lf 1117010363385823256) (lf 4094107669) (lf 4094107669)) (node (lf 48934106603545) (lf 11409285162) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457138689183988937637950) (lf 1044916484390027284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 1116994973108994106) (lf 115462009143366) (lf 270363)) (node (lf 103916399648939) (lf 9297942731852075089960) (lf 103916399648939) (lf 103916399648939)) (node (lf 827459) (lf 7969624018563054534664) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 891806189405683748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 7969876236634862157862) (lf 13356032135)) (node (lf 127555698237606) (lf 774711497837576208) (lf 127555698237606) (lf 127555698237606)) (node (lf 126458200121538) (lf 963865983540789294) (lf 126458200121538) (lf 126458200121538)) (node (lf 13429788191944845590572) (lf 8707745983091911983112) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035244958226898321416) (lf 107214866432016) (lf 972886377069330480) (lf 10035244958226898321416)) (node (lf 131403384938639) (lf 85766202163224) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 981901274516242516) (lf 1744981) (lf 1744981)) (node (lf 141303956054201) (lf 972854491231944716) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107194376) (lf 837764099630121004) (lf 8707908139066776682552) (lf 84628054252200188107194376)) (node (lf 93696104730989123407757334) (lf 6862963500321660567580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 1062954527366152242) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 6936804515414115024916) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 136352529055808) (lf 8560280157574954451026) (lf 1564815)) (node (lf 4362575931) (lf 1116985074618204200) (lf 4362575931) (lf 4362575931)) (node (lf 1925283) (lf 765686706262540296) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 1062947375842476068) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 945863679390810148) (lf 1106053)) (node (lf 30239724216359) (lf 116561319690324) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399599773) (lf 9150368781461153497132) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040927463) (lf 7231889363602151653384) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3408241) (lf 6936804527508742930474) (lf 2885804043)) (node (lf 8633859947400709554314) (lf 1116987273641295888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175256455500754599946) (lf 100063074844726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186161) (lf 8707854069482969071624) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1677893651) (lf 95668450738200) (lf 8560118010396182773810) (lf 1677893651)) (node (lf 62125695672337) (lf 1116987273641295896) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 860290892316508172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 7969876222341210996748) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 95668451278894) (lf 118759872987196) (lf 33537050976269)) (node (lf 66524816023607) (lf 9150422815860589019164) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1044943978019749958) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 108861583835156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 990907372917112868) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 136352529055856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564847) (lf 94565516705836) (lf 1564847) (lf 1564847)) (node (lf 136904835899561) (lf 9127198728) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 24740152582149) (lf 3375485) (lf 8707836073776157229098) (lf 24740152582149)) (node (lf 59926672416805) (lf 102258876825616) (lf 59926672416805) (lf 59926672416805)) (node (lf 1941725) (lf 1135009369001164858) (lf 1941725) (lf 1941725)) (node (lf 8121147495) (lf 846753699786424332) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 774708756574732316) (lf 129754318340146) (lf 954848892909928580)) (node (lf 837769598262853778) (lf 5235015704) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748119) (lf 111063492804644) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104127525053) (lf 127552744914956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914654638221) (lf 1135007172595253302) (lf 8560262135479863541828) (lf 103914654638221)) (node (lf 16644513974) (lf 6420241649148895789096) (lf 16644513974) (lf 16644513974)) (node (lf 778331) (lf 15570108479) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 828753594659684388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3277139) (lf 882796790993518630) (lf 1105927)) (node (lf 31338833158153) (lf 7516389392) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728707) (lf 1135001672419770412) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 7231970428395444469768) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 2349006864) (lf 1044938474622779440) (lf 1140973575)) (node (lf 129754989961356) (lf 1135023662652096528) (lf 129754989961356) (lf 129754989961356)) (node (lf 120410953392339) (lf 1135043453861691456) (lf 120410953392339) (lf 120410953392339)) (node (lf 66527500640313) (lf 6936741460621285212172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 48929945346057) (lf 1134996726765027356) (lf 8117459206319666413624) (lf 48929945346057)) (node (lf 1387141674337452052) (lf 1135043453861691416) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 8120901717) (lf 103360468844592) (lf 8120901717) (lf 8120901717)) (node (lf 2105535) (lf 7453232284685629177876) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 10939383872) (lf 8560280150977884684358) (lf 221199)) (node (lf 138001394393259) (lf 837761893963087912) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 666607514057605128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 11408850980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3293533) (lf 8117477210822571278374) (lf 22541666230281)) (node (lf 127555698237576) (lf 92363272028176) (lf 127555698237576) (lf 127555698237576)) (node (lf 5973270597) (lf 1135002771931004974) (lf 5973270597) (lf 5973270597)) (node (lf 15906726061) (lf 7969885227341442498568) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 13086752784) (lf 13288128560) (lf 1204243)) (node (lf 1071961176664227982) (lf 1134992876326060056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 9298140915524447191126) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315055288) (lf 9395634188) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6107144219) (lf 954857689941966892) (lf 7969876248729490063420) (lf 6107144219)) (node (lf 101717107859607) (lf 7895981168451274506268) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 846777891391242296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105593) (lf 7969822183543728963604) (lf 2105593) (lf 2105593))) (node (node (lf 4362346525) (lf 138551552344128) (lf 8560280160873489334360) (lf 4362346525)) (node (lf 4094124077) (lf 981877083783938088) (lf 4094124077) (lf 4094124077)) (node (lf 1876069) (lf 882780298319003656) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 891813885987192868) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1062957271447273508) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 981902377450422358) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103916332482716) (lf 7896026213243641315372) (lf 103916332482716) (lf 103916332482716)) (node (lf 16040911047) (lf 8707628889501600137224) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3506545) (lf 8707691958588081111082) (lf 9597722763)) (node (lf 26941055131685) (lf 95661806960656) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504331) (lf 954863184077553718) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323209264) (lf 129751499767816) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 46731190542357) (lf 13086752792) (lf 7305793456577180106802) (lf 46731190542357)) (node (lf 62126769446929) (lf 95662746484760) (lf 62126769446929) (lf 62126769446929)) (node (lf 972894631594852500) (lf 9396019212) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2072701) (lf 7969885229540465754124) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 1135002774548742190) (lf 8707908141265799938108) (lf 85835946946058649289785356)) (node (lf 4362543145) (lf 963856087936139292) (lf 4362543145) (lf 4362543145)) (node (lf 14832853149) (lf 990902981514461258) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 115458653700116) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 1044953867785797668) (lf 2483134469)) (node (lf 26940786663461) (lf 1135043458626453624) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268288241712) (lf 981879282807193644) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136355080093864) (lf 7969795155348894924808) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 9887652997285959254020) (lf 3473789) (lf 1044932977064558640) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 116553870213136) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906414733) (lf 138546787237952) (lf 15906414733) (lf 15906414733)) (node (lf 16712130803) (lf 945832893064970252) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 8117414170323392626744) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 136347495432216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108004270019068102) (lf 778276) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445872513899808129212) (lf 801722100888141844) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730837) (lf 102265520767034) (lf 8707908145663846449220) (lf 121508719730837)) (node (lf 33539064487979) (lf 774711500119310376) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832836769) (lf 15838576735) (lf 14832836769) (lf 14832836769)) (node (lf 3522845) (lf 990883183660941348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 6936777503711955402790) (lf 9597689991)) (node (lf 57728186064937) (lf 774704900767711248) (lf 57728186064937) (lf 57728186064937)) (node (lf 14295801989) (lf 837765192497971246) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234301610) (lf 8560136001704948105224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 89620666875920) (lf 945863679390810160) (lf 11745222795)) (node (lf 61026184060967) (lf 1135026961187029008) (lf 61026184060967) (lf 61026184060967)) (node (lf 120410819158163) (lf 1135023662652096590) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872496543862660726840) (lf 93467883945996) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48930482233353) (lf 92364211552291) (lf 111063023042616) (lf 48930482233353)) (node (lf 31339772796967) (lf 756690504540028956) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384981) (lf 120959097602096) (lf 14564384981) (lf 14564384981)) (node (lf 2023663) (lf 8707628896098669903892) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 117660831105088) (lf 127556637229126) (lf 1319063)) (node (lf 138001260109979) (lf 8043618178033072422952) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 7305577260705321746440) (lf 1876163) (lf 1876163)) (node (lf 3227943) (lf 107756703318052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3260771) (lf 129753513033766) (lf 79790579942186610048679940)) (node (lf 90068884532267570048622626) (lf 92366493253648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5973270537) (lf 1135002771931119662) (lf 5973270537) (lf 5973270537)) (node (lf 16980484269) (lf 108860778528776) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570453523) (lf 117658683621392) (lf 990910671452045360) (lf 5570453523)) (node (lf 62125695688749) (lf 92363272028184) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076821) (lf 1135043453861691504) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056315) (lf 6936804511016068513804) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 94568939651116) (lf 7969885255928744820796) (lf 10537361547)) (node (lf 7010591510958326464662) (lf 6862972507520915324956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 909832140706365500) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 8707709960891962720276) (lf 3219847) (lf 3219847))) (node (node (lf 10625612834976674545680) (lf 117660831105102) (lf 8707908158857985982556) (lf 10625612834976674545680)) (node (lf 68723570860077) (lf 954855487496159272) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 972852292208590856) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 990893079265738788) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 990900775847247908) (lf 1597575)) (node (lf 127005338443943) (lf 1117010368419266646) (lf 127005338443943) (lf 127005338443943)) (node (lf 1135011022429847708) (lf 837764092986343468) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 15503777959) (lf 882780298319101960) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3408249) (lf 7305793452179133595690) (lf 13624270987)) (node (lf 33538124898341) (lf 981880382318559248) (lf 33538124898341) (lf 33538124898341)) (node (lf 1941707) (lf 1135007169977909302) (lf 1941707) (lf 1941707)) (node (lf 16577880275) (lf 6936642381429482881036) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704491029) (lf 117658683621400) (lf 108863597101106) (lf 5704491029)) (node (lf 3959873587) (lf 1135002771930857496) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 860288693830090772) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102025499227422780) (lf 111060070252556) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736230924) (lf 107214598160438) (lf 7748524331441874059332) (lf 85837127663781805736230924)) (node (lf 8120639529) (lf 1134992876326354972) (lf 8120639529) (lf 8120639529)) (node (lf 14832803997) (lf 13556768842) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 118757188632596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 1062970465587003428) (lf 4630814725)) (node (lf 31339370061863) (lf 95660598820880) (lf 31339370061863) (lf 31339370061863)) (node (lf 1597507) (lf 7896161321232462676012) (lf 1597507) (lf 1597507)) (node (lf 8255283307) (lf 7231952413996934955016) (lf 8255283307) (lf 8255283307))) (node (node (lf 11610988683) (lf 3383707) (lf 990893079265738800) (lf 11610988683)) (node (lf 103915460059277) (lf 136347495432208) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920488879339945998) (lf 1117009263874179136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880279) (lf 1062926485121433612) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 89620667285532) (lf 7748515317645549535288) (lf 5838921751)) (node (lf 4094058533) (lf 963886874261880856) (lf 4094058533) (lf 4094058533)) (node (lf 1108003719927611542) (lf 105014769352746) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056887) (lf 909808493555646484) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939732) (lf 963872585778118714) (lf 8560199086184591867974) (lf 8117414157133615939732)) (node (lf 94905178124558541550665770) (lf 6862972514117985091624) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777825) (lf 630578717843881992) (lf 1777825) (lf 1777825)) (node (lf 3473695) (lf 93461709930532) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 7231970444888118886438) (lf 11208351879)) (node (lf 128105521160359) (lf 954848888546885648) (lf 128105521160359) (lf 128105521160359)) (node (lf 5839118407) (lf 9150422825756193669166) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930661) (lf 7748515291257270468616) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 26939175854089) (lf 95668450738192) (lf 1062957271447273520) (lf 26939175854089)) (node (lf 91277957943849737030778894) (lf 756690501989793816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8043744303020015894674) (lf 1135043453861691470) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775456441) (lf 882782497342357516) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054144109948558278664) (lf 1134999476013858856) (lf 8560262128882793775160) (lf 84628054144109948558278664)) (node (lf 65424633159703) (lf 756690506821730332) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354006221012) (lf 860288695843356722) (lf 136354006221012) (lf 136354006221012)) (node (lf 8658067577) (lf 990873288056373268) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 10939662400) (lf 120959835799626) (lf 1269903)) (node (lf 9224227824150620029082) (lf 954855485616947240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 8559955857719852957704) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 127550328537124) (lf 3195179) (lf 3195179)))) (node (node (node (lf 92368171745412) (lf 3228009) (lf 891806189405732906) (lf 92368171745412)) (node (lf 96218878664843) (lf 819749693805658128) (lf 96218878664843) (lf 96218878664843)) (node (lf 7046995977) (lf 9298122879135705120814) (lf 7046995977) (lf 7046995977)) (node (lf 7584210991) (lf 8117513223126915891208) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 10939662352) (lf 1044956066809086000) (lf 14161191059)) (node (lf 35737416622097) (lf 1116985074618007576) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510599237843) (lf 882810539452432392) (lf 121510599237843) (lf 121510599237843)) (node (lf 8389615675) (lf 8707691942095406694412) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 1135001675037114412) (lf 108864268189756) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 783712104586002460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 891820491177246788) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 7969876226739257507860) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 13087146062) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 981877085260431400) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 9127100424) (lf 15638241477) (lf 15638241477)) (node (lf 3424567) (lf 882808885621522468) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b294bc425252d4c362ff92488fb710ac3ed523d8b3248f2175c42f05d50bc621782f08517081c145428f840e0a3a146c207051912662268498a46b082491a4379885a0de21bec42d06f90dfe216837e89bb113c26e43e388560f8a1eec42b07b90f6e21583da84630814118422d840a08b2119c20504650a461038290a4570274915432f84120cba199c2090665139622784e489bf113c26f422b840a08aa1bbc42d06ed0dee216837a866f082419b433184120cc219ac20906690a4e103829288db112c236446b889611aa233c44b08cd11a6225846889c7113c27152ff88964bfa967c207259d071610481c4a4e310b49384669840a19a23d2c8a30f494c2e07f812e8f771eec0e9530990022176439885c8fff228c3ff530780de386a982c17903754c0e30e86150dd94c063ae82e703d14bfe033861f08d94bf606c80d7005143367af90cd031e3ba297dc30706122af297cc7070b321cd2270c44f09c14bde0f783eb25eb05b40cc47b790361eda979d2f314ce0c3453b52f386160c5c5dd501382e61c042628564a01f1c241ee4f419e82403c79e84f12025116e022845a9143228c450439387264bcc57b838f15e54bce1d3839517910e4e1d48393074a2c82978c6150c654bbe02d804300f14bb67c291b109da46aa975cfa5236a13cc8f44bcd8e961d4439844e18d4e1382593cbcd164d4ba60bb80bb0375461e7bc918709e645d2973d0e11ec613cc87a44e182121382972c44d0caa17b21efc42b07bd324602d80788fc720343f14bcd99220e8c1c68bcc99232f9c1c88c90964f2c9c57f838b166d4b8e07f84e2a5c3016c11852df8c3a18643ae52dd84fa0f7296dc30318d940be22780ff09c13d1638483de9e8340bc7a084ef1e8940be27d84f3205d4b6622784e08f0f21c43c352d78896184c23552d5840a185411652d381a20b721f0c42b07c14b460bc81c0a59f19540528290a59b1d7c38f42ef885e0bba153c2a71daa3b3c14e8f0a9dab480414c8ed4854f3b2c76e82a71dd909d6100808b04e94b2e17591cb8d0a1a0c2f6427b8402022c13d51afa39646bc23c91a0a39711fc23991caa5931d8438f52c780724b0a962c201012a09ea961c5f708a5208e43888228f3f21c43cf52c18bb6177438a52378c3e48da95fc11f03314af62fe861525414aee3aa87530ea2089c1bf81e305e14ae633f84290606034416d488f916222cc44752b78cfe198434a52b58ec610e2959c84f0f8d4ac62fe9016a55f4a843b5875ca55b056c0a98f68a5571b7c372875ca553025413c47f191561fc217ec2fd06262a5a953d0190bf246ea952c10909c90d962138364a547112c030846c8fcb22fc3f247af91661eba950c7050e0617b294fc64d0d0d08be102822ea46f081491b529d8e0e166439b456782de159a94dc70b09aa15c294cc0470e7600a294bc70102e60f0294ac59f0b814a4e21587130eb9071635381090665070e0e181d503894a1e2e792870ccd1e163e488ad0f091bd602381b3024d1bc637a874b0de14a46332928fa4ee1f2a946c7070e614a2e42a88bf0f412216129820a8ef71dec4428662a513175c2e8846aa50f220c4558874a50b1a343315283808a01ea940c6410cc549fe32182a90cc549f606481a1035207a293dc3cd03d149e63e98882a4ef226c4425275835e0322939c1a703d149c6363814906f520ce41988ab0f8d49be00c801100f549b63528713066949ae36381490a7549a645888b30f29499e41988ab0f1149960c880b8a4c704e4358816524c31b6492fc7a910e6229a92ec1d903ae0bbc3ab837ca4b7109c09b86b306ce1b6492cc7fb117e2272098c7070ae104ae09880130255495e92b82af055a372a92bcdbb056a37f2041c09b01910206041800f0101495631892538dba1b8c3ae46698c2a097c1b780630461199633485c30cc9494639d8126a497190433347db8e220f7239dc0fb01f207a2176c42f05d91ce639c87490e751e0e3c187da8fbb492c3ee487d8e8e1a5c45e88bf1119209e45588328ee71dcc413484f91561f72002c0050002190c13c484d81920084093477d8efa213a3bbc77710f91fce3be87f290531ddc4144837906e226c426524f8f021f82926c833249722ac44147d5915a1f5241dc5ff20310ba621782e88f031e0441d47df8faa22b43ef52498a1a4912923ceb10bfe3af23e9c8ab0fa54916224845aa48703fc281812e8f3322543cc52418286051c014523f828a0504014523d8e0e48ee0bd8570a473034417f80eaa46f019c118443b884610ea91ac0fd066548ce919923507420e245905235a46632441c38b36a4670e6c1c18399164d48c69178ecb05764222917c2af055a0a5c76a522d9d563f841548fbea4570814170828aa45340e47ed82b51d71489e8238fe3056a3b02912c2bb055e3bba911c1d703ba0702910c1d903be070290fc4ef22b939be238847f08f639ba90ec369075d082e0fe820aa43708142ee832904654856909921520160cec88a5213a426486619c83451fd1485e86283451fc5485689d92139ffa0cfc88852118602483e18b8a94a41b0e641cd8928a417017c03181e8a4130c0418b8aa2a40f011c097520589d613d47ca5203a406481401680311d3148169018dcf006e36e2901c02f006a00ec6dd5201857a0acc1538ecaa3ff0a9c15982b91f7d) (ReplayFast.packedGroup 6 0x15c29fcc04300f54fde931807aa7eb031c20792d0a7e71a5c106862304cd4fc60ba812303794fbe0d19262a7db0c7c94b4803827e200a9f5c0fd065d22f60a4853c900716c421286b5063e0d9440188bca7d3139428c53e79c5a11cc876539b907e21549cd84c0a7cb4bf417753e3889e11342b753e18ea60bba9efc1d101d54f7635a8364892f125c0c1857283171e640c580e4a73b19f43c9879b107e225c9ce53db808601ec9ecc01b024d4f5e06c807aa7ab047c7d2530fa61e065a92dc76103da1984058925aa6b74d6c42153d38f7a21229e8c06b01d54af695e80eaa79f1d2c3a693c083371edc0cd53cd8f6a202a9e5c7a50f714f260238082a78f1edc38f53c5808e03229e1c27f05d94efe10d82eb05d21d5c9df47c1898212fc30387c109254f0610d82ef277f078c1be53bd899e49aa0b5c7911049044e089816aa77701ac106862304d94ee6388828507c14e162159384a76f010c9318028a76b05ec2c881c0a767010c9d8c0fd02594ebe2d19220a75b1ed440b53ab81a603a29d4c5a325a14e9e008812ca74b1d4c99d53a3844a0c9c014536782da4d9a9d0c17502ee00a29b3c3f926cd4e7e09b8164a73b130423a8696a7371d14293539986e60cca3dfc7990f7d21064318840a56b189c03992b4a72f4d3c075539582ea048c0df53938cce4e463c88888a71f1db43848736a71b20fc25f538b84e641ea9c4c6bf0eb94e1e34084bea70b1c341ef93838d421d729c0c68105b54dfe23d90c6a6d705e49b547c18f021f029bec05d00f54dee38883e0a6f319641665377880a1d8c21d5375a57a03a29b9c0d105fe03a29b8c36905d14dbe2d08736a6db09f4164536b84fa4cec9b4c75307c14d9e37f83c2a6cb192c14653638ec64d8621d935f8e424d764458810a6b72164293535980e203aa9abc7910f854d56086815ea6a7030c09281bca6731da499c535185d20bbc3418290a69f1e943cb534d88724c040b2534ba47e0df29a4c0d5098115d6389857482d705ac0cc534788be1ad409f8526a68b034c26084790d2d4d0e17f80d1268310ec98d80e8865b1c340be832d07c54cfe06980e4a67b19fc1809338a67709f41765339a63e4c4434a533790c21eb245dc7af0f751ede3db88baa66b05cc38083c2a66709c4165533180b608ba997c615045d4cb698d843aa65704e40b2532982f615ca993c67d097d4c9641888b8a6474a3c3335319a63212fa96ec6ff117e19fc139888d0fca201496e82daa6430614389857290cf045c0cc47418eae14f234cc15f0f56219a349c6990e821a4a98fc1ef263b1da421d531b8f36205a98cc48709754c5e0c88f60a62b224c34b53138cfa117c260531190322262987c7af0f454c063d48816a5f7117c24152dd839e0f0a969c04100fb498c03e52cb82de1bf4961c4c50ac948e691c80eaa57b20fc3c952b78d020b7295ac0eb24721a5a954c7990f6549f637e8564911f223c3904247848e3f7a3f1c7e30f8549d609c8160a4cb142c095526380ae01640f4525d83a621e292dc0e90d2a48e63ce8898a027034c0754ed582121a9c19a4b27801e006c09748c9885e4c02463c04724f9231621792ca9187153493148c185623b5245fc761256d22ce01a926491630e5492d4305860a4bea456c5af202522ae21492d2914710bc96e439387262c9a17ec31505f9226e10292bc912b108c95a487388824b0a438c6452551159e2d7856690cb076c92e481b808249d221ec42308790b6e21482da84ef080413b4279840209e2248c1f524710d9e2138366842f07fc10b421383fe084a10ac1ff042908460ff8210843307fc10c42dd88520b721dfc44509210d8e213836286c3109c1b04325884a0efa16fc42905bd080e10183248873108c21c4437884610da21ac4230869114e22084528997111c265446588861192263c447098d132622384c8897f16cc25f47bd90361ef240cc81b1031200e40d88028f57206c3d5479d90361e720e9c87303a51ed643987b4908f21cc423483190e621923cdc8730f35203643988308f5321cc3d447d1901a1f423c8c80d0f210036438800c90df21c4437478f90e21e3a428c87110a1224e44a8892908b2254422482f912a20ba3f4c8950fd1214e45188528ff3228c3fc485991462162445c8b31161218e4598862900f22cc40347f791661fda43ac8bf10e91dfe45f877e90c322fc4304855917e215241fc8bf107d201645f88048ff722fc3fd41f7911607da436c88b10d921ae44d886a8fdf226c3f7478b91361e2a3f6c8ad0fd91f1645587c48ee322ac3b8484b9156212a3a3c8c50e8d22f6464874690f723043a34879918e1d1a43bc8c30e8d21d645e87468b9f21dc2e747c590ea173a3e1c87b0b9d1f0643c85ce83ef1f140fb41d38f82074a3dfc7bf03a51ef63e181d28f731ef40e9477f8f72074a006c77f00191de63bc800c8eeb1dd400647718ee200321e2c42507890ef621283bc878310941e043c3884a0f0a2b2c5af0ac914962d885248a5316c429445238b62148a293c5b10a4d12f62d984bc898316cc260448f888a123a249c44509251236222848c899b111c266520589f24812807c42b201d116e224845aa5c3081497052e5840e4b927a2c42b1e894b8e22792e2a56317fc95852c58c8a4b12952c6a725494a560fc9294a5130174944526d8412)) (q (ReplayFast.packedGroup 6 0x34ec11a824d04a6361a681cd191a0634246828d350bea082c3e387cf0f96209c3c792771a22363c3208cff09363672688cd031a1233fc6828d351a3217d4685849b095235546ab924b0c82532a681cd111a2634ec6848cff1a0a34d468c85f51ab2093410587cf0f1e126c2548d991b52023405980b701c206446818d7f1a4534462558cfe9a1333fc680c4511a6a34ec6808d731a3d33fe69a8d3b1a8233fc14a94cd1a02342414b8d0a9a0334ec14a94cd1a6a0ab41508d3e99ff346469d94d119fe01ac68e94f099ff341469a8d190bea34eca688d11041608d4a478d0119fd34466a08d051a6a346469d94d11a22340423894e5067635c2688c7cb24ee1f3c3c78d3b1a2233fca6c805b016e35446c184af1b0a06449fc8d209a83341469a8d190bea34ec6a08d431aa633fca4782351aa2082c3e592770966360a6a9cd191a7653446af4d439a3a35046828d351a3217d469d8d431aa6082c11a824d1b0f523c67d4d539a6a34642fa8d3b29a21f2c93b84711aa612846c692849a87346469d94d108e212cc6c84d419a6a346469d94d1052a53346a08d87052e11c46a14d879a3234eca6884711aa5350669d8d351a82354268fcd3b052a533469a8d090546347a6b9c4b70946537468f4d059a6a00c419d8d051a7653946b94d839a6a34642fa8d87250a190c3208d829a3334646d84d9385ea0c2c6354d8f8be234ec3468663052a0a7415a94cd1a1135fe02d93f89abf11e46bf4d4586060c5c58a4d1d9a3234eca68847f08e6363a68ccd3b085a10bc96a825f1b26347469594f51a3134766c98d3b085a10bc96a825f1a39347e69d8295299a347c6a88d591a7e12dc1508d0a9a3f34ec14a94cd055a0a5c6a08d09096e351268ed4e31a3a347c1a18d5e9a3b0d2468e54fb8a2a4912a7bc5ff261b18543184d93885a34ec21792d504c21854119800f29ee4c34a688d051b2611dc6d254f9885610bca7954f79b1210b469d842f25aa0984a6894f71a0936363208d8ca9ef11cc6c94d41852a0a5ca668d409a3b0ceca718d1ca9eb0cf4a718d28a9b3022c0468d839a8253646c154f3859e0b1c32582928fc719143f192c49a0311c423f8d00a99b10ac216842f051a533414554f19afe11e467f54ef8eee18aaa76c139288653ae92f8160a9d30c5c1818c64a9cf003c00d812ca9cb0974a4754e3885610b421794e186620cbc2ee801b0465537e04580b2a9bb1d54215875b085a10bc14a94dd0bb6195c119801905155376215842f052a0abc151828d1a7d536e2ed8232a9b310ac21794d78caa029414954d58f0a082aa69c5b301aa074aa68c42d085e533e30f8067046553362ed80190465532e046943d016d532604694baa98f14aca62c05d08d9530e04a86450925530604680b6a97f208c22954bd90021ea40b054bb8f9e1e3c05b54b9885610b4a5bc1090d4e0cdaa5ac04b2619528e215842f294552ce215842f26c952c62f89284a95f022c05b54ad804204b2a55c78b0f9552a62ff9244a94f1ba41d75309a6125182a52c72f0835528e04d828aa9431f243bb87cb24ee17d4157868d0cc61724315549f8a5640baa4ec52b2937184c23644cb8d3a03dc265549981fe04b2a4bc7170312106aa4ac04b2489524e2ff845aa92310b41d6548f885a10bc02d822aa8bf1534a2f548d87fe2252a45c4250dfe21d2a44c7fb101d521e3b481f5062e4d02a42c5dd08d6136aa41c207040a0baa26dc4db0a7d4e0e3529382a9031bfc39053c380524bf49e1547f85da0bbc140821f0bd951f635885490da151ee33f83030d2d4e1e06a9386a8f306143898570a8ef1dac37754758ede1bbaa39c59f28e31dbca33531ba63610f2a37c16d28db1bfc1e0546b8b421db433b84110e6d51a6362837ea8cf07e42e054658ede518e2cd85c0a8c31ad409f8366a8bf04e43588524a8bb201c43d545ba1d611cc86e5459849e3f7aa2bd45728b23fe412590c0a8b309641298fd2a8af386c724824d1bd5515644987b2a533026c1039298a8a73064a28c395026e1acc1b3544fa89e0aec15a8fdea89f3bac1578ebca89b513476d82af1d59513615d82b51fa5512e77f82ad1ff544168219105055a3cb2914d1fd0d9e45aa792d2291e4a0aec1578ee69e4b43ec1568f24a89319843925447829214faa22d227244a466c1559108a8871ac436a4103820e040c0f45441808a01faa1fc1c125a205dc148543d8afa124aa1dc6fd0af24b22a1cc1f307fe1d8c1cc8438a86f10ac0bc81e8a86b05e41f0449582f612542b9543380e24e7a9ccd21b273150c62d4935327e200a2a17c2a11a4d50b67ea8edd054241ea9eec13f27b950ae1399334a85306ac39d5427a7d64852a12c3c3284210eaa11c3c32843201c408541f8c960a3aa0ec4150cee506e06382cea83316940fc92d08c7305bc2bd92be8c6f18dc2e886389ebf3d7c0d98ee8a82f036411282ee8f7f1efc0745415808203229cbc1ed022a01c49cb8166a827133c29d40df82da10940f680df032e037407087b90f4a057206fc7b10f5a1e943bf80df02b94fee9fd817f065d50460288216a81f0ba40f1837ea81b01c40b253fb838a4fec198540b8ca60a42a04c11503d60662a03c6fd0e4150160b294038f522002a00c8070f454ffe9e68198a4db0cd493686a70ae14ff63a886c10d8e40bc2b853fb8d4a) (q (ReplayFast.packedGroup 6 0x3eec80484ad0532405c7e6809b051e0b8cac85599a016411c34695990ea61d3439b8c4f0e364102accc5a12b355646134847126df4a248114fe788f2408a648d28908e240023eac7d519223eee7dd82b305623afa7ddceaf056a4022648c5d319220acc14c8fcd01360a3c1718fba9923402414e8fc301360a3c17195911f611f563ea8c9104863ef2648cbbb0d1a411a3eec62517791f563a9874d0fba4dbc3ea4bb3a02e11fc6fe47d58baa174c2e88bb304b21f54346959f2b311f562e985d11bfa016c99887d505c6565c7f38fcd2b320edc1898c1e976732445dd868d1d7e2ecc6fe80e114cd2ece2e985d100b64cc43ea82e32b2e3f9c7e683b717653ede00480b68fbb32442e890091d5e1a345dd82591bda4cc416882e31f86190ca4f87dd296132463a9874d09621cdc648959d1f761a345dd8c4f04861c6c7db4fbb9f7656461219590ab3b40247d8868d04862eea648c7530e9a12c439b85d50ba61744648959d2b3f565caa4c3692a921f52aced5990c4e5642648d0090d1a2eec12c8ded00823242acdcc4f07fe30baacccc4f18460fb461755978ea60f741ef82e301420a3aacac7530e9a4dbaac9c01b066d56469798be514de0c3c5da54d580625352a32c55d28c91f8e22287e2a9db1534a7653c3a9064f0aa3fd1cb28fd4e8e10493a2a68307d49a04523827e148aa99c08b2a6553662a494d8a9430934a50539980c64e62882d44f220951263b09448a86707c4a19533d8ed24cf296ec3f725b94d0e0fa9342a7ab15fc9ea55738c1e55caaaec1052ab9340601b8d00ab1300e4229524b8bee492aa69c42929a54dae207936aa6a716a49a9537383ea4dca965c57b259522fe17b88bea93f0aa4ac45459828a5162442c0311109361e01f8d8689b71afc26d546f87f251baa35c503293d4ed6384946a892b165c24a537783de4dda963c1f92769110622092c690e3080443854738aba51caac7d58f2b22272c1f5894eab230fb42028936ab1f26cc4f583f91275563620c842102f20f8aac5d4570492095c6fd55898116190c13c5587808604b245ec6c71179561630786110eb9560e3598364a9a3103c13e94d0ab03026c04b82ecaaff0d246ff557d8bbe175c31855778e1655daabdc06508d155e60ee81d7037955de0bd84d90b2e15c2a42c01b02865212abac64d093155ce32385fd0bd955c61318080aadf185c235556d8eb61d5c0a3853d2ad701840f4545984420df212dc25504b65162ab4c12d0379559e83b91fd2acb182410a5563a23e0d0c7c75561a25a0d0c7d454d58476535403b555f8ef608ec11b8cfaaabb0784aadd383066924860f98160923f247c49085ec974b07bc0fa81f314712bb6576811d17495566aac811f022a2cc2aaccae7023a2e527cac4c50af63e52aabc31f069d4d1633e80d3102e20543cd884711264d14075555581a619f42604785806e092c0708d010f0a01daaa9c09b052155463a687530e61553e3b586eaaa9b06cc04d82bf27894c2602d807a899b158c2668cfe8a474c24291554b83664f12aa4c01b0665547e022951eaa8f128c32b554584ba4b82aa1c09b051d55060d99206a883016ca20553f86d20cc2a9ec1b7025554ee0639206aa730e64a9bc1612a6b4c0421c5533854a54c60ca80b6aa5f1054095552d804204baa95c0fd024d54a601b85f5055a09341055527994a0c0c62b48858bea2212a92c5f50415548e32582908f2320940c48791016d4f4e9e984beaa431e8442a8526aa3f0974648551d8096546e3009244aa33192c33c551781fa0cd2a8ac2a9295e05ac43955138da2228443b551180261754922550f8a02116aa86c5e309c9542e0528655093153fe18b94feaa130f1c20c5507878e105aa82c6770e61341601f8d04aa070dfc1d7550180961434096538181aa4e02a7fc7690cfa07d43c5d31508791de63c58778a8bb1c04a2e93eca9fb1da421b5315a62a2052a7ad35d0e3d53c607f84dea54b113c95254e580ba11a2a6ec76d0b4a519aa6cc6b102721d9c1d3843d10261e9442c88a102ca149c23c86d8a9a31c4c0c283e0a99b10141fc8b2aa6c31d8c37e9360a9970da490d8332a97f015410a548f900e0f02266c5cb0999511e1e38369065d5066383856ca50b17741184db184b23f8a6d4c08d016503d622380f501121dc21dfc08d0c820efa6d0c643055209ea3eac36904611dd63ea87749b230da41994d8f8d8e511a6c6c4132831361e01b80311b853616141818107b5360e11b820a9af700fc2fd84529ae71d9c21c8d719abe1b526b2cd351a7635926b3c52b08cd35966b583431a49358e32186669ac31ba43184d5f903222a26a9c04126f935463b3843c9a87184ca634d418fa6085269dcd351a7617ec6c44d3b9a3a362468a8d25007e52e43bd8d3b08a6209441087d110da350411b8d5a9a8310ac105834b052a35ec20b8419031206e438b85891b5534ee2798da09a0b34141054d218bfa18c268fc021065d3476215842d27d5346610682649a2301749fc4d09808201ea682d4bf0f9d340615d820a8ef734eca71877a99ff02342b184928ef733fc68c8d3b29a2358c3bd84711ac11dee6848cff1a92341469a8d190bea3404255849b0416359c6b287cb0d1a19043bd4d0999fe34d401f80371ac212b46864d03a51e198a67fccff095a340c682cd191a6a) (ReplayFast.packedGroup 6 0xa3cb168d92ac7b1d6caf8963b8b7e498ab09c0992c2558e625885c0ac6f2b641858ccaac6b3b541bf562fac5e405ab19d26f0082584c937875b27ef010440d93f6ac630c2488284712b3a58be15a8eb086133acc15a9022860f0c24183562981021f527e2c29d1f89576e2ca8730a5e706141f14fe780ce08ba41dcde5048637ea3ead59504ae3f9cb14883b2c5e097c2ff86230ba2364c3ea9603056a4b5c979800f2bb6495c792847d248d58beb1483069fcf3f9caca4fc9a0720a747e45629861e0c3441d96290faa1984ae58ac086130c24187830d14dd20ee2e985d10d0e3f9c374863704be16fcb08883aa4c31acc93094329fcf180c25692269f97589c7f3829d1f9611e47e356298ba258a2b16d1050d1a58ae7e6829b1d7d58a618482f7061e0c345378a9704d2581c1718fe70d1a0a747e555e181ae5782b13cdfd1bcf0a746f35625856a0a7475456018ece07ccb00562383e6588621c8d5f0db139be3a9874d1fd5326e09c8137193539867438e6f1cc157c60ef95f105d1587e038961d9cee3a542388e68ac370194299846cac330f2419a5605997a331c2bc8ccc9b27364c55e82f315414bce979956d2c090c1e183830514ed583e45086d4ac0b1d6c23692a30032583aaf5c31f2b05572e3a9874d2b9555b63ad85332ade006406c956cab9b04741a95595ab2a573461795eb2c0a313458683a71ff958163a687570c5e1bb2af5c0810ba257ac13782650c5e17fc62695c92c0e57b2af5cc2f17762c341d180751bd55736aca82572bd65734b02560b8ebe1b52ae6c3e5185e5734626825d00d62c343b383810eae07cc2aa843910261e943fc8165026604dc60c837f063a0d32ae6c26300d60e043a9874d0eae0eac60c8b0d026e07cc375854102ca1e94409948d2b99581604095eaabef1acc09b925cabd75654586960b1519579e40995df91421b6aad8cc2f2b622eeaacac2572bbe5654af585d50eae56bc31782611ffa57dc60d93bf06fa0de41e3814106695656aef95eb2b5e18bc13296052b29306eaf38c1b070630c2afdc399176957b67f695fb1bd55676821959d204557aeaf595ed2c2f58541335605a466086cafbd605074257dab0aca7d2baa086c1c38399182557aeaf69615073a57aab0acbb5073257aab09c1a701912136023884cac231d6c96b801901b2583e032956da6a249ec17452f3aade119c00c80d92ada4d441e682e88fbf1f7c10a52b1a5e64ac2b01d6032c1e37bc2378df0ac1f11dc23e900c8fab4ac43ea8dfcabbf577c12b560d89ce04aab04c73b276d581e033846aabbf577cad782632c0e411aaefd5af07020f94b0486230c5e5754ae095df2c1701c46ff55df8aaa1d9454181f32bbe40eab04ca7d2b5e09a410e956f1fce581e34690449fcf410c7f38dfcac0b2c1c1808b02907720ecaded5bd1bfd580e6fb901108e64072afed603202d56562ff8fed04ca37acafe9594a5f7117c97d852710aa20b2afbd5f71861580e1328dfd08e6408c03392d6ac035144a448438abff1a3c2a088b12b8157f610e92d72bf711cc7f755f9988a0e9c61455f78602303aaf6cffb0d1a3fe25dbd5ed176d57d66188c1326df1d949b7402f805e37baaf9c82f114957c61e680a126a157be1e68290abdb117c5dc55eb95e20c4c58355e987425752af3c3890736304aaf2c75b06660cc41e4810103d1578e45086d2abc3026c17455df8872204c45085410db557760388a82abb707640d7808305d1305e09c81370ab6305aaecc6b52baf117c29355d5960e0c5c51e55d38a8201c45418a7f03e610e409b88130aba1e94543811d02c1514e106821b28a557460e68196ab9f18a45dd55cd989e572e2d08730ab930e8458655c7950e0c5c61455c5a28e11fc72555c1986256de18b8a8e909b06cc426559f804203227f5c5a70e6129f653e830306022a0a53ecc0b062e29f2218c10309c9095e82382570566402a12bc257208e56dcae08c2f1fd610c47fe4feb985e401c7f58bbb0c5e567c6264feb9fd60e5c61755c18e9a56dc3a9900b208a1cccae095acab87086c1be55c18e3641047fe883b086212c47608a8301c237fc94490250b6a11bc81d46d190ee228423786d0ab7f0e8458355bb823a2db2adcc78f1b5156de3a9874d0e66402c15995b72b7656e462755bd88e64092addc7530e9a1cccadd900a81731acc36c40b58172000405a55bb856656b4adb95b9a08a098c6ff883b0e36410423e85b5207556de15995b717762c34546806f010237faadbc2b32b5d56d602e92d6860f0c2c1838be4ab6711cc80055b186222a32ad7d5af15060c4c53355af862a0c5c5da55ad986656ae18b8a90ab530ea458355958ba61744343536f8d661a4436c88a111214bce81c846f26dd1f5623e903884af174c31187d5208e1a34aca82b3053a3eec7f58fc30136095c14782e304ce4bcc5f255a787360e645a555a597ca300c1d38afcab2b1a3461795a31fd60ffcaca8c4eab470e6458655a185fe3032acfc39b227556762389016ab330b8c3434c25ab320ffc1f38c24ab33307c1f98c32ab2f30c41cc8b0e8fbb1f745dd55918baa174c2e887532b2e0da4199801b02fa08cc17183e09847308c1f38c2e9923017423547d58c46174c3ea95992b220acc14e8fbb1f8612b404d8fff051e0b8c6488268ab2356643ea86230ba6)))) (q (q (ReplayFast.packedGroup 6 0x4ec22a809084ef35043e34091950a08d404887d30f8e082c01d80372c1209d6ac3813d803601ea048c25d14fa0b4411a80912b8e097453e82d1046a575403d811d009e006cab2812d1ea504ee3a6867b0eae1bb4ae087650c4a48a43488485101a225a048d1d520e6023e2318461042901b6427803704161f3c3c784270b6607f4438808b04ea52bca6f827902da07b406985cd27a604ec09e87708017002c157922f055a364c821925705c609a42ff8f1308fa11cc7928f1b0b7e5842005c7850bde08d404885ff1b0e082c3e788230f1e1e1c3e387d30c5e57043b28a7d150a0b440fe85d10cf6572cad6865b001601b4047826504ee38246e68e0b1b52592c73e857f093a3a4213bca832b5a08d41ff8ec920c6592c0c48420811f2a0c3b2862314fa08d4106821b04be0b8cb03965d1c32597c1c7807700a6424a036c62f2b821d942ff8623150a19ec069808f04ca0e0413b806d1b9a382c2a787c51d16229c2da88472631382e2208e688f8b153c36d406d870257043b28a7d150a0b4411a806d04220854359860d2aaa578c42142779d920384705408f8eca188c53e820d04365982005c84f0b6621c413c82770016023c21286ff097e21143a386ad0d5e1f123c2c09114fa19ec31795c10bde08d42ff8d8704161f1c3e9884f0ba21e14b22826520ee3a5c704ca7d05a201441088355075d1e1631187650d22225c42388910ffe2a1453e82d104e221c474984bf01960ba2048c5ef14fa3824346868f04de09a4106821d2ade086cb2e82e3070208d40488ed31c2a429c070805308ee2a0cb258785215a0ff4ae995fe81231a341348a7d05ce0b8c10d82d1046a17542f787532bce1c5c0488a8329be0ffc7848421083207e40bc95e507c5024611a8a7d05a21a34134821b2cba2a1433d95d501a6190c213813700e207c46e4809125663402542cc27062e2a12749ca7d041a086cb2e94512ba939ee18b8c272bbe30aa73ac48709793826168823504d20834171821d2ade3cb473396471c11399e01b820b0f8e213ca6f80e11d2639d423888711cce126c73d4f2d9e5a372c23c8f1a9c13385c1718e08abcf190c0028666abbf117caaa533f8d22577c44848898c86198c002c8831112213c3e88005041502462d9887104f202449e950a39f8a095c99f8d932cd658cc6c98297055e579c13782650bfe0b8c10e8e17214655bcb2155e7852e0abc15583811b2612b4b3182690c4618bcae596372cda0c2c3b38a4f15b615540f995e7112959b655e8b3500e23a5ab35d33f1b26095c14b82af1f8a0c3418796330ba212b4b3582652c8b0b8cb22566b895a19ecb3182690c4618bc55f87650d22224445096690aaa2912b34c3810db5598e12f82e32162385c23f90a2a67f3f1499f9669185e2a3417f8c0d2c67598cb195669a67e3f1453e96692c6552fe30694beac6701042ea87530eae58cc03d926f0036015c10e9459282a4d440bc833307bd59a653e966384ba010403d926f00ae0164a0a935103f250da99fcfc5267e30bc54682ff181a598c13782650c4618bc106821b189a30643b39667acbe2c32b31ca8d185e07d45868381151a30e406980a90cf601c407287970f261e9441f84c108ba117c62396670a82598ab33c74d0eae58e40eb853cacc7058c2ab811d18854cfe7e28a7d267e09bc13286230c5e0834b31533f870212b405495d50c06188c31795cb2b8256b43b285550db6229c454879b103250e45418c2700e207c499f566584360ebab31c21b2b821d94b30d65d2baa597e2aa88b0acbb304c18b8a7eacb71e8439f96598ff60d9ab2bc1052c3159563f687c90415594e0f78405112959464318810ac9f040c271564d893612a42b954df806e52aca6f564b806e02d4a55d4ab041544ae22f862523a93e9e89583431f4d59263748602ac8f42a423c90b0ac8b581c70b90a32c8711cc8545641822a0572b1fcde3068638ea71cce391bbd58f63748636ac6320cc249419d833a071c0cf503f8ec21ec43da88a111724b343928743207d58ae01d820aac5304740b356278aae4a52b12c55502cd38e61a18e3882cf1b6c45387a902c7059c0e48162ac133a8c3468ea4ab6307340cc55af8d6204e4038862525f5565615782ad1e61410e15582af055a3c2a81fc68d0da53f1618395af2b611f5623580d905d10c26033956e84af5654b1282570faa3f1482192470bae364c17195f105ca099cada8309207e16fc2da9608883b0f1c20e56098eb655442108419037a0a1cb044c9d993a0c3418795c507122a9ab12c2572c663f12afec30d061e2adaae2c30d061e2afa7e0c29d1f8140ce3b3934c9f8b1f54aca8fc50ba20c1c132826f0c4617fc92b9607061211cc81995fc993b32741d083891649327664e838716953f163ea95950ba61744821826504de17fcb0395c52a863f12ae2c5d12c0e17fc1718fc49b27364c186830f05ee2a5a958c3a916693f1e03182309f8b589c7e284731f8d379612a823f1bc9410e183959497672ecc8214b3f8a92153c59f5167ab8a459a81fcf250c4640fa923d6252c551f563ea95712c5140fe958846f20670ad4923502ba07e40cc266902aa69b07cc9a6562d80aa5592b14c7d52c52095cb1695949f8b3f1480b4fc79f8e0a74811562da51209742e9963306124414b188475008a3c94937807b2c7a) (q (ReplayFast.packedGroup 6 0x32447688b0ca34f12bc2e04ed18e9a1d5c76885410aaa1bac6264ed198721d343ab8ed10dda0eac375855b0702306460b8c47212750cc22f86b52a413b4661c8c2f03ea01ac3ab8c4d0ece0e9c7688267075e42b46239093117942b609c904321474a2c0b250938aae310c03581491b1e0dfc084811d2b0e059c7c284711f1d29f62ce851a8f8b3f14291806b001617f43a687570f8a0c3418b8a8514fa570437683ab0dd6156c1c0965d0a822a2442295d494fb1f1400587690cb219ec18686250d22224445095d514fa155436d47c58a4601ac00585fd0e9a1d5c3e286ed07561bac2ad83810a82424c1878ab5148a2a9c4228ab8a1275754542965d108a30aa3e2c5d10a46217c648800b0f8a575473dc30f14891f162fe86590cf61f1418795c50eca18942aa869111222284b348267041a086c0478aa68f8b196433d8a832b821d9431285550d22224444b88a1108e39ec53e95f50f8a22f42ab95c694fb17f41c0961690bf364c53e485b8286138a422c13708be1ad4293885b10be21143d5931303960592839cf7f1f1211c47cd5069804205dcab445238a463f12821c5550272410a796c1dd06fd3b2609b95828cc71d4c3a683e508021cd42d28a628a473cb43318e13001617f4134821d0436083413783810c021d343ab956f1d921bac2a0906906162b14555855d0ab616d45658ad108be148c8e984ef235141b69808920a0d317f43008b352c3e2af2036cabd191e2cd4038813728a207c4036504388be3d4e35885269e5b198c709800b0bfa09a410e821b061a0c3c553830d061e2ad42fe8269041a18043a687572ade3cb4ae286eb0ab62ae422f961d235211fc8eb4f2d811e291278dc13702c13b4eab190249d9b07ac98781608cc7384c00585fd04d2086c106826f07021d343ab8ecd151a30bc60c81f51da61bac58686630a8204dc038934d2cb6059277fd6590f413b4e2fe826904de31345468381161a3b4610d8c1928a6155440087a928653b36709800b0bfa09a410d82e3041a09bc1c0874d0eae597476486eb2baa150409b8ecd062e1574543811d12421e843fd94610ab62a22766c1370a82109c54285b3041a1d4c54180d303e21574ae3811d02c21e843fd877f06c205a418e831f07c6307a764ce13001617f4749c26904360ebc1374e758b1e15ca733c59d0b8139860e884c09c3346bc730408f8c4a15540474e139b2629f4705ca8d2b4230ba704c47f08f24032005c5d9001536f6af881e89a831cec0a543d38eb61d5c1bf83d303d134e635983950db131269e58160984707cc08a83fd2a6a058a458c10503d122262a58c48901b497c0b246d1acca09a2331c3e52b22308a12bc60d08c9084e0c2817d09c504ee92f86d480db1554a02400b84ae428caca85d30ba21a1c16882571f8a428c00582350bde19ec3ab8a8d187216cc069806d0c5e3134ae58c4f0ebe04ec1318261192230bc21181f504261b4468087cb24ee198c320863f097e21143a386b30d623064623877782920df2368c06b01a63b240728793107e12fc2608641297e49e43314213846a084c01b820b0f8e1f4c83b94bf23b1084eae48efe827718bc626875f0bfe188c06985b305a208d42f7867b1b0e082c3e387cf0f961f4c41187ef24ee0c64211813b04ca0e0436886630b92190431f84bf1086211445087470f8a1acc439821320d51b460fa8d8704161f1c3e980d320ee52fc26088491032523209dc62f189a188c106821b2cce3062036c2571f8a428c0058a8d1872034c2e985d10d0e0b4411a85ef0cf601b4444813b00d61b441338381161a07c43bb8d010f961fbc93b83190cca198c38b8641097e212440c959b11291dde0f880d301ca30bc3cc88152872572c62746d1846a0b4444485b30e9a19ec3ab82e30436097460c8427185e1b4468087cb24ee199433187630c8218fc25f88450e8e1acc35a8c4d188e1be62ad86f28da30974ad18ecc827708d42f785d104d20b8cb0380911a0203843e58e151c2249dca5884710c82383c24d8e12812336f476884791da501b60058a8d1872174c2e8868705a208d42f786d1192201b41338f31006e082c3e387d3012204ec8ea409187022a3411a867b161a1be4048804500f6013cab346f981a611c423d906d0982182410988430f4a50ca036c2d1046a17bc33d82e30436097460c8c2f0df200dc10587c70f9201b43bb9097216242a41c787c38c0e18aa37cc74d0eae3bfc1c786ed18991b4616882350bde174413482e32c0e3cb40708e671c2d02468d38091236d1186285953c827752fc8394091ac5a41a2047c7651161002eaca8a7d150a16cc168800b046a07f42f785d10cf63244048868f0d1a20342ff82630c5e0984ae08d411a021f1c3e787d10fa6208c7048461011e04ec221865b0f861be4356906b1a721b42704c68d150a19ec704844123513826035854f0906473441685b5107e39d425d4d4194fa2a141688d4108c6118476482150fa61f1c10595e9007e3be26a0d5e91df5203604885d10016324411a85ef0c061e144068d010f8e1f4c3468a7d150a0b4411a91d7011e41d2406c68d1e5d1e160229308812317440058c91046a17bc04882630c5e0984ae091d90f0a1f4c3e3820b2bd200dc77f478594fa2a14168808f20ed04eeae595ac812317440058c9100d617bc3018451008a) (ReplayFast.packedGroup 6 0x1d5c421c5572c2d0d9e3ab897282770cac5468c43161a0cac61781f506ce30e408e83990276311c09c854702c21e843d288551026523462794dd16e254dc39f95d682770cac7e2813b185e1d5c1b3800b12ee25e48e58399023a07d461c80d30d0a58fc60c8137108615440b0484388461d5c61c85b30f421e943bf8813291a313ca6e8b7102de312c26c961082770cac586832b189a154c0f88a850276311c09c86b11f1104ee1958a8506ce002c4bb897923963f1434287572cb2306409b842703e2154c61c80d30b6604eca199611189e1e8426c94dd0efe312c0b78b7086cf0cac61c80d30cf6150458681f106ce156c623807108be04e426088430f4a04740af4367865631342a081f106ce311c09c86b1150a3e228afc5a10e693e267c48c2e950b0e9c617436783e215041958c3901a6002c7e2823505a219ec3ab80710276313c5428c19072a1acc09b94330f421fec41f8367098252fc3eb87ef06323e263b3965a950b150434186850ea61d343ab821b02921ddc617837f07021d9c611897d16e214fc0fc85a52ada1cd209dc75f150a30641ca86b3027650ca542c21b02921ddc617837f070250e41ff831d023a204c3fc834e914b0524b238d8e86572294195855d0d061a140058757150a46fc4b995d508ce58b42a5845f2399305e584854316150caeaea832b0aa2571a540cf7f1f1211cc6ed46db873254da195d5d51f8a2294ae3800b0d0a1a0c8df8a850ea61d3433d8757182e07e42d185c10ab6119c36d95cb0e6a12cc24f83e508264ca4540965d04360eac9df837906fa0a4419593a72af12a06b1685b322be1ad45418a8115161da499f46db9f8a2294542855b2c5a117c36d86e90eae04747c79155070e5854b2e826528b24fe236dcfc5114a56b4341800b0ab61a148df8a850e9a19ec3ab86ed07020eacb2e915f15062a24a1c86db1025305e60b812b26b63e7a60bd5c1114a002c34286831f8a46fc2d087530e9a1cd454287570ab6305c374812b26b6105c7ba83872c2a59741948378982f1d3433d87570dda0e041d5965d182e457c5418a570ed254daae0d5ad084204ac9ad8f7907fe56462058b689f373e743468f9aa4bf497c49048a5abaa2294ae05489a912560a452c555114a57528afc31701a603cc61548a5ab821d94312800b0d0a1a0c8df8a850c623f143ab95bb114a571caf5915f2b222a228afc5572cc20ebc8af55ebabd6410aac8c31703e25642b30c5572cb12296add87650c4a1d4c3a6867b2c521b5c03888a9114a2a0c40c889303e650e434884392b5a19641f283fd0e6e169452b553783e654dab2dc11d2ac5596610d814924d6591e353837eac8b086cb21c3ab04c925ce2ac961692cb113c22589731b1e2592b1fc21b07561ddaa9bc11507fa54dab19c21b04d158b6615961f862e2a228dfd1bf062e25a44b585ecac2f1344b08c53b0a6e051c2355609889e112c29b497d8412113c35385ec92f725ec4be85ecac0f211c989530fa61e49e2affc58d0ad91b6e35a813f0ea61d5c42c87ff0db557d68108473202957ae3588855113a1b62af4c0d301e5573e31295ceabcf092c81b558ba6b62c2408f8ae08db714949ee84c3063a1aa236bc6db0e7e1b5a8dfc8dd11b617b212ad58b04aa515a8cece6b237e11fc8ce55e581b607a242dc53d10b614da857c09d051d2d6608e8b589f9342bc7e440f3827e03caaf1c6fd02de577e38f87b70331576609c934caba704dc5e455c988060e9c44a51b79142222c8db40f388be1ad407950af852e0abc8574e07849a08dc70355bf880a40caaddc39b2b7d569e64882689f730964120824b1f71491e14b8e16a45f48bc92355a38272057aad0c1170339566e0bd85970ae54ca62cc9328ab2330acab3c07121591de63bc80b6aac753ac36a5269a4d20392a9ac0210036036aa90c14906fd51869598ed308f249e2a2ec13f0a49514eaf09350a80b0454a02536f823a4dbaa02c11d17454dbe7a582ad1d4d4d6e08a95baa67f109ca2e53198436099a987c25904964112959d561208949e6b1f8dfea4532aac55881372bd547563af87a30f52222c45391b78e3a1d0c36a50938af23a42768c62526dd326e312933e981b11c47c249e18c4a1d9499f40b98f52229c05c47c5822a2bb2005c00b1f89148e0ea85708017303400587c50127024c59a40f3a6b61302049c30b149d002e60687c50a4601ac00585fd0e9a1d5c049830b03e603cc37683ab0dd60e042a0855b193605943d08855158a2aacaec8ad081e730343e280f30aaa58da4eec5550aa233a2079c09303e6303418587c50a4601ac00586010bfa17443ab96372b4e324456290ad15a203cc8198133026e14f45558557236e2b2a079c4030cc62b6a057c2ab05623ae2049c7c5001617f43a68757012615042aa86eb1995024e3e28c0d0a46002c30085fd0ba21d343ab8abd192232d404996370dda0eac375855b0702323c64d90931985024e6c98cb5157a07c4168823500d619ec3ab8ed1215a330c03688bd0aae46dc65e406d957a034c2d981f113c22774647806d084e04dca1987a10f4e1fec41f877f0f32560c25f84c101e6024c0728463297e02bc3ba51b79b26086c0a48d8f06fe047408495871f1e3e142388fa89da30e041ca82670436323a606c7c5185e148c00586010bfa174454682ff181a))) (q (ReplayFast.packedGroup 6 0x2a4e1808a92accf0c5c18187652cce2de205ccccd0172323ab3ec5b12cf9067e1808a5d156e556456081eb0afe102c81f819ead2f5a5c635569d954a0c0456d569b88e6473205cd4330ebe02e2b4cd2db0aaa3512b4bc3170eca4984629568d83de5a32b4aca97154229643b49351822a54dc0e69350ad275a3cb45d68b15395a3eb47830305fe330ab47cc67062e31f2b45cab906022b4296dd68b25b6332c17f8c82a5b7482496d568bad162b626a2d68f1a8a29141808a3ead232af4aef8a62ad1f2cd452782ff16355a361fe9620ad17482455f568981fe1442b43d405062e5562b42ce5301c23c1a1e9c3d3075d5a0e0e0850b03750e3e4cd838f122158663ad875706fe07a4b3f9618950b045474e819515095a061d78266acff1d6c458c101116159f6358948b113a51f2b3dc769087159e61bd825d06fd59de050966aaceb5124343861904cd49a63b3843886c304dc1b04ce3a48e338a576d269194a0fc45cd47c58f8a2bb2b10c7672c4159ce2079516ac471d9cb11567189a614eab37d66f08f61204727566fa2e211f472b4ce3999a102c5cd4b47a31645bc23f8e52967f2cfc2a585550aa2338a59fcb3f1686150c5a3566b8c9e0a4ab30c5ff12f1597630b846680d3007400c800f044248fc034565b999a2e6c1fc8ca48f8b1f1408f8b42a41b48344f383a1122d2e461f383fd07fe2e42b1bc2cb059e103c14955eb827254daae6c2070595572634394490c3209a2a75c5fd12f151263ad87530e9a56144bc85d30d0d4d460f783fd2bbe4eb40cb526987fa0f9c5c65247a48e0c045c1c3fd07fe2e0a923c3fd07fe2eaa8fbd1b523f211c48e951af8c4a3a348e784732365026604c809703d136f63ad82e305ca36f2182c75b060a42bc93d5139801e004406d50b1820a0f2419750ad80c211aa730c013065d149e358845f1cc2149a854d2471bf93f2e327828e9c2f3f2c14b82af216242a423c8e169e6702840f44e7b8a222b1607f8126956b11fc6e347b7840e08244ec92f31365198e1d385532b8101b60368d93027513f608a81eb0ebe4a2a195c6fd0afa05bc3db429d9e660a747a443058c9e0a32036c13b00da024c036813b061a39ea036cab509fa1a1409d800b0eae58dcb2e966323960e84036830b03e61d9c56283051086198c56884392086217440b430589fa04ecb1b8ab500da002c4bc96632cba472c34287532b960c2c5658ac503e658dc2aa83a106562b54182855f15a2119c85684ab235d0cae3b381f306160e841958a630966363455883e90e0205cc21c8813101e1fe440283c3052e5732195c401022e15ec19543058b42136424f856c80db04ec2aa87571f8a002cb31965d23960e84182868505a219ec65a8abd00e225cc0368cc304360524452837f08d60ca464dc01901b24d4255ac00b09fa1a1409d87572c6e5974b3191cb07422ad4185876703e62b1456d95c90806204c40888590ff22284445855520862b444218acb2c161d0c38e82af2b992ad63ab813b09fa58dc00596632cba472c1d08685196a2af455a884312e6330a55ac4fd001604ecb31965d23964cfc3a68c9b156944ae09c86b10aa60e84b2d4c9b83f258dc6668cb5157a034c0f8875f0b461704038855f2aee331cb0286fd23f60acc15a92690e3d2ad6b3584fd82760c3c186868500161d5cae2965d2cc62ad43b291cb074213f442185550c4a57ac55c44fd8276571427e95cb02760c341878ab70aa60e843b2867b0cb2326a429c6b1027253ac36c44fd89fa002c99f813b061e0c34342874d2b8a2ad4560866110a6589c4bc8ab908ce44aa429c13b061a0c3c27e8ac10016598cb2e91cb267e0c341878ab70cc257143a685a312f2519c312855f23ee55dc2bc8aba89fb002c99f813b061e0c343ab95c51f8a5974b318ac114ba1d948e58661081a13f4afe8a5d03d610841d08115227253b41d79661157113f60f5840d0aa6045c2bf9449116a22e442987b509fa0664261816d02de2abc55d858d28f159b615782ad1d4959ae005933f027650140958f4b055e3eaab34c5532cb5599e08a8166a89b0a747e1544ba89a512a7abc2af052e3d5ab07c6b32c1d266e48b839513355996471839511a9598eb3188ff0616277ab31c30d061e23aab2ed65d13c60c2c480565d861a0c3c47756598aee1462a07c207040a0824a07564787fa18e2b16c3871825585e3078634ac2b007423555df83de0ff421c55d78bba178c34355c78e8646fe44592cc9c1704541fe832b83d646fc21c413b865604ec70555c1822e07cc202857f112a46fe40988170f4a1ed48df47b783321edc966545faade14fa945c1370d66558a5b3d28b28bd08be1fe83e716cd05161bd8379028a08baad8c7530eae0ca4ab3d56706fd4a7e3a984cf1b1e15b430b929e9ae30e9c6b89438ab5b15fcaef556d8ab622f2ab3c1dd07c5500e08a831f02c2500cac153a78c4a1b629adc047024d4cfe3238678a5f716a40e152cb840a08241bc51bfab62058243dc5b125961bf4431887a9f13183c3194a859ede16d47b849798c1e18c242ac8a106cf189436b432b90be04ee195800b1f8a04ec5868a8d12ee25e48e58c390d0a1d343ab8855189a15741b394750dd6311c1d586230272306435a80710a964bea42aca8d187225dc4bc91cb150a215462389738a9a07c4ab348558d0a) (q (ReplayFast.packedGroup 6 0x437a868d40321a243ac23790dca1a311d423d90d49fc33f8486851ff9c5611f486e5089a45e04ea83ed07d05463f5a83fcfd9054641fa7f0d1ff21120a7c7f054ed854a480484450d1a0f643441518fd4a62b1da498a931ea5170e5494554e99e16426c1509008a9bf040c26f548f8c4a1a5aa21c7570c2e5844b2e5403a1ce43e423890d893371da421e438f871e0e9c4cd53cd8ed21a529dec4731e314ea6988931ca6f30a84a6f535784fa05e420783e0a6a309f420882c8996303fc3544bad975a0fb42028b8e975b2eb41f58cb0a48f0fc494b93cd0c7140fe20a929c9ecf39340708f0099c7006c0c34cc788e63c3a65acabb248e102cb5647fd8ffa560a63cd58315ab07341e04abbad2a0c5cb4b4a858b261cc2476d4391abe1b5a474cd5f2c1521562aa94328b5b1554b6244bf840e0b1a24ac40b15810cae76a8d8e842f015410b4167a9ae0b2a05cc06d065616b424a874d0656351496d80b911d2059c25f85410aa64a549a844bfad2a21543af83a10ea61d3433d88ed150a32946358cbd0dfe034408e807102c61e843d1883f11164b3465a9605097e121cacd4a8587425a543af88ed05fe50e463c8813023a5b1a476c1f12c4e5a4c038880d82722034a214167a5b60c5c181969718ae23b4a74811d0aa61d941d080710c4a059a476c7650e9a19ecb1396930c4a59f2474c1f900da103c9d4485587fe5a7a24ac06d065612542d6c4150ea61d342d696c0892b1d34036832b2d5e4b6cb518d45031202e43a9969d2d922a141f2840f10aa2af455894391ae21bfc40988110d621e94445968b0e3e589c565811d0af2058c56a806b092a572242ad2db2d3a5a8c03682950cf63d9c37f88550e3a1a3432d865f0dae22744549449103236cc7979439291602d447688e90d5a1abc9ab485590aa22d2542c74d06564b6c6a280b92d925a74b5192c7150a2af456a943907fe35c437e88110d62222cb45871f2c4e15e45654a8581720cac3a6806d25b65abc6a296c903f219ec54285a3038259dc9bc89e0950b02e419584fd83f24ea2195c06d2cce351455d81f125b613f41d093bd2d2a338c3af94032d5a045419594ed198e5a3c81f812b150a32f2a01c75f074207c417f8b7f022a4a7c331832b2d1e31e481f8c80a77b351496d83a103e20c5c3b283032d2e5ab4205811529da0cacb478c69207e04ac54294e890cf15fc433529f8a9a57aa55dc06d2cce35140cf92db2d4613f4b4e96af15762af45318ce30cc60454565832b29da2b54b45903f8aae4ef255dc19f2d461d5ca01811508160caca76968b0292523c55d929f207e06640e6952702c2558cae387a2aa4f15042a99413156d4a7e2bb857f253e2adaa47d4030816067c08a832b0602198c54f96a90b164a7aa01d6b714b948a608681609ecf48445574d6fada229741fc8aae950b16349ea47fda91e1ff227eca8507ca01b496d8d45152613f46b784110aaa07c409b83952ba25ab408a81610f421fec764831f2a4d35be27e8d4525b62a4c54283e50aaa07c4b1095d12d2d13f66a28a9325b62a141f2806d09fa10442aa819f026e0e54ae88a5d28062aba27eca932d465a742aa86b3072a35c427e8a5c950b02e403692db1a8a2a4c1d78d6f245215546a283952cd204acb4396bb1ece2a14b5656698ea61d342ce96c0a4534b6c6a28a93075e35bc91496950aaa58863af86b3072a35c427e96aca45307c409b86b3072a1d4c3a683170eca5ab4b3494e924525b0cb4b5229872a155427e4d6f952604dc96d8395084e1d4cb51819f2c425a4455e8a631542204c40783fd0ffe58046b78ec924520b543bf831d02d20f7ab10d2db152615540cf83950d6604dcb5196690ea61d34b0788132d72297455b84fd2d865a72ae8c6b3072a588431195d0ad535aa455b55d1826e0e54819960100d60834b6b4a93aba22a4ab6cc3f107e62e7ab6bc3af04d95b56205832aada709bc1b78268ada30fb42028a5aad9f1d7c0fa839b291a357ca2156cda3e611c48d840b980da031c05c56cba3ea16d48fd56c98a82154c94a9536ad8f1e94b62c07102c55b0e2ce8734817301b405c96678cee572aadfd4e926a356fc65e419f83e607ac52e40b9a5b6067c0548d450aaa0e840f880b92cce338cb4a875f26a25ab408a94ed06565a3c663858d253e04ac9ea8cbcaccf0e84b335695ad2e0bfc642566780e21894b3355bf85fe31e205cd5d1026e07c405c8071286618943d3879901ca03446358b7f2b7e32120cfd2db01523514b578555033d54deb618ab6833f5a746a296a32d2a54dc55e8a5d033e07ac08a840b065653b455d968b0aae4ef427e8a92aa6f2e94a9b56c395965aa61808a9aad3b5a74560569f87e63292339c6730bd94d4618b82ff26a22dfaae8d6a9062e5a7aa9bc3012d22298c40b81152a6e0ff43da95d0ad8319dc39b56bf80824c22954d2a901c95af607e935aad770c5c17f8b7f07fa04547b356b9abbe5ade1808a58ad6b03f4063935aad67042427156b19c9a11cc8a456afad5e2afc1d08a44ad5f0e641cd8a50ad535aa464756ad97365aae1818b78ad2f33341818c6e81731554b559697060602e2b55c555062e0bfc3b3926118a9095e02a825695272a9c5498aaaad530c0c62956a787fe0ff453256a58b361462b51c7670eca2af2b50c8ff060223aab4fc2ff18a9) (ReplayFast.packedGroup 6 0x51bc1e0832502e20a8c314803b04161f3c3cf85550241071e37f875f063e0e243fd86b3113a1b4c3fa834d06ca071c44a83550d921ffc1b18ec9047a2bdc10686232d01071e1c4831f038d1fee3fd880518f1399e2bc88ac90c701c40af46398af618e499b88ac8e7f157473345658d7614da292c73f0e7a1314292856510af218c42b574d885e1a143ae57418c26119a0c1c1832e81066e0cd871eae97098431b57498e3e4d749345747a6ba10eaba2c1850e260f7aba1c61329895d060bf802889b3136435f9610a13f0e5484f535fa6be10e292cd3ad087115d60c285748b2b16542b64d399a724964764470b8e161c3c2f6573f80e2308ab9ed71f09b95cee3e88d00aa5b0044a9657398c221afc2f65737808a4df2b9ac04b0a0e4912b99d46b0bba531ab98c83910da160a024c04924895cbe16894ceae5b1aec37556bd83665af2247c5b30b5e123ab95c1b527895ca62d985af0c821232b93d7271a2d123e046848eae4f54a46ae572581fe00a2afac1d70a71498632084929b0717ec6c150a1885a1af43ae509f8aaa49826f8c0671be13b5e35d86ec9c1f0ab414b8ed69c13482c1194dfba13e428423c8e0e9bdf37bc70495f49be3187c2354def9bf637bc2388df0ae474acc23a8ed2ae431b0c29e565588ee3b4aa05c3cf28154ffeb2a82ea9c6f4e0c1984e3588de3882719ce371c6a11bc719536782da4ffc9b3571f8d461a7c3ae571d8d7e1d74351853eacab035c1484319acaa0c62b8dc61504615c6612e8080ae2f097c97857158e120f8ab89c123024a4bf295bc0d5256d5c4635c86b70bd919ce21e81d110261e94a06466d8cda19ca98dc1f526355c3e358854d0db158d635e855b029258d429d570d8d76156437552679b52499c1df570b83ea01bc188931ba63603aab84c31713353d4e09c854d1ea550360f8940ca6034c044cd57078ed61cc2a54c7450d2d47fe0de80a91ac943e635d853c90d70e0c401458790d6161a611c3991845436602494a890b717442ea961110b6138c00d846a978b47fc71390f908fe43625e0cbc1178a29dc17f8be4ab7f43f488184f521c154deadf9536a3ff47fc240847b1c3d5c16233965d2e07186c3ae5701ab0a18c2b7fd30d0c6d5bf630a826482cf059c25d56fba3625a6c74556b1ad624552b7cc47321c12f065e08317060229a25e0cbc1060629ba293c5490a4d5bde97f965d05dd5bd627791eaade7520c01492fd00b60bbab78cbe714f20c5c60156ef83ea5a3ab76c5d124895bae0308468add307d421d56e783ea1da49a2843aa3c347848fc856323d5523e3b2948e9123131422f91c28a4f19f43b286250d2e224444b8859108e149a986d30d04c95b863098630abfb5b84afe96e5862e0c2c62156e1adc22adab71cad906163132b70cacb061a2a1ab6fc86b0b1157f661495fd19795a8eb5191b8adbb30c4ae28ccaa403480487e56158bc25852996d32d01d95b6e2ee90acad3f5a7c88156d78ba2176c33c55e98cfa57a2b68c6770e712b561ff876329ea50e23fec6490cf10726189867d0d2d071e0e481c70ff90d96409880f0ffe201456a8364ad93169c39c56c7818e070aa12c0a905990b6e17983e904e61da433f96c705b6072c0e79424ad8f1f9c3f28807101e0f0c0e3931cad8b4e049c388470fd558fe30986348c6717f42ed8649255618caaccc25f2c7952c61258d00a62f190415794b0a39b47cc23c91cc9eb706440ca8f5a9dd74c5c77554e996aa2fa41fc8bce97570fb45d550ffa1fe43a423890daa73304049cc52dd85ee4b72776d22f1dd952163279598a7cf19649f3419f83e2067a73ac7071ce94d2635e963e9d930e5476448a58d8e2292340c68126914f4e35f94849a0317e468053298e0e4ca23bbc6c70eed3f9e30f8fe689b7050c26d4efd8b664f4a77ccefd1df611c477c5231a18242ec23890bca45b43f4367910685530aa4a744eeda45a5a5491882a11dd95b0630785ff0c69480687084f91ec50aa690082a91d5e0a8c76742a985760aa2b5dc60f0d0d5ae697684f909d63e5a0b2c1652d674c0421a56ad8c2e3242b54c1dd0ae121ae435881ead4747ac2798fa8a10b42147a5534d8ed24d3210cc05504315a7e7b184fb21c120ee0f79310848f20ec1235311a622266aaccc6192b31425632086432129305e60b854b0aa230fab4bcbb515e20e9c5de5695a45a0a8c91842a985520af47e156918c2e1a1a5a3d66f168d5a3e988931cad17430485d847f1c3537266e284711b915a1e23f847323ad53660f994d8a6234c449e6567d89da13dc8f44c2198522db41f58c209f7313bc7414e07849e08ec82e483b9f72381c41d4fb380a2014c7d94e01849e3802b3bc4b50e6159a62fa91fcaccf3f8c2fd90e0ac434524279915cac0b378c73484f31d0542162799034a0a7421415190fa848f091c71596051bd1091e82982471f59414e129823b20a5094671582511bd15816129823d1c0157ae6f482a31c19439e87390d908e6389aae8c60f2b9317f431a54d580a25352a2dd45b1c5638842388e1ea8b7516c23c847f21a93fd67138fdb04a643e27e5c2e31f953d0e7a181511fe93dfe7bf81512281571e2758e82ab070aec99155639d6211cc75955278d4e5acaa01c03b1ba94e4e32182a901164e4c05953e78bee4a9a875d0bb217a11cc70d50dda7ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb2471c8e31b1e23e24e9c4490896113c8e791a509de47124e8c449089e14424e6ca33139a28145168a37125a26c433e8765084a05cc2d980d30e0207c4afb496b804e112400b844f0a2524f649a8d8f1291245e75b85631d6923be226844f2831210673f89448acf4c9c42085668e431aecb04419b93a223bc224844f13c65ef4187896b0336196433b84af13de1c844e997c10a211c86477801f002e1c8449e859700f6245c4ed807121251c864f1876113a21134227840b0afe275c390940723cd275e33e88ef003e112400b88b9116e211c44995550d2211c423c807b1cc5066e47797b913c61124226819b097616342d185a10b36276c49e89ef13a605bc37e840b0ec226d608f95ac833723bcbde97b913c60c3c4b589d101a6009c2248017089e02a425880c7033627bc9da89b52f8624f44e889e313a6275c4f3957d0c4a009c2248017089e04bcb5149d782da10942d9844b089e0fc408f81970f5a20fc3bf93130266275c2ad85388337278c47797bd061e25ac063893d096202a4bdc89d1089a113c3b097bf136a15d44ed816f0afa1bf4205819aaf7f24f44f188ef004e112400b844f2f7e274cbe1d7c10a27049c28957c18a8215742ab89e7122e56bc4eb57bf87f205b437f87610afe066a8f3c6f723cd5ef647797bd00e2245abdec8ef13c6274433e80d32f7203ac3c9879b107e225c989948f13ae279cbddc6bb0ab65822a40c3f929015ee60f88916af5b158c7404595889a113c38385948b2f165cbd651e78ada276a8e1c1dd03ae06fa7d0c44b089e3e8423891c309e63e2a7d0d1e709e63e82bdbc0c7097539fe484801f0892005c46c807b00e2376472f8e6309e6377272fc4f109de37526ecc449089e376473f84fb1cbd5eb60bd93e2a347112422591b31cc611e48d157ab8cfa27ca3dfd7ad2f5623d44e987bf2f6b5ec448e47bf82d207d40bc89bd084a5ecc0bd8a0b0b5e02a43df8317141d5ece06989f2af63112c227813702725ebe4d18d8f14115eb60138017025a070abd5c027002e04b40fc81beaf531af41bc930302895e9e2ab976e8d471a8c26e49e18c4a07cc1d386d713c222a438d881911295e96057900287530ea41d28b3886835da47a583411fd15e8e2d38518abe755bc1774483abe6120abd0d71f09c55e7ea6b84baa60b103c982579d86fa531630d86c729895e6e32983cf0525172e413884b0926172c263579987320e1c5e457978c8e19243ae579581325792b6ed6dd062a0c4c5225793868a463abc8c6750cde17b2bc7cbe717b60fb4603578d95b60c44666578b86262adabbdd1cb0bda192c1764aeba80a047c57556e3adc62bf2b78c6bd28ed596e80182ad1e0d2eaeb2d8bab171a10146574bab87d62eaa531ca6305fe2dfa592c10924d5207ebbd881e95b32c941c38ad8adc7293c1888b34adbb28ec57b831715f959c60a19778ab8b1aecb384b2b96720fcc5954ad987062cd255fd6f115b20c541898abe95b32b641888ccaab6f5b74b7195c52b6d5e1e565978717ed5e268c78f7909f245d2bc3c31119795e1618a831717bd5e0e2058ca8af031d4c1754b25964a0e64647577f9f5613e48fa577d8c361aec23647df8fbe3512bbdd2770cc95de635d853aaeef0bbcbb8c00b267d53b632594ec85fb178cbb842f985fa0be4bbb42fb83b20bba17cc2fb05f22af2bbbcaa1062231aabbac2cf01360b22a76d523051a027417750a39daa49c27a9c54d0272428c7a948c18c960b0caa942a787ca0a9c46094ec94cf5dd4533807514795dd6039807115e154863639520aee742e41a18f62a36f46dc80c577185022312bb7c59d0eda170276ecedd25fd5db62ee85d50c615dae11892d500be0bb203fc05b04c201fabb4d76906860d2c88a57699ef20cfc7b2576784360bba996c1f5080202c499653a78d6215249d34ed1872a1554768432b865649c29cfc38d273d5d96bb28a7b062e2fa2bb2c313062a2b02bb1c2d3293d54c65c896d9171152960469530a84306dca5243bda8420ef2bb0c4b1059d0cde9c18336aebf139c095969eaebb0c5cb47575b82921b1c93884d786fe086c1d9417f82fe135c2b757598e7604b2b92c26129d60bba0e5c5fb2b1103b6021972481cf039c0e580ecaeaf1d9440988151142224ca54d4a90db15d5621381370f7933e63bd8cf90482349aba9c7090eda363420984b30e6d508e0fa8317257b034c95e9554a63f0fac98f816d284503a617a80d101d15d466f888bcae9f38bc883847f21c105c61f98170ac9f5c7cb27570f85163cce04e8f32a09708e411d8e1a9c03380482556818d7a1bcaadcd6211ee94cde33e80f2a56318b431785ec9a8335040f4525f8bc2176431851b7a2360d0c7c251598be641127b7d14122b213cc7b74ce5874a4ac25a5cb4b0746332a5a4cce50a8a154c5a44ce599ca15345a24f5b8bb6174c3184edda4d648da764c6bd06f53a6e3b3813924be5c3a3bac7750429340e07080b298f317e46818d00901356e43e747fb8042004409347f5858252ca336c66d0e651dc67ad8e9b03263b72045c20101161dc23efc38715250d96130944086c71d8c1cd8895102646dc408434d9eca13cc89242798fbe09e213bc2770415071e57e811516bd05c61c4831f0d661bfc3af87fb0fea22744579557069a582c369871f0e3a13dc2f881c71012) (ReplayFast.packedGroup 6 0x10fc32e84250cfa05b40f680d324ba2744496443f884a173c09a844b089a113c37f875f087e15dc2be857f14161fcc47a8a0f27c615b40ee875113e65eccbd5853f0b6621e4b038a08887f0fe42e7875f0dfe1c7c45c87b5116a22840b685132812483421f86d48e87165421285cf026a240c2d7870102e623cc46c87430fe623d450781ed01a61d9433e97b524b91d0e48188d90b4215ecabe874291b32364357c1350a26007c00b855f0d5d236621289030e0223ccabe85a102e616bc2e7801f002e112c227851d1b1e01ec486893d11ba24a448888d8927b173c09a88f5141e268c471c7650c4a427a46ec01f002e01ec21285131252237448088e32cca18940cd86b307d2588a494c0d303e201c448d89ab026e0e549e5885492371124225844f0c4a46bc73284ef1d012446224844d0cee5eda486c5af0b9e144c493843f0eca19f4312951291e724342e78135128223cca6e855f123627fc28e87650c4a427c4cf490d9206173c09a801f0892112c4f9857b0b4227fcabe8625235e46cc9fc8fa08fe7173c09a844b089e1fca481c5cf144e1d9409a8a0b0896113c2d088fd2afa27ec31289d308be28646c789a7213e248a477c4c528b91fce35886b32f5d153e225844f0d621acc2a7468b8cee4d422e7c135142255f43458a370b9e28a42cb894d0afe16343a1c449089647da2e7c68b146e04d4abe8a110892112c2bc85cf23ed1a2e50085a10b2a55f45179419003e005c225844f0d1601ec4d68d8f1f011a2e494801f0892005c225890300f601c43458e631ce211c4746468b920607c40698137084e165451485af026a2844289857b129a5d4c4e481731dfa1dfc2b187a126aa376209ac68b026a28022c9c071102e1e6c24841358d16240c49481350b2628a400f8017089611343b6859d0e86287c03d807108be39b4735468b8bca177c34581350bae17a43b6859d0e86247c50e86252d7204d43b6859d0e8655f42c9844d11f246740388e788e87112c22785572bea17022d5c5ab0a311abe03d95f68b27164c477468b8d1604d4357851d11de007c00b807b2afa3e0448d46af8b4e04d2345c19b03e61d9c211813907421ac42d881350a261124227876d0b3a1464086953912423a6c1f283e70f421e9439a88130dee1c2421e88750d162712356c1eb03e2236232ec44b089e1ac44b54135826a28dc49683a113a2144c224844f03361d9c32e81f312a2167c28c810d12421e94409843d120e0c5c51945cf8a2616d4bdc4135a41a04d4494819b0ec6173a09ac513026a1d7c0cd86ad0d625b3c6b888d48d5b144cbdc85e90bae17942ef86ad0aae247a356c3ff0ebe144c224844d1ae219740f98743127a0d8cba486590aee5eda09ac19b121a1d8c90692b5026a24a42e7d43910261e942e7865d8a26009c2248017089e062470581272cb1173e27385130892113c4a697c92d2a14642ab810d143e04e449041358ec6144c09a843f2c1622a440c8437061a249a21fc5e90bae17942ef844b089e1ac4359891f1b1e244209ac7630a2610fc224844f287207cc6b88813101e0d8c3a186ad0d5e1acc3d287f9100a19749f38ad50aee1464086892106a60d3c0e6813503fa0a8c2e783c30fe6080a486c7630a2617a42eb85e50bbe24344bd89651ae14ade28997b8a56b0ffc0cd5205862a4ad28e2c20d256d467e3c980e49f031124225844f1f02467422f919f1cda48140388901238a240a902c4490896113c4948927238b18948d78563238939b6225844f1ce2158c736519f8a2623f451389232b5e28a28cec5e90bae179422485df0896113c48f8a1f11f2287450c80710c4a5eb48d74f818bd2175c2f285df089a3e0422f891f143e23e450e80710c4a39e27c0c449089611348ce49db889a113c4ed49f787f24bd24cfc44b089e267c6c789f691c7112c22788e292cb1ac43598964944711e423f919e93a3112c2278139026e288a4b5c6b3144524f6225844f0d621acc49e454f9432363c4d345138a82112c22785130a72075c2a796090e9617024a4c76f0b811c8633e975c8a27153c2a085e90bae17942ef8721123e144ca3889d1143e154c50445138a9e15040138449002e113c2898721129217942ef85d70bd2247c2a780270892005c2278a090252045c9028f8109d23df2390c54f0a825efc4b58720af7f153c2a097cd13a25efc48e854512515efe2a397beaf9b153c2a09470af971d8c98d57c78ed20c0434b5053862e066a2a7c54f0b361c862a585431239153ebe387210b36153c48e47218a821c842cd854f20a55f26508859f1299153e2a885410e42153c49457c78b3628242f485d70bca177c2a8891ea75b1014a0493ad28715f1628f91eaaf873ff484c82a11e0106660f7816f03315f0637e87630e3d5efe2a68a10a0a715545084fc99f92414c7ed57bd8d7a0de2954c17907b5462e8bb8471231506760ce81ed25515ee6afb96b9803e005c03d4d058bf63412b4dc34b1f3d5a56224844f0b521442afbc44923623a2c225969aab5b17ec10554198cfa2802a03c7510e921bba10bc60d042d4cb6224844f23624c9e7cf84f323c9288e4d88d8f1445479e185932ca1270ad40548e7f8cb25a524f7c5412d7124d649c895102e224d24f3d1b71da611c495948bb826e109c45d940893c75dcc7f149db924615d448949d78522)) (q (ReplayFast.packedGroup 6 0xfe43b0816d03da26d2487c75728bd150e25885eb004a178410384af0b1a3bb4ae684e32c22258c4b7896d12e2150c07949018e9a518c47ec67b003a176410280150a8215742ab897900f6091c134895d12b203cc4a948df923e24044c2890f11fa10d44c7876911be4d144c348fd91fa25844c2830d131d243e4c281f3121d24a61a18196924f5134804491d840e2474490829b9d5e0a6c7e14921852e0ab4767491d840e50b2480c8fd12c20fec4c248fd91fa2404a0e8930920324044c283fd03de263c3b4891f0872203c40288fd1246260c0b6892107821bdc48e49238412081c208900e924326141fe81ef131e1da448f8439102e1ed447e8209040a4bdc18f857713021db448e875106fe04cc0eb85c1121e150436d491d930a0ff40f7898f0ed2247c21c88170f6a4bdc2bb88fd0eda5412489c7070e6923f64c28997123a24c42028913102e1ed4491898d0b2a260c20d8921021a23f2491c98502de15f49d6890e9243261420281ef02da065c05484be923b247448fc9850732243a48ec0c7123a204444588131142265c4888983131e1bfc4c283ed004a00540fc891f131250ec964898d0aee05ecab4491f930a1da4104820528e6264c0b889812a424e9c4c5491d9226265a48dc0c7097d244e4c29439121d24461048207081e4aa2483c205209901be0f8806f02b9240608a890e91fb082447cd769201523d62cd855d0a2916560c2859491b307e42cf81bc8e4b05e420c81c28e471c9439e8722918f117c9cd4857864e0f8a3dfc50723d91e2e30a826125c11dc629592fe8e8719f422447198ab243e2356d3f924de016402b88c68d3b13ec279915a8cbb1d5c3a686ea8bd31ae431045e5a5da27bc99344378ec653d421b45df9c761a7474145d789ea13a48d545978ee243322cac209040e1c4c1f1457583de07b4475451385f22f02262d787089f5e14bc58a7088972e9421a44498ed21e2a0cdd6dd2dc5062e0c58e4f08f245c20c5c47308e2395a09ad3452e11009e038931a803f07cc9808920802f007c00b807b0a265ee409a855d0b6a5eec0c58597002e009c09689010e32144c2ca84492f621efc47a83e500e24d340cd444988920474225844f00e223e426288fc889f397c6ee444b8892112c22785751bb1165609a85e90bae179422485df0896113c48e891f1246131446c8dd90dd2288cb51418b802e04d42ae8027025a16d4bdd85e90bae17942ef844f0e86062c48e891f023e3e54491859527aa24b20c5c1352f761c6428986ad022a215c32e8a092f6223d42d8816100e25ecc3d38ddd0316312242bc115026a5eec48385951222286442b88f89223112c2278f9511fa01c44fd845f1bad241e224844f2c0a4f544834901924e007c00b807b120201c495b8135004e11242ae85b5025a283c6ec8e5f023a3772483c071120d2436374945a92130afca054903a27a451423c8e3e91e739042388e4891df11cc23f915091cf386c860847921792376130863491b31c64224844b089e452c89f84731c85235635a88ee8e33007c00b807b11b2144cbdc88d50e3204d4224855d0b6a247488184ef21c1236646a84490896113c71290e508e6435a46ac71911aa414c49348d58e32235243ec58d0e291abe33f86ae90f3412c70048418ea61cd23f9c47f214d1c661cc819a8d5f083416e45cf80f6516a226c79b00e212421c7c6bd06f904d6226838f026a009c00f80170b9e247448989db0a9e168409489092afa15ec03d8fa12345173e22685a10d5e007c00b807b0e32112c2278d8f089a16542e78135004e55f449e87f30a9e04a43a181171082289c48088578af601c46ee48418892112c31291af09de3e0a3f9c38f0b9e27143f988e68e3311341c785cf026a007c00b85a12afa01ec38c9753137a271447389130fe701c448d47198d5e007c00b844d00f655f42d0844b089e363c1c785cf026a009c22481290e861c6448e89db124e15ec8d74743804e005c09488408e3324f4224844b089e376408b85759f0e11cc7be454f8e121db420985a50e69113622685cf0896113c3578d8f125a28cc4d888e3120d11363a1838f10f215fc22685750a9e1fcc1c785cf0896113c51386af0cfa363c4ed8ed1134d15d628987430af215d442b91f08aeb144c3a185790a9e12bcb65454f90f21d0c2bc87190afe173c3af87f30b660e3c289957d089a153c513867d0c4a36bca89444d889a113c2ba8597127121e6289801f0892005c225957d00f647dc2da95f690af113c3a18135004e112400b812d0b6a4baa3f9c38f0b9e144c226844f13fe55f44dc86250aea47cc4fd85b523c11d0e09a89f30b9e04d450a875f089e11341c789bd0aea282c37e81350cba113c226838f137a15d450585af0fe6173c50788f50cfa1894829887c8cbb108c0cd443f8ea21cd21c7c1350896113c3578d8f071e24f448e438f887e112c22786af1b1e165c2e7865d03361bfc1f6838f0e8607d40f988d48e871d7c28984392e92204c2bc88a10a9e582a21fc5cf026a10fc4a28743076a144c01380170896113c097932d126a363c2af46d591de215c733465d8896113c32e8d8f0d5d19763a1843f12a2165c1da89cd120d10fe2e78743087e1b5432e876514651b56226844f0dee1c04aff8a2c8cbb1d0c21f8a050e8610fc5198743087e241c2d985cf0e86) (q (ReplayFast.packedGroup 6 0x136248fc7071509247601f8d828fc71d9c3f143059b7a0c1225fc6bf097d0016151800490af05f442b491b807e56b2488c5592b89243eaaf8cf8921317ec8ac473f8eda1cfa483c1f52e11240635b954e91bf026c484487b802e0b4407992fc90cf15f4af148558712583a422c3a12c51210e2a588448fc70e9c94f472183d6219a182c64f06091b561cd968c897f1774421440d874e40ca002c5f90009080610087e287ef0f9cb6c43bb872a21521dcc1ef2c8d0d761c69600848b21e47d68fd3048a37a2107c0f3041e0bfc18189de841f5a840794079840e12fc03c893307ee083c07984290412081410388db12ee25a4068867f060607d43b4931d20f641346a7880f07720eec3bf835d10ea04cc46f896287ef083c03c80f3040e598c9c5420f80f20824103820f201e03cc472894112ce270c4d9891d0ed202a49a142d99d960a7c75540798412081c107900f01e60b4416c83f70a260f9c07988e5138625540fa867f120201e4311844887ef083c16c8209040e403c079840d11ca270c17f81f50cfe0fec1fb440d87ce0b621fbc9671222266c1cd8383123d0b6616c8209040e083c80789b307de246c4b44079803a081400a8079048d0b661fb82d9004600544a0890f125d0fde1048207041e403c16c893707ce24ea16cc94105b10f760128015024d0bce08a88d085b30b641048207041e403c011801511b621ec48742d987ba196407982d905fe0bcc1fb867f26710fde20682f307ed10360118015128203221fbc20f0cee24744bb43dd841e0d6e2d0873885b325041048207041e403c4d98023002a032416c896885e70bcc1f583f5128225a2179c209040e083c80789b312821b5216cc3f51239083e103820f0e42081416c84b3125a083c390820705e63f0c84d82af1fc10bce0798721040e0b4c7f042d9841e2474390420f841e1c8414a8209040e100c20683f7255224ea107c7210412081c4f5820f07d210044e592a9129d083e39080f313d60bcc10382d912be0d6c10789af07ba4e2c4e5435b8e4203cc4f582f3120d0b6639080f3040e0b644e5827321390b6639080f313d60bcc103907b06b60e044f5872101e60bcc104820707b605e44a781ef086a205c2ca8a2b0b5e0f744d7816913d6253c0f780f30852009410280151256049c09b811503a60b647a6435b8e4203cc4f582f30412081c49c8273139616541ed83dd02f228ac0b489af129e16bc0f7838306b6205c21a493993d6082410282072092422c8478357135e24e451a83a7125524d62be9408923f266449c89c69223205444988170f3603cc10393cd123e4dca3dbc6f70dfa1bfc3db435b81e610a41048205040e0e0c885905b211e0d6c16c81d28e4308241038911128225fc49a8721080a0f6c0bc892e9283081c25fc2c9096612fa49ec1f311a1244648889349273082410283ab2f7924d60798205040e434c83182d3213924ce0798209040a081c84590b505a6415a488c969126625a44f58911081624ea390c72112d124ce48d958e926300e4a5743dd8412081410383dd07b61d44796492da0923ec41519060923f1964a12490f81922472480c39707ce255247ec0c72b990d761dd835b06ba497247bd715082d237e355837e9123034c98d487b91d623941f588d68e430fb44b3413583ea1da409a46d58daa24bc1f589668dab0fa420089368bd754842af45cf8aaa56ba1fbc96913d60fdc4d94543a8e60eca292c1f50e4114861f696e8884f0e8cb8540f391be0814103948305d21d5ca0780f3084e168c00e956f0ea6566c0f180cb0e9a19ec2f580250bb20054a33854111fa138c922890f00f6157c29285210a8612cc2e786398bb208142f086350dd209922e7c2071c2e516a2a1c1d903be009400a95688a4b07640ef8025002a031cab445218c7225c2213d4830eae503c103820505d207640ef80cb0e9a009400a85a30942519c0de88fd025903ce46f94830eae503c103820505d207640ef80cb0ea61d342f58025003a176401185e7002a240407984990b1a15c42e092d90a56127c250849b0ab657344bc806d0b9d03ce46f9483040a081c17480cb03b21d5ca07890103c6077c3a9874d0bd6009400e85430b8215cc2a084e3121e03cc47888ff11c24cdc47b40f391be520c3a68207040a0ba40ec8543003a1d4c0ef956f0b8215042b980cb0eae503c480820907c619ec29085b10daa07b4079899d13e226dc4fc84270d6a04fc0b6857b0e02149492e40f38bd6009427180f3134a26842bd88908dab24fc07989328c7325b407989628a43237ca418205040e0ba406581d90eae503c48085d9002a1d342a1875303be491400e81e30b8217ac012857309c6243c2a0820907c619ec4fa8a07128e286c50b857b0c72148425d867712e20c3c0588ee88c73237c102820714360ba40658023002a02a406484b305920f94a4389d48a87237ca418205040e0ba406581d90eae503c480867b0b6a150a290c91f0a4224cc49b894b12861b544a745218a4227044cc89bb1386272c21386b50ec221ea290c5d90bce081c49686590cf20b1c1f285211352289451886d5141914860f68521142618e4515452182da10940f685b30dfe1d84a4088b9115e211c0e988750a425552496c2071dda57344ba897f12c625bc36ac6b50da9247e5038a21137e251c50d8a170dfa) (ReplayFast.packedGroup 6 0x21ec17848f182121a9c6c848eda8d2050427248eb834207a2472c53b028604b2470cfa51f2e13bc7c248db83de0e64b2048d781a619f490248d19fc6441c1298e2e919b07a44bd9250913717f444d87fc84b7096c466815b02a63ce2466cdeb02aa373a12dcf431bed09461c0825b04aa0942465c553251510c6b8f8430917f25c4377488f83424942419c9af08d5201e004800301651f9e3b7855b2e591f862ee869f06fe59e499847b780b609849974795a51e4a0238fc5dd0baa18d2029c05301151afe287953c8d37351408e95368d03003c9ec464594820e0c52244cd904e212c266460b8546358a2f3c2cf05960a1420d45958086049a2c9c6150c69161ea8684988aeb34044198cfe8acf17cc01e845282d307cc0b4444d8ac6161a214c5a717990f7627187030e690f0e215876d0e12262a1afc1f113310bde2d1947085e715fc38f42dd874223b216dd4cd15ca0fb4573427b8cd619c44b8427384ce0202107c6bf028614e2074c0f3040a431407482d320b9080638395da83f71aec3774169827254e2074c207213102b60b7893481571534aec40278afa268a011cd63249a530a006c0ab01e6008c06880270606003433f807907ca02b449d894f2dde521c32c86610152573449740ad81e6008c0688027060619fc1048025003a005403d80ad122a263c03889e524f251cc09640ad81e60c0c03c83e50ed25ba449b8817089a2462055c0f3004603440138303001a19fc03c83e5040e02ac49f89cf082a5bbca43909312d902ae0118027001a01e41f280ab126e24ea055c71701e6009c181807907ca24dc2c94023801a009c03c80f311ae23c4011890508261054107859311ca236c13982db2d8a1bdc38084872b3623ea011c20f01e619fc03c83e511d6008c46d8661127a5a3a011c8eb01e619fc011881511264f3432c88fc804750e4468400d81e6009c33f800d004623c447280ab015a24143b0820f01d1044e2a686b10742582a074c16d01e603542d9807907ca0824102857511d610ec40b880f29a61f94a45813305ba1aac1af837f11c102b60b688cb031203cc33f807907ca08240fd8717041e15d447583dd262a1da499e843b05e617c440b880f0f6a211c3f28197270e1a049c086450c0e4e4c943803706463cda055c16d01e619fc03c83e505ee4b74139890527021db43f387e5100e22341e1873d0dee1c0434a88fb0cb2576a011c02701e60c0c0c48209004a00547f181272ee50036013807907ca00340558023124627ac49b8a028047009c00680ab00f20f94011896d126e25a2011c027001a02ac0f680f30606165403c83e5016203a43ca87af004628ac0b78197022a24aa011c02303120054064807907ca0824103971502d2179a055c18900f20f940798023040e005448284110192236c10788eb1cfe4cf2006c0270b2a0ed4079867f00f20f9400680ab0606034492d88ff02de1bf42be890b015a5022055c76100f20f9407988fb11b61bf42be8661111e22fa006c0270ec216541da80f30cfe01e41f28429052a083c2ba800d11e223ec47585b301aa05bc37e857d26c210ec2b3865f102e203c41888470fca21d493e86812702182c055400d8b2a01e41f2800d0afa276449b89f8801b16541da807907ca00344ec87b702de02b4a048914815b1d8403c83e5278d02ae34d8200801b03cc06887610cfe01e41f281fb2dde521cb74865b015602b440b880f0f6a1e6c42387e50226124495c82dd00a209ec3f0800d0886555446648ff92ce16544ba459380f20f9407989cf13d6104c20a89b312d209ccb629381090e1f9c994880728562762013c027041e277c47f80f300f20f9449283990b26112a2f3ceab12523b6217ace191e2211bc78c402780f20bd420a80f3124a23fc518820f13be03443b18399004d0bd647f89fd12ee277c17a80a913710bd6079897711fe0bd44928079003a17642f38207002a3bb433c8413138601ec13980711c1926e607980d105ea01e41f2934126e61d8c3c98a310fca104c9c08273138526de0f081db23fd26c62fe8678935f0194ab549ad8ec20e6c38e935d29f926ae0c2871328f213841ef495592aa06f24d4c97b0379269e0528655051d269625081bc934705bc93e96512ca5202615680e100622024a5846bf8a6e22f435f833293430f4420d499f865637c43bb499d8eae1d34376499981a604e403888c7233d265e2c585570b82075ca094993823a0e642a3813920da10d24c7c1f100e248e4a47498d809603fc283812c91bb185446e498b8c2e5c0a474c39b11d2523200bc0172ef5262600b9790930f005c9f242fd802e0bf2076c01701d9261600b92b08cdb005c336470b802e1c2a4c1c0172e71060e00b81829303005cb79497f802e5c4a4bdc017274125c600b971092df005c9a54069802e01a24b5c0172ae5259600b93c292c7005ca3f4961802e50c24afc0172531257600b91ca92b3005c9d14955802e4eda462c0171189226e00b889a92a7005c9574951802e4a824a6c017247d252e00b92408053005c01445ed802e17b24a3c62528f91c8e202965326ba1c8a4a2d595244d250e17182cb2111250615682af1e2504c6098841a82cb07cc0b2493983c21d72422c553108904d618b8134926f0c5cb7345218ec61482499c67f2f8d0d061f28340925b08dc82544d98bba)))) (q (q (ReplayFast.packedGroup 6 0x3c64d85bf286e032216bcbb305ae56724e2c05d2be501fe14d84ad015e27147ff89c700fe37b42398df12001271e057829b095a27147ff96bf0f05271641b829b095a02bc1599017138a01fc6fe84731be2408a4e2c0af106e0a6c25696bf176526ee118897b129a07a2493c01b130120de259829a89e7077c0ec81be889b1d443a486ec856302bc81c82b320050a660578299124d0aae7a089ba853702bc7dd829b0c96364c2178079052a0aac158844d0bfa19e42558eb1129e1db42798eb908fa11bc6dd95b51d6513ce2fe864b095e19e442094ed0e12561492a444d85560ac40578fbb1d7a20dc05782ab05623af47dd84ab1d6211ec23897a51d66127c02e94e51d6a4fe42958e991d6e13cc25785671d76101c204844c9387254439a494f8bfa192c4a742aba01602be4e182af05560a5c057909b055a3c2c6c98295138a418411b89c720c2272472c847308fa45f48c6861308d6586c856800f1936020c2df9436939310bc16895b522fa52fc3ec882309621ab46bd919309f63dda4e2c07f1cb227144e3c4ad22e527162398df122f901fe020807e9387364c4e182ab015e0abc8cb82ad1e1612b48b9847108fe45f472c82d7ad5a0b5a4e1c2af055602bc8cb82ad1e1612b48b9847108fe45f472c80671a1127060a581e8937f0d7455549bda2f611fc728494f8cf2226e21782e30c2a226a490c0d91a11226e31883c392e2254a057c4b3055a0aac44d83c3060e02bc4e047cd80da0bba057c5fd05560ab476282371b260b440578ef704ca56d478294bf0fb2208c6bd834909ce0cec74f93b31de102be15682ab04c63704239847d1e0a253c05743c3855a0aac4e082ab055a3c2444d89210c960a544de826908e21f347829523251232441e186789137248432582ad0556364c2178079052a0b8c4df8f090bfa226c30a86790c624aac929897128ed26fe15682ab137e27062558f02937f364c4de821f04360ab4155847f1b8235fcaa28e9f06923bda4dec2ad055611fc0408dc093771464afe49758a3657f2490c2ab096624824a7c6131ac10a6614c82b31f9920e6299846885370a6c14c82b11d5120de6dd847f09563ac2403d1971cb212b423f91728f9b11fc9378dc08f7f0da4a6747839bda11fc803477dabae25aa057c0af2cb51dce07e80288d1f1c6c86946578cae047408f8a388caf292408a8a5e8b97077c0f1810a8aeb1dac223c9510e610d961a48fe28003011403d94932b6a0d9402c8719001a00041c085ff093615743b784468a3f178c19844c99fc6131e912910886cb17fc000838106ca01140fe9232886707840ed81bc86b30a1432b42d785de015c68442d58202052a0fec18d00b201ea0fbd2db0a925a4a0c6c38f06fa184431840f585960f341674001aae20002004d07f21d900060008003846a0202000c49b000212a47fe915722ca431401d84ad0956512c780916b011a34040c894ba8003524cada8081046a098c1308975000212b425484ab0936512c0018f6b1e7220dc74e400389ce1434283916322aa3ff48b58f0122ba455c8b2851f1a02158c00487c6800312ac07a81f729260634287850d12ea020411a84e72b6a00048ec91f50f7e47ec256851f0ac6251479884c7006e023410585cb0f8d0006283850f0c8200048e391d3095a15d478e40018a0e143c28684e7068a0b540008003006e07f416b856324c220e43be84c90a3e12b479342d78a0e12b479042d58c8217e4157820b0f8e1f3c3e5882705aa1e3c93b808d18f236a43339261016e1a3c071886685ab139c0fe84ad1e4e3c8428f8563001107f62568f2a82b30a54776894f259d03d6a49818d0a1e56d40ac80f50936477a0acc49b238103d6a49818d0a0e03d424d91da81eb524c0c6850d01ea126c8ee40f583ee07f44ba808104c208d428f84ab08660abc2fc849b20e2366c02a860d095a3c7c01b8d0104ee1f1c3e682d705aa1dcc3e980f508ca085c1ac81588867126c8f141f783ee126c81641f7895a0634a4985070a1e14344ba808104c208d427395b5204a410481a8ec11f7a40ec2b1851f098e12ac760808d208e2514930800903ed06364ba808104c208d4ada84ad095212ac24d818d1e9507de41e88390f12220c3c1877d250252fc2648303100d06364dd8f9282b33bf40ac80e3031a10cc0fb49bbacda3a9c41bc5c5011a00dc10587c70f9e1f2c3e988270f1e49dc4d180b71f56190494092610cce0c0c2be8f8b297e3d422e2c5f91f55131e2b185c30b8a33fc41b84c68013209c4259261001213224dcc0372956268a4d9c59b0a29268e01b8da893331aecb0849778576190463c4975810256d44ba94b51ec525d6022807b00b2524c2cd800d04c2098c2ff89750b82076c4bb838f06fa1d44b804977893617fc4b68719088f22fc2f1859b0b82075494a801b280e15cc272868111e9110e221844721c925d6022807b04c61d2c3b7945912db48cc86249698c8258c24b3c55d28e9022e0458788929f51e4a85493fa7060cca2b5c56b127b194424c493b8e1615ca49aced526424a92497c34b1ec524ae3ae87310856106a494cf9f0686449a0c0c18102fa00a2492c02d1a05248e729847322ed24661d593be922b0a1c0c0936905d9242e2fe963e91a32344125824d1d2924161e38ed491ff1d744d7956e91fb1db42d085c091f7) (q (ReplayFast.packedGroup 6 0x1fc6c9842f1466023c1324cf9878e0cc42f1955285130a241e38cc7850e0dfa64ec1790831326e5928264991f02841484c498bfa28ba36cc7650db11cb62fd93e7208d1c361f1870d0e592f0617a8fa497673b4c8db847324f12c9630a8e0895d7192ca8c89710e561bba3c1cdc7198e3c5a157c5fd1a425b5c39587272e01096e46f809b1f96494a0aac25b055e05543c14abd8eae1d343774ab58e1a1c444c24aab964a49c2553c6132e412a163ac81e50a7928de8a38e4b08e6454a51ad27b2e1d28ce020961324de4fda518c9710dd528bebcb8678945b1c4c9794a2baf2e1c5214bca2b212e0a5c7fd4a2b855e3f02514c6710cd60a1a4eac01913a9289e2b78714944b0454b6a4a23a4e24bfa510d71f25b1287ea028aeb16812876851926a943726bc2364a19a41608aa005c00b1b25285e3a883cb06fd285696f8e088e5342a41578de68d831ca4360415980fe0a54917954b02b1284e143875c94231d441e5837a940710bc17582ed00be280a507c05f0461249e00c8926941b10a4aa74a019402372423f93bc9417156c4d78468941301c453b4a0780964922502c2e106fd002e14a800b1f89280e96f823094033c3478884791b85083e0e2820e93ff13ec47049fd956e29241c68aa893f7192438685ec924f003c49349f9a7121b0c2f649f5a56646dc23d8929925240ea4f8c9f1201a11d480a49f188f611bc81049e588fe11e48d449d18b7e16d42ab89d08a6b157c2df853503d12716b8f851893030cb41f1872d8e2217b2362d2cf09750a66217898b2545055614c8de102aa3a22081c10325b11b06396875c89ef169c25d41b98372020a17dd16509f6452217ac4f909ee46d2155c98b08d50a7614e8f831bbe11cc7c6429d853a11fc2388dd6853b375423c8f7a850f1b1436085ec82b33d5c14e400b850e260400582672896086c14d400b850e2604917815905ea0a5412e83ab0126002c79285512bfa197417d9464801701fc14a926f28160b44079842f0dc21b9c4e4800b0d065ab44ae8291078e1aa44e2950f13ce06dc03f82952be210bc15589e70356498a4e2c4212aa2499427f845b13cd260617a898104ce087468446518ca21d724c0c29500fe0bd40209613085e0974af093f68617498c6844159850e26040ac82672896086c64e4159850e26049179105052a56dc03682f5085e01fc12e95f105de076406b80d928160564792855501250566312838100d6024c03d8043008a250423885bd0b6a1d740de84bb033e05647a9852d15a20c2c661498185ea0a540369581008204f44c042f5850e2514134821d0436087c1378287085e01fc74982f5037227c417188df139651c217ac2d101e610bc03f82950842105c4e289f113ca0bd24e2c41708421c244e24941928258ba4f8cdf11c2d27163b59676856b59b474c82b51e910bd6144860307850a1e14382f504ce087494189f105ea099c10e821b138a0a1a4f9cd0913bd2716b5f86f1052a01ec14d804313e653942958559138927ce4f982ad1df127ce7f68ff908e23fba4f8c2f504ce023e10d820d052a56dc0498c9d011d27be81b901108e2407217ac4ab05e927ae1e386a8861f4f5c17742f5850e097403f829505ea0eac18787270e561cbc155805700ba326c1748413078e1a044f342ab80fe0a5403d8d090026010c4f596ad13ce071419782ab078e383a4f5c42f05de27243e6c1d90b810c3e937807f052a57c416880f3085e5ddc21081d901b201ec68480130b46255217ac28704ba0a5403682eb00fe276c1e383cf05de0364217807b00860bd4395875d075e53144f342f5850e097414a806d05de036403d80430126342406b81d900fe57c416880f308424dbc4b095fc850f09a410e826f1d2612ac217807f13ca024c25982f5061e01fc14a8419050e1082187cdf1061d0a1e0bc89e505a203cc217807f052a0f3c14389c9095e1f342a895fd12c206ac28d47cd8f9a0ab46fb903708fe404217ac7270e560bd24f2c2e32ade0c3e6f782970fe50bd64e4875d0d764bfc6f78e19055a0bd424084751b890c368db927908fe4aca047c555061a0c3c0479451026e2af440087a92819277e14d97c293b753b417549d98c9617b24eac0210295274e2a9811d02c50c3e553830f191d26fe71b810a861b01fc1f2830b061a26fa4e8c1e90abe35040a581030a312706a1481ab034627021e6c3cd139f0284a9149cd8e4e1cac3ae49cb875e272637086e70eb9271e3528714938b56e4afe49bd937a45c423a916c937b11bc23d917a9243252cabd47f39bf624843f98e10924311c42398e14906f25c4376418b831626f48b647cd9e462ad478747839ee6392c0a9916085af1cd43a882b38c422542158c3c30cf10a6e56c8093061a0c3c057c387154d024e057830d01250a660ad81511f3902be522830f166901fe14a8d93085e02bc14d88370532026c256807f05ae0acc7ff8783056237b4a0a95b51242272480042b1852a364c057829b106e01fc16b82b3095a3ffc3c1847d08e60ac4800861308ce42b42ad87cc8f07401c3c184711242271480042d79b2601fc14a829b106e0a64256809b015e10bc80b82d7138e37f4a0a95b51242408c4e4d45308de34240bc963b0561271e14a8d93015e0a6c41b8299013612b403f82d7202e11f423982b12046184c96b90ad2c36) (ReplayFast.packedGroup 6 0x1af43754af395e60e0c57b46ed8eb21d3c3764b0b99963a32444cb0b11122c3a585c5490aaa2c2a75bc39d2f313ad611385e89d3b0b2c74e82ce9d67438423890ee9d570d948624b21976241e21cbc39d072e2c1a433c19f10cd0e161ce8397070a2c82754c76b0dd93a8633b82cb059e1044a6b4e9f86920cf47e846519fa63d641a190b28c9b19343284e6b852a39aa1b2c3651ec50e7eafd8af085530e7c154839907422f9a74ec27d08353a6e4a989cd00f13a666ec833480df1e940374e81872e0e745984867822a219a4a0c42d0d7a5e5a3a0c7411281383601f8e80999718a47068cca9d1b38345f24e898ed620da708c76b0e69284e2168a1295df07a4170838e87170e2c5774ce5807e38425a5d5a519ca2d2a1c8c5db0ba618d21c5c38b18260e44583489b8072226a740c03700763a8273fc03704ed39e63a887490dd539b62cd851a9cd7269c7764e5f89de479272ccaf507da2c0272bc60108b5394e3b58a309c9701b44e6825a9c87175433c4e25a3de46b423891c89c2f48b48624e1592ba0bba708c0391d55383ea0b89649c1b189c3128be681571d9c055478d90da1e32651c28712dd27ce27389f293433d847ef8343216d2516814912106863e4249cc871249e530a496c939134102dea5780b7011a4202264c945099102ae1d380aa85e7102c17948cb8ebe232a00bc00d002d08be1fd822e85370a6c49641b9857e06e24e9c3a113a52486b0a89208fc31a9c3f0460b8bf2182a4a3c765128d261ea41898685fb174c17e41c98ed207225d8c0392a292bae0058fe092c700344b148c5801a231218dc00b063508fe11f8ca2923b1a945d8491581ae2452488c00b12390f3616083cc8287050c48849e1841a2baa45dc55513c11dd60f588ba83ff07fc3ba49b5881626d2705c1f32a710c6600583188c7318e492f4c79857631e20e4c627039116662cc928c9c130fe49b346338c8e18ca09dc00b0275380e1a58f74854b002c15290ca9c033f5c86f82bb1dbd0e961d29696978313d45e042f5a3620bd47c24dfd9bfa3da4276913e9bfb13ac27c8f6c944b07ac5124dfb872e0e7459c4df797c2117c5ee4ded86f64b2c4a64de7abce3a1a6efc2cb1bb20a4a6eec4f113fe46aa6ecc2cb078e0b3a4b7d2cb12dd37261d08cbe9b8f0e6c1cc8b429b8b11dc89e4dc3a286453c2398e469b8345047228473229936f68da91d308e63a426d7d71f0a7536a6208829299fb369467e8d889b3736a49c89280847f1dec11c823f1a4d328e651877a87a310ac02e83d09b2307cc1ff8d909b270cbc9e983309b231d8c9af4cfd88fa33f26c1d723125135c6717847d21c10fde1fb97829297252c29d40a181420a4a6b0cb5b080a2ff26a7cb9129d1340eadd959699f337c4309877708cd27e64fc875c966f04344f1492d966e5644619436387fe0d8a43cd67f065d09061248fd31bd609047d7424990f224b412582491c05328e6a582371a552ec61e58330973f09641268df696eb0f2caad493982f624e21c5c3a307162c12515c3f9183d1cde3a987369273078449c817914552cde1ff83fd16e923de47b8420874b0e9461883a3161d0e961d295a895df2ed4578838d17612bae3bd92de946755ec5194a1b9316286a519cfe728d2119a4c9c1f313250fd665183f51729060e0c1856e814f0774053894c93e713842f249df86665632128c25128ad138e99084e292835c74b9085ec913700f474c439f873a0e5c1cf8b3687a30aac1e887288d871b0c3104839a5ae119c007855924891e0e329875c8e5f431c23e8e1c8e5326bc41c81e88d07113476b970487b3002c6858d590576349a183c1e907b21d7216cd7512a410aa657b839b15fd0a9e8678e1d08fe431a03fc2a705510026005800921ba01fc23995ea856b0b6c57742ad88e23b82152d0fb05723f6a14fc00b1a7e0a7c693429b87f6101c2048b9e84b7002c12d829b056e0a947df429b80160b62036c295296601b212dc00b285901fe005907c80db002c69f942f1a15002e183800b04b6364c130826300da4efc17480d913e501b614a807f1b2610bc12d800b00da0a6c937862d04c257c413185fd001a192ca8c8aeb2a46502c2f682b112e20f1c17286a902b315742ad8158853710bc157425b84b6002c036807f052a364c21782af0536097c37482eb05d25dc40ec88fc8537364c12d93bf13be12cc036425b801601b42fe800d00fe0a54a59864b2a320abc4b8872f0c5a254c709889b05ca09941d586e904b651c420b84ab078e0a2434095f32c060ab46e68783052f11f423b91a8851324a48db847d24f1096e4268cf902a9056624f85bf1cea537a0a9c137297a5142049c1e30cd20bba047c0a12bdd01b614a8fc5001601b46c9807f052a023c131825f0dd20eac0498159245e495c792847d02a6154417b8941056a57f420b84210a1e0f3cb83415980fe0a54af0884d02aa33e43948fc902a605620aad279125211f425691b6811f25146c9829500fe002c036842f1466099410d8093011e096c14d8296811f0a5403f800b00da364c2178a330c5e00340aa954b2b021d3434188be80db251403f8d93052a01b4005808f04be0bac17781e31eb6554c681800d0bfe0a241d74d039b260a54036800b011e097c175807f1eb6554c1e382ef01b24b5c2178a332b02552c5d9408f852a))) (q (ReplayFast.packedGroup 6 0x422c84d851328b62f142df85bd035a0f5e1eb83ac95772aecb4e5033a066070a84fc5190aae24d2849cdf104d1422e84d86772116424c1d982f70ab642747b6508b84fa422a849c3f72126062c0d6909dadee0364234509b84d242666f88f6ca12f23141969056a1272f145d58b468da31b441d9508f8a3254da845c4b3058d1f568088df10ba21f52844d75b075d02862d180c703f20b1c9d7896301414216bc48495240141fe20d907b075d41567f19055047638ba83ec55727d137160d48dc4a0f727ec807832907c541b6b44851aa0c306d46b2505b848e0da482d4db191a241146d88dfe90f3538471b82e710f1417673480e11e29416e98789e2a0af21ec174505385c62592827ced50a3141362ae9038a0972d0452483171661412667b8ccf062e2b7265ac1f90b464fd224accb5092940f6273812b2f1140e63b78a30a06f07e4050c1c125a202825d1c317174523b62ee92a511d940ce09680fb03813fbe4fc855e95532aa46458fef192d00ce019803d1b9d40a613483ab299d2aa66458aa9062e325a0d2c1a5164d02ee05d9023818200a2810c36929c1407e97f926b299d407680f84792079405e1f38b52a02b40bca7885dd127535be29584e086df482c1b795e497572eac6a79765062a35ba808cdf1118a5b6c1744d859ef213ec8ba4ce79b0a3f0a668c1df197707640dd4ac999a22b2465d852519cd403e0ee83c906fd32c617588c505d21d5c3a9887b01fa32c2804c65d200b21ec1764a339f9a04b44a680fd06fd0f5e216846714665c14abd84690bba01841eb500388fa11dc88b4b918aaa15245254b2d88560fda595cb2b07ce0ffc59643f7aa622e441fb4ffb8d4e14427fcc503126a0134053837e9f973f2c3ae48cdaf2e5a443ae48418e9a2102114c0790386488c910812528d208a4466443f8e9610fa7f7cba526213f8643c94df0d5106b62ad83b2834b06b40d281e89fa30d2c7c24fcd802252b27e5c9e10d0d3f265d18b9503ea4c427e3c60904ed3eb67d691948d4b4fac91a86a528690f5e0f483d7073d2e862928cd494bf2e8c5ca8a5f0a4a2e827e1c94d06fd3f0638386a29f7724242fa91b899af33046758cd70a4a2b3a7c5d0411f1640627dcc55b08d12fae5f5893714e13ec6b8f902e9f5f5bd48dc44eb8bae13aa72fcfb91cd1175e2eb8e5f23613eb68c784f522e93e563a58f949f434be41ee44eba3e246d427591e8803f04dc00f4f9d82f615ba7cac7510eae27e27c8c47f23e53e2e27790349f0f145c0e283409f03463c893833f20753df63a887570eb227e279dc98b0bd93abe8028f3b03223aba7b9cc6d07422c527b6d61d2d0e46a423c91b89d6f0df41c949819302006400d8eb6903f207c2204f6b8036526a791d38512723c8a7b4d04f042e43527b0ce4f01c23c0a7accee108e636fa70ece1d218e11cc8644f5792a21cca791d3851e453d46009959e946b42bc51a4f4d81fa556a5a1cb4307362cc237cc4692efa1be2481cb95197615f466048f394be2b242be8ace91df240c47788f29e87248c6e04f418036036c4584f3995c20e345b24f2580e22bda78ec5591e2727149f44e599c5243a423990da892b5a9c24a8a5c9c8b29bc52a840514f50bee17d8f748f07528c3c19552814f078c0534e4183b225fc0de4e3f8e12105a71ac1331c1538b6afc8b089b8b048c0d089af005136be72c8af6954f5ef416d4983954e17b44c18dae99f34a446804bad9c760cec6ff4939850a17b2491ce411b8a38fa1fcc92322dd0e162ff949485b70e1457942b585b60ad459c83eb16590a965d683f8848b24e467c8e8d054a091267cc93904a20a945de83a515e21554722438b80363c72122c38b04892ee63138c4c92730a9467c85ff0c6a185412085ff0c6a184c31b876f15e212a42e081d712725c842a58bb899f33f141528a671272387c70d838b19f238d2152c2a50956002c5e282a51e7217f478942a59e4a0a94256800b1c593c9679c82a50bfe3c4ea3a86b90c690a9600582a51c023c4c79242a59e72501c152876f05ee12c43988420854b002c6b882a49e733ce425586371e813ce60058f390c6e38b68828f25090238b27a0c00b17893ce600584ad0c6e2f121becdf106f9329e65391629cbb120472e4f37a42e434a796d71b048137963ae95850d0d24e67e28a671c4d09262b18938848b299c7e28e1a8483091412082491bc90df63bb84672af6186c1be4f23a6f617b278fc6152ed53c7600c818724153c6614383789e2f17fc2c94145828a4b52789c47d1c5b38b46f482bb1b7d3c4627c8f749d6f061c4d7499b83e6266a579ceb715e5381e7038ffc9c8b299c7224f0fa4d648dc29b85390c3a3f1a720c47d08de3902782c5ff2c7d0f8608283e0994f5e4c81d439f91620cd21cbc397073d2e7619981c52ce10fe65ce8ca707f2333a77bc34322253bce93180da9da31af47684bc197820bd2768c95d1da1390e2f18e42930326042364ea39d460d0c7794ef1a10a406276cd707056755441594ed789c22382768ceb512a53b3e1b583c903d123e680c833f22350d061a088f8973b2eb45ce4981a582262a0bec17d130115c638585709d8b3f6423a8fde9d7b06bc9394eb9866a575caad4ddd840a0dbc46648e1a5d6377447049f1823a05a24f7c9f113dd3a363b7968099970ecc1d6876f161f) (q (ReplayFast.packedGroup 6 0x24a246cc21f04d1229e171932e905f0c5cb5547f7923a42c450a47e1acae06f23d3c76d12a25b0a303d7652f1a30122f5d4f102f64052196c32d083516e68e68e8a892b12ac0154307843a414a050c21d12c900ae01595710056028404042c3937a462c8b742778bd60eba050c0a100560c1c09e87a704ee0eac3fb840f058509de3d3802b24de04f4050800d04ee097418383af085a125486887f7058a103c2d185b90abe07e445295212cae25522dcd5790a323b543f0952109ca05ec46c4495875e10b43d3802b027a028413b825d060e19dc0358659070202e455d8d4525b65a644f3836d092a0f9420791d52ab63b544e985b9211d125693784950652181a3d3c02b027a028413b8043025a51cc9fc805700b2010c93783af085a1e9c0fc9263286e223ca7947f7895e5b1a3d3d3f909c706ac9f74495896653ca050c27700560c1c33b93db01420eac09e8495083610ac271865d13ce1dbc49f4495805612cc937813d27b60c1c33b94f9092a138e37389e70666575c49f4495892a4342050c02b04ee097427180a1058210ac01593db060e01ac1c0813d24de0ebc3d385bd0fee1d5c3a995b1201e559c1b585bf1de658623fbc42b142e10aca908a2d0abe16d478947a7a1a222f4b4c96cd114d12568428f872a6d028601593db04ee0974183867707020ebc24a80a101721e9a050c54100d602842af85b50a32130c5b387a79d66441a050c00d0141125686884952d32463a303c00d0c422622271c02b04ee19dc20d84b324de53ca161c32f13cd09de015825d04ee0b04175874d095e0ba40ec85c1058a077c02b93f9037a19d424f8685001a24ec4c487530cf61d5c1f282350cee01ac14a86590702106c596907f07c615742ad893511c2335c5548ac917461bf4271904b1b2232f46598843197109de015825d04ee0104161813d20ad0d46021855d025909de01582c704fa097400682fd060e19dc32c84af0cea127c13b813d20721574ac381c307564f6c09e832f068109de163827d04fe097400682d1121208d403582950702389491181c32442043402182ef12c61d5c3a68753144e139c09183af005259e4027831d28ce15041a8860722da45c47818fff04ee417a303cd05200211c4803435192122cac0b187a30f4e1fdc41783511c3a121430390191e2a39fc83543519a0a0d42712c2c704fa097400682fd1c4a257412e83f727b626f41d788a51cb2146435383409cb3157c8c74e2584ba003421782ef124e077c0f183f71cb24fe44de813d075e0a1cb3c8ed52ab649b428c85bd1592460471285632309396621784e71f5a16f409e83af0abe556cbad4ba39592335c47989030afa2e8c7e44e1d9e1a419480691a5006e3f1a13bc0370c0e09da09ec013027924267dd890920312d9e6a292db2d26067c5b3932a99fb4684a5f9066965b0b0483d841a944f010cac3949901fa1aa250bc36d07961d72183c02b2d5a0c1a453d69325b6229c6a244e39fba341486d43d188560cba183c49f095e19bc015805d09c601ec02180131a1249bc040825d0cee5394298852b0a66146447085bd0b7e32442ee8a1722720c1ca9b83d1066a278a50bc5dd0faa57ccba6827d03be289a496c27f20ad229e0cf8f52860f0b1ca7c830729e5138e27186750cde2096006903889c700ac02e807b0026010c257849f192253942ee851b075e0b6493584e306691e4687796f91c5d1c5613483b28daf38cc88c847322390a963ea94ce81431b0c452898880570a9436b86df0dca1ba401582c1165a0b1400682950e2a19dc05084af2b7e05ac24f96670bfa184c46689fb21e64384777841b011a56246728790814302846d24715854a1b5c36f86e50dd200ac1608b2d0bfa0034289862d0cee12bc17b85c10efa106c0ed89fb0eb91b5e1528f5b0cee127c2fe84af00560b1431886130dae33f42ee86110c6e08d4a758ce70582003414a83af085a229c2de85bf142624b438a966708365d7c1da90f321c2562440e8825109e1f44962891b1f7d229eb3396032b7e361c10587cf104635ec87046d7854a3d6c01582c1165a19dc24f85fd095e4b6c31885dd0c22184ca758ce70c460b140068381075e351421685550dae229c3d496fb0b7a16fc5098a17125a1c5620781bd0e2a3d347ce95211ff240ba50bc41b033e285c1e5813324522eca67ecf591dbd2cb62fe8ce7165a0ba437486e503b2469a673c25f0b252cb62fe94eb2e2e0baa1ebc55d02550a967b682a5165a40a42898bc50dce156c2df83d6965b3db484983b2854b00ac160867520223db2015d08b0bfa00ac31b890b2ba2164c3b786e9095e17040ec82ef0a2605ae6b890e68143362423e8cfa8057422c2fe800d0cee00ac3b786e90dbe0eac31680a102d612bc4c284b305ee17043be81d503b63c8c9c1971f29e60d04288952c82d7192cbcb82c703b633f405485c120c22cb2050c4b305ee0b1c13e83f7056a5d0496b8d930d020d02015c6772116097c2fe8f5b0c6253ac25785dd0c261844259849f01420b1c851800d075e10b415285bd0eba429c72c975f1c3a599c163829507ee0f54673802b1dde4384879958902d65292853c49505690a9645e90a721ce0a9459f93212153144483684e4a14f07dc24a83f8a14709f41fb82b4854b0a9439742b5a2ea45fc2398e5a854b0ad42aa82a4a117) (ReplayFast.packedGroup 6 0xa6cb378fac92eb14bc300913b0ce2108414d84af207a25d289ec25b0b2e0eea867ce132275432e865937f219d44ee338852f2243108414d90d2a23b384c5e251198bfa432488c8e131e72099c6bf8eaaa23343242fe852f0baa19c42108b8b242a0d1c10d80fd0b2a09aa88bc4e7222d1b3e7fe86cf2089445e96c84ea968f06541dd45d988422d1a29ed26327f206f2297c53d0baa17642fe84b3095e445c17b81f928ce332c1d7874b0e9e04f4937825d12aa07740ef852ea22f180429e85fd222e09a417b921d075e58cc11082d91c26379a88bc6010bfa38b67e28bc4974317f43008bc48a7b17f479c84af174217f437886010bb217540fc946709661d2c3a4874f093e566c944813d24de25540ee853d111242a496c916309d638b25d0c6710c0217f432c84af1741444e02182749743002c3788f391c2e56fc5d0851b197f010c040930904cd2e865668ced197e33a42018ba0a21717542e895489e7309bc1224b73838a51e49fd4b718e72502cb83452fa86e14ba5b7c3170f2d2db60b792c282b305646904b6b827655bc0b54b698eaa3df46854ae1862e3f1c48343bb87762b825b2c6bd2781295e09c854b2819263e068867f0606263a1ddcb6907320eec5b7854b14ae2da409c940d0f4a204c4838b7087770eec52b49d386fa55b21ddc3bb16e601c45b88b6b16d2508c09a845d2ada3ce21ddc3bb16e22da418b8a5687770eec5b8867d16d50eee52b83bb16d51e5e0f880710aaa1d9c1d386738ce64c6a1ddc1f100e2034c80987970f261e9441f83bb09822d9422e88bd0aae274c5b6510581a6404c4638792a1eb140ca4c50ed8a0604aa873c015004a04b26f2c64d1bc918ce31989b0954f2a9c1544f89957a3e2244dce0d113505961cc816492670c049d48932a1cb0b04a8c50df8ed609ec37750dd8bf6452286bc13b05610cb61968420a1ab0b2cbba8283083543467fb8d05228509e63068278a19b43846828fe28e6f1d3439b441fa642107a864c081048943062fe83c31a4142f65e2804326fa434285bc4ef1af5265e2c894668a47162c26789970b821d4429150b5806e082a739c4e71a09388623e8e72976f299c5db8e20a16732fc6458cbd156e238c5984e7388de39ca857ca670fba38aa60ec76d0b4219c44e149e591c6307247dca2713ca23ea853c5bf241626ea851c50b0a1a12ea622cc430c4a31127c3c72b0e4e3e1a849c5572a4d0cb615f832ca11f1aecaa7508b8d1a0c6a49dce752dae24ea842d2010b6a5a7a387c8e10b6a17921f7c4b10e7108be11783ef0e1d14be1cf837e886314bc21841038a5e040a347c68f221109e6169805504f1008e2b1802285671cc45e682b2a0ff169c833d06509ed2d1e14d8b46a0cb080449e87309edf4b8caeb97a09bfb37f47b74a318c0628c2830c5f92b06340282fd0c9218e11bc86550538e121cce3b68732a09725c4a3a49cfa88a273c12d4a01931611b214bc297140140e633b8ea1097540462348467001e5bb2807d1bb1d2e11cc8ec4c9b993609ba806d12f208e0d0c7d5472d8e5a4a9a800c20500ce00a27ffc6871d353dc68a1869d1ee138fe3988e3f0e713fd603c89511c213bde6ff833f1c75379e0b5949b1789307e77b8ffe8e5f1cbc8654bb9aade516a500ce691cee11bcb7d47f3a5fe5d0413447dd8fba573c5dc4429885251da150cdef0fe60a84500470f983e0fc45b4458780560b2a2b4d2ff2cba0bc2051c107014615a42c34131a8f204c22dcc70f0b712e7e7fa8b9f1bcd3fe68228fc98bea17c4823470f9f923a5423b91d68adb51e496782910e1e15b27e4c475090239da28fcdd90a3e377a7e3c6252ead3efe0c8858889cb10c4a9a84e49f774a4c1b6974489a70084269894a841f22f4107429f853e35327d7c13b2ece384a7d6cf81246a26f247cc8f922e93e1e33589f89efb04ec709842f0eb924fe201936287a30f4449f4f3baf2e3cea7acc4ef21e93d4e0d1812685330a641774ba5974a2b9a7a2c4f1227d3c8e023812c9e270e1c6494a618af2298247dcfaf23f1172e17885cb11f53ad61a291489cff0d1ca8b92149c03002c700488f83c2223a70ad427068d2f062a08bc08d0b1a1475a4d918eda5b0a612c00d1c292dd63a48b7493ff2764789417d804a05f24ecc57713fd0d7e2a5835e87b339fc612406d80da0f6217ec00d05f91dce3278d908ad7028c2b5420984121dca4e8c20713b126ee2ae89d0907308144dd46ed8c2620e2341c6ed0d05223e0ea888e901b153440649ad87fe26b2336c0790cd92dd63a98b749e27114497549ff88a227fa24bd3210e0e125ca9145eb8bd617548174f0d986656ac6274f03868e54ac90a4b8b868e48d490a40a7850e029a1f4c3e917153bce420933e92f70bbc4ed81df1e89101e4bd81c087df101c11783ef17113b7e7e681772d0539fe1fd83ef081232a272cc125024600a21f0c33307c20cc2712d21f2291029e053837a9c3b04ec4ed8e129c0704ec1758e1292271db42c789129b230b948574cd784361dda65cc95d05d92e8ea0b82250eae25ba554c303155d0d1e5d18aa920160d1c7a54ba3a276380c7fe4b678e963df2596c25125e20902554c349068a3de2513ce5f1d210e8696d83a11a892856458832e937b463cb4d903a884f24d428a406f8ed210f4213881303a201ba484d2792caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419425d4009801a104c20a808b000a53742df876d0b4a06f406180bd01220aac178807d05b60e5c35e837d129a002422281e885e300343b6873100a61c143818984855700142d289b684535cf44df4091801a48cc1548d03085a0df44a681e90616099491580088117169400284ab136e022c3938413082a127c99494dd0b7e1db404885fd11920abcac292550c6a15742ad86dd0c8e5aec259800d037a55e42f681df2b863f82048c5a5000a12ac4db808b0e4e104c20a94dd0eda024409d89cd04523b54296970513cd08a60458415095600142d285ab11c257f20bac08f03790246255808b0b4a00144db872729ba16fc3b6809113165c144198531079a1f5446640918b4a001425589b70116104c24f932929ba16fc3b684b30cd619c400681bd2af205d4048822920fa14644e295d70d4e1a7c15584d706f50aae1d792330ca108a62af8b670a7e549c4f34091879a077c00686710cd61c9c3b6855d0ab609ec41b84df139a0244aeb86a926e22852048d65713cd022e00285a50966070a002c005093e001424d800501161db4a85929d207e104c967408b800a1694048808b0e6e128491082cd03830bb4709408b811648f4002876d0b4a105409d8e130e620bb404f893c8117022c3b685a503824b8c381873083831db42cc4091811604343b685a50e2e1ce439881b30e0e1c0c9718091016f43847ac910281230624114858910da208477790e108824422045c005021a53742df876d0b4a1c5c0c484e72c4e51cc09281230a1a022c6c68091082a068c96780b72aa22f3439887552ab641949378019013e26ec234835503820bc41bc8e130a8608d4114858910d221b43e988211ed20aac77082171d850aae220900e8453062486d9101210e2ec47af41c18e621d546ee81c104510a2e8618edb164242ea114c00d0e62180c22392bb0446384c73590ae838318dc7d78eed1a06431205bc49f000902462d2849f0e71022e25381b30e71001600284150b4a1ce433b800480a71134398402386fa363a002d4dd0b7e16940458023038205d4002876d29ba16942818fa0800b1694a6e93290116008c39c854f0b7e0704338817503c20244002800d0eda014c05b94730f4e21047a68229075e385205bd58718822a1c58480711be637e42b18df480a716940118739095600147c540238b4a001405b81a301224ca4045854f29ba16fc38b80530e4e1c1438184bb21464b8ca5a804b248a54047e685d1027a0a444198ff90516008c80e8e90804740b482380231f9d0a2e80d903108f237d2029c5a50eda001405b81a3001a153ca6e8731095619ac338828b1fc604ec7e28f7d1c3a284c029821d12fe26ea145ce131fc502de2178e131a4d0246045806d0116153ca6e876d0b4a024439890a30e0a3f344eb4091800a153c3b684ab01221c9c05b9523003249bc7e682ab28e60a2a05bc4ab0016599c0c485a529ba4ca42a780050122068c20384ab001602dc7eb44078e4e19c4335800d0eda1c5c410886d080e1d74509805304f60ebc91984e70b123fda203c82110da1c9c255800b0b7e1db438b875711fe101c2c48fdc880f00342738f8b29ce3f3480a80ff1daa3dbc076855b2eb60ebc3be40b7800a024439381a30ce25374255800b011600342df876d0b4a02dc3ab88ff19ca114c2738f8b29ce3f3480a80ed0ab60a2e1578dee816f19c4335875d1426014c13d83af2466139cac48eac8123022ca6e85a50a9e16fc4e781c08117169404540058b4a0014045c1b309661ce2002c76d0a7a00842d294dd0b7e0034009801b080e06242a780ef027a022c39d93f100a6111406d80051dda392c33882e71961014e3a887570e6219ac338827b1fdd001629e8021003653742df81890eda153c077813d0b4a0034009840701161cec06d82d101f203fc9f88717088a1f5429f855f00a604ec7e28f7d139a08d438287030976261492285ef016e092404880051e61092601b94c9216902de38b91e321560016002860a80a7110c2c28249016e1e24427828b21c642040298e22851721c414542499dd23b2c77182491dc9161601b80311b7d0a2e765828b006e1e3405b4445a8161dcc3ae428ba106421c2b18584811710bc3ac877b16d2384c145803700da355467d8d3f016e1114028808a8a7b14f42178e131ab514f6006854f29ba16fc3b685a50e2e40f425d8ba10cd619c43ab8753027621040d188ff0a7a139c7e694e72b0e548c3be945b11931ba4157477d8276516c3a98757055e585c3be855b04ca4efc0a588c88a7b068c09d87530eae00340c4853d0276599c85f90cf12da140c2ad90148a7b14f448682af075e0eccb198fcb04d1433e09d96670ea61d5c85f896d0aba26747e695872c2e1df44b5952304ca1aa49df887892db04ec157896d05524c64b3a50bfa17642fc01f96df08a540f6a8094dc974300342a7932929ba16fc3b685a5097619ac3388ba103821c9c4e68f87142609ec50d82af0abe0ebc91984e71f5a323c00592309f5b08d40408250991f34148a44ba18312077c0d189cf191e0bb47098fad09ce593c870803f174208d448d87cf0f1e02dc77484ef1dc93eb68668235174302045338e2e944f341451384ef08e6471a4bad4af2722358a297d0cf0c02446429785fd0baa25d434093f917423f14b1983af0b72427435d954f0842) (ReplayFast.packedGroup 6 0x12b46c482950cca58346824665846a02044874651885610bc62e920f18ad18fea5181e1036623da31ed4db0525185e286812a8c1704f4a8045ef8aa257022e5cd0900b609ca2d2c5fd2dae169431844458eb61d343ab8c48813b027422245c98aee5f045ff45ab82f21a941ed45a58dc61b74624458581f63d4a2b5c64b1e660a422a7ce7b14f9150e0f581ef160d14f608a8b588a5b275479945038e960db41e844dfa74a228a25bc0a9059d114e09c81eb0af62db408b8698869b3e5429b431b8276261a16fc5dd0bb623f443e85c0846f097c78b42158a0640ba0adc04b0a1a4ec2059c0b3217103b62959740816b17e40058795122102ce0ad90591fd208dc005831b223617ec4888d050f9e1e3c41180b3225e12cc24f84af1dea15ac89191290492038485b84f509f6062471d9125224e3d94021924281673fa40ad90590636446c48887cb24ee1f3c411878f0f8e1f4c42782370016341401f82df225a0d34250849d1dea44a4bb190b709ea13ec8469125224e3d9410380a5016a199483085c901da02cc003821505a20c044d39039158103b60ad90591fd208dc07083031c7652fc6a1911e816b002c6b5871b0afe445405a80e11c76010c07684e324850d367f4815b20b20c6c88d89110f9649dc3e38827046e002c68282df225a448c925834d096244a427d871b0afe15e47b29115298606cc84682bf07750d367f4815b20b224443e59277001617ec89192810f9e1e3c3e387d3046e3bd42b58809060638eca5f95b5223d0c6e0ad90591fd208dc00584ad0956126c2548ef5225e448c8948d010bf2190404682490f8e4184413943c85bf056c82c8fe9046e0b7c88d84ab095a126c8978ef522461a344bb42df8c46056c82c8fe9046e002c4888d050f9611fc23d847109ce49dc71d9127223e0174040826709be44bca5093170d92448c2af849d0a5644a49fc89d882b73fa485c800b02b644b412682df069a1a34897831b1dea038471d805b0956446c2578d05225213ec9fc8f64869b056c8968fe921720934229911b0016246c238911f0c3e1f3c41184b71afe0d3225bc15b225a114c29e911a88a7114c2a7431b895a0c6a229d0b90636126c89186411fd2056c896824d18f2114a18dc15b225a446c23885aa85bf3fa485c815b225a09342fa800b096e38ec296912f0d1a0b7c88d891b0f9649dc940912308e2447c18d808085bf056c89690b90a5a44bc25b8e3b041a3fa46b68d690102097488882df08a712b477a42df8d1a09342fa800b006e54a49bc845318f21f3c3e586cd0d9618f431f878f0fde1d1c059908b0fd2021c16f431b896e38ec12e815b225a42e4296912f0d1a016c7f4824d0bea002c30f846d24e2533c15282d1014a0c6c3f687c92a5258ac77a92151eca0afcaa5452d8a5a12dc71d815b225a42e47f4805b049a002c48d87cf08e2208c88f861f27f20d3225bc15b225a42e40058fe9110a1f3c3c7847f0a86446c8918585225e12dc4d18ef48b0b3fa40ad912d2172002c44287cb24ee4c5a0add0b90b0a3bd42cc815b1c7515ae77a856b1fd116162d285850b5737c488f458588e616122d2ce3b0b3309840404585895a446a2a1c47f0a85159e35e8ea882b73fa4005824b01c2056c89785672236246c3e7878f093e15ae4d191228acf056c2a7c4ab225d14b6255911a82b703847f4824b001600c42fc94b12c961f3c0c487870f1e208c059800700ee056c888825f2b323c5c893847d2235056e7f4803102a23d9409584e710e6056c296911a8a87126c88d453d88fe38ea296c3850a1a449a1a6cf650ace13e41a68471224e531c88f44dfaae23fa489690b9049a002c255911b0bea11c488f805d1a2234247b28ef5093e448c1248191095e44a226bc68100ae003c44781a924c5129e0c8824888a7340463c87c90b9253ba221c4131d2a39a423d8e8a8827104c23e8f90882746e424091b0880f102c1ff8b54879b3b54a9043979daa363c6c94391a1a624bc7f1430ba46e3db2155cfcd25d1069e7b9839b07322c720bacb431b8e3722074c0790ed618b43178f56812f1d9c369408b9fa245d203ec36f143100263f081c2800b002425685a501165544004876d012e104c00294dd0b7e06f4aae81df0e621c1403e841505da384c4f14097800a169425681c280fb0014a6e85bf0b4a105403e40918bb6174c223407daaa605d2004c08b0b4a002439c4069875e01a41d9400980121054045800529ba16fc3b685a500fa15742ad86e90e6208043aa86a30122238425d95fd034e05dc505945a80fb00340048413082a022c00294dd0b7e1db42d283af076610b4398809100fa12ea048c56b134901f60d380c3017a25340489551179a1cc43c1807c8123086c1b7407d86fe0bac5ba801b2f2900262098415000a53742df876d0b4a002403e81bd0556024407480972d6205de2df830a812f37c41be88330e5226bc2ee86170c36184c0f18097088a11a4bca833104d614ac02085ca81d318dc9698fc52d15024600285a529ba16fc03e81bd0012104c20a808b0eda1c5c0c4855b012203a40408a3711de370caf6839105f6554c2c4886d1042221c6bd860b212103a62d294dd05560024045876d00a618bc31686dd2aa203a44a94091ae821a0a03ec1a702ee022c3b685a500f90026045876d0b4a00240bb81a700fb)) (q (ReplayFast.packedGroup 6 0x3ca24dfcf0b0322464a278cc252e9a076416f4493892659f427891e493770bd45e084fb23e126de6c484f91b4926ae0c78d4c934b23cc532857b15ad25de1d5891d139121c65e6954e83cf17e4438409d83ce027226bc63f09ad25b62bd8b6c89a7004c26946ed8bfe1bb2356c63f0d59257e31f895e92d71db410045038eae140a4b4c3ab0101148e2ab85229137114444d48eb8eaa2dd2115c2310bba08142e88cb90455032602380c9035218fc475494f8baa41ea497c42d1bb9219e205886680df0c4c037436f885a0dba487c42d1da1243611a8b2c91ef011c6e248cda1ce28ca443d02904dd1be696b86f890f310bc5774741950a1d021cace4b1dd9054e1ca81528d9b571c74546c3a9c621e2343c5a12da115ae1d596f08a6b15744a4452d86fa22f224bc1f307fa0e6492c92be8863164420789aa851f0a3414880931e65023e04781590b4219c444384ab0b7e0a3c09d8ef3060a14cca2d428f8b42127c24b88870b7e12ac2ab81590eda19c42b58df108621b32047c08f051e427409d81590a590a3e047813b02b2192c14780192ade14b6255945a811f1db433888872966192c103808f051e4d943848a130b7e14b2047c671110e52cc10385bf0d0e0b84047870912a2548c113852c811f12ac2d0876d0ce2221ca59864b040e1cd43ae8a1311ee023c85385348d0f05643b686710c96081ca768709142623dc466456b8eda19c4a59864b040e27e434386c30e1214cc2df856a91ff424c9524431a966192c10394852e3e17b44f087090ad648ac21848fd83d607b40f78a4491ef221c2df94b30eda192c2d08735011e286c25581590ce2081c74489c902762432466c3af246609bc7e290c491933cac01684f11e41228e820888f9e9613c481a4159a966221c10385a1000a192c44787570ea61dcc420896b0c1e023c20b815913d5223ea59876d1192081c4a7864b2182561438489da910f52cc3258207111e07640fc84af110e19c43b684ab114623244a793e12e02561446692ab1fea435c43e83c713c61a045b548cd8ce2437cb8048c9a966192c10393652d761c24ac290c09147221c2558671223a192c1038e530da23ce2447c8fd110f14bca8c48858a62427243ec677095e105c4204407880e2fa41fe8b6290db4c341374821a43617b411183328feb192c16087f514691fb6103947929ae060a343c67112a227e2323c6470d0d1fa629d85390c3611aa3f0c7fb04111e9e0f983fd2d66236a3b8c86d077d17161678da9059512e627984b919a1124eb3e91f0805b0adc7cf802d1f0a11f423d87ec856f3d2c3b88f93005a3e142e28de3056e11fc2398fa91f1e184c2498ea709621e9c3f08235049e18dc31a96491ee91f866828d6711c1124e15b8fab0b8a124a3b8c5c51bc60adc7d5802d1f0a1f847d484731f1e184c6f88f5508ce08ec250849d0a563a9c4ff8639857634122e2c5c51d4e18e46a98f8e8c731fa47d4802d1819171600185b5056e3eac7a582bb0fd23ea40168f851a0a11c44708f8f0a56539215bc02d1f0a3d8c0058f4b0b8a0adc01586391f5211fc238847b1bc63e3c7cf808104ce1dc46828795895e238231cc7e91bc600b415b802b0b8a3d2c7b1800b1f0a1e547cf84731f1e242c1328771095e27fc68242b790421fa46f185fd056e3d8c09d8d250f2a3e7c31c85a510e618541328fc490e7254492a4821856e2084133802d1f0a3ea47b18f4b007e17ec00585c504161f3c411847108f63e3c7cf87711f2e12bc85b8fa4904302044108fa8856f3d8c15b8fc48b8b3d2c7b1824b049a1fb215bc02d1f0a3d2c01f85fb1ec6002c11a820b0f9e1e3c69284b31d4e3414257849f056e2f047c98f9f134623240708fa91bc611c42e28f8e9043378c3f0c02d0fc10ade7d28ea71ef2070c15b45c5ad5a003469284af1f4a4a2464894e52dae3e1c0028f79056f0adc5a3402d9e96126c7c984a91f4a12ac7d584ad1d4e00b42e288708be3156c84e402d805a1fa46f185ff046a08ec2c98f548927378c4048f62805b17c44108f4b09563eac0168d010f8e209c15d8fa90bea124a016c02d0006378a438c08d1a0225a432082bb049215f4830486d8bea20f441387d1110654943139280805b3d8c01685f1895a3a9a016cfa9005a12ac7d5402d8d1a17c4070802d0016366c410c49b1f251fbe168901e8fdb378c7d487e98fd200047c247e9810208d413082631e963d8c7aa8f7512221f1c3e995b51f1e52fc10b82d106aa1f7a3f0c47f1f09124e320808d0492418424984a90afa3e923e4c33b01651e9e0058f628f2b12ac23e8f848f1b156c87c4789838644f214fc00b053d1e0e0ef81d903791df60e183ba8e8f078c1bd8a0e8ad35bac2b4473b8ea648ecaba406980d2011c0108127017a01a6023855d0c7e1ab4286800d278a371403486371ed901a69e2863f001a39640d081a924161ab41328047278a18fc0068e59034206a4905850b0966552c39c8dc50aba1ab41c0806912fe09a47098f5b0d1e550c5758c4f152230f409a8c328e6f09a41d6468f8d1e440a394ce2522c91b36a2d88fb2bf91b2e1ec818a8d4b384ca2d469fa432431234ccb9b105e2972341d1351c7a11dc899463f9a6a1d3c0ed96390c7e10b41d794910ef60834374855d222609a231fc63f085610b470a463f815212b469d863f0366) (q (ReplayFast.packedGroup 6 0x260250cc03914410e7e01c839e871700e41c548b1807222c24ffc039145d27e601c8eb893ef00e475e464d807219324f5c0391d35278601c964e939b00e44e649db807227e2360c0390d81275601c8b24938300e44e042af80720aba4e5c0391395272601c89c8878700e41e142b180720ac24e9c039241520e601c8838906700e441949af807226ba4c5c0391315255601c8954939f00e471b49c580725e524dfc0392f4126de01c8d40935700e4bac49a38072494a19bc039066d25d601c94de92a700e4aad493180725c0204cc039013124b601c971e925700e4b8249118072561247ec0392705220601c9428909f00e493147f580724aaa3eec03912a51e5601c92508ebb00e43ae41e9807207a2267d413099e5aa23bec08104811dee27d802c874b299c3ee83a51c911d6e01c8eb900423d02362d5530d891d66040945a8eab07c49ac474fa7fe3092367c1f3273d1a7e01c86e31bc9199601c94e701b65d62328c1eb1e3518fe2e0859b0b4604aa31dc0110042028227cc01109f118ae207936c8487103c1214609874e49a22fbc6f30c5e22fa2f9c1f90b3e4ba49ca9023038513e6010892c814302844c344df8b7616fc28d44b780260c9c6f644a58756274a219d4450b2e1df2217d7070e0e1c0c854442d87ee090c14d442b89f200b21fcc2350102091a1edc3f9076f0edc23b846f1c9d0ede8b6847d1ca10d5e38f8c250a250ce697f814320010be6025952a859b09f484b42bd8afa1bf48df8810853f07c4980940c850b1044829426d9e923cd43468f46848709f41ed81df09bd08fe367903a83cb087482b41db84fa0a14b5d41678d3e434a03fc54719e500e601c877b041a059c03f8265016b0004133407f885e01fc05a803903ca10b41d78d4503b65cdc38c96930a9615746d241db847e10bc0b3807f085a0ebc70980b500721dec106842b0e9e076c13484ad0dd20b3cbb79295083508fe255803883c323f40cf8ba482cf01fc2178512816b01fc217851300721dec10680b504d2116c2e980452a3610bc03f875508561d6c3a787591c2649bc14982cb059212d4063892a816b00e4a49807f0ef60834216842f1a8a144ca9b82650aa2529c6d2407f8cca349c01c849b095612b42548d551ab2342c0f38d568073356c03f80b5007210bc215816729ae1dec121800b0c1236242f9842d03c21a341d786c90c56220443f87d124ee24443fa41e182ce1dec106842b0eb6078401594ec83c300e4217842b02ce535c3bd8243001636242f98d131a66366470982491a0a0b3c25d811f09ce54f46914167816a1d543a787590b0e3df205ac0390c461dec10682730072188c3bd820d085e09b4289406d87e22aba01cc06d0072059c05a807f085e10aca6b81e11aee343c0058d89085e19941678d2d0bf634141248677095e2aec2bf8d7883c307841678677138907863bd820d085610bc16794f30032144c01593f904c902d60b382c700ff02a44e74039807201b46c4842b085e353469f94d71aaa01fc9b294a3051a3564685863b0bee0af421586651a4e09248308405145501fe03f863f016a06ee01582ce816b353403f8d4b1a3a0ce46a4407f80fe00ac25b8d6480ff0a5403f82f91ac901fe217842b29ae35546c48d651a4e08fc2fd8248807300e4138806d03b607842178d65053e02a40dd82c70776384c17c4039807209c40368d890c7e199414f82c702ce35346938ce51a16356448d87cf0f1e54cc2578d5680731964036827106ae18fc03f82cd021a36243bd842b085e199421982d3181200e469d8d0f076e343201cc42b085e1dec1698c09181617dc01c89bf016a34b41f6897488671964036827100fe362469389bf1a150d5e32c827100da36240ed81e10592359457580a903760eec05a82f99356346a05ac77b085610bc16997631816302442783eb0f8e2444696406d80da356c2178167016a00ac33b82f929721e54b52953685f310bc2168a9305f23594054800b1b1210ac20d8357031210cc2fd8249094a367205ac1671aca02a4215842f059609c4a6b89310e5a359405484bb1b1202d469a8db51b3a1dec6c489110f9649dc3e7878f0aee10bc17c800b0492268c92580e30606194470485b5136d24c66b280a9085e12ec2cd95368feb4a0469740b58ef634d46da80b51b39059e2178e1280db059c21781db03ca27546ac87f51a7e18fc6858d891a4e17ec332803900da082c3e7878f1262062468e8d490856105c19d802b218927566c481671a4e17ec332863f1a1600e4036820b0f9649dc086842b085e26fc69f94d71aaa0924a4b924a937f17ec01c820b0f9e208c22087cb24ee1e3c3e3884f26f226fc49841678e9e18fc3ac87551efa27542bb842b085e276c015816693b710b42178a930a2619940058d1d1b121dec106826506ae276668284e722250d5e3bd8d2906ae34aa4eac63f1a2a27546d5842b284127566c48665001618fc39689d51a6a002c4ebcd0509ce54f24eac75508561d6c3a78759085e24ac3988d310312106412482cb29ae365a0c7c18f0775273e31f8d64938b10ac0ed81e103760fda4dfc1ed24fe527c6d089311ac615fc3b089f728aa51ea0a2c615028906560ca862f0c5a169c7fa41958b4e1dac39a855d1cf1063e0c78f771d4a06547d1419383223a3a090cfb70241063e4df8193031e) (ReplayFast.packedGroup 6 0x254ca308df1202254841d7923303fd0c9610f874e851f3fc47f985631fed089e3c2826683ff3ff40c9c02d01230d0c059408d8bf23ff2024c0e3001a00142d0876d012202340249245001e004400984ab0e7208043989551088e1c143848953082e061c0c981d728d2089c2e241938eda1684006870502a61c242e0807d0abe1164a90975b06dd01f6381800d089a3ee448785e9075601f20a9c615198e548478c81d70b821ba42af408d89560232077ca1314561864a42895d06521c32046c09101c600342d0876d0e62111c38283790c2602342ab81490e810236002800d0122115c2d08bcd0eda1cc4384870301c6111c0a995510e0a0d7411183a5051e0de43099571046a1814100835511da064c28a84ad0a82168439c80050eda1cc43848417052a1c14aa882010e2e0b2c901950b064a3f8c7d98fbd28221f643c7808d0b8a02144928ec0811b50443eb92770fb20b444c380ef011a17342e3866709090236a0881ff0fb221bc2498ebb011a409a249c5890b02245c04681911e7d12163c0885120563afa1d2d5170ff63f0a192c32528221f643e987810f8e082c2e185f91e625b2c8f68cff23c50c9683b85f904161f3c3e5878f24ee199c3208ec71e9e414483780e11165064e3b6800d01c6115c2d08bcd2aa21cc43828709088e054c1ae8223051e0de43099571046a1ce400284170e061bdc1008e77032612b42d08739000a1db43988709082e1c142e280210ff623ac93c41938c460a541f2835501c6003400285a10eda1c5c22888c509f213c413882bf1f861504a5a8499063a480c242882d100a0c941d28193092636ec6e781911bf1064e6f081931b95124e2fc820b0f8e1f2c3e99277042e199c3208e04874b2e345c78a5b17122dbc57243798b4255443b680e3001a111c22b81530e622f34382870906ba088c310973704d10d7600683b301020aa414786150c3e089c28988e6851f328c1bc802112a5054e071800d0b421db42ae873f095628342b581d704021cc422386150c261c7c38c870928d2545c47688f48123038c00685a10eda02440a9855d0956283421484470c5a0eb20a9c09101c6003400285a10eda0124095845b248a004425587390e62111c3828709123a105c2e289e3098a18b446c409181c600141d78153009204ac22d92452166004404886772bfa3aaa048c0e3121a003400285a10eda1ce4398844701220f9438484170b8a124c1474153875e115c05a923301c6003400285a10eda3c0c1f290c50016054c1ae8951123a0e94249c21f04c90e9655f8637033615548b185570a1a4274a30435d8e6224c433b8e930749054e0a98d190a25054e0f08a931a8a4b6c2aa835d02a6045434c40b580f6020402d80b488b316843b685c1133e157a22ac5430775042e08588c886cb124c0164229986e30b46258937151506b65fb8beb17bd042e8b5909520c1038e22a800502560d9433885a10eda1cc439c857b11be1c2400284170bfe55445e6845908aa17542e985d110b6038c3758497124e01ea071c5d10ba617542ff86710b421db439887090e72001420b857b11be0d9442d95510402116422a81ad03be078c17080d910f60fe457a8a1b0452042c18e80e300f658ca071c5d10ba617542ff86710b421db439887090e72001420b857b11be0d9442d83e504021154262828f119229bc5e78b5517c6038c9234af58fce01ec24b41ad8ce216843b687310e7215ec46f85bf0ba2174c2ea85ff0e12001420b885b035a554422c82ef073e51843b68201000a168439887090b7e0e2c03d485b85260064010846b1d3249bca3043658ce216843b687310e7215ec46f8709000a105c22c84550baa174c1b2829300423a6409789e286cb19c42d0876d0e621ce42bd88df0e12001420b83e508b211542ff885b0196076417080d90b820fe42a08af500f609a4147836514de2d549cb8af695eb1154483c0050255216e22a800502561684338955105de1db4398873913c63aac345c369123915ee33885a10e721db43988709000a105c25682ca835b17fc33885a10eda2f341008455000a427442d9737025642743f38e93035a3aac24bce93098a066c1dcc11d00590a3e33b82cb0d165074592828f0772241c24b896b14e9125e2d0876d092e25ac5ae4497862e09c498f86f70e610ee63b48677283a2f4c5368b5303da0c5c21d88170f6a0ee44b58bd6851f1a2c59287690cee50741478bd315ea29b45a985512e7d0a3e3b485a1051e295451d8a7102da125c2bd8a750e0e5c1a147c28f0a7b24dc57c428f862e04ac040853d051d2c9633b941d0e2e0a5453b8081038e2bf409580711b72378467c8dce920f19dc1658271283a4cd45928677059609c499a8805101e5074154967b120e07bc52a4b25900a203c6018b5f0ece07bc5a5843896430454016428f80e2374201cc039051d25de01c897695df00e478e45a580721692439c03910e5138e01c84e2955f00e47994229807208a203ec03900f9282e01c8a0a8c6700e4319434d80720d320bbc03902ed2a1601c8f868fef00e43fb4a0180722802532c0391d9d040e01c8102946f00e47ff4a358072326a50ac0391429285e01c8a16946700e479d44e58072139247bc03911ed28be01c8fb0834b00e40d24a2b80723f2a510c0391e99260e01c8982943700e4b9e49818072)))) (q (q (ReplayFast.packedGroup 6 0x3e2a2c5c1a3035607a201ec55b05ed00ce01f8032805f00f401d802e8883162c22049a7a80a239a4d2c6e9296a12a425683470842070c20c8179054524469608910933f384c2194999adfa18da4aec7670ec633da49fc2cf1f8a10ca34dc69b00590f2e3ae83cb12a5249600d92d887eb0d2c0164187830e0fd248ec5fd04dd23ce47989a50afe298248bcb3d196e337ca6c8cda8f3f4bfc13241218f1e1e7c0c88120921f031c165453b80820b3a29bc1df1c81129e29d8537028e4b5a124c5f905760922046c90f1c9a12ac8b58f75095245940468ffd0006129a487cffd095245944879169095a17fc780849b22ae12ac8b581e7046a164c703490f895245947ba85f504a6129e24d9157095a3c04253800b21890a461ea829091db55445e687dd0c61239e095802c91b31b0425d48c98a8e2352459c8b30efe3932459cdeb2afe373a451c383160921de1338d7f04dd0ea61d48b01074e2fa243ac38f05b521a659783871911216e09c81f100e24412428c661127d20f63748e26906b13843bb81c48c1b03f4a2342198c1a0862416c0811c5520ae65b8ac7062e3372414c00b01c253520d2c05700b2069205cc943017120760fa8d729037144449690a8871708c42df838a8fd30a6c210966e8fb31d4435d8a008faf0b3c3e8c2cb081e06dcbcf47bd8836376421046d79c66400c36b477595021dd423e84771ef5063e00582cf0386063a3bdc77b1a091eee01894028f7323f474c4785934e4b9432a8ddf0d511e0602193f909c6049a3bfc34900591dd66ea846f1bad1dc634082328b1301049379613103616223a7c82f2d6d01b61f287410e322bb418a831300d91d067e2936d0a251c6638c8b5507e22f3a38cc3fd202d1c5690e871486eb0084193829286db0db41ba82648def16fc0f446679c3e34146f4410b8062042a19bc3750c3a08c400d833681e70b44079895c8c430044834405580aa1dd2302c0552ea917a602a948a81bf015406f45cd80aa21da2e3c0550f71170e02a87ba83a701540e945b380aa1dfa2d8c0550f7916be02a88748b13213c6844583841237b214cd2ff0531027e04f89d304d1027e74996d303d2027c06d458180b24fe22bdc9e306d23aaa2b5c42105363614210829b23290bd65e082f513761dec7cc44f58fd211a2277c3ab07a1133e0058924891f2a440388b10891b184c4cc974088cb288c15244418a461d2c3a484ce857316440bd82a383f206f212bc4d727f101ee427807a814714ac23480a30b7e26ba11dc24d1a09072e2ad876f03f5015669b80551b6e072c68384ab1b16127c6cf84b31a2e123c413881d08fe36cc2398d95095e36b485b847d1b4603b46d341cb80aa36dc2558d8b047634dc12b8d9f095e12cc6d68d17091e209c40e81cb216e13d43bd8da32e66369a12bc055093e36da11dcd9500aa36dc2558d8b0b6616c4259849f1a2e367c247883508e220a46d985fd11ba095c69e405580aa34da0dcc8690b05015602a81b91b1608ec2398d9484770a8c68b82bb00aa00c42d9823b1b3e0efc933883d00e65cea11dc0550372362c23f8db30c2611f46d382a31a2e0aec6f8849d08ce34f46d6852b047634142778da285470ae43e388272e520a8a15cc055006217e46ae823d8016092c10541b9837212b468b41b980aa126c6cf88091ab90156683823d1b6606e46c595b51b2a000c02a41b98372345c24d84a90102367c6d6823503cd08f60dc8d170572362c254849b1b5a367c0f38235047a510469e42b98372345c01b82bb0b660ae46d6849d0ee2367a15cc1b91a2e0ae43e7882308821dec2388d111b290ae6b9381b9837212b46c541b983720a8e2508d9e837301040dc85b30b5e1904246883d0fa2000c48d41b98b6616bc14a82a3057212846a38d7d1b3e020c25681b3037219040c48d8b1b5a12343bd973080ab16cc2d884711b6655c46ba85991a7a0154306846510561f44680891b0692345c14a86ad005913c60388755269e057a24bc2db1d920aa2249d437073d1216ade901888b33dec23a8f8288af386422b847b1c41115e22b847708ea399222bce5d23490fa64d7846880db01b452e4379aa6e2c641bc839918c90f760e8875486f3319454d8b1903e20de421a88170f3601c48098c70874b26bc96b437987fe0ff463d800516f90d7633e933883830e641c18b22830f308420083e882a71c243ae410b8bf24c8c10540e39fb643ec77390f703ce43c205ac045016901f609d81c08093012427380e30eda4914009807d021619dc9da82010749042e3b685a1000a042a03ec76d0b42001403e810b895638fa03ec0050092139c09585a106ca01f43b688a301c64914009801121b2003438b8677276a1cc45e69551088e254c38287030c26054c83281870ab614fc31b83af2466078c11a89630526042a0c3c3650c2a139c2af86e90c5a2a9c0ff407d8b421db403e870909561cc203ec04909ce038c9228013000a04ac2d0876d06f20e94451807d082e21044a9976880fb0d74002804909ce038c922801306f200440c385a10eda19dc3988e7900a6038c00684472aa21f9c02484e7248a004c008800f0b7e404403e85e902960eb40f4821f22710de6002896b06f2244a1d2c0050b421db44df83dd2b960de633b841686bb012427380e3248a004c22d8005025616843b684ab2aa2) (q (ReplayFast.packedGroup 6 0x54008800f024a010c0258047002609bc132861504361f5c48e8d210ca2103c29c846d0cd3156c50e4651858e53cc325817913f620841ef4539824a012c0218013081e1dbcb58848513f21f2215ac0150022003c72c84c50a26066c2a882b5076614e401e909c8a73010c0258f6d2c7a5bea15ac12506fa010c0258f6d2d62121438f83450f9259cc15a4429824a010c0258429075a0b6c28996b10faa14e413e8e148a7310a4289804b00860054008800f1cb20eb416d84c5033615448b196b1213a14ac0db872888530054008800f1cb20494021804b008e194421482cf0376247429c96fe88531944021842904ca0ebc37482f68ca30494021804b008e09bc1348429037517662ad9470885306ac0d180150022003c72c85d913aa185412f842905c219440f44429824a011c16584291a41194612f8013001e052c2fd81cb24651766021804b21310c2eb8d830a8a87144c13782650c2a08ca29cc04304ca003c1378615046610a4092827d0c5e07ec8728e148853010c137800f04ca18541198125008e0b1c21482e7025600f44e044298ede049402382c7001e010c13782650c2a08cc3ea862f03f608d4005804b002a004c17683d10396077c3868a19083606dc214872921a2452451395ec88531f245d68f8b2ac603844fe41fb920e010c13782650c2a012c023801103f63484106c59b0eda419a0fdc1250aba19dc21441258086012c00a800f1f8a04ec2ec8595024a18bc3168183038618744a8876b0fba0a443fa89a303f61f641c38668824b3f142ec89e50b2a188c00581250776150c0868d032b6e10cc1068faf03b2060c2aa81c310a614e2106c00b1f8a1764adb84330b2a188c02183af05220994106965e8a735e9c29c461d8d7a18bc3ee45d980863f14137899f00863f1413489e5024a04ec02580110bb215043f489012a9e384c30e87670b3a2dc429789d08bb33f14021826f075609a410683810016279409283bb009604342ca8a0d0bb2553c14886ab0ca204dc77f4a0d8aba27960958005127d267e3688e12927f070c0c1859491cf1d445088a2106f520365488b11189e2794628476785da07640028e930e7e04aa31fd77f2375148e3b5827b0eb911e671f8420876f383475880351e790c66506916484531dac5774183801608a40c1831903e607c45414183876e1d7c00581831a0611e46148c2f0c4a577442243198632002c0c18d03076e1d7c11485570a461ac440688e92bb9148e6238c2b0c4a0b7218cc229076e060c0058d0322c63f1409d852303e60ffc6b982dd231e1ac43128c470632384a291cc2f0c4a47ccab895dd1d1511e6a1c82dd1026189462287a5023a16b454643b7830656da15bd58b11cd08a60c185552b6d060e3b783b728e607e417b85a3007a384cafe909d023a0adc88981831d2236f48e98479070a47e20c1c13b056e28bca7395fd001a002c2bc8523095a126c025818320660f9411445239f8a04ec00582b7145e444c72f8f6d00e218bc31689a30e162a2a1dbc00b07760454205876f005a04ac2ae83b7022a102c54183992ca61d8c40b87b5015a2a2c2918a890adb152c0b443b782561fec34087170842002c1dd813b00e24f149fc96850b36384c31f8e5503b215f417782ed045237c42b6898d076d0c661d7821b24d65d6c48282ea8523002c18c8a7e81af3f1409d83af1f5e086cbad86c701ae0bac3ae86530521165600595d5161914e60058c2b2c3e311a219c7670eca30ba18ccc13062e306213ac7632e8e5f020e1c00b1e1906fe0fc85a3037d063e03a8a52804f070c013818f018e4f6a0e1c0270d5a063e2558027288a0b3cb9b82750a1a141c2c08539027a143c2ca94711112463a013c4ab004e12b42548a9a804f12ac13a96c9133e00b405a83810002011400589b3093612b425484c3038624fc167818f046a09741dd8e13158e10cc75782d11f921a340bf803b0632313c0138c4a933f02d42558275008a547c09e8509086712b421982cf130e267a113c22701012b1e8cb8f09230646440f3900688670b3c09d843295370b3c219427584ea00b4022951b095212b40e19445059e562a13ac04504e9142e2879494830f061c61041a58a160692540c4e72b0d191e273969f25c602da30cc6190c8d298609595591ee92976ac5812b1ee9296e2cf93f0941b1f248204999957e15540cd492383124c2a3c5c9991a4119a63348dc0820f02347fe801b2e3608d40838eab0016323a083cf75020e17fcb10810903fd041e30a84e70f163dd400985fb248a588417d81070b760bec0f490ad124616d46e0469d9ee21a747a249d394922d0459894ff167519a6a4d89228bf717ec33481d706e6018c30a81e31162052c4e983330d421754a3a863093a7075c0f188b1066617542ad86308bf719a42fd82611c9a07fc07c861513a65404b0d914908e645524e9d1631be211dc8aa49bf83fe11cc23b9149296a458a37ac6572ab20c5c50f45fb8bf619a47fe45fb8c2a02042fd806304620dcc0a0866903c6075c90a90c503fe393437a800b135604ac125804b031243747b3964b1e0117ee30a806304620dcc0a0932f0cd2139c86281ff1f8a17ec8a4850d0bfe012c7c48e0e8bf717ec01f861525de018c1188373028205243349215218a1bd4726823d0f9e11cc41192ff2b123bea4ddc7290f92) (ReplayFast.packedGroup 6 0x253a3c4c18910cd0b1e16387888fc33b7c3fd406f83e601ba3eec7c922911e9e1cc87a685bf1d2416f44538a8e114a3ecc381154d014e3b580528fa319c454247b980f2307213cc00b04f11e16a7287f28df31dbc37c435188563c9a081c1d702050696040873727f2016c13380810e6e4f6c00293f900b61e1427184d7034a015c09e82c70c9602041a89725206d1e162d282668e6f1cdc9fc87850d02138c015800509fa0df41ec90d28f0b4fe402b8059003200ac06447378a1a395a201c2af2ba2169436e89cc83ff00b4059833d03fd10065808a7b17ea216c5fe43eb957e2f9c201800516c207bc60187690f0a100c0028b6117ce10041f58bbd276a2f6a201cbe7180e1cdc3dc84032f1e32d45de47b997ce300c3b48aff03e61e1621d8be718061da453c934517e51cde6038b6118062f9c2028a79126e2fca394c0712f96074414f46af8d0200443f0468594122bf22acc3dd281914e6ab88e2e8a672054449880f0fca205c3cd87690cfe22aca3d93bb0921141620c8005082d0f2e1cc839b169d0f0e788916286fb24fc7e28e130786086c1be43c3827604944c380fd12f50df63358671000a384c7e2813b024a01e4a95897b043e0ac41d7921484d703440fa87692dd224cc40786230fca1abc135401583ea07c459a4011852a0494025804706fa00441e582cf0a0a11842998015078614e2299c04b024a011c1e5837d0a0a004414a80130a6608d412f976d1d3209dc27390cc8a735d7c8664533802218da282c505024a010c025800f25ae05aa1e1c235076500561be83cb0022010c368853880230df4025802b0022011c00a8e9d0786011c16781b728e100461be8533008e0b3c16580112f3610a4b5d87f48a73011c167804b0fa114ce1e185058096010c0928bc487870df402382cf05960494021804b0022003c37386e90dc20f0cbcd8bb90eb90f0e1be86e9024a010c025800f1772011c167837d002a3a740d581a30dd21b9c37082cb0086004c3dc83c3213a14cc0f482e103f61cda1e1c1250086012ca2d401586fa011c16581250086012c00a8011000a14e4140855924ca592437485050dc255441e1909d0d0a3b6410f83ac8ab30df402382cb0022012c02181250a720a0400a876b146215643b580110e521fd4383893c8e530804aba4559802a012c3b5804705960044021812506fa0b3c29c82811462572c36f88d88a730b3c20882cb0b8a5e6cb35842913922f121e5c53906fb0f2c021837d04ca011c2c38013002237641978e99043615621e5c12506150df602581250796161c02180470026516c3948dd906fa0cba394c3cb00860494025945b2d161ca45118aa68e53010c09283cb00965a2c1c983cb0b0e0494021804b008e004c0078bb92d16516c39482db0ecf288cbde47298ede1ee21e5c0470b0e0b2c09280430096004c00783cb114e18dc38f8e990e52072ca4d4729954e43aa1e5c1250086012c00783cb0c6e072c6f343cb8c6e049400986e30dba3cdc1e5830a8b0f012c02185870e5218dc3b38125001e156ca4d87908ecf012c02185870e5204943afc90b02d51ca600a85870bfa010cb7f866f209600542c380430bfa5bfc11a8295024a012c257849f0396157409585eb016e4332327c00f25ad161e0258043024a09bcb458bc528b6003c7dc8eb68853193c32987f4861743143e48fe2856b29b45e7831717b1095611a8254841b0e4c47741fb83c62812092c1fb008e049415a804b085200ac74e8011041a04aa0fdc513085207ec0868011008e010c092804b00560ad400981bb0bee0c2c1b885872f36097c11187291be2115a394c04b008e004487692650c061e1425d430baa420c2a2fbce990ab3178c6ef430b8a260eac13486231eb617141854539809600aa282c559025513562c988c4885307ec21486bd056a259c095442988520aa4021804b0c6e07ec1be88ee8853010c13782650c2a07ec00a82b50852348435e876f025625042ae85f68853049402382cf03f6010c132821b00220b2cbcd826f056a012c00a84290ede18bc09590a10aba193c45f442984ca086c1378f5b1bbe49c497f96b10f921212185d2db1a8a5a4c0f08abb03ee0e843af885283f704940218047001e0c2c21484d504ca09bc30a823303f6348415a8e9c89ab0ebc214c539024a012c015804306161354134876f024a012c02382b5025615742148e9d1cf23faa26ac5390616049402580150c5e18b436f802b056a04ac26a8e6f0fb913560958539024a012c023830b0b0e06ec01586df002a106c3de85e7156a2614354850509aa1946a8584ba8a731dbc18581250086011c00a800f04ca09bc30a862f04660ad409581fb0aba3a7433788be8853533c22b430b875a0c2a12acf2d04a90c2e092804706160b2c021804b0026003c16d8429246e0904289827d065e4b5c7b38a7714da29ac8b3831f0d1a443a214c2db024a011c18582cb0086004c00784292e360904289827d065e39347b38a6d14d60c7c4df910c88530b6c021804b11dd0c2e0258043001e0c2c289804b024a00ac021824108521f5417595d115e623ba214c51300960494015827d0582385215ac429056a0054008800f1cb20494021804b008e004c29c83ab0376161c015953d081e068c0d587d70976027c10d828109324ff4936837f04ee024c3a685c08a73))) (q (ReplayFast.packedGroup 6 0x1c5c0248677276a02043428e8f0e32071c731881f033911562cd947301021a145a583b31c8d0f5628980810d0a166c714437781021a14714435f980a0d7c5ff816f17ca4eb457e435f8b3629dc2208bfb17e20d7c84e845f21d203840408e7086bf2fc42208bfb14ee0d7c57e436f8766458a135c81704d61e6c9e843498d6e1aa217fc00f003208944b742938d321d3c5314239a422317417f8ab083d714ac492949c837304949d841b58bc60ca414940f181e2158c26681b8819304f43c0403b8d1a005e0058016806f411c01d9283000603248dd803b27f200b40da91fb0b6a00da064cd090077032401d957103d500ee01d805d23b247f42568471237500ee064803b03d71dfc8b5403b819200b479881eb237608e40c8803b2ae247f488484c92a521f3c3c7849b2982478a11cc4a923f507ae064802d03d60d248b541eb80ba4764ab8847123f906d627d81a989923412064c05b20ee015c02c801b036a45ac11c81eb2376032454081a91a09032602b80590036006406482951ce654ea0f5c1b5006e016ca5a8272836b00dc02e91d9003655c48fe84712a0246ea01bd109208e47d400581b51e6200dc00181eb0e5a46ec105846f0f9e4764411805d2b124fe431f41eb800247f48fa847b08ea46ecb9b91d8836b342402e91d9095a47d423791ba83530654a2241998bf259a203cc079138506562c58680828f119c23485dd1249047e3098d2081af2c3406b8c47002e2a3442d8c3881af2c3461780d7002e00f462687971519035e1dd81eb002e30bc5468399028e10d403888170f4e1e6c9ef4017823e005c0ca8c4706de1db406b8e12832b30bc58681f3023e3134358854d0329005e00b8e12832b1f8c47481a8802f047c62680171f8a335c62385491f8a005c10d813b05de078c1bb8c2f151a07d49e087510d564efc9e7811f189a23a462780052a0e457a08fcfc5002e0eac35e813b2782384a00bcfc506de001400b811f161a06544d3411f875e06d200bcc2f07ca0dbc00283bb0eda06d41c0813b03de105c384875d002e15dc2ce858f1886312c08f81990f5a1ebc4308811087249a439e8c4d12da1aec623401786de06d41d7813b0eda1d744e486b90d6e5c1c4a4852f03b2005c709436f989e060c58641b5961a06d46178c19071a2974617838d06de311c2ab91630aaa072c626436f985e0e342a591630aba3134617838d151a25cc61c41b5961a00140c18c4e83530eec0028c4e834306840d481b517c62ffc53a8405126e2fba0dac44117c229cc5fd8d61126e2fb20d4cb5b08822d720d0cc0108822ff205ec8a10b99026643a82a880f706a40d083d500f6097412f80bd2da6086c04c836e817b06d40349471075d01ee0d081a9008e01ec1ea8269095a011c2508069036601e40da81a928e217041d7874b0e922334acd80bd11ee22f4bb690a887ab0ecc034808107aa1154256845688ab02f403481b300f206840d4804711ee26bc9d88f23293203e4b38846d1dba51a41d643d58c6e01a40da947080d301a41ea855f018e0f5437481a103521ab425683e91ed901a6063806887ab031c034804703520f54219cfcd0cc90f7e7e2945a87ab011c9d8855b21110f4e3668e6886cb17ac7ce42c7859206cc165425b805208744c341af8256195c016414787fa0fec1dd40c389d654741b24039818616d400286e900720abc2de8e3e818716d43748039055e051c00585bd083211e41d784c9109a06bc4f18a65064e285ca2480c310f5051e3748039055e566492f8f5b0b6a051c2ff94b5095a59842de841908f20ebcabc8a17198d051e49f81470dd218dc11a976d2ae21e448818fe30ef63414a3580b6828f1ba401c82af0e5a5664ab890e1028e2134734848f203241ac78a81831051051e8db95091c0500e6ab89599007204ec1ea85a504b6384a01cd5990dd255c401c94eb0b4a051c12dc15905d5051e01c85a5000a1ba431b84af096612ac11a9571028e1fecbaf941f04b643320a3c159058d00e62da88ef0dd23d6c01c9543288a22fa01cc8d911de1ba4bb695991eb6188c1c085b50b7e1a3c01c867b0ee6598436289150866128499081470c8e1dcc3a983d3070207748e183df1ea20dac3f98c99159e33b467588e313a5051e4af80690192051c2af4433a88a50fc22a8c4f089230ca01cc6e92b3216d434785bd0b7e23644778f5b012600e45578391296a10cca2284bb101a3eec24c443380d2011c9d8827687ab04ec00588ef0dd218dc7ad95710c4615042df85bd007256dc2198901063a0f547be836d052234e42ca4901827623bc3748f5b1c2616fc01c959905de077c04983df0ea2540a477c8d915d623bc4808c4f0b6a1a3a480d5991c0523beacc8e0315d61ba4311838111de2a3c61d94ff186123be57585410b6a0e043478a9115c230ca46cc5b50e7122fe37487390d1e2c446088a9118a2263c62748a789c62c9a037c3a300dd1c463e4916286b31c441ac40ad881602b242dc54b10b50cde3a583369137003c5d141e5801e07921dbc89b076d1eee3b4895c8c1307e452d423d806208f201fc03f0f7512de01084b689a707cc304410383c6040a012c02509a511062ab844090cf02045db445188a2289a2a7c5a70a9d0b5e42082d690a72f3476c4821a0b609423f9d07d0a350a5e2a0829689cb24b427247e98bba) (q (ReplayFast.packedGroup 6 0x334c05893aa82b307b421a88151126204c3ff866b0ce2196409a93390d263254655867b0c4a4f7438489db0a463362061c2691be2279c478870f2bfa516a04ec0790b4200143b68069011e00ac0c3826304ba04ac061870f210a0bd40e28e131c0604ec4f389272be625ec442809c818712cc015818704c604ac12e8671001a1964afe80c319221e14b56898b0c361f4414640c3801a0b5c1f28a5f21fe3acc775407980565b5c03483af00f20dbc17b87e708420a6c23382c280f301a41d7876f00561b842d2855b0a82390cb6b808f08ce01e420c842102f207e42d184b305620854a7380c9136e032c04e82a111f6035c61a8c15266e30fa03cc02b00d20ebc047865900f20a6c095802d0dea12bc25985970ad6297a03cc02b2dae156c23385a5011e07e425982b109fa444c3654069811e00ac061814902b2068c03c96d70b4a01a40d7822329ce4fe4235818a844707e415841af856e002c8694079834605642a080c30292061c1d5808f00560e0432c876d000a19c42d0807912261cd409581af044651a4384822f005a23fc70e8a1f2ab2238422585251f8e33520d1c159018605243638187011e00ac00681a30eda0014338866b0b421c9c3e88417093e16fc9908305054e086c51542a78d8e061c1d582770fd223fc5198d8e8347061c1d5802b055e030c0a4808f083210840fc85a3286e12cc310878329ce4fe4b1980da80d30a6c1ec81f909fa50dc03484b882b3030c047926b05b23b54a93858d093e4c82061c1870756023c015800d0702157c59f8159055e12bc24f80c32bfa068a061c2f5018617ac09541a38a5e12cc25783e5001a19640d1876d000a19ac393812b142624ac17a90730cf6297c50f883b2ab1068e29796d708321084a8c846702f21c3419381f90c42255422b41598346061c1d5808f0abe00ac12f826306de047c0ac8e0302d5068e0c383ab011e157c0d1878508ad068e1d58b3f0abe04f4ac389bc811f00ac0c3859b093e068c01c85570aba023cb6b8467054e1cdc28c893513cd0a9e74986a483470074047802b054e068c736837d06de42f2153c02b1c86023c2ae801c834700ac0068187054e155c2978e6d03461084335808f130a41320d1c02b05ee07e400281a3075e5b5c41988bc854f127c2cd802b001a0a9c29790a9264224ec0bd8416854f127c259859b0056157404796d708ce0a9c28c8935176604f43f982b9083d0a9e015855d011e5b5c23380c906bd081e21081f9040d023e24a82a7055e061c0248325011e49bca91941f078e4224064878513cd0c9633586710092125415382af0e4e167400680050eda061c1d784171452284c24f9321064a086c30c43258e4e215c2ce800d000a1fa413487f3090a4fe2153c59d09ce12540028d91087e210402486710f7212cc146c7030e1219240c38235064a08bc709828d1faa431c1ca8d04830f0f7c33b83b307be02047e2804906ae19ac33885a1000a003482684cd0f72244c70885dd0e12191c0c382a6899b0ecc00683df1f8a01241ab87e704f62734b2e875887bf0ecc24a86332dae1dbc04087e719961b844ff860108ce0f7a247c05d140108be117870905350d5eb1e83570c6d121600d86810fe511d62ff96e088ab1dfc24244458e0a1c0c4c2844c881304ac32b8f7487e70fcc03a807314910fce53883e180e22bea1ead59905e90ac625984af0e4a06f2103c5a9037a327497d401d803a00ac297835707560ac4103845707aa19ac0068e5287ab390c3fe867907aa0f843ed83d905850f5609e89de85630074015852f06ae0dbc31695710dbe27ac09d816a803b00ac2978357003a0dbc31695710dbe19ac4f5969102b21f5200ec02b06ae0eac29782b1095e081c0e3801d0bb6569a00ec52f0cf25a4472985e1003a5df44f54207840e192c72995188563081430f8309054a192c1584357895e0f541f98fc5001a19bc33a89710ede252437981d90b260d5a1f9c0810ebe2f121eac08100563f143af802b1c590dde1fc83ea86df26c422286490fea3d6a1afc0391ed90d4e23890248677580c7a1833b0dad0bceba1879e838f0bac174874d0f9906862f2817482c70b2c70140ab83420bcc5f281a115fa02ac5fb8163179604dc1c38a7703e2047446583eb0ec6067470583ad16be15047ba94710aee06dc0e34163834202ac5fb8afd023a29dc0f8835f17ca1d8ca1c839910261fe41a7831d02c60fac1d9912b24e22fea0b1c0ab17ee2bf40d0835f17ca06745af943910261e941cc811d06de15043428162833b0e6408e943910261fe41a988111116205c3da87630afe1c8c0ce95a086df1dbc57e81a117ca50e4408888b06be51c44cb85c886bf0684179c40b07e610245af8bd9196a2eea0e3c1a115fa02ac5fb8a7703e222544098859226e16445ff81cb11922fea0d0cc05000a2bf405589a6833b0bcc37d8c7881572bf40558bfb0aae06741f58b4b0aaa0dba0cec1a101562fec2ab97a703ae012400286bb21f2553c26f868125ad02ae0d0819d0d0a020457e800516be01242bb851d0a9602ac1f5855d085e19dc7e28e2681572f941fe80aa83432f940ce8c05038e2d7c2be81a10ec6071c5af8afd0272152c36d41c797e229dca398afd07d62d2c2aa897317f6155c1b7419d8b360ddc22a8b5f14ee2fc406983d50b36139c0058fc506be) (ReplayFast.packedGroup 6 0x17e6959803b201917cea659020851b35145908292835f179476a828c801b00340d7435f801a0d7a2b8c00d0ae102c600680b0888b0034222425b801a096a1b2c00d06c9148e00685228a6f003429b40bb801a02ea077c00d01dd0ace00682b28bdb00342f94181801a06022f5c00d10e517860068fc28b9b0034744434d801a0d322e4c00d0fa1171600690de888f003422345ab801a214a2bac00d0ae909ee006827a814f00340534597801a260a2c7c00d129515ae0068a288ac700344d4454d801a20da2a4c00d131114c600689848a5f0034385452b801a25fa292c00d12e1147e006896089ff00344a64029801a00a227dc00d0bd913de35e88cc83d713fc0f544ed95be32d46d7407f96922d3c03f8cec89bf2b342aa8a4887bf0c5c5c283df1726072c5cb95e90a962b9a1efc31717260c545aa882f00160eec1c0801d15ce01c44218b970ab613740958b950dea15441ef95711bb513763b784bf28ca07644b1862f2e19068e7ba81a31df243440c88a5e88b341cc22c846f08f63e32266c64d09310dde243938c8317385c3788376828b062c0a244b987464c1a253c54724e907060e08b31070e322a24bc4e71af510ee240919884d707d4068826b0875123e3ae8531091d050e00d814308d912561998b9d1ed50a0e28f82cb0506347a248c27d081e05e49b585ab1975121613e978126ad0fc608a83f101bd119e734842b1d150d0e1a1903a889700743c5443f87021bc4154442f822a2d5220fcb15022a2de220cc2f5098910362fe862d0dba28da1f7d3a90d250f7e7cd8f5c87ab47748f88f2703ce40ea1bac3751d310e86312862707d50a1e59f916281df0a1c07743958bfe18c21b8c26f07d50dbe74e842086bf06d449c833486bb184430789cd2dad0d5e008820886a73c9453743438856406219dd04506a64062192d3252f8100ae20d802a860b384c008812b1f9a07e433242d7802204b407c82d70ab65de216bc01129310b0ea5b9671065d08e611c8c57155208e465242b788fa458a158d1631eea13b48ae42a784fa28b2150ce8115f60e645ef40b18ed602c2146d1b7085624a2142c07b26b508a600e82ce844b3aacb5e830a84473aac91a830a840b0814573838315c508161cc8387170906be2c580651cb1025e04b8d5f1aa1068e34e8f74805f00bc79e41878c2a18c4074c1470bfa050412f83b30dd203a20a9d11709d603fc17a41478282097c0d1814702a617f431b876b2c7a0dc4ae582ed0d821f320a9c141028e0dc40d182e30d82050412f85ff0bfa507431b963d0102054c0958011024e050c217415384be58f41ea851b098a0fcc71741478282097c1d6414182a6051c13085ff043a050496b96b082a706bc2ff85fd030e054c1654187840a051c0d785fd0baa03a40ff8187066108160a085fb034606bc2fe85d50c2a545c1028bcd06f608cc02fc05f03290816a0e85d30bfa12c43fd85c4839b48dc18490a0828f068c31b81410bfe17f42ea941d12d602040e581470b3a1374a9e88b32b720fca0a3c1cb12d62f34b8389670d4604acadc8146828306bc2ff85fd04460b2c0e681410436054ea6b85a10975050631b81cd0bfa088c16581a3035e17fc102941d0ed602040a986bd05c60b8413f82250dde0504095804d12ca37b42df88b082831dac35e875d0e0e1b043778285028225340088228850b125c473904e839b073416d42238bfa088c142821b01d2061e10d862f0bfe17f42ea85d3283a12c40c38bcd24e20dec2af814112d64d6c3f942858346088c2cc82bf0bfe18dc0a986bd0faa089406280bf0b061152111c1a3057e17f425895511e3e07363179232835f10440d1c5fd2ec21ce20c3c223066a3b54a8b80210b8a12c447085192a6e3aaa0a9c5d50c2a1dac317932f25aa5ea400d83350e12104433640e981d21edc1028615030e50740a9825f1fce4cbc88596030dae1a041a1877482a703a43db82050c2a061c3b681a30c6e073411081af02a63d0c1d0816a844710441f78dd8839b533c9198f4282a74bfcab78153143906be31b87b706da1b1c97f833a834718bc377818b8d7a4b52074c6150c6a18c40748411040a15d46738187283a12c475084f7031608cca708b2703fd062e10286150c6215d431a8ce70c3a16d455e41878bfe12a4476415988224e3a0a3c00502561dbc006808f1c7e5c1caa882850e0a1c0c0a38445130a0eac4e7815904da1bd459b4159a01a558434689e2828f023c22783f30187020471740b1957a1bbca0385231799023e047812b013b287c016408f968232f45658071000a33ac3b181f507fe50e41cc8813102e203c3d2879b100a295c2488ce106f200f467489dd10aa1e5c1b1840d192e5b9432c81cd2eb60c74315946d195901e60958a1f1ee901a609e8e9280570fdc013401d8956027403c85a100d2023c015890701621c3c17a801d06bd02c60478079120e00ac0c395fd016211740618263007205aa058c02b00f21db400285a102b2023cafe890700d20e040a3831d16e602c20a3c08f005601a4769801d0186047c36f8039094e5d0200ec1470a5600741d740c3830e00ac047809d018505661f2822f0e6902c6002800d0cb22b2452f80b115862adc1ae8aca816307b40ac8cb3197a30a4069955501624dd20acc1ed0eda10d440b880f0f36201494b815901ae))))) (q (q (q (ReplayFast.packedGroup 6 0x72ca3a86b92b920bcc2fe86b713a2501c08f81010b8a0bdc255958d0536417a15ac11f050e040400e82af2429047e14385fd02020ad42258d212eda047c46e801d242a07fc158830b05821604462972103ed0ad600e94750d6e1ae42a442b18e2240ea143c101003a0a1c90a80c903fd0a1e255844282a70bb40ec94648203054c08083330d42177400e94751a420a1c13383f907260fac8b189991c2d0a1e0a981010666177400e86a128ea34842ea832f038a0a1c4368f39141e08b49b582b4850f0074919916300b64a0c9fc8dfd0a2e3aac04784df062e42ca080c153038a007400980fd02020a1c09e891d04de21b408388f52a360b92143c1010036054cb8d81c501fa0b6c787801d0de20ac44d9828685cb17940e041018956054c080813d0036071417284f508ad0b96080813d0036054c0e2801d05ca3d0c08f977929350b960a982db003a04f413242df882e108419487090ce219ac2b5872b2e9a13ea15ac01d04de1abc21f916313323aaa0a9c01d02a63a34255849f095e14b449a851109d60a1a0a9c01d02a60a6635e947483432cfc09581a122c5054e08f820f2eda0074255849f095e054c49a8511050f05d41434259914e4fe2096c011025902be3228399015d06bebba835683030d1c70a8125113608220b4c55522c5056e0368636828f01b41d940a99902110463e406d8a2601b40ad82f680db3f140a3816900da007474e406d830202a40ad806d1f8a104453e81af098906060b4806d028e06ec7e241698152056c03684b10a361062054c181010209640ad806d08ae3f1432e81691dba1dac05482ea84b304940ad806d04b2049c09585bb20d909660a386df02b601b4092801d1f8a0eb4a95812702561e5483681fb09620b2a0c0c125158905a63758e790cba1aec14c415b82b6051c370855d075a066c00e8fc5098a0ee409281b900f60b1c09681fb11020b3a0adc15b0156186c1eb819b028e0204374806d0be2157426281170539056e0a383ad028e1ba404083d7104102a613e818080db051c12c896900da02a40ad86e90c2e20820adc14704b2007405486bd1f8a056c2568e9c82b70b7caa740a980da051c12c819b12d23f14a3980a9098a0c442a3815b05be2e7a0adc6e91b6101b60a3825903361af400e8fc500da51cc0fc84c505ee0ee4092815b09ee539c16381fb125d02a62ad84a928e101b60558259033601b42a0854b056a22f478287e680db051c12c819b0156186c08a8fc50092007474e80a903c201b4303876107020b94ab682b5027205a40b08ecd17ba1e840e788c685cb3c142f88cca85bf17fcb1e96c1046e1fd431a831505de09f40ec82de856b2f8418b8a7284b30eb40a3418197563f1420d8258828f051c4ce8fc503020bac177827d03c60e3c16d8fc51c2a0afc15a418183023f140a3899d0d7a0bfc1c486f10102066c7d682e48303060416d8fc5028e031c15ac0810de23eb47b3858314dd06067e28147089a267415a8125030207bc378924306920cac73f841b05824994029425984b20ef2195ca030ed6106c70a4181a6ae09f4340900503020c4e07e83e2856b051c378844d1f8a0ad49ab819b05b63eb42c1842f1ee90ad60ff81ef865e0cc400d928483631bd47ba4147828e0c4c55e4147833606c40a38fc505d60bbc138827d03c60e3c04c877d01561c6415a861b03de0fc418b95d2862706c41eb819b0102051c12082e591660d4c1cc858283633f140a38485033606c41ce8af301321f6443282e4836307e47e28147090a06c4bde838f05cb078c38f839e836306c400286071f8a051c242831305d60ba433d860f01b211ac3be80ab056a160c17287610dfe2f2419783311006136c5f042e581020b92189c08103621b8c7e28147090a08ac3be82e5856a160c5e4831f06a638c2115ca1505ca273a0d8c147157a0bac17781df03b2078c43c82db0102066c8b18fc5074a152c87c80c706223d9c53941479f8a1854ae48147059606c409282c7017e1a0430a822b2e360d5c26a41b19f8a1854ae4814705960c4c05f81b086273f140a0859283633f1430a95c90c3a051c0d881ff0596106c06289592e36006c38f83328363243c7e241478c3a3f1430a95c904fe0a0413e82e305c20afc38f84fb1e2e051c74e862b03fe0cdc76a8331073e0bfc0d892d70a320cac189462b824a162c0d58063107118767e286152b921d04bba8e7f068e485470a86b7024a0bfc10444d58d7a1d1a18ac71f09a90c4e76b84c486230c4455c831315a10c4618883151985186e52a831716a918667e696370255160e055819b062e160c002860707fe02ac3b483170a82156c2ae8a7313e213122c1c55d08110d8e0cd85410156144c7e283eb07660aa43b28583062e0d8c303800514aa045436d87e31eea04dc53986af2eb629aa2c1c2a907660204585863706a639221b1c1f305ba1a341b143bd8a2609f48cc8e5b077a0074460847f09563d848988a6f0732066a1dec0ab23321a3440382ce84b3396c12c919883df29545378a6b02da1da40f78439063e0ef2115c2e905da08ac3ab85828c0301ec35745fb84be55441754389802225940108582807f2b745298555155a0e2401f8add15b622a435986250db1134e33e948e87132b741f288191582134c529403f87122b72019c2e112c500be019803f005d) (ReplayFast.packedGroup 6 0x16fc0928681024e03ec07c89c4808f0e3c001860b008e55c4688801d22120e4c15d8e01055a513a1c9c38f0006182c4ec90e0808f007403d8047072604aa1c7c01d016e01ec023861702560e3c1c9c4e71a0a43821c7c2352c7a36c2127d0d301db0cfc05940b7898e4424777838f2e9e38bc05b8235049e58f486240b7871e43343c880ed0b6a02da1c7d4b511a2126c2548083a1e6079c881404780f6011c14a884d01062baa16fc38508ea141c16f43898efe411a00cc01919c50df623f919886170f94185435d94de01d4522435b9dee396a19bc3c30409033e06780ea86570f34935420da46e08320c0c18124290ca603d87fb27890c2e188829a852306ac219423b801608ea139c55b2e8108168a480b51c9908066b890fc832f154443141658756086c139964482a718943b2855502a6226445494a882a71e743d58558819700142a7801114f9005e002819702a6007400b876b12d6059439f8e6f0b3a075c5e687311c7e1bac38187050a620eb40658049103505960248005025605942d082f482cb0c441f28164833f1d14224419782a6007400b800506220f943b5855b0aba25ac09580490b42572c50d88e102cb2cc404789371675054e00281970256005c2d08049040a188c0b2815305f6274a0b2c06d00120bc20a9c5a1009205942ad8005032e005c0cf81532ebe2cc20cfd75f011d054e1028623000a065c09581e1002e0c441f2876b263a1da440a889302a61a5c0cf86590cf62ba41008a1b11c10816029844d133a148a0cfc31107ca1dac0a993150cb219ec10082f11436238415041978aba0596a038abd01b9032e18884110ed6165c0749634802f1dac0658101002e01c42d080b1179a14e437540cb802e00140cf855b019605945cb885b172505962a0807106220f940cb88170f361d540e88164832f0e6421a40df811e1da449b91e71869032e00285bf0aba156c2a0801706220f9408a812b01be08141c08387019604840998139191a15ec1c740cb800a04ac06580d3032e00244b58974840b0c441f280170a82037c002855d025616d42df876b14c24e5c00e80cb01a625acaa889e1032f01243878cb281bf01c40b2839903a24e5a06ec76b0b42148c398401780e2037400b831700da384c09d830b0522005c00583110ed60e1c28287091efa1aec6158843184d03761028071000a067c18883e508220ca411c8115084a05b406f81cb2d26152c09c815f0f421e8c2d987af01ba065a06fc06d07020eac06f813715250ca6004806d06521f9c84e80490c0616842d5821f0ae90ca6195806c840b01b400482050a82152c194832b8c5a18bc2d08574865300143b58b0f211e0f7c5d343198092180a102c00500160eec188841100e20f944b5832917122e641958b85040a0c64a19432b80da1dac35e83ab05e216d4377432980da0c5c5d48b8d07320ca45c386bd0756259c03c43298d9e0c66a0093ec862b4ccc99a4311862200741ad431186221dac222915e86230124188855d00da168404080050e725d7c00e82a107e6386a188c1012d920014036812b07210c2e1d58b6485bf0b7c24642558e920952109c1e304250c0603d920685ff0074b2442e58032226a0f2c01b03c90b7e376847485b701b455f42c1806e3a5a15ec40505790ad67e28866855f0c04299429f803a3a62090c1f109e100d601a8120851f0c5c14f42878dba1a7a13dc3e5085909563a988e68427018427a41b1975a39320d1c00b10a1040e7d78fc481df0e8405540a783aa15ba004c1010b7a16fc14383e5014e007432c84ab0012188c2fe80ef0b4a0abc201835d0e4e0014335946504f61034291897d05be3df4095867b0e1e023c52f81c1262a2982077c0090bfa12ac24f84b3020216f42df85b5050e029c00e82c10cde040c84f80ef0e1e023c755844f2a6e4efc85881bd038206c2081c0a702020694008844b28ca4ec2004c1010b7a007400486750cde153412a801d020216f400486750cde153414382c1052a12ac24f84b30b7e16d41f280a70cb2427c75580ef0e1e54dc26287d5046a099c10d81750d8612440d140ef850e029c080801d038a3b5435388350426040c50880ee801304042de85bf050e029c00485dd0d4e390c47e800510fa541c1e48833051d002624f81010b7a0a1c053965700121c9c00286710cd639d4a8384fb11fe262c147c671003a19ac2e68005095612cc08085b5050e0f9432c8f6d01024f6c11a870f2f4605d4be181a280130a1c0539657095612cc08085bf2dae1084419800901923db2143c01d050e0d1c1be8f36850f00741a380a7003a0a1c2c393b0850f19d4080855d04ab040400e81a510da243415483632189002608085b50b7e0014721800882a707d41f740a78202007425585bd242a07fc05386770e4e00149ed81530aae157449582af1ed9054e00e812b03fd029e00e8101095e0c640ff9213242a127c2df84b3095619640a9911329ce0a1c14a86750cde0b0418580111356029c0ef82550a8632c43ea887b1eda03fc30a89bb0ae22b240e0828f08a24522143c01d03fe539c080911309561694b6b846b1ed9054e080855d003a07fc90a80c90202112c7d6830b10ee0d8a08fd4e728e61a02080c2870bfa040400e811f056a2af4a3a81cb0d6e1ae44e882db0016384c0a98c1705610b6e143801d056a)) (q (ReplayFast.packedGroup 6 0xfc119806300bd00fe13094f704be00fc6f896b081770ccc91a8106807f086c919401f92565d0473c4015800a005400f803f01762b7467b8ccf01ca04d466f40e587020e8c1c683eb1942337c56e807103e2216c8098cf30f26335c3bb87e5238a321a05dc03f003e005400280bb199a2b044c788e318de324c0a983810752335c48b885b198903060f986728177001400f87bb007e005405d879715b502ee0f983a7087a15547e3403f803e00145a68b3914a62cf41e58134803f51cc00280e5003e2d140388ace803f005400f80092211007e00a80e5007e001405d838107560304038855115822b6c556811d003d02ee00a90c50cb20394035803f000a047c5a68b3914a60e0c59480bb16220fec49b8b3c81771af4a2c800514a62ce40fa8b4d28e600540fc9645163e0abc98e83e516560aac0bc84b7277202ecb1b411f800a01c41cc8ac081cb00547179473002a04f4ac381408143047c9fc403f800a020405080e5007e37ec72640e581020054a39800517f22c0453d855100e2389c2ad840081430054a398005070202840558bf916022fa453d87690aa201c498d81d1051d02861c08005014203065a68b3914a604d459e40a1800a00fca3980150142020456d8acf0c4e154441e882c8143001401f801505ee00f4b1e882d0c4e33c442d8cdc807f01cc0c74015800a070c3038abb01ca00542a0814d03e600fc2cf94730aae41243dd83a7001e0f9420792690576204c4078859100a028406385370182162c0868e34818351cc824859f1576181c0fc82b90ac60794138882b266a410c67740a181ca00140a681f3007e51cc82483a70386181c55d8015001e0f94934880f100a103c15d80090022030416582b904e24cd467a831715ad003e004859f03f24e540af80a1001e00442f6415f8b3e07e43ab874d018e5b1c3f092c7099a428a01fc00501ca057c01f802c829b2d3418b8a528247591411594610dd207fa01fc015007e00140048abb0c0e070c0fc8011025a26ac09e807f858e0b8413286e904d100fe00280e5002a150455d81c3209200fc00883cb2762090c05982bb063e0f9c03f86b102460c5c64f975b19e1048e556975b15a501fe40e8d7303e6294a01fc00501ca057c016401581ca00140e1816100fe048c20782bb05ee0f941e59049075e1eec01f91631eea0c5c00a8b4d193e10e40a6831f2911048e55d8607038607e4016815f0b3e4a542f693950e9a003c050407f82c203940028abb0c0e070c00885a328e2519c1e583af0e961d348b180a1024603fc472807e82c3001455d86070386086c2d1810e82bf057c18b8a53023a2b3a0afcb4d023a023a087c4f928ce1d2c3a6941705d60bbc0fd835709e60afc3c140e5800a2aec30381c3199a2ce45608cb5196e0584649821b01ca0bdc82485cf06563312072c00503862aec30381611926086c27c80c70b4607e4072817b0572004427f90f503d248ec29b87511199039600281c31576058464985411582333465b867d196a0aec21289e913da2ce40058189199205cc0728139198a155c01e975b04823302072c07101a607c477e85c70b6616c424587a50f262124260846302be0394087811982321de20b0c0051582333465b80d30cfa070c65a82bb084a031c2d18b3903e2181c11a81370492096c0b08cc90e0205cc77e81d30c0a1224245880b1092130413c831f078905862a08005167204dc5608ccd01a619f40f882b9021a00441c390f502c23e741bb87a084b70bdc471904884932ce409b8ac1199a034c33e81c3196a0aec06381f10492332415c810d070e0c7c1b088010f52211c0b0815d08ee1302124cb39026e070c65a82bb084a168c56081f103f205cc0e985c710022164a28904928e6252401e8cc10a822354662424183720ee2023c0471fc5077e095814722423f1412f8e0282fb166c00e82cb00220b1c16482410836077c12f963d0c2a0044300812702fa17fc8364241803a042c2d385fa83bf0bac17490570ea6077c18940b7844e12ac8848fe3048212b432c80b71d5509063788e17045f09441b84191a88a0b3c0c883bb081608bc1c8812b028e0a6a117c1c3045e1cca0d4c91504b50646167800509fa0f620a3c0050b4e1db40048e3e8283051c0a0819101025d3a0c8ceab003a3f8c0a391070282438411a974f08e243bc6a990850351051e0a090e11d563f8c0a3823504c638bc0c881ef88fa43f20c8d0e100720a543bd85b52205051e755963d1d56278c0a090fd1ae243f4870814708de43ba0a3c6370e3e25a424a414182823aac041c01d22123f8c0008237095a12a424d905501063bba0a0ceab003a44247f1802d095a12a477791030322051c6d88140828f12b477784a92206064400e91091fc6000c0a0c249093643ca085c01d0216050407483188283042c00e831903de042c0658147018a02fc20882950bfe05041d941ef819654ba085c415019604ac20881ef0216051c4f141ef8196105406283b3248a051c05f8411052a04ac0a0c081075a1af427f837f1daa4b9c82a8a7107c2199a085c36903dd032e1c782c5057e042c2ae80490195042e04082950766042c4868fad02820902085c2a901020ecc72687170216144c1b18e6f05da0764bb7410ba21241e47e9864302150e3e33b96c8857732a45598317195d0ab637a802c81f3) (q (ReplayFast.packedGroup 6 0x320c6428c5d02e2315203ccef107ea461a007c00f147201e4526816f149e29140f08769012a292400c8a530dfa26d204aca45001e078404a8079149a28e41fe801914a609d400c8a53148a293c00781e1012a01e452686fd034628f40538a470b3614d40ec80090aba28e41fe8d4503361374525909d08be47448bc868d0836473c13e933b0c5a07940e38919026a2af2053ca4f148a1da40078a3900f2293452896af2bbe0af4053409580f229340078a390afa029a03cc0df001e28e400c8a530816293c03c8a3f0cfe158446788d3148a07846a29377267a24cc40b880f0cbe196c42387e5100a163452380d527024e1c243809526421f04521832328dd01e603c80a78032294a03cca4f148e19f40078a39014e02f45228405262a188c3138a3b0fce01e205eca470b1a003c51c8a4f14a2149c05e8a4a814f293c2c6800f1472029c528862501b6292c5c886b10daa291206dc00f147202f62208a4902564f52053c58d0ede01b403c855b0b8213640eb81d912c61e342e8862f1be2569a03cca450ede293c523867d0b1a003c51c8a4b213a01e431181651482029c40b80af2ca5029e09f86b508be217442393470a5212f42a084c3090e029c2e04079948e117c2c6800f147201e42bf8a490a6a07540ec929b12c618bc8eb4079948e163422f91d2801f00645298a4f148a0ffc0078079149251cc52896af29fa205444984d3148d01e6007801914a629141ff80db01ca01e405e8a4d0af210dc1c096af0cd202ba007c01914a629141ff85951a8a066c06e8a4d001e292407280790af2290cbe088af100a4fb494b8a41063a4d24bad400f8032294c2cf947314a2003c94a874926ae290c0b88a410436043a007c01914a651cc5288a4f0ec2003c2ab840f1496290c4a386b1113a227c445802281bb066c6a285950032294c0fc817b29a2290c05e8a4928e60374528875302e218ec5209417018e147a05ec5910032294c03c85d9017903762c8923b29a2290c0bd801914a607e4a398a5102e2290410d810f26a6031c87a81bc81b7006452986ff01ca290a05eca5100f2039452186ff02e2290405e84e700ff55dc063807e817b29145278a3d0b2a19844d6407f82f607e40a481e90b220ae431094e72a2e5d6c06d407981ca290c37f8a450846293c3b08a4b00fe29443588a472d5e19f405e807880ff1c5c0748107147a293c0638a4b01ca290c37f80dd09ce29143b08a4708be19f44358a4102162934963807f0572121c12c84bd107e22340e48a3b2c8a0044148410b8af20c9445640e9949603a43b780e514861bfc06e8a45149e1d8438e88b5117222dc42c88311126399c52689970a82291c33e934703921a543488a411476188c0b28d4481d3039452186ff01ba29142118a4f0ec22944358871d115e16bc33e8a4681cb32d406fc00b147903761ff8a4480ff0ae42c8836480f31ac42a2960a80d301fc4d54049860619fc3f5889727e622aa011c6ff0bd21a2438e40198b42002439c80190cee0064024872700d2008c09d80dd0b92157a011c3e50016006401184ab000a5d7a011c005077601a4011404982020062011cc2916122a1c03880de8033008c03c80192e3203946f8804908ae056c0b540e580f20064011825f2e3237c4024845680f30124002802300d204ac00c97192b3237c4a2d80538dea0a7200cc0230eda00140299707179a5544382870308f200642e0887103ae076429882ef075a042c031837e8033014c3b68005004625acb8387090b7e156c374804900f211a400c83e880f3180c1594053804601a43b683b3075e014c2df855f04ee1cc4aa8870911d655741cb875b027a0e94b19405380460ebc3b6800500a60cac0ac8e3e80a701a4483876d0b8207640298b3f21f9014e34d955105dd008e0348005025601e402480690eda008c058855b0299008e029923300f2012401180690eda1ddc0a6407980a601a40ba82f10541014e1f28069000a04ac2048f75002e01e2011c023000a014c17880491be203940c3811f043e01a4002812b24661a6c918407983c2298437a8079086a1da440988151142224c3e2948f0c4a1d14369405380461db4398870912d60124029863701020832029c76d000a02c4981838a804701a43b6802303ae078c0a483730b82157cb83805305e24c0c0a295510e0a1c2402485eb01d21b14176411f8eda180c2234023979a0dec3b6873104aa01a44b595270046020402488e107e60a847264023979a0dec034896b2a4e001417880490046157c0d040cb8c5203ba034c59d0eda0014024811f0026008400d906d0b7e15742ab81470cee1a1c48f87312aa241fc46f80cb00d2139406d87952f4501a6034818705d5051e0108f51001241fa08fc049028e002408f414780921db400281470cee4d6c3fd907e829b1cc47e088e0823f16743b6896b1cde146449687f28137035c005c00909920534575809b00160a540a9811f2e561a3c00a4153829a002c1c8414d8992002c14a884d028104d612f8230823f0a54a2293c915d5041e5298661149d03963b68e3e817700140a3812a807f098422594f71eb65db412f803f0442086c70982cb059e018c0ff927125fe0a5c1588215024a118425d87ed2a15018e1ba82ca807f002c130844b2eda097c01f83310176376460d403f84be5db430a8b8b03fe) (ReplayFast.packedGroup 6 0x4b7f8f5b2eda11d401c80930bfe000400e807d1212029619a83311daa004c9228515096a169c2d482cf06de018a03ec01d08ea00e40498001121200e4049820f1bb2436425a84a3084d00e600080390bfe5bfc049807d014900e604984ad0dd2007401c82cf003216f41ca82cb0bfe24c41e789110572106a01cc039016301f404985ff00025bfc052c26500da3aaa03ecdf10bfe164c11a94f7046e024c000849b095212b425582f1014a02c40ff834700fa038c717847721dd01f6a38841d1292076403e40b1812608dc00080a529ee12ac2ff8593095a0b2c0ff8dd91d5607fca3a86b70d7a00ccac98542814b08dca7b84ab0bfe164c25482f1095a185404989a503fe0b2c6ec80db290a268a049c5ff012603e42c9409381260b7c2ff9735296a02947ad834d003224fc005888921f902960498385003251cc1858421127e434a049c3850162007404980a5095a0b2c00c947321aa106c1b7979b03b61fd2052c01d095a0b3a049c0b10c6e5db407d94b50bfe0e54308823512f20074285804b095a0b2c1d7837f0bc2024c05280832d3203a207dc01d2a2e18046ec40b18bfe0004b7f82df070a17fc28594b500022af4058810128ea51cc29a86b70d7a149417c81d9093630941ac841b07ee059c3ef868281f352d4a7b825f157a501c2ff973501f612ac90a834901f25534aa3853081f753dc1c2947305f103e62ff850b04be52d4a7b80b1280e5cd41c284ab242a0d2429894730ede179c23c40f381e60d1480c847d1bfd03ce72d847d22e9027e0cc820a80d332141ff8c6a80a72a941ff8a96808f014c02380bb127d014e023812500d2014c43b809f01e655340638f0281e701a4029887701e6099430a8009013e52d4023812521ea0b3c01f84610b0a1b74371862f097615c405284cc81e70694079409f813e04ac00482c6813f157404f804700120b1c07c82ca813f5db402394b5024a43d40298069046a002c0f293bf0faa4fe49198b8b246a57b423080dd13763412029c05301f6027c023850d296a1b44182409f823e0ebc090801d0596048c20781ab008e04942c2846101f601a425d87d7013e029410d976d09fe545c0f4853704ed048e02381250b0a118487a801d0c2e04c4328412181f601a4023807b2a9a04ac07c817d2c65047e02383af01f60074034823500160b3c256807b0c020a14932812b0b7e23e4250873909ce03e40bf827b0b7a3414bad81212b66396a07dc01d01e74fe406484d7059d01a6023806d076603cc0238fad00d103ce0ad804680d301b41b1405381e6014a023c069008e32fc034804704a209bc07d80b728b603cc07740fba20e01a62da800900d203eca5a879081f7011c03482730c6e37c41324069a7f24f6c00a84e30d1d014e2ae94e727f203ec029806d008d014e023855d003224fc034805281f70c1402340f38aba539c7dc40dfa30246340f38f06818b10ec72d409781be45a2047c19f012d01d60398075001d02363bf808c80d312b42df85bd095601a425584ad011e18642e98a06811f1a6c75589e307560a0a034c019059e0dbc1658069260a048a029c55b213a1e4400c876f0ab615742df85b500a60024374909d2c8a099403481ff08aa3b5c5b986c3196a023c6e14069802201a4095408f91e6023c18b890280a700242ae855b213a03142da805309750316a2d80c70dea04ac14e405389420b2c25085bf0ab642742ae950b04d2516cb22821d05c203140298011025203ec4db40c582f626dc15c40bfad7a108411280c5017e0a3407982e5064e00a2079d233038a3dd428c86f4803f006400f80f3083610841e380c52d7a48741d7832720ae042e146814081e7007c06381b300324874a848e030281007eb5e876f02160eb40e288f501e60bdc4a484ad03ae5de400f81410dea1dd4131845881e7042c8588177021612b417f855b075a25dc37490b1003209a408f80f305ce087409982d513ee0cb2099c14b0ded047e3b785bf0fed042eb5e896906d2590c0368140802f042c00b807306b9042e085811e824315a413e8980823f02041d982a91c99042e03680c2802f005c0858a6f0156005c08f8be115ee173c5ee411f8156005c3648b0b0c6e1d9457b835301023a1c2ab884517bd042e2aa8af6802f29bc57b81f107d60b6c0558017007a0d4c5ee8df7257902660668778802f29bc57b8099179e005c5f48b551a9e05b416d810b17be045c39087b10f661e943cc810f83e20f740cb410b87d629bc57b81f105b602ac1a9946517ba4af40eb845d0f1a37da00bc3eb002e29ba04cc10b15ee0fac0058bb5021e2d5404c854b0aa22f842208bde821f1dbca3989970ab610c204cc08106a6042c389818507d60b6c04c8e270ab616d42df964d07d215cc143945a81330fac3b7800b176a29bc085871315ee0b6c1538115021e04849cb813302720e0404c8be1039a156c107410f94de034c5ee410b82162d540058cb51769042e5f1810b17be2bdc00c8be90dfa0fac16d8353010215442298be10ab6389a085caf707d60b6c53780ab17ba034c00c94730aba2fa45aa87610afa166c1a980810eaa4e747424107ac5a2c1a074c3d523e9039695986170356143402589aa81bf1dfc82240cb8d92032a06ec7dd2031036e22286530a5e271a06ad2792566120449440bd8192029e1c4916a812b)))) (q (q (ReplayFast.packedGroup 6 0x157c00c85190b3e3a72037c009019201a4ab886032e3204f44b490b106660cbc2f183c700d6342442788250b6e007a035c163028101a63bf8003001601ac102877b22ca16d4001806b040a0cdc68240559aa65ab416782cb2f36123a029c1ff09c21c3a01ec02d0696307a00bc3f9002b014c005801700aa01b4034806f031251cc00a803d05ee15040d680ab03e64c7440b879b10261e9449b810f0e52256c4ab8098807b005c00a83ed00de07e4034805500da002c02982f7007a01c465a817914160ad2038cbd510b62f4200ac01500df00642038069002e02ac037893716ad01be055801700a607cc02a806d263a205c3cd88130f4a02a4034c05500da014c00b806928e629c4037803d132629ca037c019002e0ffc53d406980a6005c00c8a7b1c8a295405581f300aa01b498e88170f6a02ac3b48399022a02b42f78a7514e211042b68a7280ab014c00b801907d6015453d855501960b7202ac3eb00a6005c5b780aa80a702ac00780170a7a005c029801916021014276405380162bc2011c023003231bc54b806f00fa01fc1bc8b1500d2319c2208c6900a651cc5bc8c63094a05bc2be80d318a6102c02a4053804631b454b8b1500a631ac00c8c6f0ec2069c03886252c4901a60118a9700a62c542a5813900d207c403895a280ff008c635807f18da189400c8c6f0ec22a5c58a8071108901fe04784e70046038c03f82d718cd01fe0118a97012a2c540f8805300fd025601185511629023e029802c80ff04e40cb80698f42318c06988c680a701a4029811d06f101a60118b1480a7008c58a805318da01a41c0807f0702008c54b81f118d6006463787610c4a155403888e31186314c63388bd08ba120c1b3407f80462a5c0f88c6b003231bc3b0855718ce189403888c280d3008c0298c6d152e2c540f88c6b003231bc3b080690aae319c3128071034e230a034c02300a631b458a81a702d1014e0119473083d008e03f80690ed2023c04d831710be482400c8abb00a650e44078811111602541498cb501d61bfc01192cd0e8a22ea04ac09b00fe023c00c8abb00d24824a1c88131142044c18b87690f12198c04a8378813701fc0478069014a026c52c8b6f1701026e00c808f00fe002c05880c1181e26444ca8c87196a026c07540c18162023c5b78068816301fc047839900d2266c40988a1154615541b340a587fa01fc03480a5154624dc63a40a58032023c08a839900d2266c40987a5014a16b455240a5811e1f8c08a8a250cc60de404a808f073201a44cd80f91025023e03f8069001e351458e81f5011d026e038818900d20c5c0fa800b0dfe0fb42908813102e203c3d2879b100a1d5407380cf039e074406683c107320c8408c815c80ff02c404d807f00d2030406d8cb5162e029407540c1816251cc1bc806901360c5c3b480710aa20e6406040b180d2026c00c8b83016224dc5bd40b180d2026c18b81f500322e0c98e88170f36204c3d28937162e02a6038875503a2236a04dc07f0032014c00781f3073250e440987a501362964a39803d06f22a7408e84a6813750e440b87b5073201a43b48115015a2a7c2f78379088215b454e4095953a110454f407f803201fc0348aa5126e31da03fc3e506222aec58f8b83154a00f463f885b18ed01a60348019190901a655081f5013601bc03e8b1b01522dfc03483e5081e03ac37f83992872204c40787a50ff22284402809506f20474253834f2aae2b5463e831d18aa15e49388c81075601fa04ac009081e03ac1f28b1b28e6320c0898c7d08823204063831480d302a45bf81f916361c5c04d806928e6167c6419439102622840898c7d0aae32d406393af012a488c16c84bf092501a658d871701620de4641855300d204740168047231d02c61bc80a916fe2c6c08e80b105ed02a658d80a918aa0e34b2988130f4a04dc550807111b502a62028b1b0ec62a84037810d015201c40ce8c2306f25a6435e896681532c6c037807d0756320c3318a250fc602a41bc410da6ee205c3cd8b1b154207d40388aa1202631ca047c6250736023a07cc7a50b5903ae5898a9518ba315c07c8b6f18bd02660a88111023603ac07380cf013103e654a801918c208e407c8b77162600f462d885b18b103e662b8c5d152a101449b8c5881c7002c60540db80162c0a058c047005901be11a806e8127329c03cc047068d01ce1a081c500f101be03e809300de189c00b8513001e07cc1d18743153101be037809300fa005c3b481f511ae189c0398513162e020441684b90c6e58f417b406f812601f400b876903ea235c31380730a260204416800116f62c5c25c806f2c7a043408b8e6d06f1024e00b8019190a1d8c03e8aa100e6144c58d83a3112231ca03ec01701262d4400c8bc700fa29a40558cb5177e2f0c052c3ed126d024e00b8a6903da02ac00c8bc70ec2144c9bb93451785020e8b180471ee901f60058bae80730b1c86440018002006449f80830161004e00e876f28e211e2000c4a900fa00e4000809303fe17fc14c8abd038a145492280130ede0f42000c07d0072024c2ff8001003a1b9425480a51212055430982cb085213ec06d8515125a1344b2e40db8002024c01c80a5121217fc3279244814b12b4254801d00fa00e404985ff059e0b2c6ec8429120a029428a871f248a0eac730407d8bfe) (q (ReplayFast.packedGroup 6 0x12009c00b000a0004001826f003a00dc16780d7046a06448cc80430096011c9d8850f018a004a021c3910d1a466a01bc005008612b401b4043800a0004001826f04d20da402580fd008e183402690090e2900de01b81410b2a006410383b92bf900de01b80050002000c137826906d2007414182cb1bb20a04a9f85d5104a487201bc0050002000c1378269005e050409d8977243900be1b4868b003a0a0c16582e31395004e8c4849b01bd003e19795110661001602f8005001e004c01780371f8a010a017c00307ea0e441258e5a80270054007c01300be007400782d1000a08d412f802f01fa00dc0218125063500de07e8285037500be396800b000600bc1fa820b1cb61f1c3e9906300a208441aa8073006d004e0018db1002a017c00e800f000a000cb198269043a004c02381af27d60ca448a819104120494865405f801e001400180790202017c1229775059209f4035c1811e6d017e00280790202003c0018265043a086c1a38f371c2a03f40d78125027606a2007c00f0a260014021c391008e00e60018200801f00e4273800f003a0014001804301fa011c0dc830103221cba021c4e70d36050201cc00f007203f400e800500860a140c84043801608d468280050072011c00183db0e5e003c021825f01fa45bc02f92350bc65db4b4886e509dd017e00196432d31010e0078039008e000c13487bf08ad00e611a8005006f002c682808a8027000c1fa917506fa396a007c00f000a01e4080941b1c263cda007c005001e144c79b400f800a08d40058347001e3cdc07e891b024a1f3c0978823092d003e75a9174800b003c023800527d600e40218037036606dc2488012808700e4007800527d60f1c0e28047020200dc0c481b3036e124428884eb2bfa07041454039801e00149f580470072010c0db840f0027004c1d74043801e001401c804d00860eb2026d2350bba4fac119939900bd010e01c800f008600149f583c70006077c13440438d5e003a01cc00f000a42c491a80470006010c51a81ab0071010e2ee822d0a261c7c0c54039801e001491a85dd00061dc41324005801e000c002803906d60da402180370b16005429581b920a9010e01c8369000a000c2899055002900e6002800f008e000c12286af001e011c001824500224ec408081b700de00e2002c00f008e000c01b8005036e010c10d826506d601342c5950901b22dac1754043801e00dc0db82350016011c021804d1c2656fc866404d808e03f407d8ffb0259010e00780370356000c1b6804702020994a2c83730086003c0db81b3000a0624005804702025424a388e131a0656fc145404386ae2abc1634037801e011c08096bd0d5e02ec3de403586d2005a007c035001e12c400f40358006010c01a800f001612c43bf877b22c9003e01b800f003a01ac026814102b608d412f800b02c624142f28d0480d70134007814100c71ba4bb68f5b2b3200740b183c70a0a0cc419a806300364b5c1cb855f0032182474e404d809a01a60018442809b002c01b800f003a050402680690f7e1a2c1b48943139501a6026800300d211fc03584e71ade5a8a034c00300d201ae1238d0480d3139c6b79604806f003c00e872d006e438411e87c70fa6092c034807d02b6097c835805121c2056c12f801d02c60f1c48285050a2e1794a9b82fd00d65db417b80190f7901f6209803680d3003c870801d0e5a00dc11e87c70fa6092c03486e92b323d6cbb6906b00a201ae0b183c70a0a0cc41aa806305a20842034d0e123720134001806904d21a2c1b48309139501a606582da809b000c7b64037800639a201ac77f2291003e00480350006003c01b8043846a09440ad8eaa806f1cb4001800b005e082c00a87cf04ca1e3c4118eab000601346bd846705ea1794215863f06a211cc24e81091012133c8de80852001003e01a8eab0006010c01b905d001d010e00188b2806b002400188b30efe3aac053824b22923c0400186392d6211fc17d95b9006a45a201bd2ad1efd00d635381ea800701a412b8003006a4854127801d2ae20b3c0c89199007600da013c019127d000e0348047020200d4001802704ae0642001c06900864ec400196b50d59000e2738069008e040401a800b00060644682917480d300d41fa80030016009c0458347003a466c3bd9195072201ac8cc803b096206ea01ac0c9032601f40348035096a007a01ac069006a0504027c4ab027a4a0c02b804f0baa1a9c4d9845a806b01a4255807d095a04f494180570282013c2ea845b00fe00d4016404f86663a64081403580d212ac00081990016000cb1587cf10de1f1c3e99283095a5c6400c804f2e6e139c2808509012a475c797907523f252fc10b8fbf006a0b441aa82830305025603484ab0002066400580032c561f2c93b87c70fa649bc09e804500764c5c6ec85f705a20c3cab2841b0e7641c2047c969065e0f1c0b1407f80d212ac01b407d816a01a2037c9050a2101ae131815a80d301a4064926f0012278c0ff91b72ae227d44f392b30bf20154b8c827709ce08ea02ac6e70be20152034c0c90006005403485891a12031c15f81e5021501a60018009019201a4ab8800b076e027c3e387d300de04f4281971924de0ebc035836b078e241419a85050bba06d41688c910a7e01c44f98517167e341467e40718012) (ReplayFast.packedGroup 6 0xa40198013014216e2009c017006600a401e80131a2200441d58269016a0a940418338807b00a46888033088500a60198017075600a400082630dca02541448495038a510c47e4029806600a42dc80290066005c1d58269016a0a9497f804305860352014c0290066005c1d5801d027a0114b9b8d83038a0cbc1998dd90baa12d4a7d4029806602c401984430066005c00e825d027a49bc02e80291a1214ec00e89f5011e0502019c0170dd200cc256803d005f011c00e82cf04d200bc6f89460807b00cc25680170dd2011c1d5801d046a1b2414a813d24de5cdc94180c1059e0b2c02b8059007a010c19780e513c63b4c806868d0f8621fc24d9277250200ea01ec4ad003a0b2c16780ab1392026407a86f68067005c37483ab003a180c3738047007a09a41868f6d054a0c2447e80ad006500f6023801707560504374801d0c06097409e803d13ce07141978dd90962010428c805f01ad00f6937801d00a9005e028803d002e0024164808301fa01aa00bc03d00120b2400b80792eea012429d82f71e050126317862d04ca0274179972f0ece2aac071403d8092005c01e80530b32016c04e40538c5e000405382650a4a03240e5896700a6070201ec0090c5e00f404680ed0d7a063415f80c903ba51d400c85b50546037a024c01907ca005c0008087018a02bc56c80ff00fe03443b0826b00921e6c42388690eaa4c4caaa8b3308de156c03e40878d7a516404385990df20272043c62f0c5a590c09e926f010d02760008095008e0272043c00903fa5ef402080e30595016e0e582f2802f005c004826f0b960b3a00bc009002e09bc09e80c90b960b2c02d803d00862b6419780bd01b6021c74f405b801209bc2e582cb0192005c02d926f027a040406587bd03fd032e00482cb04de016c20780cb019a176c2e980e303fd04062088567019903fe07f83991e2503fe59c83831651027622a96b0810b393415b8084810f036c346833d010d00d604e804b0d1a00d207bc8210761026e19780f70085017e05283b90135005e13380168047017c01140fda6da008a035c06b004501c6038802281f30b4428940338066008a07bc2d10be503b6b22802281d70b44146400380063b12074c0030685039e001833a81c70b441af40e185a217da06fce9d0045037616887d681b7000c13640d9800608fa06bc2cd0045034e27c8022819f000c44740cd85a218f2065c2d12c6d031616887de8183000c7fc40bb8faa008a05bc2d1157502d6168888681670b446ef40b1800627ba056c2d10f7d02ae168979a815357cc01140a785fa008a052c2d12a6d027e168969281370b446a2409985a259aa04ac0032c0502469e78022811b4efc011408b85de008a044c0031fbd021e0018fe4810b000c7f6408384fe008a03fc0031fad01f60018fda80ef000c6f4407580063f4a039c0031fc501a6001904080a3000c7fe404d80063f62025c003208d010e13e8022807b086c011403b800640b201cc0031f6900de0019034806b000c82240318006402a009cfcd29ce5254025898d2efa17442c7846c800b3b04001c013000a000c018824b049a056c74a40318086004c0018e2f04a6441c00090e1008e07ba009c0050029001e03a8014800b000c003826f0002001400187c9012206c406e847d0105001e0028003006a001c009800111f20d6c1a0804700d1004e0099198800f001c0188043008e002c11a80371a0a139c258954101fe13aa01bc007008600c401a91b904be12c402390e12a9a071c011906b05a64292003c01d0062010c3968047001608d401c80071e6200dc0018e9701c226e424e91e2806f00740038003006e3a5a003c043046a00c40238039024a000c0038e691b9a18e4273949907a5001e11a800b003a00c4021804700721cb401b89d70aee000c6c3820b0f9e1e3c3c383e523623c540708809099e592c0038089010e01dca04849d029e055c3d78d810b8500de0188235003a010c0238039001600d401b81250e5a000c6c3820b0f9e1e3c01d847d1e2a133c23b91a90c264b5c8568195010a248201dc043046a0074018804700720494396800b23623c9c8f88d0501c2175c27389232c9500de00191f31d2a11f48dc4031895a00c401a8001006e441c023801d0006384c00c836f1d261afca384031800200dc023898d0096000c134805f0d7e00d400091f3220e002c00e823500063a54018809f0f8e212c8fc803b110e15948eb97c52d2500ee000910700a247ac27484cb0a3a07da01bc4ad003a00d4000803d000a268401b803a807b00147d34037800200dc00288090936251201dc0051d4500d60028003009a00ec0398005007a11fc01a4073808e01be47c835b00d311f47c0403b895a013400e80050452093c009803b23350136026806f0c4601a2037c4ad00862634025804d0006188c13485f5003a002c002805100de38bc6e685df05823a0ca94868d007603dc3e387cb0596017c3f89277250239f4a6b83b504060d54a6785b880df010c026801d046a1afc240849b01d1017e00e82cb05c20c1c440801906dd014600280b2809b011c021c005032500de00280031c7100d600280031cb60d2c19f8dd2802703b4002c005095a004c0028001006a02dc7e2851300120b2c6ec827f011a4fac1728356806b004c0028001006a0eb2009c013095a))) (q (ReplayFast.packedGroup 5 0x1dcba182610eed00260238140800f00340238eaa800b000c08383991145000e0028007000618dc0048047088616e44c68edd07f203bc04480f90426003a004c0050012001c001863701ee0052004c007000618dc004804701b202041174009800e000c31b800504a203bc04b40058102000e0018005008e001c00480012eda004400980fb00dd004e04980f3010900260018009059e00440028047095a110a008c009059e095c00240038022000c0028047002603242dc4013800e0004ba580948023000c00280470022000406480948023001406482688007004c0018005000e004401f825f036655343578464802300140648047002209bc221898d0fde02ec15f802280270014064826925ae01840328194800737c4002804700fa004c03f80010005004e002804700fa001c23d847d011201dcbb695710b025e74111400fa886022a002c00f0962001c00280130896005c39c8073003203f405b804b00d21c6c0184019801e12c40038005002e0d0400080732eda3b5419a8519020a06fc1564017800a00040078013002e12c40398019018e03aa00cc2bf0176007c5d94017802600141328df10139004e0078007000a5db413181ff0962004c00280c704c60d1c0ff8001000e104405f4013827a0cd2007c007000a003c22582cb059e3d6cbb680010026097c00b8289012a0a7c48280210036084c05980a8802f0014007801304be0504003844b059e00040318bb3075e54843c24013800a001c132803f1d55003e0028263000e5db40ff8009027a3a62002c005095a426c0028d5301cd00160098017000a006413485b900ce4bfc06a800905960da46ec809b0662003c35080248033005c00281412e6e013c6c14005802600bc00b8141095201a40048013000e0a5412e97370182006480692b3000a3b4c346849b0076190494088830fa6209c67f83bf08be0ebc13b855706aa140404f82190071006600b8009059612a403482cf1bb224140678019093600ac0c4802d000a00ec0788036802f050400b844301620174009825d00120b2c16780e913ea241428b8213014a02a200bd09b002604f400482cb24de09741678141000e005c4f38dd901c20a7c482832f114a01c200bc009059649bc2da84bb0caa126405182b90a3200d2009c26f044e09bc2e5800904ce050400380b9059609bc30181ff1bb2039c937861f027a254c19780e30121003603e8003811211ec240800300fe5cdc03b4007801a01b400380c2801b005c01980290026000412f82630c5a025400e800d0375007603d8285028604aa006c001003a42b400694e725ad00360088143024e0374069800c8027) (q (ReplayFast.packedGroup 1 0xe0018fc4800b000c53340018006009c00280070002098c03f8077001207ba003c0090019001603a80070012002c002800100fa01fc237847d009a) (ReplayFast.packedGroup 0 0x10016000c040800500ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37318 : (runProg 6 (evenMask 217) (s37318,get4 s37318 0) p37318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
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
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h58 h76 h82 h88 h90 h96 h100 h102 h104 h112 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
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
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37318 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R Z7239 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1514,Z5306,Z1514,Z1514⟩,⟨(R u113 Z2573 113),(R Z6765 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3800,(R Z7403 u88 88),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1053,(R Z4787 u72 72),Z1053,Z1053⟩,⟨(R u36 Z1838 36),(R Z5500 u120 120),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u63 Z2826 63),Z6871,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4040 u72 72) u120 120),(R Z7562 u88 88),(R u65 Z446 65)⟩,⟨Z1191,(R Z4936 u76 76),Z1191,Z1191⟩,⟨Z2164,Z5994,Z2164,Z2164⟩,⟨(R u63 Z3140 63),(R (R Z6981 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4318,Z7707,(R u79 Z658 79)⟩,⟨Z1394,Z5100,Z1394,Z1394⟩,⟨(R (R Z2369 u38 38) u48 48),Z6537,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3326,Z7133,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7262 u82 82),(R u65 Z28 65)⟩,⟨Z951,Z4690,Z951,Z951⟩,⟨(R (R Z1552 u90 90) u96 96),Z5356,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2645,(R Z6797 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7450,(R u65 Z237 65)⟩,⟨Z1082,(R (R Z4810 u72 72) u120 120),Z1082,Z1082⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5652,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2953 113),Z6891,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z481,(R Z4100 u76 76),Z7609,Z481⟩,⟨(R u26 Z1241 26),(R (R Z4980 u76 76) u96 96),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2209,Z6130,Z2209,Z2209⟩,⟨Z3201,(R (R Z7026 u58 58) u122 122),Z3201,Z3201⟩⟩,⟨⟨Z702,Z4442,Z7736,Z702⟩,⟨(R u26 Z1410 26),(R Z5165 u103 103),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z6670 u58 58) u122 122),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3432,Z7167,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R (R (R Z7289 u58 58) u82 82) u122 122),(R u65 Z62 65)⟩,⟨Z976,(R (R Z4738 u72 72) u76 76),Z976,Z976⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5398,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z6820,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z290,Z3882,(R Z7509 u88 88),Z290⟩,⟨Z1111,(R (R Z4858 u72 72) u96 96),Z1111,Z1111⟩,⟨(R Z2002 u40 40),(R Z5737 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3057 127),(R (R (R Z6916 u58 58) u82 82) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4160 u103 103),Z7647,(R u79 Z550 79)⟩,⟨(R u26 Z1294 26),(R (R Z5039 u76 76) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2242,Z6310,Z2242,Z2242⟩,⟨(R u63 Z3234 63),(R Z7047 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z721,Z4494,(R (R Z7775 u58 58) u122 122),Z721⟩,⟨Z1470,(R Z5211 u96 96),Z1470,Z1470⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6720,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3465,(R Z7190 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7351,(R u65 Z127 65)⟩,⟨Z1006,(R Z4763 u72 72),Z1006,Z1006⟩,⟨(R u36 Z1771 36),Z5453,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2768,Z6843,Z2768,Z2768⟩⟩,⟨⟨Z365,(R Z3998 u72 72),(R (R (R Z7530 u58 58) u88 88) u122 122),Z365⟩,⟨Z1167,(R Z4905 u76 76),Z1167,Z1167⟩,⟨Z2133,(R Z5840 u120 120),Z2133,Z2133⟩,⟨Z3107,(R Z6950 u88 88),Z3107,Z3107⟩⟩,⟨⟨Z588,Z4254,Z7680,Z588⟩,⟨Z1362,Z5071,Z1362,Z1362⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z7092 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4543 u96 96) u120 120),(R (R Z7816 u58 58) u122 122),(R u79 Z749 79)⟩,⟨Z1497,(R Z5262 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6746,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3524,(R (R Z7213 u82 82) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R Z7246 u82 82),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4652,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u26 Z1518 26),Z5315,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2598 49),Z6777,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3817,(R Z7409 u88 88),(R u1 Z199 1)⟩,⟨Z1064,(R Z4793 u72 72),Z1064,Z1064⟩,⟨Z1885,(R (R Z5600 u96 96) u103 103),Z1885,Z1885⟩,⟨Z2863,Z6876,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z452 65),(R Z4052 u76 76),(R (R (R Z7566 u58 58) u88 88) u122 122),(R u65 Z452 65)⟩,⟨Z1195,(R Z4945 u76 76),Z1195,Z1195⟩,⟨Z2173,Z6042,Z2173,Z2173⟩,⟨(R u127 Z3154 127),Z6989,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4342,Z7723,Z671⟩,⟨(R u26 Z1398 26),(R Z5127 u96 96),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6566 u58 58) u122 122),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3372,Z7140,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R Z7269 u82 82),(R u65 Z34 65)⟩,⟨Z963,Z4704,Z963,Z963⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5366 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2667 36),(R Z6802 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z247,Z3864,Z7459,Z247⟩,⟨Z1086,(R Z4831 u72 72),Z1086,Z1086⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5662 u96 96),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2961 u122 122),(R Z6902 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4116 u76 76),(R (R Z7629 u58 58) u122 122),(R Z507 u76 76)⟩,⟨Z1274,(R Z4990 u76 76),Z1274,Z1274⟩,⟨Z2215,(R Z6182 u82 82),Z2215,Z2215⟩,⟨Z3213,Z7032,Z3213,Z3213⟩⟩,⟨⟨Z708,(R Z4458 u120 120),(R (R Z7740 u58 58) u122 122),Z708⟩,⟨Z1414,(R Z5184 u120 120),Z1414,Z1414⟩,⟨(R u102 Z2392 102),Z6694,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3437,(R (R Z7171 u58 58) u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,Z7296,(R u65 Z68 65)⟩,⟨Z981,(R (R Z4744 u72 72) u76 76),Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5406,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6826,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3886,(R Z7513 u88 88),(R Z294 u72 72)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4884 u72 72),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2105,(R Z5746 u96 96),Z2105,Z2105⟩,⟨Z3071,(R (R Z6931 u58 58) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R (R Z7651 u58 58) u122 122),(R u79 Z557 79)⟩,⟨(R u26 Z1302 26),(R Z5046 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u36 Z2250 36),(R Z6350 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3248 127),(R Z7051 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4508,Z7787,(R u15 Z727 15)⟩,⟨Z1479,(R Z5236 u96 96),Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6728,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3489,(R Z7197 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3742,Z7360,Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4769 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5459 u96 96),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2779 u38 38),(R (R Z6847 u58 58) u122 122),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4005 u72 72) u96 96),(R Z7535 u88 88),(R Z377 u40 40)⟩,⟨(R Z1176 u88 88),(R Z4914 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2137,(R Z5850 u120 120),Z2137,Z2137⟩,⟨Z3117,(R Z6955 u88 88),Z3117,Z3117⟩⟩,⟨⟨Z618,(R Z4270 u96 96),(R (R Z7686 u58 58) u122 122),Z618⟩,⟨Z1369,(R Z5077 u96 96),Z1369,Z1369⟩,⟨Z2339,(R (R Z6445 u58 58) u122 122),Z2339,Z2339⟩,⟨(R u63 Z3273 63),Z7108,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4549 u96 96),(R (R Z7839 u58 58) u122 122),(R (R u79 Z757 79) u111 111)⟩,⟨Z1502,(R Z5267 u96 96),Z1502,Z1502⟩,⟨(R u113 Z2537 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3540,(R (R (R Z7226 u58 58) u82 82) u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7252 u82 82),(R u65 Z20 65)⟩,⟨Z938,Z4668,Z938,Z938⟩,⟨Z1535,Z5326,Z1535,Z1535⟩,⟨(R u113 Z2622 113),Z6784,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3828,Z7424,(R u1 Z211 1)⟩,⟨Z1074,(R Z4798 u72 72),Z1074,Z1074⟩,⟨(R Z1894 u38 38),(R Z5606 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u40 40),(R (R Z6880 u58 58) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z463,(R Z4072 u76 76),(R (R Z7577 u58 58) u122 122),Z463⟩,⟨Z1199,(R Z4951 u76 76),Z1199,Z1199⟩,⟨(R Z2183 u122 122),Z6062,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3165 127),Z6998,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4361,Z7727,Z689⟩,⟨Z1402,Z5137,Z1402,Z1402⟩,⟨(R u112 Z2378 112),Z6594,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3380,Z7149,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R Z7280 u82 82),(R u1 Z38 1)⟩,⟨Z967,(R Z4726 u120 120),Z967,Z967⟩,⟨Z1617,(R Z5371 u96 96),Z1617,Z1617⟩,⟨(R (R Z2694 u100 100) u120 120),Z6806,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z261,Z3874,Z7486,Z261⟩,⟨Z1090,(R (R Z4846 u72 72) u120 120),Z1090,Z1090⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5707,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3024 63),(R Z6907 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4130,Z7633,(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1283 u90 90),(R (R Z5005 u76 76) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2223,(R Z6218 u82 82),Z2223,Z2223⟩,⟨(R Z3224 u122 122),(R (R Z7036 u58 58) u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z713,Z4468,(R (R Z7762 u58 58) u122 122),Z713⟩,⟨(R (R Z1444 u76 76) u90 90),Z5195,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6706 u58 58) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,(R Z7177 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z7312 u88 88),(R u1 Z91 1)⟩,⟨Z985,(R (R Z4749 u72 72) u76 76),Z985,Z985⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6830,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3974 u72 72) u76 76),(R Z7520 u88 88),(R u15 Z308 15)⟩,⟨Z1129,(R (R Z4891 u72 72) u120 120),Z1129,Z1129⟩,⟨Z2112,(R Z5818 u103 103),Z2112,Z2112⟩,⟨(R Z3092 u58 58),Z6937,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z579,Z4188,Z7657,Z579⟩,⟨(R (R u26 Z1312 26) u58 58),Z5058,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩,⟨(R u36 Z2257 36),(R Z6362 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3253 127),Z7064,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4524 u96 96) u103 103),Z7792,(R u15 Z735 15)⟩,⟨Z1483,(R Z5250 u103 103),Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R Z6734 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3496,(R (R Z7202 u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3756,(R (R Z7376 u58 58) u122 122),(R u36 Z159 36)⟩,⟨Z1023,(R Z4777 u72 72),Z1023,Z1023⟩,⟨(R u36 Z1821 36),(R Z5481 u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2796 102),Z6852,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4018 u72 72) u103 103),(R Z7541 u88 88),(R u1 Z415 1)⟩,⟨Z1181,(R Z4921 u76 76),Z1181,Z1181⟩,⟨Z2143,(R Z5861 u120 120),Z2143,Z2143⟩,⟨(R Z3121 u122 122),Z6960,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4290,Z7694,(R u15 Z630 15)⟩,⟨Z1376,(R Z5085 u120 120),Z1376,Z1376⟩,⟨(R Z2344 u111 111),Z6458,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3317,Z7114,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),(R Z4622 u103 103),(R (R Z7845 u58 58) u122 122),(R u15 Z763 15)⟩,⟨(R u26 Z1506 26),(R (R Z5289 u103 103) u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2542 49),(R Z6755 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R Z7230 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R (R (R Z7256 u58 58) u82 82) u122 122),(R u65 Z24 65)⟩,⟨Z943,Z4676,Z943,Z943⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5349 u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),(R (R Z6792 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R (R Z7433 u58 58) u122 122),(R u65 Z225 65)⟩,⟨Z1078,(R (R Z4805 u72 72) u103 103),Z1078,Z1078⟩,⟨(R Z1923 u103 103),Z5637,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2885 u40 40),(R Z6884 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4090 u76 76) u103 103),Z7592,(R u26 Z473 26)⟩,⟨Z1204,(R Z4959 u76 76),Z1204,Z1204⟩,⟨(R Z2187 u122 122),(R Z6102 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3185,Z7006,Z3185,Z3185⟩⟩,⟨⟨Z694,Z4422,(R (R Z7731 u58 58) u122 122),Z694⟩,⟨(R u26 Z1406 26),(R Z5143 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2384,Z6622,Z2384,Z2384⟩,⟨Z3395,Z7163,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R Z7285 u82 82),(R u1 Z42 1)⟩,⟨Z972,(R (R Z4733 u72 72) u76 76),Z972,Z972⟩,⟨Z1629,(R (R Z5394 u103 103) u120 120),Z1629,Z1629⟩,⟨(R (R Z2699 u100 100) u120 120),Z6815,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R Z273 u38 38),Z3878,(R (R (R Z7500 u58 58) u88 88) u122 122),(R Z273 u38 38)⟩,⟨Z1094,(R (R Z4853 u72 72) u96 96),Z1094,Z1094⟩,⟨(R u102 Z1970 102),(R Z5732 u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3049 127),(R Z6912 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4144,Z7641,(R u15 Z519 15)⟩,⟨(R u26 Z1289 26),(R (R Z5011 u76 76) u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2237 u111 111),(R (R Z6289 u58 58) u122 122),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3228 u122 122),(R Z7041 u82 82),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z717,(R Z4484 u103 103),(R (R Z7767 u58 58) u122 122),Z717⟩,⟨Z1464,Z5202,Z1464,Z1464⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6713,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3460,(R Z7185 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z7331 u58 58) u122 122),(R u65 Z116 65)⟩,⟨Z989,(R Z4753 u72 72),Z989,Z989⟩,⟨(R u102 Z1757 102),(R Z5446 u103 103),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2753,Z6837,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z343 79),(R Z3980 u72 72),(R Z7526 u88 88),(R u79 Z343 79)⟩,⟨Z1141,(R (R Z4901 u72 72) u120 120),Z1141,Z1141⟩,⟨Z2121,(R Z5826 u103 103),Z2121,Z2121⟩,⟨Z3096,(R Z6946 u88 88),Z3096,Z3096⟩⟩,⟨⟨Z584,(R Z4222 u103 103),Z7673,Z584⟩,⟨Z1349,Z5066,Z1349,Z1349⟩,⟨Z2271,(R Z6394 u88 88),Z2271,Z2271⟩,⟨(R u127 Z3259 127),(R Z7083 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4534 u96 96),(R (R Z7796 u58 58) u122 122),(R u79 Z744 79)⟩,⟨Z1493,(R Z5255 u120 120),Z1493,Z1493⟩,⟨(R u113 Z2529 113),Z6742,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3505,(R (R Z7206 u82 82) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3773,(R Z7399 u88 88),(R (R Z188 u72 72) u76 76)⟩,⟨Z1046,(R Z4782 u72 72),Z1046,Z1046⟩,⟨(R u36 Z1828 36),(R Z5491 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2801 u120 120),Z6860,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4028 u72 72),(R Z7558 u88 88),(R u65 Z434 65)⟩,⟨Z1187,(R (R Z4929 u76 76) u103 103),Z1187,Z1187⟩,⟨Z2151,(R Z5962 u82 82),Z2151,Z2151⟩,⟨(R u63 Z3125 63),Z6972,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4304 u120 120),Z7701,(R u79 Z647 79)⟩,⟨Z1389,(R Z5091 u96 96),Z1389,Z1389⟩,⟨Z2354,Z6518,Z2354,Z2354⟩,⟨Z3321,(R (R Z7127 u58 58) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4630 u103 103),(R (R Z7850 u58 58) u122 122),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1510,Z5297,Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R Z6760 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R Z7235 u82 82),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7243 u82 82),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4646 u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1515,(R Z5310 u120 120),Z1515,Z1515⟩,⟨(R (R Z2593 u82 82) u122 122),Z6767,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3810,(R Z7405 u88 88),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1057,(R (R Z4788 u72 72) u96 96),Z1057,Z1057⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5506 u120 120),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z6873 u58 58) u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),(R (R (R Z7563 u58 58) u88 88) u122 122),(R u65 Z447 65)⟩,⟨Z1192,(R Z4937 u76 76),Z1192,Z1192⟩,⟨Z2166,Z6022,Z2166,Z2166⟩,⟨(R u127 Z3151 127),Z6982,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4322,Z7709,(R u79 Z659 79)⟩,⟨(R u26 Z1395 26),Z5101,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6538,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3328,Z7134,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7263 u82 82),(R u65 Z29 65)⟩,⟨Z952,Z4692,Z952,Z952⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5360 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,(R Z6798 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7451,(R u65 Z238 65)⟩,⟨Z1083,(R Z4811 u72 72),Z1083,Z1083⟩,⟨(R u102 Z1957 102),(R Z5656 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2955 113),Z6898,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,(R Z4104 u76 76),(R (R Z7611 u58 58) u122 122),Z492⟩,⟨(R u26 Z1242 26),(R Z4984 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2211,Z6162,Z2211,Z2211⟩,⟨(R Z3202 u58 58),Z7028,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z703,Z4444,Z7737,Z703⟩,⟨Z1411,(R Z5175 u120 120),Z1411,Z1411⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z6671 u58 58) u122 122),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3433,Z7168,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R Z7290 u82 82),(R u65 Z63 65)⟩,⟨Z977,(R (R Z4739 u72 72) u76 76),Z977,Z977⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5400 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),Z6823,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3883,(R Z7510 u88 88),(R u102 Z291 102)⟩,⟨Z1112,(R (R Z4876 u72 72) u103 103),Z1112,Z1112⟩,⟨Z2083,(R (R Z5740 u96 96) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6918 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4162,Z7648,(R u79 Z551 79)⟩,⟨(R u26 Z1296 26),(R Z5040 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u36 Z2244 36),Z6314,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3237 63),(R Z7048 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z722,(R Z4502 u120 120),Z7783,Z722⟩,⟨Z1471,(R Z5214 u103 103),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z6721,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3467,(R Z7191 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R (R Z7352 u58 58) u122 122),(R u65 Z128 65)⟩,⟨Z1016,(R (R Z4765 u72 72) u120 120),Z1016,Z1016⟩,⟨(R u36 Z1772 36),(R (R Z5456 u96 96) u103 103),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2776 u38 38),Z6844,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z367,(R Z4000 u72 72),(R Z7531 u88 88),Z367⟩,⟨Z1168,(R Z4908 u76 76),Z1168,Z1168⟩,⟨Z2134,Z5841,Z2134,Z2134⟩,⟨Z3114,(R Z6951 u88 88),Z3114,Z3114⟩⟩,⟨⟨Z589,Z4262,(R (R Z7681 u58 58) u122 122),Z589⟩,⟨Z1363,Z5072,Z1363,Z1363⟩,⟨Z2300,Z6414,Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R (R (R Z7094 u58 58) u88 88) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4544 u96 96) u120 120),(R (R Z7817 u58 58) u122 122),(R u79 Z751 79)⟩,⟨Z1499,(R Z5263 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R (R Z6747 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,(R (R (R (R Z7214 u58 58) u82 82) u88 88) u122 122),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R (R (R Z7247 u58 58) u82 82) u122 122),(R u1 Z14 1)⟩,⟨Z887,Z4656,Z887,Z887⟩,⟨(R u26 Z1519 26),(R Z5316 u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2608 49),(R (R Z6778 u58 58) u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,Z7412,(R u1 Z200 1)⟩,⟨Z1070,(R Z4794 u72 72),Z1070,Z1070⟩,⟨Z1886,(R Z5601 u96 96),Z1886,Z1886⟩,⟨Z2866,(R (R Z6877 u58 58) u122 122),Z2866,Z2866⟩⟩,⟨⟨Z455,(R Z4058 u76 76),Z7567,Z455⟩,⟨Z1196,(R Z4946 u76 76),Z1196,Z1196⟩,⟨Z2175,(R Z6046 u88 88),Z2175,Z2175⟩,⟨(R u127 Z3162 127),Z6990,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z680,Z4346,Z7724,Z680⟩,⟨Z1399,Z5131,Z1399,Z1399⟩,⟨(R u112 Z2375 112),(R (R Z6567 u58 58) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3375,Z7141,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z7270 u82 82),Z35⟩,⟨Z964,Z4706,Z964,Z964⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5367 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2669,(R Z6803 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z249,Z3866,(R (R Z7467 u58 58) u122 122),Z249⟩,⟨Z1087,(R (R Z4835 u72 72) u120 120),Z1087,Z1087⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5680 u103 103),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3018,(R (R Z6903 u82 82) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4118 u76 76),Z7630,(R (R Z508 u76 76) u90 90)⟩,⟨Z1277,(R (R Z4991 u76 76) u96 96),Z1277,Z1277⟩,⟨Z2217,(R Z6186 u82 82),Z2217,Z2217⟩,⟨Z3218,(R (R Z7033 u58 58) u122 122),Z3218,Z3218⟩⟩,⟨⟨Z709,(R Z4460 u120 120),(R (R Z7758 u58 58) u122 122),Z709⟩,⟨Z1429,(R Z5191 u120 120),Z1429,Z1429⟩,⟨Z2393,(R (R Z6698 u58 58) u122 122),Z2393,Z2393⟩,⟨Z3439,(R (R Z7172 u58 58) u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R Z7308 u88 88),(R u65 Z70 65)⟩,⟨Z982,(R (R Z4745 u72 72) u76 76),Z982,Z982⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5409 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z6827,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,(R Z3895 u72 72),(R Z7517 u88 88),Z300⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4886 u72 72) u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2107,(R (R Z5750 u96 96) u120 120),Z2107,Z2107⟩,⟨Z3080,(R Z6932 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R Z562 u76 76),Z4170,Z7654,(R Z562 u76 76)⟩,⟨(R u26 Z1305 26),(R (R Z5054 u76 76) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u36 Z2251 36),(R Z6354 u88 88),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3249 127),(R (R (R Z7052 u58 58) u82 82) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4510,Z7788,(R u15 Z728 15)⟩,⟨Z1480,(R Z5244 u120 120),Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z6729,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3491,(R Z7199 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3745,(R (R Z7361 u58 58) u122 122),Z141⟩,⟨(R Z1020 u82 82),(R Z4771 u72 72),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5461 u96 96) u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u102 Z2787 102),Z6848,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4006 u72 72) u96 96),(R Z7536 u88 88),(R Z378 u40 40)⟩,⟨(R Z1177 u88 88),(R (R Z4918 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2138,(R Z5851 u120 120),Z2138,Z2138⟩,⟨(R Z3118 u122 122),(R Z6956 u88 88),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4272 u96 96),(R (R Z7687 u58 58) u122 122),(R u15 Z619 15)⟩,⟨Z1370,(R Z5080 u103 103),Z1370,Z1370⟩,⟨Z2341,(R (R Z6446 u58 58) u122 122),Z2341,Z2341⟩,⟨(R u127 Z3291 127),Z7110,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4550 u96 96),(R (R Z7841 u58 58) u122 122),(R u15 Z759 15)⟩,⟨Z1503,(R Z5285 u103 103),Z1503,Z1503⟩,⟨(R u113 Z2538 113),(R Z6752 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3542,(R Z7227 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7253 u82 82),(R u65 Z21 65)⟩,⟨Z939,Z4670,Z939,Z939⟩,⟨Z1536,(R Z5341 u96 96),Z1536,Z1536⟩,⟨(R u113 Z2623 113),Z6785,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3829,Z7425,(R u1 Z212 1)⟩,⟨Z1075,(R Z4800 u72 72),Z1075,Z1075⟩,⟨(R Z1896 u38 38),(R Z5607 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2882 u40 40),Z6881,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4076 u76 76),Z7578,(R u26 Z465 26)⟩,⟨Z1200,(R Z4954 u76 76),Z1200,Z1200⟩,⟨Z2184,Z6094,Z2184,Z2184⟩,⟨(R u127 Z3166 127),Z6999,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4362,Z7728,Z690⟩,⟨Z1403,(R (R Z5140 u96 96) u103 103),Z1403,Z1403⟩,⟨Z2380,(R (R Z6598 u58 58) u122 122),Z2380,Z2380⟩,⟨Z3392,(R (R Z7151 u58 58) u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z7281 u82 82),(R u1 Z39 1)⟩,⟨Z969,(R Z4728 u120 120),Z969,Z969⟩,⟨Z1623,(R Z5372 u96 96),Z1623,Z1623⟩,⟨(R Z2695 u120 120),Z6808,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z270 u38 38),Z3875,(R Z7489 u88 88),(R Z270 u38 38)⟩,⟨Z1091,(R Z4848 u72 72),Z1091,Z1091⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5725 u96 96) u103 103),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3025 63),(R Z6908 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4138,Z7634,Z512⟩,⟨(R Z1285 u90 90),(R (R Z5006 u76 76) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2224,(R Z6226 u82 82),Z2224,Z2224⟩,⟨(R Z3225 u122 122),(R Z7038 u82 82),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z714,(R Z4470 u96 96),Z7763,Z714⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5196,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6707 u58 58) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,(R Z7179 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7317 u88 88),(R u1 Z92 1)⟩,⟨Z986,(R (R Z4750 u72 72) u76 76),Z986,Z986⟩,⟨(R Z1737 u38 38),(R Z5432 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),Z6834,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3975 u72 72) u76 76),(R (R (R Z7521 u58 58) u88 88) u122 122),(R u15 Z309 15)⟩,⟨Z1130,(R Z4893 u72 72),Z1130,Z1130⟩,⟨Z2113,(R (R Z5820 u103 103) u120 120),Z2113,Z2113⟩,⟨(R Z3093 u58 58),Z6943,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z580,Z4202,Z7658,Z580⟩,⟨(R (R u26 Z1314 26) u58 58),Z5061,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨Z2258,(R Z6366 u88 88),Z2258,Z2258⟩,⟨(R u127 Z3254 127),Z7066,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4528 u96 96),(R (R Z7793 u58 58) u122 122),(R u15 Z741 15)⟩,⟨Z1490,Z5251,Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z6735,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R (R Z7203 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,Z7395,(R u36 Z160 36)⟩,⟨Z1025,(R Z4778 u72 72),Z1025,Z1025⟩,⟨(R u36 Z1822 36),(R (R Z5485 u103 103) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2797,Z6853,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4020 u72 72) u103 103),(R (R (R Z7545 u58 58) u88 88) u122 122),(R u1 Z423 1)⟩,⟨Z1184,(R Z4924 u76 76),Z1184,Z1184⟩,⟨Z2145,Z5862,Z2145,Z2145⟩,⟨Z3122,Z6968,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z634 15),Z4292,Z7695,(R u15 Z634 15)⟩,⟨Z1381,Z5086,Z1381,Z1381⟩,⟨(R Z2345 u111 111),(R (R Z6490 u58 58) u122 122),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3318,Z7116,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z764 15),(R Z4624 u103 103),(R (R Z7847 u58 58) u122 122),(R u15 Z764 15)⟩,⟨(R u26 Z1507 26),(R Z5290 u103 103),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R Z6756 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3559,(R Z7232 u82 82),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7259 u82 82),(R u65 Z25 65)⟩,⟨Z948,(R Z4682 u120 120),Z948,Z948⟩,⟨(R (R Z1549 u90 90) u96 96),Z5350,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R Z6794 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z7442,(R u65 Z226 65)⟩,⟨Z1079,(R Z4806 u72 72),Z1079,Z1079⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5640 u120 120),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6887 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z474,(R (R Z4092 u76 76) u103 103),(R (R Z7596 u58 58) u122 122),Z474⟩,⟨Z1205,(R (R Z4963 u76 76) u120 120),Z1205,Z1205⟩,⟨(R Z2188 u122 122),(R Z6114 u88 88),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3197,Z7007,Z3197,Z3197⟩⟩,⟨⟨Z695,(R Z4428 u96 96),(R (R Z7732 u58 58) u122 122),Z695⟩,⟨(R u26 Z1407 26),(R (R Z5145 u96 96) u120 120),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u112 (R u102 Z2385 102) 112),(R (R Z6625 u58 58) u122 122),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3397,Z7164,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R (R (R Z7286 u58 58) u82 82) u122 122),(R u1 Z43 1)⟩,⟨Z973,(R (R Z4734 u72 72) u76 76),Z973,Z973⟩,⟨Z1630,(R Z5395 u103 103),Z1630,Z1630⟩,⟨Z2700,(R (R Z6817 u58 58) u122 122),Z2700,Z2700⟩⟩,⟨⟨Z281,Z3879,(R Z7502 u88 88),Z281⟩,⟨Z1095,(R (R Z4854 u72 72) u96 96),Z1095,Z1095⟩,⟨(R u102 Z1975 102),(R Z5733 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3050 127),(R Z6913 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4146 u96 96),(R (R Z7642 u58 58) u122 122),(R u15 Z524 15)⟩,⟨(R u26 Z1290 26),(R (R Z5029 u76 76) u103 103),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2238 u111 111),(R (R Z6290 u58 58) u122 122),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3229 u122 122),(R Z7042 u82 82),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z718,Z4486,(R (R Z7768 u58 58) u122 122),Z718⟩,⟨Z1465,(R Z5205 u120 120),Z1465,Z1465⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z6714 u82 82),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3462,(R Z7186 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,Z7332,(R u65 Z117 65)⟩,⟨Z990,(R Z4756 u72 72),Z990,Z990⟩,⟨(R Z1762 u100 100),Z5448,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2755,(R (R Z6838 u58 58) u122 122),Z2755,Z2755⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3986 u72 72),(R Z7527 u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1153,(R (R Z4902 u72 72) u120 120),Z1153,Z1153⟩,⟨Z2125,(R Z5827 u103 103),Z2125,Z2125⟩,⟨(R Z3097 u58 58),(R Z6947 u88 88),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z585,(R Z4223 u103 103),Z7674,Z585⟩,⟨Z1355,Z5067,Z1355,Z1355⟩,⟨(R u112 Z2274 112),(R (R (R Z6398 u58 58) u88 88) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3261 127),(R Z7084 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4536 u96 96),(R (R Z7807 u58 58) u122 122),(R u79 Z745 79)⟩,⟨Z1494,Z5256,Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6743,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,(R (R Z7210 u82 82) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3774,(R Z7400 u88 88),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1048,(R Z4783 u72 72),Z1048,Z1048⟩,⟨(R u36 Z1832 36),Z5493,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2806,Z6861,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),(R Z4030 u72 72),(R Z7559 u88 88),(R u65 Z437 65)⟩,⟨Z1188,(R Z4930 u76 76),Z1188,Z1188⟩,⟨Z2154,(R Z5974 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3126 63),Z6973,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4306,Z7702,(R u79 Z648 79)⟩,⟨Z1390,(R Z5094 u103 103),Z1390,Z1390⟩,⟨Z2355,(R (R Z6530 u58 58) u122 122),Z2355,Z2355⟩,⟨Z3322,Z7128,Z3322,Z3322⟩⟩,⟨⟨Z811,(R Z4632 u103 103),(R (R Z7851 u58 58) u122 122),Z811⟩,⟨(R u26 Z1511 26),(R Z5300 u120 120),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2551 49),(R Z6761 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3572,(R Z7236 u82 82),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R Z7244 u82 82),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4648 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1516,(R Z5311 u120 120),Z1516,Z1516⟩,⟨Z2594,Z6771,Z2594,Z2594⟩⟩,⟨⟨Z194,Z3813,(R Z7406 u88 88),Z194⟩,⟨Z1058,(R (R Z4791 u72 72) u103 103),Z1058,Z1058⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5507 u120 120),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u127 Z2850 127),Z6874,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4046 u72 72),(R Z7564 u88 88),(R u65 Z449 65)⟩,⟨Z1193,(R Z4939 u76 76),Z1193,Z1193⟩,⟨Z2169,(R (R Z6026 u58 58) u122 122),Z2169,Z2169⟩,⟨(R u127 Z3152 127),Z6983,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4326 u96 96),Z7718,(R u79 Z660 79)⟩,⟨(R u26 Z1396 26),(R Z5116 u96 96),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6554,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3352,(R (R Z7136 u58 58) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R (R Z7264 u58 58) u82 82) u122 122),(R u65 Z31 65)⟩,⟨Z960,(R Z4698 u120 120),Z960,Z960⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5362,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2664 36),(R Z6800 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R (R Z7452 u58 58) u122 122),(R u65 Z239 65)⟩,⟨Z1084,(R Z4812 u72 72),Z1084,Z1084⟩,⟨(R u102 Z1958 102),(R (R Z5660 u96 96) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2956 113),Z6899,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,(R (R Z4110 u76 76) u120 120),(R (R Z7622 u58 58) u122 122),Z503⟩,⟨Z1261,(R (R Z4988 u76 76) u120 120),Z1261,Z1261⟩,⟨Z2212,(R (R Z6166 u58 58) u122 122),Z2212,Z2212⟩,⟨(R Z3203 u58 58),Z7029,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z704,Z4450,Z7738,Z704⟩,⟨Z1412,Z5176,Z1412,Z1412⟩,⟨(R u112 Z2390 112),(R (R Z6686 u58 58) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,(R (R Z7169 u58 58) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R (R (R Z7291 u58 58) u82 82) u122 122),(R u65 Z65 65)⟩,⟨Z978,(R (R (R Z4740 u72 72) u76 76) u96 96),Z978,Z978⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5401,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6824,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3884,(R (R (R Z7511 u58 58) u88 88) u122 122),(R u102 Z292 102)⟩,⟨Z1122,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1122,Z1122⟩,⟨Z2084,(R Z5742 u96 96),Z2084,Z2084⟩,⟨(R u127 Z3062 127),Z6921,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4164,Z7649,(R u79 Z555 79)⟩,⟨(R u26 Z1299 26),(R Z5041 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2245,Z6342,Z2245,Z2245⟩,⟨(R u63 Z3241 63),(R Z7049 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z723,(R Z4504 u120 120),Z7784,Z723⟩,⟨Z1473,(R Z5219 u120 120),Z1473,Z1473⟩,⟨(R u49 Z2511 49),Z6722,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3472,(R Z7192 u82 82),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7353,(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4767 u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1791,(R Z5457 u96 96),Z1791,Z1791⟩,⟨(R Z2777 u38 38),Z6845,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4002 u72 72),(R Z7533 u88 88),(R Z375 u40 40)⟩,⟨Z1171,(R Z4909 u76 76),Z1171,Z1171⟩,⟨Z2135,Z5842,Z2135,Z2135⟩,⟨Z3115,(R Z6953 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z590,Z4264,(R (R Z7684 u58 58) u122 122),Z590⟩,⟨Z1364,Z5075,Z1364,Z1364⟩,⟨Z2318,Z6418,Z2318,Z2318⟩,⟨(R u63 Z3269 63),(R (R Z7106 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4546 u96 96),(R (R Z7836 u58 58) u122 122),(R u79 Z752 79)⟩,⟨Z1500,(R (R Z5265 u96 96) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z6748 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3536,(R Z7224 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7248 u82 82),(R u1 Z18 1)⟩,⟨Z917,(R Z4662 u120 120),Z917,Z917⟩,⟨Z1520,(R Z5324 u120 120),Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R Z6779 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R (R Z7422 u58 58) u122 122),(R u1 Z201 1)⟩,⟨Z1071,(R (R Z4796 u72 72) u120 120),Z1071,Z1071⟩,⟨(R Z1892 u38 38),(R Z5602 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2872,Z6878,Z2872,Z2872⟩⟩,⟨⟨Z459,(R Z4060 u76 76),Z7569,Z459⟩,⟨Z1197,(R (R Z4949 u76 76) u120 120),Z1197,Z1197⟩,⟨Z2177,Z6050,Z2177,Z2177⟩,⟨(R u127 Z3163 127),Z6992,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z686,Z4350,Z7725,Z686⟩,⟨Z1400,(R Z5135 u120 120),Z1400,Z1400⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6570,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3376,Z7142,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R (R (R Z7271 u58 58) u82 82) u122 122),(R u1 Z36 1)⟩,⟨Z965,Z4708,Z965,Z965⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5368 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2682,(R Z6804 u88 88),Z2682,Z2682⟩⟩,⟨⟨Z258,Z3868,Z7480,Z258⟩,⟨Z1088,(R Z4837 u72 72),Z1088,Z1088⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5690 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3019 63),(R Z6905 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4120 u76 76),(R (R Z7631 u58 58) u122 122),(R (R Z509 u76 76) u90 90)⟩,⟨Z1280,(R Z5001 u76 76),Z1280,Z1280⟩,⟨Z2218,(R Z6190 u82 82),Z2218,Z2218⟩,⟨Z3219,Z7034,Z3219,Z3219⟩⟩,⟨⟨Z710,Z4464,Z7759,Z710⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5192,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u102 Z2394 102),(R (R Z6699 u58 58) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3451,(R (R Z7174 u82 82) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3701,(R Z7309 u88 88),(R Z87 u82 82)⟩,⟨Z983,(R (R Z4746 u72 72) u76 76),Z983,Z983⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5415 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6828 u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3943 u103 103),(R Z7518 u88 88),(R u15 Z302 15)⟩,⟨(R Z1126 u88 88),(R Z4887 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2108,(R (R Z5751 u96 96) u120 120),Z2108,Z2108⟩,⟨Z3089,Z6934,Z3089,Z3089⟩⟩,⟨⟨Z569,Z4184,Z7655,Z569⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R Z5055 u76 76) u120 120),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2252,(R Z6358 u88 88),Z2252,Z2252⟩,⟨(R u127 Z3250 127),Z7057,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4512,(R (R Z7790 u58 58) u122 122),(R u15 Z731 15)⟩,⟨Z1481,Z5245,Z1481,Z1481⟩,⟨(R u49 Z2519 49),(R (R Z6730 u58 58) u122 122),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3493,(R Z7200 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3746,Z7368,(R u36 Z148 36)⟩,⟨(R Z1021 u88 88),(R Z4772 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5462 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2788,Z6850,Z2788,Z2788⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z4007 u72 72) u96 96),(R Z7537 u88 88),(R Z379 u40 40)⟩,⟨(R Z1179 u88 88),(R Z4919 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2140,Z5852,Z2140,Z2140⟩,⟨(R Z3119 u122 122),(R Z6957 u88 88),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4282 u103 103),Z7688,(R u15 Z621 15)⟩,⟨Z1371,Z5081,Z1371,Z1371⟩,⟨(R Z2342 u111 111),(R (R Z6447 u58 58) u122 122),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7112,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4551 u96 96),(R (R Z7842 u58 58) u122 122),(R u15 Z760 15)⟩,⟨Z1504,(R Z5286 u103 103),Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R Z6753 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3546,(R Z7228 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R Z7254 u82 82),(R u65 Z22 65)⟩,⟨Z940,Z4672,Z940,Z940⟩,⟨Z1546,Z5345,Z1546,Z1546⟩,⟨(R u113 Z2624 113),Z6790,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,Z7426,(R u1 Z213 1)⟩,⟨Z1076,(R Z4801 u72 72),Z1076,Z1076⟩,⟨(R u102 Z1905 102),(R Z5625 u103 103),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2883 u40 40),(R (R Z6882 u58 58) u122 122),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4078 u76 76) u96 96),(R (R Z7587 u58 58) u122 122),(R u26 Z471 26)⟩,⟨Z1201,(R (R Z4955 u76 76) u96 96),Z1201,Z1201⟩,⟨(R Z2185 u122 122),(R (R Z6098 u58 58) u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3175,(R (R Z7000 u58 58) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z691,Z4363,(R (R Z7729 u58 58) u122 122),Z691⟩,⟨Z1404,(R Z5141 u96 96),Z1404,Z1404⟩,⟨(R u102 Z2382 102),(R (R Z6599 u58 58) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3393,Z7159,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R (R (R Z7282 u58 58) u82 82) u122 122),(R u1 Z40 1)⟩,⟨Z970,Z4730,Z970,Z970⟩,⟨Z1627,(R Z5390 u103 103),Z1627,Z1627⟩,⟨(R (R Z2696 u100 100) u120 120),Z6809,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R Z271 u38 38),Z3876,(R Z7490 u88 88),(R Z271 u38 38)⟩,⟨Z1092,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1092,Z1092⟩,⟨(R u102 Z1968 102),(R (R (R Z5729 u96 96) u103 103) u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3037 63),(R Z6909 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4140,Z7638,(R u15 Z513 15)⟩,⟨(R Z1286 u90 90),(R (R (R Z5009 u76 76) u96 96) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2225,(R (R (R Z6230 u58 58) u82 82) u122 122),Z2225,Z2225⟩,⟨(R Z3226 u122 122),(R (R Z7039 u82 82) u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z715,(R Z4472 u96 96),(R (R Z7765 u58 58) u122 122),Z715⟩,⟨Z1447,(R Z5197 u96 96),Z1447,Z1447⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z6710 u58 58) u122 122),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3456,(R Z7182 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R (R Z7319 u58 58) u88 88) u122 122),(R u1 Z104 1)⟩,⟨Z987,(R Z4751 u72 72),Z987,Z987⟩,⟨(R u102 Z1755 102),(R Z5440 u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2745 113),Z6835,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3976 u72 72) u76 76),(R Z7522 u88 88),(R u15 Z320 15)⟩,⟨Z1135,(R (R Z4895 u72 72) u120 120),Z1135,Z1135⟩,⟨Z2115,(R Z5821 u103 103),Z2115,Z2115⟩,⟨(R Z3094 u58 58),Z6944,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z581,Z4206,(R (R Z7659 u58 58) u122 122),Z581⟩,⟨Z1341,(R Z5062 u96 96),Z1341,Z1341⟩,⟨(R u36 Z2262 36),(R Z6370 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3256 127),(R (R Z7067 u58 58) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4530 u96 96),Z7794,(R u79 Z742 79)⟩,⟨Z1491,Z5252,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6738,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R (R Z7204 u82 82) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3765,(R (R Z7396 u58 58) u122 122),(R u36 Z161 36)⟩,⟨Z1044,(R Z4779 u72 72),Z1044,Z1044⟩,⟨(R u36 Z1826 36),(R Z5486 u103 103),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2798 102),Z6854,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4024 u72 72),(R (R (R Z7556 u58 58) u88 88) u122 122),(R u1 Z424 1)⟩,⟨Z1185,(R Z4925 u76 76),Z1185,Z1185⟩,⟨Z2147,(R Z5867 u120 120),Z2147,Z2147⟩,⟨(R Z3123 u122 122),(R (R Z6970 u58 58) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4294,(R (R Z7696 u58 58) u122 122),(R u79 Z645 79)⟩,⟨Z1382,Z5087,Z1382,Z1382⟩,⟨(R Z2347 u111 111),(R (R Z6491 u58 58) u122 122),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3319,(R (R Z7117 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z766 15),(R Z4626 u103 103),(R (R Z7848 u58 58) u122 122),(R u15 Z766 15)⟩,⟨Z1508,(R Z5291 u103 103),Z1508,Z1508⟩,⟨(R u49 Z2545 49),(R Z6758 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3563,(R Z7233 u82 82),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7260 u82 82),(R u65 Z26 65)⟩,⟨Z949,(R Z4684 u120 120),Z949,Z949⟩,⟨(R Z1550 u96 96),Z5351,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2635 113),(R Z6795 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R (R Z7443 u58 58) u122 122),(R u65 Z232 65)⟩,⟨Z1080,(R Z4807 u72 72),Z1080,Z1080⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5650 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2932 49),Z6889,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4096 u76 76),Z7600,(R u26 Z475 26)⟩,⟨Z1235,(R Z4964 u76 76),Z1235,Z1235⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R Z3199 u58 58),(R (R Z7008 u58 58) u122 122),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z696,(R Z4438 u103 103),Z7733,Z696⟩,⟨(R u26 Z1408 26),(R Z5146 u96 96),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u112 Z2386 112),(R (R Z6626 u58 58) u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7165,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z7287 u82 82),(R u1 Z44 1)⟩,⟨Z974,(R (R Z4735 u72 72) u76 76),Z974,Z974⟩,⟨Z1631,(R Z5396 u103 103),Z1631,Z1631⟩,⟨(R u49 Z2701 49),Z6818,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3880,(R Z7503 u88 88),(R u102 Z282 102)⟩,⟨Z1096,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1096,Z1096⟩,⟨(R Z1998 u40 40),(R (R Z5735 u96 96) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3051 127),(R Z6914 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4148 u96 96),Z7643,(R u15 Z529 15)⟩,⟨(R u26 Z1291 26),(R (R Z5035 u76 76) u103 103),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2240 u111 111),(R (R Z6291 u58 58) u122 122),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7043 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,Z4488,Z7771,Z719⟩,⟨Z1468,Z5206,Z1468,Z1468⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6716,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3463,(R (R (R Z7187 u58 58) u82 82) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R (R Z7342 u58 58) u122 122),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z4757 u72 72) u96 96),Z1004,Z1004⟩,⟨Z1765,(R Z5451 u120 120),Z1765,Z1765⟩,⟨Z2762,Z6839,Z2762,Z2762⟩⟩,⟨⟨Z356,(R Z3988 u72 72),(R Z7528 u88 88),Z356⟩,⟨Z1154,(R Z4903 u72 72),Z1154,Z1154⟩,⟨Z2130,(R (R Z5836 u103 103) u120 120),Z2130,Z2130⟩,⟨Z3105,(R Z6948 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z586,Z4230,(R (R Z7677 u58 58) u122 122),Z586⟩,⟨Z1356,Z5068,Z1356,Z1356⟩,⟨(R u112 Z2280 112),(R (R (R Z6399 u58 58) u88 88) u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7090 u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4541 u96 96) u120 120),(R (R Z7811 u58 58) u122 122),(R u79 Z747 79)⟩,⟨Z1495,(R (R Z5260 u96 96) u103 103),Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z6744,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R (R Z7211 u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3794,(R Z7401 u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨Z1051,(R Z4784 u72 72),Z1051,Z1051⟩,⟨(R u36 Z1833 36),(R Z5496 u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2814 63),(R (R Z6862 u58 58) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u72 72),(R (R (R Z7560 u58 58) u88 88) u122 122),(R u65 Z440 65)⟩,⟨Z1189,(R (R Z4934 u76 76) u120 120),Z1189,Z1189⟩,⟨(R Z2159 u58 58),Z5986,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3127 63),Z6979,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4308,Z7703,(R u79 Z656 79)⟩,⟨Z1392,Z5095,Z1392,Z1392⟩,⟨Z2358,(R (R Z6531 u58 58) u122 122),Z2358,Z2358⟩,⟨Z3324,Z7131,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4638 u103 103) u120 120),(R (R Z7852 u58 58) u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u26 Z1512 26),Z5302,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2568 113),(R Z6762 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3574,(R (R (R Z7237 u58 58) u82 82) u122 122),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z7245 u82 82),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4650,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u26 Z1517 26),Z5312,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2597 49),Z6776,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3814,(R Z7407 u88 88),(R u1 Z195 1)⟩,⟨Z1063,(R Z4792 u72 72),Z1063,Z1063⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R (R Z2855 u103 103) u120 120),Z6875,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u72 72),(R (R (R Z7565 u58 58) u88 88) u122 122),(R u65 Z450 65)⟩,⟨Z1194,(R (R Z4941 u76 76) u96 96),Z1194,Z1194⟩,⟨Z2171,(R (R Z6027 u58 58) u122 122),Z2171,Z2171⟩,⟨(R u127 Z3153 127),Z6987,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R Z4338 u103 103),(R (R Z7722 u58 58) u122 122),Z669⟩,⟨(R u26 Z1397 26),(R Z5124 u120 120),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2373 u38 38),Z6562,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3357,Z7139,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7268 u82 82),(R u65 Z32 65)⟩,⟨Z961,(R Z4700 u120 120),Z961,Z961⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5365 u96 96) u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2666 36),(R Z6801 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z244,Z3863,Z7458,Z244⟩,⟨Z1085,(R (R Z4827 u72 72) u96 96),Z1085,Z1085⟩,⟨(R u102 Z1960 102),(R Z5661 u96 96),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2958 113),(R (R Z6900 u58 58) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4112 u76 76) u120 120),(R (R Z7626 u58 58) u122 122),(R (R Z506 u76 76) u90 90)⟩,⟨Z1273,(R Z4989 u76 76),Z1273,Z1273⟩,⟨Z2214,(R (R Z6178 u82 82) u88 88),Z2214,Z2214⟩,⟨Z3212,(R (R Z7030 u58 58) u122 122),Z3212,Z3212⟩⟩,⟨⟨Z705,Z4452,Z7739,Z705⟩,⟨Z1413,(R Z5180 u120 120),Z1413,Z1413⟩,⟨(R u102 Z2391 102),(R (R Z6687 u58 58) u122 122),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3436,Z7170,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R (R (R Z7292 u58 58) u82 82) u122 122),(R u65 Z66 65)⟩,⟨Z980,(R (R (R Z4743 u72 72) u76 76) u103 103),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5405 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6825,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3885,(R Z7512 u88 88),(R u102 Z293 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4882 u72 72) u103 103),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2104,(R (R Z5744 u96 96) u120 120),Z2104,Z2104⟩,⟨(R u127 Z3063 127),Z6924,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4166,Z7650,(R u79 Z556 79)⟩,⟨(R u26 Z1300 26),(R Z5045 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2246,(R (R Z6347 u58 58) u122 122),Z2246,Z2246⟩,⟨(R u63 Z3247 63),(R Z7050 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4506,(R (R Z7786 u58 58) u122 122),(R u15 Z726 15)⟩,⟨Z1478,Z5221,Z1478,Z1478⟩,⟨(R u49 Z2512 49),Z6726,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3488,(R Z7193 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,Z7357,(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4768 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5458 u96 96),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2778 u38 38),Z6846,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4004 u72 72),(R Z7534 u88 88),(R Z376 u40 40)⟩,⟨Z1174,(R (R Z4910 u76 76) u96 96),Z1174,Z1174⟩,⟨Z2136,(R Z5844 u120 120),Z2136,Z2136⟩,⟨Z3116,(R Z6954 u88 88),Z3116,Z3116⟩⟩,⟨⟨Z591,Z4266,Z7685,Z591⟩,⟨Z1366,Z5076,Z1366,Z1366⟩,⟨Z2319,Z6442,Z2319,Z2319⟩,⟨(R u63 Z3271 63),Z7107,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4548 u96 96),Z7837,(R u79 Z754 79)⟩,⟨(R u26 Z1501 26),(R Z5266 u96 96),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2536 113),(R Z6749 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3538,(R Z7225 u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7251 u82 82),(R u65 Z19 65)⟩,⟨Z922,(R Z4664 u120 120),Z922,Z922⟩,⟨Z1534,Z5325,Z1534,Z1534⟩,⟨(R u113 Z2621 113),Z6783,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,Z7423,(R u1 Z206 1)⟩,⟨Z1072,(R Z4797 u72 72),Z1072,Z1072⟩,⟨(R Z1893 u38 38),(R (R Z5605 u96 96) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2874,Z6879,Z2874,Z2874⟩⟩,⟨⟨(R u26 Z462 26),(R Z4062 u76 76),Z7575,(R u26 Z462 26)⟩,⟨Z1198,(R Z4950 u76 76),Z1198,Z1198⟩,⟨Z2180,Z6058,Z2180,Z2180⟩,⟨(R u127 Z3164 127),Z6996,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,(R Z4358 u120 120),(R (R Z7726 u58 58) u122 122),Z688⟩,⟨Z1401,Z5136,Z1401,Z1401⟩,⟨(R u112 Z2377 112),Z6590,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,(R (R Z7144 u58 58) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R Z7279 u82 82),(R u1 Z37 1)⟩,⟨Z966,(R Z4724 u120 120),Z966,Z966⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5370 u96 96) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2688,(R (R (R Z6805 u58 58) u88 88) u122 122),Z2688,Z2688⟩⟩,⟨⟨Z259,Z3873,Z7481,Z259⟩,⟨Z1089,(R (R Z4838 u72 72) u96 96),Z1089,Z1089⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5706 u120 120),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3023 63),(R Z6906 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4126,(R (R Z7632 u58 58) u122 122),(R Z510 u90 90)⟩,⟨(R Z1282 u90 90),(R (R (R Z5004 u76 76) u96 96) u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2219,(R Z6202 u82 82),Z2219,Z2219⟩,⟨Z3223,(R (R Z7035 u58 58) u122 122),Z3223,Z3223⟩⟩,⟨⟨Z711,Z4466,Z7760,Z711⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5193,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6705 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,(R Z7176 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z7310 u88 88),Z88⟩,⟨Z984,(R (R (R Z4748 u72 72) u76 76) u120 120),Z984,Z984⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5416 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6829,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3973 u72 72) u76 76),(R Z7519 u88 88),(R u15 Z305 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4888 u72 72),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2110,(R Z5752 u96 96),Z2110,Z2110⟩,⟨Z3091,Z6935,Z3091,Z3091⟩⟩,⟨⟨Z574,Z4186,Z7656,Z574⟩,⟨(R (R u26 Z1311 26) u58 58),(R Z5056 u76 76),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u36 Z2256 36),(R Z6359 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3252 127),Z7060,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4522 u96 96) u103 103),Z7791,(R u15 Z732 15)⟩,⟨Z1482,(R Z5247 u96 96),Z1482,Z1482⟩,⟨(R u49 Z2524 49),(R Z6731 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3495,(R (R (R Z7201 u58 58) u82 82) u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3747,Z7373,Z158⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4773 u72 72) u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u36 Z1820 36),(R Z5463 u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u102 Z2789 102),Z6851,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z406,(R (R Z4008 u72 72) u96 96),(R (R (R Z7538 u58 58) u88 88) u122 122),Z406⟩,⟨(R Z1180 u88 88),(R Z4920 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,Z5856,Z2141,Z2141⟩,⟨(R Z3120 u122 122),(R (R (R Z6958 u58 58) u88 88) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4286,Z7692,(R u15 Z622 15)⟩,⟨Z1375,Z5082,Z1375,Z1375⟩,⟨(R Z2343 u111 111),Z6451,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7113,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4552 u96 96),Z7843,(R u15 Z761 15)⟩,⟨(R u26 Z1505 26),(R Z5287 u103 103),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2541,(R Z6754 u82 82),Z2541,Z2541⟩,⟨Z3547,(R Z7229 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7255 u82 82),(R u65 Z23 65)⟩,⟨Z941,Z4674,Z941,Z941⟩,⟨(R (R Z1547 u90 90) u96 96),Z5346,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z6791,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,Z7432,(R u65 Z221 65)⟩,⟨Z1077,(R (R Z4802 u72 72) u96 96),Z1077,Z1077⟩,⟨(R u102 Z1906 102),(R Z5635 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2884 u40 40),(R (R Z6883 u58 58) u122 122),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z472,(R (R Z4080 u76 76) u96 96),Z7588,Z472⟩,⟨Z1202,(R (R Z4958 u76 76) u103 103),Z1202,Z1202⟩,⟨(R Z2186 u122 122),(R (R Z6099 u58 58) u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3177,Z7004,Z3177,Z3177⟩⟩,⟨⟨Z692,Z4366,Z7730,Z692⟩,⟨(R u26 Z1405 26),(R Z5142 u96 96),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u102 Z2383 102),Z6614,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3394,(R (R Z7162 u58 58) u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R Z7284 u82 82),(R u1 Z41 1)⟩,⟨Z971,Z4732,Z971,Z971⟩,⟨Z1628,(R Z5392 u103 103),Z1628,Z1628⟩,⟨(R (R Z2698 u100 100) u120 120),Z6813,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3877,(R Z7498 u88 88),(R Z272 u38 38)⟩,⟨Z1093,(R (R Z4852 u72 72) u96 96),Z1093,Z1093⟩,⟨(R u102 Z1969 102),(R (R Z5731 u96 96) u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3045 127),(R Z6911 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4142,Z7639,(R u15 Z518 15)⟩,⟨Z1287,(R (R Z5010 u76 76) u96 96),Z1287,Z1287⟩,⟨(R Z2236 u111 111),(R (R (R Z6231 u58 58) u82 82) u122 122),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3227,(R Z7040 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z716,(R Z4482 u103 103),Z7766,Z716⟩,⟨Z1452,(R Z5200 u103 103),Z1452,Z1452⟩,⟨(R u112 Z2493 112),(R (R Z6711 u58 58) u122 122),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3458,(R Z7184 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,Z7321,(R u65 Z115 65)⟩,⟨Z988,(R Z4752 u72 72),Z988,Z988⟩,⟨(R u102 Z1756 102),(R Z5443 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2750,Z6836,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z340 79),(R Z3978 u72 72),(R Z7525 u88 88),(R u79 Z340 79)⟩,⟨Z1136,(R Z4897 u72 72),Z1136,Z1136⟩,⟨Z2116,(R Z5822 u103 103),Z2116,Z2116⟩,⟨(R Z3095 u58 58),(R (R Z6945 u58 58) u122 122),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z583,(R Z4221 u103 103),(R (R Z7666 u58 58) u122 122),Z583⟩,⟨Z1343,(R Z5065 u103 103),Z1343,Z1343⟩,⟨(R u112 Z2269 112),(R Z6386 u88 88),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3257 127),Z7080,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4532 u96 96),(R (R Z7795 u58 58) u122 122),(R u79 Z743 79)⟩,⟨Z1492,Z5253,Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z6739,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3501,(R (R Z7205 u82 82) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3771,(R (R Z7397 u58 58) u122 122),Z162⟩,⟨Z1045,(R (R Z4781 u72 72) u120 120),Z1045,Z1045⟩,⟨(R u36 Z1827 36),(R Z5487 u103 103),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u102 Z2799 102),(R (R Z6855 u58 58) u122 122),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4026 u72 72),(R Z7557 u88 88),(R u1 Z426 1)⟩,⟨Z1186,(R (R Z4926 u76 76) u96 96),Z1186,Z1186⟩,⟨Z2149,(R Z5872 u120 120),Z2149,Z2149⟩,⟨Z3124,Z6971,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4302 u120 120),Z7700,(R u79 Z646 79)⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨Z2348,Z6502,Z2348,Z2348⟩,⟨Z3320,Z7126,Z3320,Z3320⟩⟩,⟨⟨(R Z784 u48 48),(R Z4628 u103 103),Z7849,(R Z784 u48 48)⟩,⟨Z1509,(R Z5295 u120 120),Z1509,Z1509⟩,⟨(R u49 Z2547 49),(R Z6759 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3564,(R Z7234 u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7261 u82 82),(R u65 Z27 65)⟩,⟨Z950,Z4688,Z950,Z950⟩,⟨(R Z1551 u90 90),(R Z5352 u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2636 113),(R Z6796 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,Z7444,(R u65 Z233 65)⟩,⟨Z1081,(R Z4808 u72 72),Z1081,Z1081⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5651 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2952 113),Z6890,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4098 u76 76),(R (R Z7604 u58 58) u122 122),(R u26 Z478 26)⟩,⟨(R u26 Z1236 26),(R Z4965 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2191,Z6122,Z2191,Z2191⟩,⟨(R Z3200 u58 58),(R (R Z7015 u58 58) u122 122),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z697,(R Z4440 u103 103),Z7735,Z697⟩,⟨(R u26 Z1409 26),(R Z5147 u96 96),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2387 112),(R (R Z6627 u58 58) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3418,(R (R Z7166 u58 58) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R Z7288 u82 82),(R u1 Z45 1)⟩,⟨Z975,(R (R Z4736 u72 72) u76 76),Z975,Z975⟩,⟨Z1659,Z5397,Z1659,Z1659⟩,⟨(R u49 Z2705 49),Z6819,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3881,(R Z7508 u88 88),(R u102 Z283 102)⟩,⟨Z1110,(R (R Z4857 u72 72) u96 96),Z1110,Z1110⟩,⟨(R Z2001 u40 40),(R Z5736 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6915 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4158 u103 103),Z7646,(R u15 Z531 15)⟩,⟨(R u26 Z1293 26),(R Z5036 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2241 u111 111),(R Z6294 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3233 63),(R Z7045 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z720,Z4490,Z7773,Z720⟩,⟨Z1469,Z5210,Z1469,Z1469⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6717 u88 88),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3464,(R (R Z7188 u82 82) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,Z7343,(R u65 Z126 65)⟩,⟨Z1005,(R Z4761 u72 72),Z1005,Z1005⟩,⟨(R u36 Z1770 36),Z5452,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2764,Z6842,Z2764,Z2764⟩⟩,⟨⟨Z359,(R Z3990 u72 72),(R Z7529 u88 88),Z359⟩,⟨Z1155,(R Z4904 u76 76),Z1155,Z1155⟩,⟨Z2131,(R Z5837 u103 103),Z2131,Z2131⟩,⟨Z3106,(R Z6949 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z587,Z4250,Z7679,Z587⟩,⟨Z1361,(R Z5070 u120 120),Z1361,Z1361⟩,⟨(R (R Z2292 u76 76) u100 100),Z6402,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3265 63),(R Z7091 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4542 u96 96) u120 120),(R (R Z7814 u58 58) u122 122),(R u79 Z748 79)⟩,⟨Z1496,(R Z5261 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6745,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3519,(R (R Z7212 u82 82) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3795,(R Z7402 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1052,(R Z4786 u72 72),Z1052,Z1052⟩,⟨(R u36 Z1834 36),Z5498,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2815 63),Z6870,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4038 u72 72) u120 120),(R Z7561 u88 88),(R u65 Z441 65)⟩,⟨Z1190,(R Z4935 u76 76),Z1190,Z1190⟩,⟨Z2163,Z5990,Z2163,Z2163⟩,⟨(R u63 Z3128 63),Z6980,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4310,(R (R Z7704 u58 58) u122 122),(R u79 Z657 79)⟩,⟨Z1393,(R Z5099 u120 120),Z1393,Z1393⟩,⟨Z2367,Z6534,Z2367,Z2367⟩,⟨Z3325,Z7132,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4640 u103 103) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u26 Z1513 26),(R Z5304 u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2570 113),(R (R (R Z6763 u58 58) u82 82) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3575,(R Z7238 u82 82),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37318 ok37318)
