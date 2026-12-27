import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 990889782341763122) (lf 57349)) (node (lf 86441664369572614215221262) (lf 9150287705672744402968) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 1008906378532192310) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 990902975072010314) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122371432581) (lf 95668450910254) (lf 8707773037675025088580) (lf 84122371432581)) (node (lf 7046897705) (lf 9150512885654113337368) (lf 7046897705) (lf 7046897705)) (node (lf 59929625468997) (lf 1008923970718318668) (lf 59929625468997) (lf 59929625468997)) (node (lf 1675405039932162148) (lf 8707664918298619166728) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 9731940489) (lf 810743601377476654) (lf 9731940489) (lf 9731940489)) (node (lf 3557187605) (lf 8043744272225569259548) (lf 3557187605) (lf 3557187605)) (node (lf 1108007568553951430) (lf 891789698409218060) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056863) (lf 828739305035202572) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210772) (lf 963883583041880142) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136902151184565) (lf 1117015860944044072) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827023) (lf 1004403883919212594) (lf 1827023) (lf 1827023)) (node (lf 3440925) (lf 81371645804564) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3178845) (lf 8707773031077955321912) (lf 1335443)) (node (lf 2214830097) (lf 7600842268271616311320) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 9150449853951027707962) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136355080077512) (lf 127558314950744) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13624270987) (lf 810737553325326360) (lf 990902974870650954) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 900805692213231644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 8265123247394833252438) (lf 13893197967) (lf 13893197967)) (node (lf 16577781943) (lf 7453367386077380771848) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 864790095440904244) (lf 12013756563) (lf 12013756563)) (node (lf 12148162708) (lf 864790088797028392) (lf 12148162708) (lf 12148162708)) (node (lf 12691792317210438467608) (lf 765693306889125908) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023663) (lf 8707745985290935238668) (lf 2023663) (lf 2023663))) (node (node (lf 828750302635262088) (lf 5756068777307456864272) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001260044443) (lf 1116988373153480750) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 1004418177973239864) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 891803990382575654) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 1044942872669356092) (lf 13221568645)) (node (lf 12953329809) (lf 819738700165857304) (lf 12953329809) (lf 12953329809)) (node (lf 13490512069) (lf 1116998268757835840) (lf 13490512069) (lf 13490512069)) (node (lf 7584194667) (lf 6789032397843495747592) (lf 7584194667) (lf 7584194667))) (node (node (lf 85771571798154) (lf 1116999920173121560) (lf 85771571798154) (lf 85771571798154)) (node (lf 11745452199) (lf 9150395794262824747036) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 1004396184519131144) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905775456441) (lf 6789068428839538032652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86321931657349) (lf 1116999922186387510) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 102259682132008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1004423673115541524) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 76973599293452) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129505521677) (lf 963849490866176016) (lf 51129505521677) (lf 51129505521677)) (node (lf 516151) (lf 864790092018352180) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 127558314950716) (lf 1597603) (lf 1597603)) (node (lf 3375425) (lf 828755795830571050) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 127550328864828) (lf 13355901063)) (node (lf 10847144912193109426215) (lf 864774698855563288) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 99740291233316286277107722) (lf 7896134315027861192776) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657386792662171752) (lf 747672308961034248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706443) (lf 1116982328255512604) (lf 13892706443) (lf 13892706443)) (node (lf 30240126951443) (lf 9150449837458353291292) (lf 30240126951443) (lf 30240126951443)) (node (lf 14094467220) (lf 1004423672310235144) (lf 14094467220) (lf 14094467220)) (node (lf 16846315739) (lf 7305676342096147333132) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 105564055928896) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542169) (lf 117653516156968) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977949) (lf 1044957720237375526) (lf 123709890977949) (lf 123709890977949)) (node (lf 3244301) (lf 801722105317441556) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 8043744265628499492880) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 8265105214304626065460) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 909835982755938374) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 1044928579823796266) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 891813885987225656) (lf 1106053)) (node (lf 1564833) (lf 837753097467265048) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 927841586313281590) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129453998121) (lf 1062960569982378058) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379382255801213173892) (lf 837759150552727568) (lf 1044942872669519940) (lf 7379382255801213173892)) (node (lf 1400875) (lf 9150548914451132366872) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 119854284357708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1675405039932047412) (lf 828737104132898824) (lf 1675405039932047412) (lf 1675405039932047412))) (node (node (lf 1187977) (lf 878307492130979886) (lf 1187977) (lf 1187977)) (node (lf 64325524332597) (lf 1008892085954936860) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 1004418175020449804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 909407) (lf 945832893065166860) (lf 909407) (lf 909407))) (node (node (lf 84122774184073) (lf 1117005970372755534) (lf 84122774184073) (lf 84122774184073)) (node (lf 1116998273120780468) (lf 8264961095818015064110) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695256) (lf 1004413779524010034) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3359007) (lf 765703200144965670) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3318163) (lf 1044936275599753272) (lf 872488965)) (node (lf 4362346521) (lf 6715425574329711493144) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 8265105217603160948794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266891) (lf 1044956066809110620) (lf 8255266891) (lf 8255266891))) (node (node (lf 7453250302387237781643) (lf 837759151089598488) (lf 8707854105766852788298) (lf 7453250302387237781643)) (node (lf 4093992973) (lf 981870486713860124) (lf 4093992973) (lf 4093992973)) (node (lf 15101190345) (lf 9150593984532266614870) (lf 15101190345) (lf 15101190345)) (node (lf 66528440295513) (lf 891787498916200456) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220629) (lf 963869282075697204) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 963869282075574312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 122605479100436) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 8707754992490189996044) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 684626313297985552) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998013082) (lf 8264961099116549947444) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925349) (lf 1062950674377728056) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 91267250225190) (lf 3506479) (lf 3506479)))) (node (node (node (lf 882786900221427845) (lf 3309929) (lf 945864778902454332) (lf 882786900221427845)) (node (lf 1400995) (lf 819738702581776408) (lf 1400995) (lf 1400995)) (node (lf 13490512009) (lf 963875880890449984) (lf 13490512009) (lf 13490512009)) (node (lf 7584211051) (lf 7453115184498247565320) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973579) (lf 878300893853155356) (lf 1140973579) (lf 1140973579)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668770955282) (lf 122604673794056) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 140754200477880) (lf 8559955859918876213260) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 99516339626117) (lf 1008908582051905594) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 105558217064488) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1062972117538930708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 1044912087149379596) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 7379508356586416799760) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 8265042163909842763828) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1004411581708681284) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 882798990016872490) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 120954064437308) (lf 22541129293831)) (node (lf 127005875364007) (lf 8265042148516679974936) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768011) (lf 8265105225299742343240) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 8707610875103090622472) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 100066497314856) (lf 1187857) (lf 1187857)) (node (lf 11289920813158069854226) (lf 8265042150715703230492) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 122604674252808) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 8117333081340843999244) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 963880284506996808) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119897) (lf 136347495530536) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843421) (lf 882798991828877354) (lf 1843421) (lf 1843421)) (node (lf 3522833) (lf 8707691946493453205524) (lf 3522833) (lf 3522833))) (node (node (lf 990879889489084556) (lf 9150593946049359642640) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1614019) (lf 9150566944242804670516) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 108858027212870) (lf 6912794663) (lf 6912794663)) (node (lf 3195211) (lf 828760195756130354) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 101162854875192) (lf 1597573)) (node (lf 1564827) (lf 927825091356852248) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 1008906379606097974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 1004423677276291154) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 900803498022609028) (lf 1008913528579162128) (lf 8707854102468317904964) (lf 900803498022609028)) (node (lf 7181131819) (lf 1008889886931681304) (lf 7181131819) (lf 7181131819)) (node (lf 61028197556295) (lf 136347495825484) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 882780298319200264) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 981880387217866798) (lf 5570207763) (lf 5570207763)) (node (lf 4094074901) (lf 900815587817930792) (lf 4094074901) (lf 4094074901)) (node (lf 66526426882121) (lf 990868890211549196) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105591) (lf 1062926485121630220) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349909) (lf 1117010368419266646) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120764056) (lf 8265042160611307880494) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 12987084341976450662432) (lf 1044957721042681906) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3195173) (lf 8707664934791293583398) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 8707854095871248138296) (lf 1409392645)) (node (lf 6510092321) (lf 7600869289869380583448) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1062977062656868447) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167521805) (lf 107212584878104) (lf 1062977062656868440) (lf 5167521805)) (node (lf 892941) (lf 783712102170083356) (lf 892941) (lf 892941)) (node (lf 15034073288) (lf 1117015860944175200) (lf 15034073288) (lf 15034073288)) (node (lf 66528305946681) (lf 945830694444744712) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836929063844724740) (lf 1008913530995081268) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 1116991671687872552) (lf 101717107957911) (lf 101717107957911)) (node (lf 104575551798932480008470554) (lf 1004411578487455764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658034753) (lf 8560199054298754662412) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 684626315713904656) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 837768494254080052) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 122608834625596) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 91267250454566) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 945866977925742652) (lf 4765048839)) (node (lf 827433) (lf 8264979098121896673304) (lf 827433) (lf 827433)) (node (lf 15638012041) (lf 1008911877164236864) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 6567707497755597504520) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 878307490923020316) (lf 5301723147) (lf 5301723147)) (node (lf 12953444497) (lf 837755300114546716) (lf 12953444497) (lf 12953444497)) (node (lf 14698569875) (lf 1004411577682149384) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 6789149493632830849036) (lf 2056315) (lf 2056315))) (node (node (lf 6641530511650192507012) (lf 900827140743299136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279136309) (lf 1116998268757737512) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 1004403883113906214) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 765693304540315668) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663780156267462668) (lf 8264952072126085890064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 981883680853688372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 893029) (lf 1004418178778546244) (lf 893029) (lf 893029)) (node (lf 3195205) (lf 1062942977796046890) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 7453376426261984362564) (lf 40134926016521)) (node (lf 1035927981061849222) (lf 963853888912982040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 1008916275210747976) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 765686709349597192) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 109962102112296) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 6863008549520194945170) (lf 963856087936237596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 47834326425623) (lf 765688908842614796) (lf 47834326425623) (lf 47834326425623)) (node (lf 17181917420) (lf 801717707270930444) (lf 17181917420) (lf 17181917420))) (node (node (lf 1253401) (lf 113262784528460) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 1117005965339246632) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 105014769680426) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 1044916484390223892) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 6715317487938654404632) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1044943972181205062) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 990889780730888242) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 8707746009480191049784) (lf 1597575)) (node (lf 1826967) (lf 83570400231448) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 864793388137316410) (lf 127008023060679) (lf 127008023060679)) (node (lf 136355080093924) (lf 122609640308818) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10403029131) (lf 878287699444989976) (lf 8707773038774536716358) (lf 10403029131)) (node (lf 837765199679471754) (lf 810733698323644444) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 8265123242996786741326) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 990866690986704904) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 95665028186152) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287234073) (lf 1062926485121916940) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056439) (lf 7748515293456293724172) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 123156241973344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550600218) (lf 9150512897748741242926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1004410481391730744) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 8117396146029278461990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 909834881834975292) (lf 4630683653)) (node (lf 15100813469) (lf 810731503327019032) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 963875879145537600) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250187) (lf 129757338304620) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 981891931351760920) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 7896017197248293535772) (lf 61026049810471) (lf 61026049810471)) (node (lf 15034024080) (lf 1004379691844468744) (lf 15034024080) (lf 15034024080)) (node (lf 113643749955258445950812216) (lf 74774576037896) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268876947) (lf 107214598144054) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 963870381587218472) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139091) (lf 1004418175557320724) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 8707809035685718540300) (lf 2105593) (lf 2105593))) (node (node (lf 14698111115) (lf 7379400270195359711248) (lf 14698111115) (lf 14698111115)) (node (lf 4362575901) (lf 7600923348458071916596) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 12818513980) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 801734196187250730) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 1062960569982206012) (lf 13355786375)) (node (lf 30239321546759) (lf 864774696439644184) (lf 30239321546759) (lf 30239321546759)) (node (lf 50032947060747) (lf 981894675969966152) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040714415) (lf 8707529810309797806088) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 963877533110681628) (lf 9731956871) (lf 9731956871)) (node (lf 12886327440) (lf 7600923335263932383260) (lf 12886327440) (lf 12886327440)) (node (lf 14161584277) (lf 1004418174752014344) (lf 14161584277) (lf 14161584277)) (node (lf 2056435) (lf 8707610877302113878028) (lf 2056435) (lf 2056435))) (node (node (lf 3691175955) (lf 963877535526600768) (lf 3691175955) (lf 3691175955)) (node (lf 31339772715033) (lf 1008916274136809512) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839366271999406604316) (lf 1004413778718703654) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3227913) (lf 801722101559345172) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 864770298393133072) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 7896134304032744914996) (lf 12953526433) (lf 12953526433)) (node (lf 15906709733) (lf 1044942872669577284) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 1044928579018358826) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 7748542345840383574084) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 1116976278525280280) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 981897974504865868) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 801715504489578504) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 123156241842216) (lf 9731956877) (lf 9731956877)) (node (lf 8929061901273685835922) (lf 1116978477548535836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 76972189777932) (lf 135804116164807) (lf 135804116164807)) (node (lf 17181802716) (lf 828739303156154380) (lf 17181802716) (lf 17181802716))) (node (node (lf 48932092846101) (lf 123158389325900) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719513) (lf 1008926169741606952) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 1044957720505810986) (lf 778319) (lf 778319)) (node (lf 3473689) (lf 8707745989688981749780) (lf 3473689) (lf 3473689))) (node (node (lf 221207) (lf 7895909108658213191704) (lf 221207) (lf 221207)) (node (lf 11953940559313576148996) (lf 900819986133090358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 945866978798223434) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 882803391284674610) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 1044932977870307378) (lf 155653)) (node (lf 1319067) (lf 783709901133512728) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 100063074943030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 1004423676739420234) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110511187370117) (lf 878285499884830736) (lf 909834884653596740) (lf 110511187370117)) (node (lf 7046766601) (lf 8043744270026546003992) (lf 7046766601) (lf 7046766601)) (node (lf 51132458639373) (lf 117655261069388) (lf 51132458639373) (lf 51132458639373)) (node (lf 1675405039932162100) (lf 801715508247674888) (lf 1675405039932162100) (lf 1675405039932162100))) (node (node (lf 10805715085) (lf 819750800632234030) (lf 10805715085) (lf 10805715085)) (node (lf 7852171315) (lf 8265105201110486532124) (lf 7852171315) (lf 7852171315)) (node (lf 999917328870719638) (lf 1004411577950584844) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1007735) (lf 882782497342455820) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252196339615170568) (lf 1008919577168183374) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136901614280857) (lf 136347495825448) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843297) (lf 122607492366386) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 1044916485195890708) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3244381) (lf 945857082723811384) (lf 1597587)) (node (lf 4362346525) (lf 8264925054926368129048) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 900822185156345914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 129755190755416) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 810731500307120152) (lf 1044946171204403274) (lf 11476885643)) (node (lf 499755) (lf 85767007567900) (lf 499755) (lf 499755)) (node (lf 16040714439) (lf 981902374027870294) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 882780299661443080) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 900827139937992756) (lf 14161240211) (lf 14161240211)) (node (lf 12349513876) (lf 900818886352863272) (lf 12349513876) (lf 12349513876)) (node (lf 12691900407449987498008) (lf 1004400583371014164) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2023647) (lf 882782500563746828) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 684626310882066448) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 7084369478396991160372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942187) (lf 105015709204536) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 91265371176998) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 1062957271447273532) (lf 10000375941)) (node (lf 15100813457) (lf 7600878297068635340824) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147973) (lf 7896134310629814681664) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194637) (lf 630578718649188360) (lf 7584194637) (lf 7584194637))) (node (node (lf 85771370446980) (lf 89620666974236) (lf 85771370446980) (lf 85771370446980)) (node (lf 11745452175) (lf 819740899189112860) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668972421186) (lf 1004400582565707784) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 141303956185273) (lf 666609714691473420) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537345173) (lf 864793393975787578) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 1008908577555300392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 1044916484390510612) (lf 138003407790235) (lf 138003407790235)) (node (lf 17248821441) (lf 8560280119092047478796) (lf 17248821441) (lf 17248821441))) (node (node (lf 33537050976269) (lf 1008885487810969616) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 9150449850652492824628) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 7785406524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408193) (lf 8560118005998136262698) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 129749620555836) (lf 13356032135)) (node (lf 10847144907794660253702) (lf 9150449835259330035736) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385788735498) (lf 8043708267617806041160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 7748380183268449107976) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745222791) (lf 1116999920441557020) (lf 11745222791) (lf 11745222791)) (node (lf 63225610018867) (lf 900805692481929244) (lf 63225610018867) (lf 63225610018867)) (node (lf 120960373522580) (lf 1044909887320743944) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846315707) (lf 7453250294686092181516) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 107215269527616) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023605) (lf 119852807847976) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810651) (lf 1062940778773078054) (lf 1810651) (lf 1810651)) (node (lf 3375377) (lf 828743699323617300) (lf 3375377) (lf 3375377))) (node (node (lf 720662262378037388) (lf 8265105194513416765456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581699) (lf 963869283820683316) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1004413780866187334) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 828760191998033970) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 101160975827000) (lf 1138821)) (node (lf 1826977) (lf 864774695634141208) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 8265123229802647207990) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 122609103437898) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900799099506311300) (lf 89619861962768) (lf 1062957271447437380) (lf 900799099506311300)) (node (lf 3959808043) (lf 8265123213309972791320) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153036) (lf 1117012562409111628) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023543) (lf 8560117987306438590472) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 107214061273134) (lf 1319057) (lf 1319057)) (node (lf 3825639445) (lf 9150593952646429409308) (lf 3825639445) (lf 3825639445)) (node (lf 53332287348809) (lf 105012756414476) (lf 53332287348809) (lf 53332287348809)) (node (lf 909375) (lf 76971720015884) (lf 909375) (lf 909375))) (node (node (lf 101715094462613) (lf 981902379597906006) (lf 101715094462613) (lf 101715094462613)) (node (lf 9150449853405433594008) (lf 819750797209681966) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12986944728738600517664) (lf 1004418177570586674) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490079) (lf 8560054953404329705510) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1062950674377670712) (lf 1409359877)) (node (lf 6509830169) (lf 7084360455804573614104) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 9150593969139103825978) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1044957723861254236) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 878307490654584856) (lf 8707908148962381332554) (lf 1155085)) (node (lf 7315218445) (lf 1008892084880736284) (lf 7315218445) (lf 7315218445)) (node (lf 13893181585) (lf 1117010363386036310) (lf 13893181585) (lf 13893181585)) (node (lf 70926621122665) (lf 891787500795248648) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 29139004497941) (lf 963877534721294388) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 981883680853491752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 7748542315054057996300) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 7895891089861657165840) (lf 10537361555) (lf 10537361555)) (node (lf 4362575931) (lf 819754095744565300) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 122607895478328) (lf 1990885) (lf 1990885)) (node (lf 3522863) (lf 8707773021182350671910) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3285391) (lf 108857557303356) (lf 1105927)) (node (lf 1466531) (lf 9150404799263056248856) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 9150548936441364922432) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211047) (lf 630578720528236552) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973575) (lf 819744752848519196) (lf 1140973575) (lf 1140973575)) (node (lf 16040452239) (lf 837755297698627612) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 882780300131205128) (lf 14698602707) (lf 14698602707)) (node (lf 136905708339384) (lf 8707529812508821061644) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10537312389) (lf 1008913531397734458) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 963875879145439272) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 122605479559188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 1062926485658894348) (lf 3260675) (lf 3260675))) (node (node (lf 85837127537679366701088780) (lf 810727102864588816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 900818889037381684) (lf 1564847) (lf 1564847)) (node (lf 860261) (lf 909834883244310596) (lf 860261) (lf 860261)) (node (lf 3522881) (lf 93464394432554) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 1062977062656868412) (lf 13745036271621)) (node (lf 819750800901554310) (lf 900803495874592792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173398212802) (lf 9150548940839411433544) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 747672312719130632) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 102265520603176) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920815357093109778) (lf 900805694897848348) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 48934106587159) (lf 666609717040283660) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846266589) (lf 8560054939110678544396) (lf 16846266589) (lf 16846266589))) (node (node (lf 14429642887) (lf 1008916280780783688) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 963883575726948392) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101304989) (lf 1004410480452206634) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 828743703081713684) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 702645107438092312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 1008905280094470196) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 122608834773062) (lf 16040927463) (lf 16040927463)) (node (lf 3244363) (lf 882803388063383602) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 7453367412465659838520) (lf 1138823)) (node (lf 1826971) (lf 963853888912687128) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 9150593966940080570422) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 1044950569250971730) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033271307) (lf 89619862257680) (lf 8707908145663846449220) (lf 5033271307)) (node (lf 102816082649227) (lf 9150593950447406153752) (lf 102816082649227) (lf 102816082649227)) (node (lf 43435743043599) (lf 8265105228598277226574) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130803) (lf 891787497708158984) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 1008901984982138926) (lf 5570453523) (lf 5570453523)) (node (lf 7852236853) (lf 95662612267048) (lf 7852236853) (lf 7852236853)) (node (lf 48934106505241) (lf 1004423672578670604) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105583) (lf 76973599064076) (lf 2105583) (lf 2105583))) (node (node (lf 101715094446217) (lf 1008926176385433690) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 1008901980485681198) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 122607492825138) (lf 17248821469) (lf 17248821469)) (node (lf 3260709) (lf 828753594928267302) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3490145) (lf 8707908139066776682552) (lf 106501)) (node (lf 10805813401) (lf 7896017195049270280216) (lf 10805813401) (lf 10805813401)) (node (lf 57730333745223) (lf 900825486107148352) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726059) (lf 1062977070374420584) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167620109) (lf 927848735823216664) (lf 129750157590616) (lf 5167620109)) (node (lf 7315365901) (lf 6862999529118679597084) (lf 7315365901) (lf 7315365901)) (node (lf 123159128375440) (lf 122608700391487) (lf 123159128375440) (lf 123159128375440)) (node (lf 70926621024345) (lf 8560235080896750436360) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10182836931262867980292) (lf 1116991671687995444) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 864791188308672552) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 909808494965243924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969249) (lf 8707773006888699510796) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627475) (lf 9150269686876188377104) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 9150422829054728552500) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 111057050353724) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 8560280133385698639910) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 111056580591676) (lf 9597689991)) (node (lf 1315106070263562244) (lf 837753101091291160) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1044945627757707400) (lf 9150593972437638709312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 6789068426640514777096) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 89620667269148) (lf 5301723143) (lf 5301723143)) (node (lf 1573038) (lf 9150422815860589019164) (lf 1573038) (lf 1573038)) (node (lf 8929206034056095482002) (lf 909801897895477256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332443) (lf 747674507984289804) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237015) (lf 105564055633984) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 109956263641128) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398229021) (lf 122606687060006) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326211) (lf 8707628896098669903892) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 810727105280507920) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 1008905279020564532) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 122608700555332) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 93466273480746) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 3309947) (lf 891820484265033796) (lf 40134926082057)) (node (lf 3825541159) (lf 981868287690899480) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 9150593976835685220424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 8560054936911655288840) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784712) (lf 109964249595944) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273753084066) (lf 981870486714155036) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215151126) (lf 1004400582834143244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17181917404) (lf 828739301277106188) (lf 17181917404) (lf 17181917404))) (node (node (lf 48929945346069) (lf 117660831105100) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719541) (lf 1008923970718318632) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 93464864423978) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 1062930883168141332) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 7084252369413516525592) (lf 270351) (lf 270351)) (node (lf 11953940561512800755778) (lf 837769593765707830) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911047) (lf 1044957722384859206) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 1044932977064640562) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 891813887195267128) (lf 1204363)) (node (lf 1826959) (lf 1116976278524985368) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 7600923351756606799930) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108541542600) (lf 120952655151192) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476770955) (lf 89620398538776) (lf 1044943972181147718) (lf 11476770955)) (node (lf 1053944579064422562) (lf 819740897712603164) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 1008919573745631310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 1044909887320457224) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 1116999921649516590) (lf 14161191059) (lf 14161191059)) (node (lf 12349513906) (lf 1116988373152940072) (lf 12349513906) (lf 12349513906)) (node (lf 66526963769369) (lf 1062972117002059788) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056431) (lf 882782498684698636) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278484) (lf 123158389456992) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 102816351084699) (lf 8265123225404600696878) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 1004411580903374904) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 8560118003799113007142) (lf 3309863) (lf 3309863)))) (node (node (node (lf 565253) (lf 3195235) (lf 945863679390810172) (lf 565253)) (node (lf 10805780625) (lf 9150395792063801491480) (lf 10805780625) (lf 10805780625)) (node (lf 48933166948361) (lf 981890277923455040) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250155) (lf 5460866824533992112136) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 1008895936929988632) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594852390) (lf 8043591149838238384156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 666607518017028104) (lf 1728595) (lf 1728595)) (node (lf 113643491687329514818043960) (lf 8707908112678497615880) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99516339626131) (lf 963877534855512118) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 1008906378532012072) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 81370236518420) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105569) (lf 990868890010189836) (lf 2105569) (lf 2105569))) (node (node (lf 14698373275) (lf 702640711807500304) (lf 14698373275) (lf 14698373275)) (node (lf 4094074909) (lf 7896071253637961613364) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 14965997628) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 801734199945347114) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 111058459639868) (lf 11208351879)) (node (lf 56628540153895) (lf 7600923333064909127704) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 1008916274136842312) (lf 58829979639883) (lf 58829979639883)) (node (lf 1076488969238724782) (lf 666607519426314248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11745239183) (lf 1008895937198424092) (lf 11745239183) (lf 11745239183)) (node (lf 1573008) (lf 8043645193033766928412) (lf 1573008) (lf 1573008)) (node (lf 14832672917) (lf 74773166751752) (lf 14832672917) (lf 14832672917)) (node (lf 2056427) (lf 6789167508031340363788) (lf 2056427) (lf 2056427))) (node (node (lf 5838921751) (lf 981891934036115520) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 109958679560232) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567305453124927516) (lf 1004418176765280294) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3260681) (lf 7305712375291212873748) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 900799095412162576) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248559289) (lf 8265069185507607035956) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 1044957722250641476) (lf 15638241477) (lf 15638241477)) (node (lf 3162439) (lf 1062942977796276266) (lf 3162439) (lf 3162439)))) (node (node (node (lf 84122371432583) (lf 3408255) (lf 909834882774548548) (lf 84122371432583)) (node (lf 57728185999399) (lf 7896134288639582126104) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625469003) (lf 1008919572671742028) (lf 59929625469003) (lf 59929625469003)) (node (lf 16309182643) (lf 7231925392399170682888) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 10939662376) (lf 9731956873) (lf 9731956873)) (node (lf 1482805) (lf 7896134290838605381660) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 122604942229516) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056891) (lf 8117396131735627300876) (lf 1056891) (lf 1056891))) (node (node (lf 48930482233353) (lf 10939662412) (lf 48930482233353) (lf 48930482233353)) (node (lf 136902151184567) (lf 119854284357672) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 1062972119015325738) (lf 1843423) (lf 1843423)) (node (lf 3490073) (lf 882786898610257940) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 8043483061248158040088) (lf 221199) (lf 221199)) (node (lf 11953940561512599404548) (lf 8265042165009354391606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1004418179181199434) (lf 15503777959) (lf 15503777959)) (node (lf 3490127) (lf 891810590539431986) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 1062947376379822130) (lf 155655)) (node (lf 1319063) (lf 810731499300388888) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1116992771199696950) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 1044946171204460618) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 110511187435657) (lf 734172510832263184) (lf 8707809066472044118084) (lf 110511187435657)) (node (lf 57728185999369) (lf 8265105198911463276568) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551661581) (lf 1117010363385823308) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724918087124272316468) (lf 828737102253850632) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10805715085) (lf 837765199141748782) (lf 10805715085) (lf 10805715085)) (node (lf 64324987412501) (lf 981870488190664732) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 909804096918732812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007727) (lf 891789696731414540) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210760) (lf 1008919579315667022) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136902151184537) (lf 810743595539005486) (lf 136902151184537) (lf 136902151184537)) (node (lf 70925010313305) (lf 1004410480989077554) (lf 70925010313305) (lf 70925010313305)) (node (lf 3490077) (lf 1062930883705405460) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 8707809059874974351416) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 783709905562746904) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 9150485882748046737466) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 129749620613208) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 878300893584719896) (lf 1062960569982320714) (lf 13624369291)) (node (lf 352269) (lf 927827290380107804) (lf 352269) (lf 352269)) (node (lf 13893165199) (lf 9150566962934502342742) (lf 13893165199) (lf 13893165199)) (node (lf 9150697582724241866934) (lf 8707745983091911983112) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 107214463926324) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 98961147199528) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 828743701672427540) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023615) (lf 7453376395475658784780) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 6641512492847125954576) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078634) (lf 7379517383576880857140) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13060808272824844976194) (lf 122607895248952) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3440943) (lf 1044926379994873894) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 107759924707388) (lf 13221601413)) (node (lf 15101075617) (lf 8043600154838469885976) (lf 15101075617) (lf 15101075617)) (node (lf 110514274869385) (lf 9150512907644345892928) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906717924) (lf 7231754255613330292744) (lf 15906717924) (lf 15906717924))) (node (node (lf 85771571798148) (lf 783715955829489692) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040452267) (lf 8264961085922410414108) (lf 16040452267) (lf 16040452267)) (node (lf 12470404365078690807826) (lf 828737104602660872) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 140754200477928) (lf 7231790286609372577804) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10268876933) (lf 878307492936286266) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 1116994970222805032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 1044957719029415956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 8707854071681992327180) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 79172353720336) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 900818886621462580) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 14966227004) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 8707691958588081111082) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7785349180) (lf 7305658333200028598407)) (node (lf 10847144912192706764806) (lf 900803493458673688) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129207314800843) (lf 9150512912042392404040) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 747672310840082440) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706439) (lf 95668450738216) (lf 13892706439) (lf 13892706439)) (node (lf 32439284424723) (lf 7896107269240841109532) (lf 32439284424723) (lf 32439284424723)) (node (lf 14765555860) (lf 1044957718224109576) (lf 14765555860) (lf 14765555860)) (node (lf 16846250203) (lf 7748398199865981878284) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 123151745384488) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832853149) (lf 1062972118746890278) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 828743701202665492) (lf 3457297) (lf 3457297))) (node (node (lf 8117288054694580748428) (lf 9150548910053085855760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 9150548929844295155764) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 945864779774967878) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 828760193877082162) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1044936275599523896) (lf 1204357)) (node (lf 1269911) (lf 900803493189976088) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 981884781841825846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 115455096979538) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 900803497552822404) (lf 107212048007184) (lf 107759924871236) (lf 900803497552822404)) (node (lf 7181033515) (lf 981868289167409176) (lf 7181033515) (lf 7181033515)) (node (lf 12249124504285601103884) (lf 123152819290188) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8121147479) (lf 8707691939896383438856) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 963865988708352046) (lf 1204243) (lf 1204243)) (node (lf 7852204085) (lf 1116978477548830748) (lf 7852204085) (lf 7852204085)) (node (lf 66526963769431) (lf 76972190007308) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457138689183988937637950) (lf 990868890009960460) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094462601) (lf 1008923977362178134) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116994424628740248) (lf 8264979110216524578862) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106390194929471084095537184) (lf 122607492595762) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522847) (lf 8707628905994274553894) (lf 3522847) (lf 3522847)))) (node (node (node (lf 73733) (lf 3408225) (lf 101162855104568) (lf 73733)) (node (lf 4362346513) (lf 7379508360984463310872) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964805) (lf 900825483691229248) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 1062970465587028060) (lf 16040960235) (lf 16040960235))) (node (node (lf 1946296333) (lf 900827138058944536) (lf 1062960570519355466) (lf 1946296333)) (node (lf 499725) (lf 85769423487004) (lf 499725) (lf 499725)) (node (lf 15101190289) (lf 1008926170815397978) (lf 15101190289) (lf 15101190289)) (node (lf 66528306077785) (lf 8117477194329896861704) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 1008905283517022260) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 1008905279020367912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 1004410478975811604) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658034801) (lf 909804096448970764) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 8043465042451602014224) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 9150404814656219037748) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 107758515421244) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 1044926379995103270) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 1044943972181000252) (lf 2617319431)) (node (lf 434217) (lf 837753098675372056) (lf 434217) (lf 434217)) (node (lf 15638012101) (lf 981890279399964736) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 8559919828922833928200) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 837759151358033948) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 7600896313666168111132) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 1004410478170505224) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315186360) (lf 666609718449569804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147990677) (lf 102265521045562) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813353) (lf 1008911876090232872) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 1004396186532397094) (lf 1810525) (lf 1810525)) (node (lf 3285391) (lf 747678906030800916) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 7896017190651223769104) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 9150485879449511854132) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1004413780731969604) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 990885382684377130) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 127551134302268) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 9150485864056349065240) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 981897982089117834) (lf 8265123239698251857992) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 6789167505832317108232) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 105564055535656) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619602099) (lf 9150485866255372320796) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254343) (lf 1004384090159480844) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248919773) (lf 8707628891700623392780) (lf 17248919773) (lf 17248919773))) (node (node (lf 14429905047) (lf 1117002671837872200) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 1008919572671741992) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 1004411579963850794) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 882786895388966932) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 6420169582758764707864) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663171) (lf 9150593965840568942644) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 990900776048754758) (lf 16577798375) (lf 16577798375)) (node (lf 3260747) (lf 909824986230259762) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 882806687940509752) (lf 1204359)) (node (lf 1237135) (lf 981868287690604568) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 1116992771199991862) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835899593) (lf 1044957723190165586) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5033517067) (lf 1116999919636250640) (lf 1062957271984472132) (lf 5033517067)) (node (lf 129205167055019) (lf 1116976278525575192) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339946054) (lf 963883577471844430) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130791) (lf 945830694041911304) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 927837185984806952) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882073) (lf 1044912086343999500) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105567) (lf 7305793435686459179020) (lf 2105567) (lf 2105567))) (node (node (lf 101715631349897) (lf 119857707090010) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064487979) (lf 1116988373153185838) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304993) (lf 122607895019576) (lf 15101304993) (lf 15101304993)) (node (lf 3309861) (lf 7231952430489609371686) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1062950674914705464) (lf 4630618117)) (node (lf 10805813393) (lf 8043591147639215128600) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 9150485886046581620800) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 127558315049064) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000833945388945089052676) (lf 963859940656201752) (lf 1062977063193772136) (lf 81000833945388945089052676)) (node (lf 1351139265865924620) (lf 7084360458003596869660) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 13826064528) (lf 14966227007) (lf 13826064528) (lf 13826064528)) (node (lf 66527500640313) (lf 1044909887320686600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931263069331460) (lf 837769597188259894) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107859607) (lf 900819985864507432) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1004413777510744084) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969217) (lf 909804098328018956) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 702640709391581200) (lf 14698111123) (lf 14698111123)) (node (lf 4362575925) (lf 7379562419573154644020) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 115455096930364) (lf 1892547) (lf 1892547)) (node (lf 3473719) (lf 8707908129171172032550) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 990902974870536252) (lf 10134560903)) (node (lf 1368103) (lf 9150422813661565763608) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1116998268758130752) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 666607515668217864) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 85767007789084) (lf 5301985295) (lf 5301985295)) (node (lf 1425552) (lf 7379562406379015110684) (lf 1425552) (lf 1425552)) (node (lf 14832787653) (lf 1004413776705437704) (lf 14832787653) (lf 14832787653)) (node (lf 8255135803) (lf 747674509863337996) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 107215269232704) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558553) (lf 963880277192015912) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555702301) (lf 1004410480183771174) (lf 53332555702301) (lf 53332555702301)) (node (lf 3178761) (lf 765693308298412052) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 9150395787665754980368) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 98963563315252) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 958565) (lf 990899676537126980) (lf 958565) (lf 958565)) (node (lf 3260741) (lf 8707746001783609655338) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 8707755023276515573828) (lf 79791760533807327459983364)) (node (lf 2751782921) (lf 1008889885857775640) (lf 2751782921) (lf 2751782921)) (node (lf 51132458688581) (lf 1117002666804641864) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880243) (lf 8707628889501600137224) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971768328) (lf 10939367464) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8929043885775664726162) (lf 1008892084881031196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 828739303625916428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754267504860) (lf 7231952416195958210572) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 31337759285257) (lf 119859854393420) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 117655261069352) (lf 101717107974297) (lf 101717107974297)) (node (lf 778331) (lf 122606955724842) (lf 778331) (lf 778331)) (node (lf 3408153) (lf 81371645575188) (lf 3408153) (lf 3408153))) (node (node (lf 516129) (lf 7379400274593406222360) (lf 516129) (lf 516129)) (node (lf 11953832472922519257092) (lf 8265006136212335362102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 1062958370959122502) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 97864319991858) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 8707755016679445807160) (lf 1335435)) (node (lf 8191210140627507527822) (lf 6715398552731947221016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 8265006138411358617658) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 122610311200856) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624254603) (lf 783715955561054232) (lf 108859436499014) (lf 13624254603)) (node (lf 1053937981793255562) (lf 837755296490520604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893198023) (lf 9150593980134220103758) (lf 13893198023) (lf 13893198023)) (node (lf 16577880247) (lf 1062924286098374664) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918100) (lf 819754091852234792) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526426767385) (lf 122604942688268) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056415) (lf 8117450174931155845132) (lf 2056415) (lf 2056415))) (node (node (lf 828746454143238280) (lf 1117015865977405536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001260109995) (lf 1008901981559586862) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 909828286174543928) (lf 942181) (lf 942181)) (node (lf 3375401) (lf 8707691956389057855526) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 107758045659196) (lf 9463472261)) (node (lf 12953329817) (lf 7084369463003828371480) (lf 12953329817) (lf 12953329817)) (node (lf 57729259970569) (lf 1008911876090331200) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 6124949611188743929864) (lf 15772246187) (lf 15772246187))) (node (node (lf 702640716170477700) (lf 1008913529116033048) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 8264952078723155656732) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 1004384089891045384) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445145505848) (lf 1044909888126124040) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312403) (lf 1008906383028650038) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 100063074762792) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 122605479329812) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105537) (lf 1044912086343942156) (lf 2105537) (lf 2105537))) (node (node (lf 8043618171440365453450) (lf 810727101253877776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 8043645206227906461748) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 122610311200828) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 828755793951522858) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 1044950569250865212) (lf 13355835527)) (node (lf 56627600613383) (lf 7896071238244798824472) (lf 56627600613383) (lf 56627600613383)) (node (lf 99740291233317385855918146) (lf 109958679593032) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242088) (lf 6272640657369000624136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892722831) (lf 1008913529384468508) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 8265006121918684200988) (lf 1466419) (lf 1466419)) (node (lf 14765670596) (lf 122604674023432) (lf 14765670596) (lf 14765670596)) (node (lf 2056411) (lf 765688906493804556) (lf 2056411) (lf 2056411))) (node (node (lf 10268893331) (lf 1008911880586788928) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 1117002666804314152) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 122606687289382) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 801722103438393364) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682645) (lf 963849490866470928) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231119008) (lf 9150512901047276126260) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676933) (lf 1062957271447494724) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 8707854088174666743850) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110510650499207) (lf 3506559) (lf 8117477227315245695044) (lf 110510650499207)) (node (lf 57727112241161) (lf 8265069170114444247064) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688525) (lf 1117005965339246668) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528306159669) (lf 7305712368694143107080) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187983) (lf 136350381572136) (lf 1187983) (lf 1187983)) (node (lf 3825639475) (lf 8265069172313467502620) (lf 3825639475) (lf 3825639475)) (node (lf 135804116164759) (lf 882782499154460684) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056887) (lf 8560117989505461846028) (lf 1056887) (lf 1056887))) (node (node (lf 48932092846089) (lf 13087146060) (lf 48932092846089) (lf 48932092846089)) (node (lf 136901614297241) (lf 1117012562409111592) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827035) (lf 93466273767466) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 891794097865015316) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 8264843990133075312664) (lf 188431) (lf 188431)) (node (lf 15369576645) (lf 900819988549009462) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266164902) (lf 111057050468426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539279) (lf 909824989048946738) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3293523) (lf 882806686598266936) (lf 9518817189505810874372)) (node (lf 1319055) (lf 819738698689347608) (lf 1319055) (lf 1319055)) (node (lf 47834058006599) (lf 8265069186607118663734) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 1044957722653294666) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 684626317392527492) (lf 783715955024183312) (lf 990899676335767620) (lf 684626317392527492)) (node (lf 10920940896786378440712) (lf 963853890657894424) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468941) (lf 1008926169741606988) (lf 59929625468941) (lf 59929625468941)) (node (lf 1675403390463279156) (lf 7231952413996934955016) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1187981) (lf 864786796906020910) (lf 1187981) (lf 1187981)) (node (lf 4094107701) (lf 9150566931048665137180) (lf 4094107701) (lf 4094107701)) (node (lf 1108007568553853078) (lf 945832893937762316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974959) (lf 909804095509331980) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107194376) (lf 113260637323342) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 864792845495992472) (lf 9150395804158429397038) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332555800609) (lf 1004411580500721714) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522845) (lf 6789167522324991524902) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3293533) (lf 990893079266000952) (lf 1089541)) (node (lf 2214797329) (lf 9150368770466037219352) (lf 2214797329) (lf 2214797329)) (node (lf 8486466154191170060422) (lf 1008908577555447866) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449960523) (lf 14966227032) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 878301993096364056) (lf 8560280153176907939914) (lf 13624500363)) (node (lf 892971) (lf 963856087935942684) (lf 892971) (lf 892971)) (node (lf 8781650092016033906830) (lf 1008923971792142422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 882780301540491272) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 963869287243235380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 927840484519739432) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449987383320) (lf 1004403881905946644) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1958111) (lf 8560181039900245147660) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 6715299469142098378768) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078618) (lf 7896026217641687826484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892581) (lf 1044957721445335096) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 1062940778772791334) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221666949) (lf 3260777) (lf 909835981346619452) (lf 13221666949)) (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 15638012103) (lf 8265105220901695832128) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1171471) (lf 1171471)) (node (lf 11745419407) (lf 7084387479601361141788) (lf 11745419407) (lf 11745419407)) (node (lf 12470512451469747699730) (lf 1004403881100640264) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315186360) (lf 7453151215494289850380) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147957909) (lf 102265520750650) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 900825483422728232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 1062930883168428052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 1116971880478474256) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 7896107282434980642868) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 891820484734795844) (lf 7852597349) (lf 7852597349)) (node (lf 3473729) (lf 828755797709619242) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1044956066809086012) (lf 1122313)) (node (lf 100617059360903) (lf 7896107267041817853976) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 8043744296414825070664) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200706664) (lf 8560036922513145774088) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892968591) (lf 98966985670696) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 8043681221830785957916) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 1062924286098661384) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 765688908372852748) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 109964249628744) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 7516815400) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 122606687518758) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 8560117993903508357140) (lf 3490065) (lf 3490065))) (node (node (lf 990879889489084564) (lf 8265123208911926280208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 680003) (lf 8265123228703135580212) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1004418178912763974) (lf 7449927751) (lf 7449927751)) (node (lf 3162443) (lf 8707691962986127622194) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1062950674377441336) (lf 1335429)) (node (lf 1269903) (lf 83567984312344) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 9150566945342316298294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 122609640079442) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900803498022609030) (lf 963877532305375248) (lf 8560280149878373056580) (lf 900803498022609030)) (node (lf 3959775243) (lf 9150566928849641881624) (lf 3959775243) (lf 3959775243)) (node (lf 1695823) (lf 1117015860944044108) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 828737106011947016) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 963877534318641198) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 810743593928343592) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348761) (lf 122604942458892) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105595) (lf 1044912086343712780) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 117660831318102) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116998273120780440) (lf 900815588086579246) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12987084341976450695200) (lf 1004423675128807474) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178789) (lf 801731997163995174) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 8560280143281303289912) (lf 4630585349)) (node (lf 6509830161) (lf 810731500911099928) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 7896107289032050409536) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 122610311397468) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143965709) (lf 89620398833688) (lf 120954064437336) (lf 42333143965709)) (node (lf 892989) (lf 1116978477548240924) (lf 892989) (lf 892989)) (node (lf 15101141137) (lf 9150593986731289870426) (lf 15101141137) (lf 15101141137)) (node (lf 66528306077753) (lf 8707773004689676255240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836931263069331474) (lf 1008905279020490804) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107957927) (lf 98963563118632) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398212635) (lf 891794096455729172) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658034785) (lf 8117477196528920117260) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550643867) (lf 8264825971336519286800) (lf 12550643867) (lf 12550643867)) (node (lf 4094124085) (lf 7084387492795500675124) (lf 4094124085) (lf 4094124085)) (node (lf 1876131) (lf 122608700391484) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 1062940778773020710) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 108859436351548) (lf 4764803079)) (node (lf 335877) (lf 7896044216647034552344) (lf 335877) (lf 335877)) (node (lf 13490495625) (lf 9150566950839874437184) (lf 13490495625) (lf 13490495625)) (node (lf 7584210991) (lf 8707493781512778776584) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 864780749122306076) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 8264979100320919928860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 891787499385962504) (lf 14430134419) (lf 14430134419)) (node (lf 140754200363192) (lf 6272640659568023879692) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12147925125) (lf 1116994973108994106) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813337) (lf 105560632983592) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817037) (lf 1004400584578973734) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293443) (lf 6789167512429386874900) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 8043591143241168617488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 963869282075770932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 945863680263340100) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 1044928579018129450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 129750157590588) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 927825091357147160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576127045770) (lf 9150566955237920948296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332403) (lf 765686707470549000) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224988445433233416) (lf 107215269134376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617462112403) (lf 927827290380402716) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106488855) (lf 1004393985764278284) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754267504860) (lf 801717703512834060) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 7896026202252887867526) (lf 113260637044812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 113257214492712) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810589) (lf 909820589593149482) (lf 1810589) (lf 1810589)) (node (lf 3277077) (lf 81369766526996) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 6641530511643681980440) (lf 270363) (lf 270363)) (node (lf 1728707) (lf 1116991671688364084) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1004423676470984774) (lf 15638257863) (lf 15638257863)) (node (lf 3342667) (lf 97862440943666) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3293529) (lf 8117450199120411656248) (lf 1335431)) (node (lf 1564823) (lf 1008889885857480728) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 7379562422871689527354) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117020816129425608) (lf 1062964968028889170) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 8117477228414757322822) (lf 9597722763)) (node (lf 129204361715851) (lf 783712100156768284) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322848423038629232654) (lf 9150548944137946316878) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130775) (lf 74772696760328) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 95668451278894) (lf 10403094675) (lf 10403094675)) (node (lf 7852171285) (lf 1008901980485435432) (lf 7852171285) (lf 7852171285)) (node (lf 66526963769417) (lf 1044957718492545036) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105535) (lf 7453367388276404027404) (lf 2105535) (lf 2105535))) (node (node (lf 6789122479188201341064) (lf 1117012567442522202) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94905178124558541550665754) (lf 8265069182209072152622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 882806688410271800) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326245) (lf 828753596807315494) (lf 3326245) (lf 3326245)))) (node (node (node (lf 172037) (lf 3539297) (lf 891820483057057852) (lf 172037)) (node (lf 12953329821) (lf 8264952076524132401176) (lf 12953329821) (lf 12953329821)) (node (lf 57729259986953) (lf 927847081589702720) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 129750157590623) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 963877532842246168) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 810733699934355484) (lf 1433647) (lf 1433647)) (node (lf 15034073232) (lf 630578720997998600) (lf 15034073232) (lf 15034073232)) (node (lf 113643749955258445950943288) (lf 1062924286098604040) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657363) (lf 878307492667850806) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 100060658843688) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657838145) (lf 8560235083095773691916) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627467) (lf 6641530507245635469328) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 864790089602433076) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 122609640030268) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 1044926380800540710) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 1044946171204288572) (lf 11208302727)) (node (lf 30239724216359) (lf 7379562404179991855128) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 963880277192048712) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 8559955857719852957704) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 107212853313564) (lf 9731956875) (lf 9731956875)) (node (lf 12886327440) (lf 864776895462899740) (lf 12886327440) (lf 12886327440)) (node (lf 14832787605) (lf 945830694914506760) (lf 14832787605) (lf 14832787605)) (node (lf 13946292525157864652858) (lf 8560036924712169029644) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 5838675991) (lf 927848738507571264) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023607) (lf 981894675969933352) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567305453124927564) (lf 1004411579695415334) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3211529) (lf 6789203541226405904404) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 8264961079325340647440) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 1116991671688069172) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 827461) (lf 1004423676336767044) (lf 827461) (lf 827461)) (node (lf 3293509) (lf 8707773023381373927466) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 891820486144081988) (lf 79791760605864921497911300)) (node (lf 7046766631) (lf 83570400526360) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 963883575726948428) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315731) (lf 6789203534629336137736) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 13086851112) (lf 9731956877) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 85769423781916) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038389123694614) (lf 1004403881369075724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16779149532) (lf 7453313345080875483148) (lf 16779149532) (lf 16779149532))) (node (node (lf 48929945329673) (lf 123156241842252) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297269) (lf 1117010363385823272) (lf 136901614297269) (lf 136901614297269)) (node (lf 778327) (lf 1044928579018416170) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537))) (node (node (lf 778273) (lf 702645109854011416) (lf 778273) (lf 778273)) (node (lf 97926681079912863791333380) (lf 9150449851752004452406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 122608835002438) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 7305793456577180106802) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 909828285704781880) (lf 1597579)) (node (lf 2214830105) (lf 783709903146827800) (lf 2214830105) (lf 2214830105)) (node (lf 127007486173319) (lf 864793390553235514) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355080093896) (lf 127550328922200) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11476787339) (lf 878297595049787416) (lf 8707809069770579001418) (lf 11476787339)) (node (lf 1053944578863022218) (lf 864776894657396764) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714443) (lf 1117005965339525198) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 74774575808520) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 837768497676632116) (lf 14161207443) (lf 14161207443)) (node (lf 101167217918100) (lf 837768490630152232) (lf 101167217918100) (lf 101167217918100)) (node (lf 12691900407449987498056) (lf 1004393986301149204) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056383) (lf 8560172032700990390284) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635278472) (lf 136352529055856) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001260109979) (lf 9150593962542034059310) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 1004413779926663224) (lf 876647) (lf 876647)) (node (lf 3424553) (lf 882796790993616934) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 990899676335603772) (lf 10000343173)) (node (lf 15100813465) (lf 7379517368183718068248) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745161) (lf 105560633081920) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 6272523563778688778248) (lf 1941613) (lf 1941613))) (node (node (lf 79174300680324) (lf 107212585173016) (lf 79174300680324) (lf 79174300680324)) (node (lf 11142328850567594819598) (lf 810733702350274588) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 1004393985495842824) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955257345633878072) (lf 1062924286635638792) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12147925139) (lf 1008913531129298998) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 1116992771199516712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 990873288258060308) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 1062926485121859596) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 79169937801232) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 8265006135112823734324) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 127550328922172) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 7231952432688632627242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 115456506216508) (lf 11208417415)) (node (lf 10846928735012546469894) (lf 8265006119719660945432) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 99739700883462732043010058) (lf 1117002666804346952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 6789149491433807593480) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 89620667564060) (lf 11745222795) (lf 11745222795)) (node (lf 32439284441139) (lf 864776897878818844) (lf 32439284441139) (lf 32439284441139)) (node (lf 14765670548) (lf 990866691188293640) (lf 14765670548) (lf 14765670548)) (node (lf 2056379) (lf 7231889365801174908940) (lf 2056379) (lf 2056379))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542185) (lf 113254932774952) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 1004423674323501094) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 8560090972305744085012) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682637) (lf 7896134284241535614992) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 8043744285419708792884) (lf 1597507) (lf 1597507)) (node (lf 129757943210180) (lf 122608700784708) (lf 129757943210180) (lf 129757943210180)) (node (lf 3227975) (lf 8707908131370195288106) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110511187370119) (lf 3539327) (lf 8560199085085080240196) (lf 110511187370119)) (node (lf 3825541129) (lf 927825093638864920) (lf 3825541129) (lf 3825541129)) (node (lf 59928551710733) (lf 981902372551442508) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528306044981) (lf 801715506368626696) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731940489) (lf 136347495456808) (lf 9731940489) (lf 9731940489)) (node (lf 4094074931) (lf 9150512887853136592924) (lf 4094074931) (lf 4094074931)) (node (lf 135804116066455) (lf 1004410478438940684) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056879) (lf 8707691942095406694412) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 136352529055820) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288703129) (lf 123152819290152) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827031) (lf 122606955954218) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 8707773011286746021908) (lf 3391773) (lf 3391773))) (node (node (lf 778255) (lf 702645112269930520) (lf 778255) (lf 778255)) (node (lf 13490495621) (lf 927841584031563830) (lf 13490495621) (lf 13490495621)) (node (lf 1908841) (lf 122609103208522) (lf 1908841) (lf 1908841)) (node (lf 3162451) (lf 97864320221234) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p31708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ca84dc43d0862426a8bbc9e9015a2c2a8b9c51d18d13cbe28a850f0a2631ca78ecf2f22e63c7423b8f44a2e73cbc8b984751e4145d621e85c907f145ce23d8f2f9e663cbc2408f16a2e31c6438786cca2df058c282509188fa11e4848516d840608340cc43fb8b9e0fea3ebc8290fad45ae101820d033d1dc64148770a2d31f643b9c7bf0ee543262fd90c8a2cf17642f880c4a2cb0f143a1824507b91bd639e86f4a2c7193c1e180cd057945862b987330b1d457e06287390e5545761f585810afe10a28adc6c10d861caa3d6c86f0f59456613f82751f2906862ea85d1212906760ce82050341455e09284d286570f0419551558e8e1f4288ac3bd2229454e01783f684df091c03182c904dd454604e846ca29f06c40d6846ca29b15fc8678025035608728a5c8790f4545262b9858f0396451e416877f90ea1dfa8a2c23d2287058c0cf50f38d1e43ca8a0c7330ae6193424d866521ce1fd2062c6db0db2170a060c0c10016031289fc24704dd432612390c8a27b07ec0785139834e14d2899c64f0cc944b63278257057d44a604e8470a24b1764891c6310c89446e2b98231222a163c88cc7c9106720d4419511584620f5a879c3c104ae193c15f81fd0659431602181150049407e0b0823d06f2067a7e0c57b0ad6165a3edc04708051e6630986c483db19ec09282f483d707ac10181ec8eaf172c12947518bd20144208474d80ee1d263c8874790e21d5a086c10d2052176489546cf807a040405e410d8b8a16bc2d5902d021a3a24016874d203e0f9414187511f2e1794026912d202a10f43ed87470f32099419286cf04a60bec18b83031eca43147f246cf887a1e443a487570d9d1d463a885dd1f8240aa80dc107017d3f062d785a9054e44648798fc08ea304347449015087a00b43a6901f07ca171480d87950ea21f5c1fc501b821a3a24141802d205a171489247db8f9e0fe2367c5e504fa0134131913300ed1b2e36787110d951d3689185ad0b521d341f1901b093a11ba3a6c74d22460434744843d222a1f3c3a387db0b5a16a4894846ea22b17141fc5027a1c61f3a086c10d0ede3be404d9023a27e3f023b7c2ad20150fce1f083f28a5316b42d384490849043681691150a5204343a6d12d202914a62d785ad062e0c0c7b28fe5007e0464012410da27a40b42d685a922361e3c3a387ff021a00f401f8ef91eca11e4241901f204e14a4238410da2361e543a887d70f261d343b7913d00760f8488a85c50b5e16b42d38025021a408c7b283f9026210ac2178171203602242128101093a3be423c901ea04704343ca87510fae1e3c3a387ff07c240b42e2811902363f94811866d098e0fe42739138a23700ec88a85c504a6446c7e082a51df244c601e9130a27b00ec1f09115205a171489e803d007e3be47b28317221e1f5c3a8879504a60a9488d8fc0a27b00ec88a902d0b8a16bc2d6802522761f5c3a88795227e3f0488d8253062e44f289fc2a3201544f61818f6502323f9289dc3e107f544e62d685a7085610bc213901aa26f08cc0cd5115a016445401d90150bba0abc8155135817607540ed821ca25f03fc0485115a22a44ba899c2b701d20b52897c0571f2e40b42e28277224b4494129512d8bba44aa88ac059203644bc80a85dd205644b488a513181fe02fa897c7950ea21f5c1f185c5085e0fe2896c5a90b5e016480d85e300ae3e5c3c787470f32012c13b8263056e0a72895d02b055e402a88dc5af0b4e09dc88d5129891e127480d85e3009e103a893c74d10ba1a1a892c3132015448e053809d22433f041528ef8a23f4464815511d8212022a889c09922251f9e3f3886f0f9d446e7cb82c104dd446615382b11f82026c77c511785623be288ac2a71f81444e009800b012e04040449111831e062410e510f8ba600e41fd510d8cf21ba417b4133822204ca885c6a302da1412294c5290a6e408c884c3e70cd6044426451078f264416425876ea2070114201486b82ae1a340c286bd0ef620d4435510187820554347832d0d7a1ebc43c8864a1ff1b742a34091813602ea047c0910012023a87cc3ed21f143f62f8833500be09c287dc115043a062c0a850f98c7a029c23750f78dce0e9287ac09b21e70b0414e4115822e045410e50f189fe1a92877c7ad10de2162876c63f0ded1be62c08659094d1bde37b870f0df11f8e41487e2a1d70b0416a50e98e1a199443b90e790f22132872c86f0fcd438e3a387daa1c3058c10e50df9086216486d48058e9a201286ec5e3081d21163a48844a1b718442d08680a1b3176c86c47dd8e921f7286cc3e9089a100a86bc86f0f314356115857300da163c869c0f521a320c43b2c8530ec9433e0b3816b004905960b48165004943360af815d0049432e36e81b10a8d4326031827087ab0ef41ea50c78632431608c82f481d702b407550c3a1860d8c1a5835f167d430e8618bf7069a2d42861c35106ce2cca860c205041a07a285fca79191e143c6425021835a06c42385013a17e40842429012a17f11fc23c9018a17b1c5c38a81d703ba087285dc207041e07a27f4c42f087a10e475442fd9fd20bf485d4eef9dde0c0c78942fd861a0bf47fa4fe9860e3fa285dd0bb1fd30c4c17f8fe8a1773f8c1819010a1731c5c38a805b00be08721fac3e107e938ee0168037006638ea85bc23107a5) (ReplayFast.packedGroup 6 0x46fe8df83d487a70f4c8dfc7c91066163a8ddc157030146ce0d88be8a1a708bc05890d30b1d469e0298055043946663a58788a30b176430c513da27a073a8bad0d3239120f6100883ca2cf03c433187698ed2215a8a9c013010d45262e991d88b4b21042d251398466479289ac4130a0d446e06780f2a20305b4351910b099a0d1c09282f6a1eb049433d82f6a1e7092c8cc50df808644d286ec3ed234d436e2e390daa16f091c8f35091844a45225fbc35b21e521ae28a886a90ff171c86f487d848e473a43dc35d220121e61de911a90ef15ec8e148758afa46fa439c3cb237521c623f909090df00bc8ba486987864612431d1b317ed2176123916687f70f841fd485387c2454a428c575227120d61f190dc8f331a543cc48298e721bca40fc24921e90f5e1de83d6857b0f0c15e446387ca118a2c7c5730b1d102e1f1840a88230f8c208432d87820cb215fc3c3057d0ca61e0832885770f0c15d47cd877a42da1e9c3bd07a50f461de83d0879f0ef41e743f787c20fda263c3e7098d10361f1840c881f0f8c20744c387ce130a262c3e7098914c62ba85308a6b15d429a44998af212623a9c7cd0ea51f2e3e687ca8f731f343dc47ab8f9a1eaa3b4c7cd0ed1080641a82008f0b20d43c247f3906a1fca3fdc8350ff51efe41a881e8ecf20d43b3477b906a1dea003c7bf000d1e5e3df87968ebf1efc3af474b90521d2a413c829104d205e4148816900f20a4403484b90a621423fcc8530ff11e9e42987a6901b21a4406481d90ea20723f8c8750fe11ef643a87bc8f4321d43d0483b90f220ea3a7c8790e9d206e43c881a901721e440547f590f21fd23ddc8790f751ebe43c87ae9083212c42e48259096209240ac84b1029208e43188228fd7218c3f5476190c61d82408c87110211e36437878c877f21bc1df47ff90de1ffa386c87f0e1920fe43d870c907b21f4386483b90ee1c3236bc8730dad169641e85a4907320ec2d2478d907216923c5c8410b491e2641f85a484031e2c10047538f1a08023a7c7890401001e3a980068e971d3c00347458e96001a1dfc745000d0e5e1df839687330efc1cc45338aea14ca279c57709e513de2bb84f689eb15dc27a44978af2125a24ac5790929126e2bc849a88bf0f9422f446187ca118222ec3e508b913261f384c88b1b15cc2c645898ae616222c5c5730b1547362be91cca38b08c48e251bd878e46f287fc57d21fd46461e29190a33f15ec8cf5197848e465a8b7c57f22dd464e1e39192a3e30dfc8c351c9845e458288ac7372229453e1f6914ea2a30fb48a851578cf6455a894c3ed2251443e1f0910e9f8308e47e0452980b214a2886c24b22191d461f187508fb70fa43ed510387d2440a87bc3c721ed432e2b390ca859f0f2c16744a78b02129a14cc24905310a76124829c8537092414d440387d2100a2a2c57d0a8911ce1f6847288db0fb4236446b87da11aa863c24b218d0d061e48340868b0f241a2434787920d1a1d2c3c707490e8e1e383a284e3091c138426d848e09b214fc249053d0bc612582f085eb092c17a44d387de134a135c24704d5109e1f584268a1315fc28445078afe141a282c57f0a090cfe1e4833e86870f241a142f984960be2179c24b05e50bde12582f685430924150442987d610a2212c3eb084910861f5842088470fac211446f87da11ba238c3ed08e114062bf85008a0715fc28143dd878a0f722cbc57b0b2d152e2be854a8a8f15f42a345498afa1522810c3ed204146861f591c8a2ff09248bf45c18b824682885c57f221507b612581eca3df011486c50fd848e43f28f6c03f233605428f5c18123d320bc3bbc8690eed03ae11080ad01d607ec0e451e7a19209c42f88452a3cb050c0cc426f8bf609ba8f1c03907f147868b483f8a3bf04448ce479f90d21e7a3d9c8690f6547760d781e2a3b700e48ecc68523af0fe48eac7d710bd474e087919ca3a31dc442f51cf80b6471c89f51cd837243fa8e5c05700c6114a8e4c0630bf610a236cc24b0dbe1b6417c51c781c6037c01243f987c20fe28e2c5730e6e16328e1c5690b2d470636e85670de546fe0dc80d704391e1e1128837039a1f343c351a5846246928dec6df074946ee14a83a48b2315cc2c851b98be218728dbc3c902c20cfa8dac82f10cf21a443351b3a36646d45058357140d46d61b7835d166546ce1b8835b06da28f28d8ce9b1c9a070c72b51af8be218628d6c057007e021a52aca01076629528d5c2c905a53cd623b84851e6946a638887190ddd46761f08039026245a41fc4bf797ee4672610c3ef07d21382569cc2115c20eac56944198afe1a7c20c8506a34f114c24e8428a34b15cc39b858d22320f528d1c043012146862da801904e10e9e1e383a6a33f08fc2cb4bf797ee0dac1aa8b3e97ef2d441ac8bf6a33b292c50d835314c5466e00a8086a3330be40128293036e0ea28cbc05704e146562fc85f50e5530861d983b91841464e36f83a6a3231cf41ee518f8c2201e4424875d90521d728c6c23b033d462e458836b12a9462612385f104d9461e1e2823d07b9439e06683c10c9e1ccc89686650f47439c3d15185819a0afa1d4c3c70751460e1e386df075146060d781e8a2ff18f4053829ea2fb15b425c517b8b921842292c4e90a4945e622984a30851426e4ed80ad15c541ce84d9089086e)) (q (ReplayFast.packedGroup 6 0x6bc8c9461f8c3e169c31052b1a1a203c2957c427094d090e399822f04854ab60ad869104021edc19552ab827205140124173845e15cc07987630eca1d3c41881730b214aa601e80baa54f132c28252a5809a09920c2c06f0309443617b910d0cf6151a951c03f01111fe63fc8830a54306ac09e81e4a53f0464178529d82da141a94bc1630a0d4a361138242a4f7143c65252178d220caa909c01502a146fe0569166a33f1d4c3fe513d82c644d25f7c84510712fb6265910a97d318445eec8450fa11dee3bd83d697af00fc8d38024979b469c0434bc387720f525d9c5f7084d2eb639d920c970f20344174b318db60a7a560d0d124e528ee40e882c87ab0f540e787850f91202e06780f08ac3498c1fc42438c9a033c8b341f5901620ac2c8414182822fbc0fa84ad17ba2f5c3268b3117861cd412185610fea213490b42438282041c5f78b3117861cd40fa84ad17ba19345eb82430c86198c42b87cb24620ee41d5928d158115865988bc3045228ec1118ac103e62fbc0a081f5095a2f743268bd72426126c24c8be5080a115422b816317d2141c0d885610e321522598c14103ea2f5c2568bdd095e2f34121857b17de0f1416880fd170e2cc41e180d50c12190c3308855109a1fec8a59213251644b49438be517d22eb4145816d176606ec10e456d817245320facbd717de2fb439981410ada07cc0fa823104562f0c51d810905a22e1c598864313aa407c5d649d58c9e44b437fc7a30cc515b65eb8bef17da1ccc0a0856d158208d408386ff0b1e20c442586430cc619843268bdd09564a7a499c1ab035a00922b6c56d178615548df456d8e660504120856d1582041c1688b870c9e190c33188551066163c37fc54d0a9e467a2b6c7330aaa163c418884b05a22e1c3279216847306c40f44141a27a24cc11c89d5028208b45e18743252e165a0a0cbd717de24cc4ea8141019e2f742548bcd166202c4321929c828324cc89e8bef24f615b437f8bd713aa02c432180f10ec61d9c3fa88550cc205045ee84a9253f2f343048b30a4f72f5c5f7893313aa02c4321927b019e2f742548bcd16624a7630480710cc21da407a527b93aa2fbc5eb80b10c8624cc93d8b30a537087419d82cea53320743fb5297926615ac89e5295835e460a499c9d517da08bc89e8bef0e660b545eb84b70972190c2c0865901ce4a54499854d0a9e2fa40d890cb0dba12ec265854917ca027405f804303ce08cc51d850f02ae16444178831101a212c27987070cc524ce215848f0c8602c4399822f12664724869882f105a20c440687f10eca212c245848d01e2198c3308455005e17240fe80c90e0e192432584a7080a104c5f284f707f21f3c872878d097a118a94ac2d501ce19645eb8bef227a4a542a6854f17d206c40f4823705b54a5632189d501621ccc117913d2392434c417882d1062019c40687f10eca212c24580f10cc611540fe8707094e10142098be509ea143c51d92938466050c8b681e2a52306ac09e81e6a3d316448f48186a51f1f9c1fc528d976615b48c0528b88ae4a2632884988ceb19d439552878ca20af2942c23723014a0e3089281908a1e4293fc7c924fb20cc2c851b38996151c38c8504a33f46cc0f4513da27a27545608bd7015e08845f7873b233e48ce39d9232a33f2f0c39a83b9233d49ee07891670ece193442a8bdd0cc212a43048bcca4f31cec43b5277819a193c8b35275834a0eb40e7513d93aa2b045eb8bed227a2fba8dfc3b9237d44f62aa80af0442472441688310efe1d9489e927507722f0a93ac221015e15548e488310eca03c40fe884b105e1ecc8ba8733166243543218a3b0cc6198411e870704fa0a148c8832d06f22eb2939c0cd01e149c6418884b0eca20ac8a580cd0c9e44cc434827d01e549be319829aa1c315fc87041418932115422b8be90dba48fa09bc141026e0092936c28b0731484e25784ad179a484c5ee526b846246fa934d20b0cc5499e2c891e9030949963279256a33f49640fd919ea4af1cd492b52638f2e1f62930d14b0ec5497e36a84570a691dee3bd8184a40f05941a2519fa46a1f243c287670e6a088c9038bd7015e49640e780cf0a9a2f742548bcd00de467c51d5229844a02b48e4922924bb20c40fd876501e148963269224a4b7010c05e525987aa48bc0785257a46a49569088662a4a706a436a8398a4a33b9c1588fdaa3e747cc078524f835214d2926c207042a0662925c1610689492602b913ea48f17c489f5245a45e0f52921c157030949060098426a47f06c42a4523d8c9a126291dc5fb084d48a61129228a4731dcc40c466783761ba42a446618cce1bfc3305237844a163a91ac223246148ce1228876a4631cd41ea522f8ece1f22916c57f0996432a915c73707a948a68e49147039d489e41987a8a37f1cdc8df5225819e1262911c76501e54886326920b0cc9487e4258664a43b06940e751d5a3aa1a2290dc09d018548660e791470b1d485e3218662a42b1b742a452138c9a101c24d52118f96215a907c2430b2d48361218876a41747fc2c852098472165a3bdc77b0f91481e07a80af17ad481630492038c9a1992900c58f23ff20cc42a51fd8212023a8fdc651057d47e62f89196a3ef03cc8fac7690cc947ce3b28782a3cf20143ea51e5901a13ca8e7c215033d470e8e490d101e5) (ReplayFast.packedGroup 6 0x4544703876108ae02ac094857f1c5607843ac8af08ec302ac094857f0b0231dc2a78e2b03c22bec3acc1a7212102d69eb857b0b0212c40428ce50856320c39980e9069215fc68b80b518ee153c43c8c4306fe2dac1268bd8816b1ccc2bf820b042619343328855106602d42c7854d0a9e15440f48af0816b1ccc326866510aa1fec01481f3044a450424c804f08ae024c03a80b50ec21d62641c2190af615fc105857d0b02329c64a8c831946115c2a78e071c5612c425b9151277e021468b8e33090a4f7e6ed84db03314f7639a864d045a487e90f83d6a7b71ccc8e493d9a3fe19929ebc5810afe29ec2be8a8314e24f649eb84571a2e38cc70382ab21f235e290fd21f0f8d4f5e2c0857f14f615f454193bf27ad4f662c0857f14f615f4541915127af29c49eac4571c0d4f4e288851716e53cbe353857b0afe146c797528d8fb21d7c9469356a7a3015c01f8193279f042404353cd8afe15f4334866b1a124f2e08d84d298530ecc61453c98a2a2f829e3c3ef22ad4f1608491aca7870c9417453c1862e094a946c7d1108a1f643af87cf21c6178c9ca804f0c1e4a3403b4d039a06468467753bf8afa16049dec63108d54eee02c8422a7671cec7e053ab810a0b6a91dc6e903760ea24f4c0632475201e5ee860e880327a44f241338b8e4caa013c02727664eac20082ad062e19ac1ff8041008e201c74b84bb0266137a403c5d510be1a1a099c66b0ee2201c0998131098e02cc289850f0ad2316a9dcc393053d4ede3b888070262145426353b180a2098a200d3b10802010402382b10c8a39629dac5f127254ece023804102220ab472a53b180820ac41568e9d054a18cc73753af858244fa9b6c09308fa4db29d6c2a51ce9394618183171ca14eae02082ad1d3d4ea62f78424a74f16e414f53a5800a10429a2d34509854e8e356851ea7431b742a2539f8c6619129cec63108dd4e6e356860ca7330a742d8913ea72f18f423853958bc610dc027840ea7270cbc13853918dbe1bc2952c5e525494e3e19782f4a71b20243b98130a71712141fb53898e321c4437845098d4614229c3c5a90b4e1274212801308dd4e16019802d1c89466628e8b0a84b3096412d919887ab088c1ea5383820e03029c0c17700f14dfe1e483c5070d4df639883d6a6f7127404e853708d94de6006801b017d4dde00980bea66b00f499a5375801a006c05e53738cd61a1a9b8c6af0d094ca6006801526514dbe006801b020e02f29b6c52b08c14dae1e583c505ad4da60888130a6cf094c93183f6a6cb16e41505363805e0fe48aa80768fc705c48ce47898fc61e229b0c7cf07f14d7e3af8078a6bb0f2c1e282d2a6b7169c9acc5b10c894c1e9838b1ca6af013c03c5355806e05d413f8748a60b0f241e29304a6a700ec2b05351878e0f241e5935104d515862b08252a6a3005417c85b304d92fbe5f78610a5034a0430752c7a69a32049638a70a69f0024201534d89ce42fc286851514e94d2e2d8846ea4fb49f43db53498a36328299dc5c7060a4cea9a3c411098e4d1640287e0a507172c9418756a6872a3c2a78a92a683171c3088847267f2104340533d8a1e32ba4f4c5150a36278a4f2c9e51366143c4f442018af203541005107821e0c04883533b8cda4caa99cc037061605d488351298c6244a299bc5db089a1f6a99ac0892667004c05e440b8bc6102a998c53722514cbe02c8426a65b01042278402a6571ab4342532982120222993c1250cf60be2992c04108054c8e32782bb0f561c3298cc3c707964c62990c3c7079649ba8e8d1d102614c7e09891d10d094c7621d83f8a6371ab40a0531981360a62883c131220e1d5a98bc4370bc6013c2085315806e4c4e098910704a54c4621785e322f54c3e01d92dea61b17bc21346718ce2044c263530b82f204c2984c8410f254c169828388a1b3010486c42d981d20b62983d30706a60d645155307940a0d5459053058e2e1c94362530387064c060a3819a89e7145427952ff8e6a49661169258a5fb1f2c38646758cf219d297dc68f05be0d44194528981aa4a2297cc16303314bde21c917aa5eb00b413f85d5061a1d2603c874904a54bce026802f00f245541fa52f182ae1cbc977c22b03021ddc4178590a5db06ec3748546a5d71ce436452e981ae036401252098e7e4822973d22f07ad4b963508346901708bc40552e3845e1642348c69102b60cb2279c1570d1a13ca970c2dd06414b7e2eb83f88f731ee441b52dd8c9a198a3c1c84b0f05431604d824921894b6e74681771ed14b2e1ae92caa5b30d740aa868f06594b5e96b90330d6242d296bc6ad0d6a40d2967c60516fd21ee303887aa2e73cbc5498a690a222a12797cf2f22e632a2533d2cf14cd4b5628c851714014b4e8bf82490a96028c0da829f0b760092901c60724054b3e28c92ce8a1305b428452678456499a533d2d118d6146c53352d18a1a143c53652cf8a2e142c54452cd8d1a1ae2965c15525754b260d581e2a1533c74438907d090a42a2963c51b217d4b16091811f04394b0e28689f8a14b429479f847921154b062658500a57f05340f152bd88a2187a95dc72f0456146c93352b9878e06bc10e52b7835e0ea290bc15b242d1ef617d929f05f90e661cc87bd0f854ad604d92b297d32fa41fb52b38c660a72915c2312455493e36a924e8c43))) (q (q (ReplayFast.packedGroup 6 0x1c54362857b0afe15c42be8581199a00a421f860f1aaa46846e4845318ca31cc6378c6b092612442c385850a5e14b427784ed1079183e6e9843f1bbe1ab42e3857f0afa179413e804d0c22210c42390d7077e210495284dd07de455c6ed8d850cd20b84342408d8e461c5436284bf016a172401a93d50fb21e5c30786a90d5e1ab46d2808d04ee1d5c181910f1b19023605a857f0b0235748d0870d0c4e35740468cdd0506013c21785c90af6160425980e926c51aa67088ce08c4f15fc2c08d5d234237aa307c0b50c1e17942f18e028c1f02d47138439006a17249ea87cf21ca382c6eb87d1108a1f643af90e307c21c8c38a86c519c21acc35486b51b5613746ed85b30c1e10143c686271ace1c34797808d19d20a0c9ab408d807e064c02b808c8e1b4f442294627880a15ec2be8751081e143428a845b151631b40c984528c1f32d486b80b50afe15c42c08e031bee1e3431586270c521c343d5842122ba11240258ce904fa183c03b916304c538462e485a10bca178c701803527aa4cfc3ea4e079aa646846d84e038afe16046b391a11bed338624180350b920f842be8ce11c16389c9ea87cf21ca375c3c68c8b15ff15ec2bf858108b6327464b85510a1e2bfc0a193de9bb715fc2be93ca9baf15fc2be85a30cd24db49e58e1899c300d42e493d50faa210467084dc9b1f046417b4ce18b9215fc2be811b09a619a434044bf816a15fc2be8e031c5e024c2e38ddb097e375c6708e1107de455c6c78e1d0cda10e4356830323b133867018093016a38bc6ed93e7097f02d471785c70e2a1c8c26c8e110d8a387435684bf087e10cc67082ab1bdd12fe6c883e50af615fc2be85811be613a46f791a10556357c670804d04fa18444218849077e1d7425f933d00f137ce2bf857d0b02329464b84571909376e6c88001000600d40148dd719c213641558e111c3a37bc33584e908664d1a6c8c57f0b0217942f18d5f234237ba6bcd1ff0cc51836422860c9a8b0acc6944d17801a466a672c57d0b02454225ec4bd0f1921ae01d83f48eb30404043440f80a217a420740b5816a3514672935f10d6376c6a28ce5005e37cc3ac8e0708f2345c23a8e2b1c6a174c05a84d71c4238546bc866b07f21f5442086810a2a146c8b44d4590d6376c6f987591c0e11e468b84751c56040457d886b1bb637cc3ac8e070b0215ec23c8d17020212cc2158e350ba615fc2be8d4509c2308401c915707f236443ea88411b8121ae6f9857b0afa16049f48d1722a2381c4358e3308f638ac9f08ce50202113c259486b8b0237cc2be93e91a2e454470385dd265a339443593e11c554fa69f68e0708fe11f47198e2b0bba4cb49f453ed8afa16049df846b1c6616a4243932d1c564fa69f08ce4a7cb146c64b4745900a1d12435c0b51c4221ac0bb852b1a8a136470a53e1816a136c9afce2102ee35129a4c12909c1449e8da86bc9be737cc05a857b0afe388428a851b190137ce05a81710e2a15ec2bf87231c421b1485f4dc18cda174c182868690d702d438a857b0afe1c8c2be8e210d8a21ac99e8ca490d715ec2bf857d0a2a4d223c5c37110d502d605a82af1b811dce02c915c8ec34d7c3c542ab8afe16049f640b59c6a02d471582ab1bb6174c3b984d71c2a38843358d791b8200ec3b08313224e1f523b9ce35016a38ac1558ddb0ba615fc2be8d45062e1dcc1f791571b223884087919d1af34f842168df28ee702d471584e1055738cc26d84d527d2385205ad3e51a2e38cc6bc821904160aac6ed85dd220602d42278198816b38cc1558ddb0bba4f9468b91031c4202d426c8e1509d211046f942ab8a9a0aac7038d790af615f41f884750ee6051c0a193ef17a32f4c55b855117a14fbe71a83031b22443e9eb84dc8ee7376c71a857f0afa35142718039221e0fbc8ab87d91b221dcc087830502614fb602c844508454fae23c913aa7d335e405a821904161774710819909d24c942228df2a7cf12ec26e53e5855a37029f1c57f0afa1604236846b003616e426944738afa1604053863d08e54f862bf8581085610ec211805919c9369e2bd857d27be115c6d353df8af616049f04d799af21c7438a86f09af34efc70380b50e2a15ec391858127be38843628d7908ae4f8653e850d150135e62bd857d151602d438a87231c421b146bc53df816a1c542bd87231c421b149a653d78afe15f49e353d5890644ea6d3ca8b1af314345474be58416084c2be8a8f0aa228040a681e6861310ac8ce40b5a7ae02d46d387150e4638d43638dc106122f92155c57d0b02454487c93bf1a2e35e41558e3297cb369c10c857f041638840cd86b1028e2f92943c0d5250d45a62bf857d0af632842c08c93190245449ea4d61a78e138a64ac22527b2163a096d1690259320e29088110fa12bee0f080c08eb315f42c09151277e345c2428e32816b15ec2c084b727ae15ec2c080e9016a12c40428ce5085615fc10c820b0b0206643ac8ddb08a600bc8d08d61009a01d43af87d90ec30fe42e98e348eb315fc2be857b194231fc0a184db1602155471540b5a7ae08642bd857f041615f42c080b51926320422b8e07096245449df80851a2e38cc243848527be38aa05ad3d7043215ec1058581096202140cc93d719061ccc2bf857d0b0202d48a88e070ec2115c3ac855102862bc23acc5810afa) (ReplayFast.packedGroup 6 0x380c38e8cd50d5212446a0c4db0de51aa635685990b421aa2660c5e30bca380c35685990b4215fc2be85ff07de455c2978cd509b235d2297c5e30bca380c35685990b421a1442c87ad0bc205dc65c852f09220aac6ab8d87232e043c9e1452f8d5a16642d0843923b514ae01b8130899317942f18d8d1a061aac2ff8d410502335404682630c4e16642d08561092233942978e031982216443087ff0f2e094c00184c90a56136c6c84561807610e42b04d8d8bfe350466a85e50bc61aac31386b50b32168426c8e031aeb1244354c03b0d5135062f285e30d56189c35a87230bfe1c5436682190afe082c2be8581025205e40cd88c11a8204440878d0322ae35466c391a11a9d350610c820b0252066c2f185e50c4e1aac0bc87230bfe1c5436686b50af615fc544857d0b3216842c0934d1b4e14bc8a882631c0600c48e8932a9a0715fc2c08d5b2342379a660c5990b424dc265cc57f0b0233448d08cbe91ff178c2f287150e4617fc362931b0c4d1d566d8857f0b0246846a946ab8afe16046cd91a11aa112f66b682a31b61098e2bf85811a05098604680b50afe160413085e50bc6340c05a82610bca335413184bc8ae3004c06144bd86321c7410983a9253e0cbc6a682a31aa5098e02180b50bca178c70185e10b9612f404d8d5722ba012c02c8d53051a32fc189802d04a61e543ae807701d202fa130c0b519aa0c6408c808d0e3a1c541308d1d008615c46b38d8d04ee15f48948e0b27ae38641f385cb02e2064c674802d009a01e43aa90d704c64a9415b8325218e4ad433486ab1afd15c618c871d04260cbc25e857084c3098466a832f218e1d862d585b90c8912f619790c70b72207a130ccd50632023405a87150e46376c0b881930d8a32e41468261256a0adc70884bd005a013403c8263097f435c3aa44bd99ba37ac664428d84ee0a0c65f42618afa44a405a85cb27ae09846ad8d591a9a35741f3866b0c5612fa130c57d2252064c0b880b50b964f5c13086ad1aea37fc7078cdd07ca18ac335802d009a1d82130c19327ae02d42bf857d0c22210c86b8d41064a4a941308b7716fa23fc6608cd9051a12f26a0c3190e3a084c2b84cb98b9633bc6878cb904ee1ab46a04e119aa635746f5c3132635376e66a831919aa376c66a808d016a4f3467782771a1e1ab49a04ddb82321c7438a80431b19375e343803b23ad36360a881e10de535ee35686809a9318cc40f4d45a1c64e926a0c02d009a463a69ac57f0b024eea3a4c04d0e91347e67693c9146d33b6286851b146533860c980ff235933560468ced18df15ec2c08c6e996b17748814cb38136406a637c107096d31ae69c93c71a453196219842f1ba5303e117917497df10e497b8bdd07ed2bfe3358684951f006c0a8408d811a2a3c2398af385620a946bd4a8fa77e0232545c11902a1183630687d0907b042425b47ab887a214a307c5e5009a09f413141e5807e4f3a046c1e5011a00cc15687ab016a136c2e584d70c1e371405a85cb0fa221142bf85811516093441e93111b6246846a985e525ee36ea545c4d71b6e19ac3ea88410d0a20f63568dba8f57136c1568dae8e1b18cc14f46b386260c0c6c146ab8c561e32307c0b50af616049f583f90c1e10ac259c10909651aa621c91d88c1f37ec6e68cd507ce21ba2c3c2310e6e0f5c88c91c48ae30ea494f41e5811a34d40f28571080a15ec2c084b1096e04242294571816a1c543918d4b1a7a1b1435684d51be613a469c41e59a6207946968d451a921774220857f0b024d3c21144c1877e13043c644bf8d5a2fba0f2c0b51a62079469a8479006a17242c0857f2342347c2b8913b0fa2211413b8d4b0c221ab469e41e58afe1604215843d0846016465e408d8156082c109808d1a8234d40f284be8ae315fc2c085e50bc6347c8d08d30897f11f46a580b50e2a15ec3918d3d0d8a1ab430781c195f21544647408d897e02342b881c108fa136438a87230d8a161c2bd857f0c1e42fc64781430aa22be2307c57d1915161e23e857d1c1e14ac64541c1897e02342b8847d09b202d42bf857d0b0e183c35686ab1c1e14ac35481c118fe16442be81c1069220bc3bb86b3237629ca359c57d02862bcc0e38dba838307041158af3028629ca354c57b0afa321a307c57b0afa389c70c852b190e15fc2be850d18fd161e2c386af0d5a36922c3ce270d6a36aa2b8c0b51c1616142b886ad1bfd161638a87230d8915c605a8dff09b237ec2b88585087e10cc66a82ab1bc516162bd857f0afa31bc6398c6b25a215440a18aec8ae315ec2bf857d0882378c2748ca51952153c642452f8afe16042f285e31ab246846f144efa33e1262276c5c9087a0a0c30844918afe16042f285e3064f35548d08dc8811b12fc05a87150afe1c8c2c086c5011a37346ef8dd30d5a12442768d55064e14ac2778dd1085610cc6ed8dc90b661082193cd551ba608642bd857f0e4615f46528caf132e13742879157151e36141a38193181e0c9c6cc44ef8bca1ab42e383e50a5637446ed8aff0cd220e442282770c2113b66ef8dd30d5a171c1f2857f0afa16048d08dc90bc613b42958dd107de455c6ed8d8515fe19a43c6885906061a12276c2190af615fc391857d194a32bc4cb84dd0a1e455c6ed8a8f0b66064c1a19196892302d46ef8dd30d5a024c1f28cb30e46)) (q (ReplayFast.packedGroup 6 0x1e1e3c3858ea6e308ac11389c2a6db1cbc5c1535f8a1e2dda945d28b18e2147465853558ade1bca9a7c56909c94d360aa9266a68f02cc2aa921ca6830bb48c9820d068d4cfe0aa87f8a43b08941d9921c87a71cdc1e950738e5e08ac839533d8e6616422c4c7330b114c2e302930aa673157c2a4527d8f660cb2839d2d90a3649f2751d0731d454cce1dd8adea65704ac0e8530b8a2e4c2a98dc03b22754c4e28c851b18694c2e399865d0b214c261fe85dea027048410e4ef7a0263bfc77a84771ded0fee23b83fa80ef1d7403b50ab82da0d12849c03b04a503b686880ec9ca317a49d841efa1563d1c23c909283a7394472d83011d0507460e881ef03a5061e38d87130de1060e0c381f1030532ae6588a950a1e32aa97bca6106d23152968c37114c14b3602f8270a55b0e1404752a5a1ea0d1a8cdc72f23354a76031913ea493017c92451bb94d631d428d8c709fd31c6c38991ba9d473ad47f48ea2a517146428d8c748d7308ac28d868f02aa1cbc35c47cd96fe1f345a746b98b2220bc3bb87b310ce1fe40c083050d7149d6397822b0a36164292fc0092665492619a8270a48711fc24c51f38a2a490a8f8c2310f9947a6112919aa3b706040fc81c88da71b4c23051d982320bd28e8c11502a147162b780c08f9b1cdc93f87cca37715a437750b38d5e42ca2b5c56b096d467e96284d2a337145c893d1270b21214e0178852a31f112c02c93a8a2eb1144047485380ee45544295169a36a16428aec06121e51976418884b0cb91eae3eb87aaa2af3c1c23b8f02a25f11e478850ad813602fa84ad095215a11e47a5512d87524adc0db80c2897f00bc21e804d0c1e12fc03b510f80b21092883c66d021e0baa403c80707ed0ba608782e8a197004c14e50bf81460a725f7c5c917dd41de2bb92ac9ff708ac8f44ff78b9a1a022b0c5c90ac13d7618a93729be7173c6f94def8bd637ba6c3c22f1b0d14ae2e5852a83eb14340fa4f5b806a4faa670c5c919c108061e182009e5f035494541a98352497a71ac3c3225938ce1dc92349c5f00ec9c24e2b847e450a439c6e710e521be1f0886e8f9b1cdc3e64e218e7a47c270ec57d21951eae2e487aa9c2b174c98e4e118a6e11c2707c6a32539381e2f585ed0e5537fe2f893ae8ff31a3c195449b8b1e1fe424d4df388ee0fca211c061084537be31685d90b8537ae2f9842480bb017410e4497819e125a6f3c31105fe3d726f1c37704d9376e6ed830306023df26edcf5b062e3fea6d3d07706063fda6c8c67505ed22de1148180916b22d445b85c29b1b088c11682291341340e2868d029b0f033495891c89787089439b8bc290f31cdc43c4d75819e193424d4d6d848a1d0c2cb4d67814a14fc2384d5f81360a7a6aec7130e361bba6acc7390d89355e2a791c89aa308dc1ee4d418c9a4f6a69ac2250399073e11281ce9a1f088c05680cf23e649d2681c72f25990ba633682e883eb1cbc11581f509e5338621791e298ff154463f4cbf86f2066a47fcd0f055a36ea3acc03d0eb120f618083111b051d6602b875888e7357423987558af61604258462780020fe2239c26308e617fc20284530af6160441e45998af6160425b447388e6356413187150e4617fc2cc86271abd16662398d5904c61c5439185ff089e1d5426c8d5b0d8a16642748df28eab32fc10c820b0bfe33540cc81770e2a15ec2bf87230afa17fc3628599268642fa313c6c50b3213543138df288e711cc6a68ce519de0aa46a9462789d2356a2cccd670d5a3572297c2c10751098e1318cb90506172c2bf857d0bfe1d5466a85991a060fbc8ab84d90a5e380c3138327060615822ccce0307ce1d542ff8cd504c632e438e87150b321e543eb886f1a820c9a2ccc263197200b42e585990a551f8e08391a2864f15fc2c083268eab1d543134773865e0e223aac263197200b414185cb0afe16040bb91070a5e4f5c681811126260c4470344bd8506172c1859339000a4d52131c7551b621d5425e85b1055a098c6ab881f054635b23aac4491a6912f63f1852f0eaa1aac3b988ff0ee612f43f1852f0eaa1aac14085cb0ee6355c02b82470bfe33840468cd504c600fc08c809b004a0fa46e4803b04a61e543eb913b08e6378c23a8def03c200f48974ce18fc614bc9eb8d030eaa1aac01b82810b96094c3ca87710c4e044498547e38ee6355c02b82190e460b743f1834304e133063d6878d05d6188c9dc47e38ee6355c92487e31aae015c1608d6d054a098c5f2c03d01fe022a3f1cbe51aae1f8c13182c1054a35b23f1c42b0602172c0878d5700ae00f422781011b921f8c0434be59aae17fc0468cd519c2098a47fc3071b611d563b98d868d53134c27045e1865e0bd400a93928557178c2f28e030bca178c155859986261d52297c57f0b023542155c5e30bca0aac313452b8506094a264c01504e1124698482528557178c2f28e0305561aa424842ab8a5e178c2f28e030d5a23fc39185ff0e2a1b141558cd5028e136c2cc42ab8a5e178c2f28e030d5a23fc39185ff0e2a1b1426485e1025214ac15584d50b3315ec5498be51b210aae10c820b03320dd415591971aad14ae29785e30bca380c35685990b421a1442f87711a060444295452f8992178c2f285e1198235d409481770a5e138465c82ab1b0f355c02b93929aeb17942f185ff0e2a) (q (ReplayFast.packedGroup 6 0x8943038aec8f9b495c3e647279c8e10bc7264561820e03a438d842b095644bc2d585ad277217742ec80db05a2042ca3382c50ac20c6c3939169075245ac3908d5905f6218c736472788a61c841a290ab2925158689784ab2772519c39085d91ab20b442ee85ad0ac20c640a384530e420e3ca37806102da45e22b0c71b225e12ac9dc82c528ce042c2ee85d908a60b4406d85ad0b5612bc215810701d20124190872722ba4d542b0515d83320dd48ae4561a25e0d2438d87130de6153439085d91ab217742e282fb0c8e50441c79341243a1584569948d28d6146c43c8a0a8ac30beca3c94851d3615847485485a8ba3e942b08f9ea43b5244a42921d291d524e0309178a8774844a1d54919c960a947384ecf855a0a8c767548f9e160a947e54e3f854638faa46d4851cb9522e8e6939ca4af495ca218aaaa4af510c92b8b4c9fc309d476b4f8784824642736cf871c820a947364f879fc2517476882a51f0d52262ee912e9cbb521c1528e5ca90f38f413b8e4c9fc3172c2ea8f49054a3f82a42cf8b04a2517414182a51dad519e2fa9467059209041694e679cce0e3aa41cb610a1e283a7cdc3231ccf0cbc1904e5f9f36397c14082731ccd397e72f8e8a9f3709fc14182751f35520632c82d29cbf09dc72f547f8bca09dc941547d805e452225fc27d097d517613a945ca8f719b4343521d95a651ac3978587243a51245a44e5d9ce609dc72e5479a8f23a6c13b8e60a8f309d41418fa4a8ef051c0cc5475968e2d6c92b8aa0a8e717aca38c5d90c3551be18d8347071d51b674482751f2d51461d69450a8d72d3455583ad16854f4e5ae8b590a1a2d525bbd3d316ed51a67cb902904fa3a22a1cd43918bd31d65ae8b590a362832575caeb0a2e146450d4aeb942e14745c0487b84ae21ea3dccaeb14d631d45fe82250e5e1ee2534ca6917222fec6398c7104ae1cb443d526996ba2d6c5ac8a0d0e5e49a2a33c2c905a609b4a32c3732321518e305860919213e2e14182751f1551861538e3ea8bf0a9c7674fdf854a3f7a9d6d3ad1c9d5176026874ca4a30a9c928545b8e261c84364474d805a1d3412954599faa0a8c82154578546418a429c5d310a551562e88252983b173c0d04c17983a2b7256ac2a71f7d2b265648ad50766305aa19c6370cb55046a199410a8a71ccc9ec4c1d87663072564c3b907562b22a28c1a507a951263999448a89f1ccc934c22b24d15066114836f288d5046a0c9410a89b0ac47874f119e220a947e84c1987663062568c3b907562b42a25c00f003a030aa24c64324d13cc699e860527b124de49b8f309a6b069c2a88d34835324fc4c288dd12f2252c4c9868f0aa606a2a23c73507ad404e623851514bd24de809836f126d0ca634783288f631fc43d853558e361c4c9aa54458b1247fe8ff8660a4ff49fc88a544188623c9a15dc32d0f4e0aea90ecc3f15be510490e8c1ea8871ccc9345441987e155456f47b9a67e1ee42c6543f8a361474618543d84621cdc2c8911924552b3e1dc83ab159d4fbe8de93ef232550ee39a8662a873146c532543795d2146c4fa4ac593fa4cfc562543587d60fa42295433a83208a411189fca8630be418c942f824a13828b4c72705f13cc679888c09a071cbc28691691a054866106821501524332854c635093e11aa840c5630ddd3c76117921890e33c748548871090e120c8405219815e155490c4077805201da132c05104c950b60a681eaa85715746b647a78f4e1ed2a14c71b0e26509e2b486f281db03b42c751278e5e1a342869126a7ff0bb49ff83a6a84b00f40445423845e466aa10c41d00c9476e10f812b23b54276218909c880305c4200505382361372809c93706ae229a798c96506aa2502394c47509063cc2393c7290e4e04748094c3b8aa230ea655c4d70641329e785905308f240f2543ccab194e2a1c5484ca78a3614546534a878a1a2a1a7bcc4791ef1507e397873118a1507606c8064a837133c2824b058aaa153c58254198462089411589f2a82f505c21c843f1d21505e820843b1d355056830903d087a3a5aa09ce0f14cd4bde97b8bc0a81317cc21053b98b4e50228b9d3b914e9299e5339172a823297c10f8adca81b5034a05d40b282214344b4540da81a2672a08c5172815503e39a8c74a2f345e42f98452a81b2644285896ca8172634288896aa81316a432d54078132025c10e54058c6e0a7290bc2df242d2dde5c0850b16ed500e051821ca803075406153ff841a0d0a9fec3ef07d213722b8c0090ae14f369e684e0a7f710f472553f980160a7290ed21d0b194fde31b829aa7eb1554848493791560d7449b53f38bd6186a41fc5b30b72196a0d4c57903521b5441f53f186c2050285fc3a5217e0e9a9f7c1b705394fb62668504a7d7083487f53e9882614029f3c04302a14f86123824b06811aee8da86baa7bf1c6c389912f0de120fe40e883ea25f18b43225059a0b244bc82153d5828e05029e8c3ef07d614029e6c24b07de19ec2e146bf82c20df48c646bb8d7e1bf435d53c9899a14029e1c163254d47a6347872f23d14efe04f829ca773316c28e8c8ea53306a494c8f2ea76308ac0aa91eaa43b20b4059877f24394cae059932a83a302cc1dd812b0aaa074291fc567247d4ebe3978590a3d747ac2c553a982da0d1a9d2d14724394e1638987210d89) (ReplayFast.packedGroup 6 0x4b0428187190d3e083486785c308d2152aa5cd4b90b85544e26b8df88dc31b8437285c2a3cf174c8f355118bda1a6c2e1550f85824a32a86d4e9038a1fb44128558aa1718bc3188544a9e353c4261462b899631e21fbc03529d21f9c1fb40958af215d404a862b08c5208622e88210aad542639f94c2aa0f027489855059c2e135c6a35503855e36b29d1c5770ae64e8aa80c09d29ff010c05f54fd813a02faa7dc3170a5553a62bc857529d153e626b8d06a9ef078492d54f589ae38328f3c3f923ce130e33585750aee130a2abc5750ae6155aa79c09d004913162bb857302ee148426294f18ffe203aa77c8150fc111762bc85750c4a1172a76c1770a41102e2bc8577081553ae40a8520a9d3024c22f54e7838a1562262c5750aee04442624821a1ca2082a72c04f08192e1e03d918c89eb4cf45c384f4826b035409a43d384620f4aa71c3c90d321caa3c5c22700da1e2a9cbc0a7272d17ee03185faa9c3003c00e80bea9bf02b455b54dd937a01bc50254db945a01b44e445fb8bf61092a6cc07300e226926edc69f0a0d074e0e984351bb518762d885a90c39535e33a82f29cff39fc73e842d1cf5535633b86730e55534e2ee8402a9a317c413851fb843e08844d449db94ca276c0368b52a37f08848df4da581aa47ea6d1cda51b46087293fc73724fd533e39a927f846249faa66c6950d26170a0c2c3d703fa1f143bb8184a99718cc6af54c98e820e046a852e7845a4b9aa63c3830c3d53161be924aa9871a5c36252e7a5ce03ca170c2e1065544ce9059132830b089c0c254c18c265302971c73325c5530630a80c4a52f1ce43774e2b8d2e09141c28163252e38ac0cd803f297f1124a5354bd8e0e1992a5dc36f222952e600e8470a96f1a5c283509d8bee1caa15fc0d5057d3ae6846909d1d7152d639f8596a96718145975289848e0b3a3d1d17f059d0afe32786630f460afa09ac651251204d415f54b1a5ce03c2a57c161032d52b62dc90c6a48b491407a54ab8c9a04baa54d16505b5529e02c808aa94b18e423554a38ade1bda798c72d1e614a960b68e0f22164a3495254a182c20e4292ad287251204d63fd87a8825f1cd492a83d0800704d4001812ea93f17bc225861aa93b17642d8862f22b6186264ac7331929507e1b58353148d4c76015931c9ebb17347ae4c1d8c7e30729f6c69b27d94f26396941ea6731b7499c533f86ba4cfa94ec69b279121de11f88769c2b00bc70a452b805a14aa91fc6dd247d42ae35190aaa51b17ec94e44c1886e4a321f3c3e7098113be2bc84eea76f04449db52f18a1a4bc2991c3c3264527561e189d4a5370f2c94d5179a86a45e2a4dd45326794f4e5bb93d29bd7128c6f550a1a9363242843c72f0b193cee8438f3b08f24282a4dcc8d0a3629da645c5ab225d07060e08c8a9f333e6413b902e9e23525c78854998a7606f276fc2b1054e3b7aa4bc2af292d3f7e7ef8f46a92f0ac41538edca8eb40f4a3a9366a92b181ca42549397022dcc28a8a16a9230ecc585465b8bd6196aa46c4131c1d521678782a51f9d51d683082771f4515860848560a8e7155c3e9c8230fa551be052854103794d9e2eb803b26cd519e15682a31d9e09dc775546185460ab476f4b4195460ecc5a0545f8ba600e48ebd1d70d1149464bc858712a931d65758c748f9b49443e6543b86da2a4a6bccac50f7116263998d790b1117d62fa826ca863143c624541797ea0d6452f5013a026314a900c7332402198a9efcb4716ba0dbc506535fa6aa286c2868a12a6ab146c9af530ba876511a8f5c2ed237946ee0a780488cbb1ccc32e858e958b2b145c84e69968e21e45ac4cab855a3bb23a6c5cb086e013c3a64c17982e09fc1398e68982f3a3413a8f9c97fb3bfc1528fc4958b0ac45624bfb9d6a09dc73245618ac2061a5c8c2b128c12b1613a945e94d72d2443c8b648f9b3f6c1528f3e8f731ee47da82751d751ee614182771cd11586a1487b91f0e15848b447b98e264834390856128e635649aa83490ac251cc316863f020e1c6c38987210f9a0b44710837328ce52243dc8a691d462bac53385010de632ac26b82dd14d62b149458a9094d7146428b92d514f22a5405986091fc2521a534c5f30946196a3dcc3490f9a0b4471083732912158431f871b0e26191c3908c170f72299c8dd93df0de616ac9dc854d0946141c2808153041a32aca1883a9051229a45fd8b9118e61a3c12b82ba94d31ccc33188551066163c112822b13e91ee6323863f0ac21f34710834905a20dcc60b871b0e2629a4379854d0f720b74190812914d608ac8d8944302aa2ff2535ca6d14d6181ca2251b1845647aa60bcb5916b6283463a944e8f9b1584a3987cd23624c2c5698ac90c16519ca0b8517159f2b3c60b54179d6a505613a8faca6171c6c390946726820e3c16982c5237a0ea418c916ca4d3505ca0a51b18f9a1584a39946728f11f36a4483490ac251cc31f86470f9a487491891b124d24c2c557946b87722d42934cb4f24af0ee455647cd8c8e51d4a0b86470f9948c65a683b9155548765a383b9154147c6a1d9230a36308c48d847cd8f9a47c45a68223155547c68f891b1844a2a7a8b4d481096145769dc912e958b1824330915d109e46c43d98ac5161545760398fe114ea02cc4fe4e6d844a08ac4f547b9a4d229a43dc9443288a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c42e0877b0c3622dca0a88f2916f0a0c479477b91ee23cc3bd8bfa89e323dc47988b709e21dec1408eb48ef723dc2d685b50c3513c61f58ea911ee0fbc28489691d6213c44918e8906e60dd41bb8589115a25b411487310ef522de47b83eb07de14244b4892307d225144aa837306ea0ddc2c488ad12da08a40ab873107ae1f143bb9349116d255647b894511e616b42da82830c3640a24a2c27f11e5248e47b8923049a23ca485c64f0c9a242cacd897092731c6438786c891ef0fac1f484530b5a007c2dd801111ee191449c829d20361f3249cc55f079a566c2d685bb0c8a17fc1f483ed05b612bc083887112e225e44be82310e6e4882484c2db05aa0f342af42658bd2099247bc8ab07d60fa422989590f9a007c2dd829d0abe0b042a68909095e54bc4a288f70c86266c15791a491ef0f3492888f706920d4c8c5924b127125161f483ed1f5e3adc852827511ed242600f85bb115625643e6959d053923461e682da9157007c008901a8b1341f44af858911a208944a288ab0abe24244b1895512af193ca244589a0fa257c4a288ab0abe24241f6923f12b6258c4aa864f0a9e190c2c449518a9e4a624a2cfd70046006400f801112a212aca9d894512b6158cad34945a0fa255c4af855f1212153c22b8f2f25321fdc3fa8945103a20ac84b88d1252a0a2492a509790a21becaad507d975a3f5e2af82d69f5702bc0784f33845e03c2477c22f2562163a2afd59d05a2256447788d12b36255cace8f3312aa157c4ad84570aa615a41f483eb07da56d483e9097020212bc756843112a1157e2af95a69e6723bc468959b12ae257c11289550aaa258c3268643240123beace82d107da48fc4ad959b12ae258c47789591f562554160864308ae3f5c08382a51e653eae1f6923f12b604244aa864308ae3eac13a8eaeab6b0fa41f6887112a93d867ac8f60a3ef1cb4067864d0c0e47daad9c64d240156c619b8270ab5f08bc90055ad87d60fbc2bb85791166568c4c0559dab3a4ff27f0c2831fc156762b4959cab57080c1ee48839c46220a4cfd5ab133a1ccc4cf55ab8e5a1cbc4cd55a9846e464271fce3f1c851e2e39686070f15569e1f683ef27412596326944292b316b42dd864491570fbc28b85190a162594455955d12b13cc628b8f30ab4b0fac1f795a382c6140aad0c69727a1567e42a876701dd5676acd84b690ef1cec43b559b8cb20fac1f680e7094d5666106820503cd565e10382ceab2b064c365559385460abc7ee559185f20c6a37cc0e70df1563e0d5813b03cd563611992b8a0df3dcc18b906eab172cb450285191645562623c9056ab0f1bb4375872aab0b561428e8517146d56165e4851b1459560e1bc91b6ab030de4855557f844a15443c3557d8a9e2caa78bc03300763c5aabdc5f70d2e4cba599c361069e2ccaabcc62d0c5e1caaabbc369164155d6186830720c938463188e10aae71bac27255718dda1392ab7c69925d550c6ab58a1898a32984a188c50a8371a5ca0d556d8e421c4c36650b3a16642c2a9fc7412a7d55ae5c18369165d037e1e580df014a0872a49caab155e146c4f5535fa6be524aab4cb65141e146c5b455678d2e1a8c1c655658e7a4e42ab1c29d053218ec1d355618a3628629a9c5d726a5557e9b38f1aaabb058c34b85049b73069c6dc555b844a15442c755598c861554900555786b62e8a899c6090e66146489953af845e4ebaaaac161259947868f08002a7531a8c9d454af847a52ba2cbc73b0b2d4d169a293168a7b18e429e84708bf712742fd463d814e18f414e54eba9d61f82050c0a1094211b2a52c53d29494d2e9c3849d08060024005934b0849531624e84249eb30c0c18983171eb13d867b0830106223fd27b0cf7505fe3d8295ac6992989491611683b9015a4912917d22f01dd461e11080af24ed388e3a091869b7308942a89161147614ca6b8c4db0641342eaaa8e230796555c68592b51ae20a8c6dc5557855a36e2aaac2a71ae24c641588d0aaaa719d417c43d581660f52708c4e51c22138298fc66b02224c7a07ac4ff085103be07781f301e952f639687c50f8e219c42594bd0d791d4e1e081550ea5554610482170331553e10683a6aa9b033c97f554b8a9e115c381c58f147614d21ccc3ad246a06941cc43978e060e5a8a0c0cf2281552613c827d0d79551e36f86f4aa8b09b413585b12195550e8ff91c8a80706c491f856703ce54040f452618532027ca01486986da4452079c257019a193c434926101e555061b990aaaa7f0dec34c86cca7b31ccc9ec92e2aa7b0c641c8553b92aa254c01248b1916222bc01242878c0e0a1aa9cd53927e229e2a9cc36306de28baa9bc63108e154d61518eeca5a30db49685533952a0dac62a55318b6216a430c552f8b6a16b430c552d8b6e16bc30c552b8b4e109a944c249251154a6707928d2155492e34c924a9fab24cc0f14edf9dbe3f541528f20aa4f12748c75525878e0f2418c82f0aa4715fc2c084430371548605a84e9262d547e04d91309b7b17649cf44918baa12449b94d139b7a0ab46378d12aa3b2864556812b165d44669719119288d546e34b8500aa330e041ee41b98bde10820dac1b9036953ce01e94f2aa2f08cc0cc551586e64592374c1bb0dd20e9a8c3c385230d4b0634b9134836b06d4012529d87061b22234c4cb253a) (ReplayFast.packedGroup 6 0x6a62b7810703d5044e42c9372800f042400340d187764caa011c36506e20502003c00709e1007e1129126800f4ff44558006803312c425c801181ba129a003c011000e256406840118ad2001c273854d0046006400f83e900220fbc4bc850d0a1e142c4bf88b112ce158c3a984e112ea044c2ff897d12164f6c44684ab092a25c2089c3e907d6565422940d187d20fac1f7811301a206a423f82011e31044e1f583ef0226157c23c8f3909d23ca2100c4e91e2906a61f483eb07da0fbc23040d1890a11dc068411387d20fac1f7908509d241d2068c3eb07da0fbc79284e91e55001e1db800701a1034e326865c81a315a4ad280230032007c00888b12b4225e428d897e800f0fac1db93d10e420fb41f78503042a129c10687190a96229c1e081532b4a568428482010a9a0f7c1f48569133e0f0c275821f01a226744cb89892ab6115c4158f171036001a068c1bf07da0fbc2a582dd0a3626144cd864d074e06a2003c1a710a214c438281130ce213bc40480d101a6001a275c3df07d20fb445e88c1117222ccad6872f044a069c22b955b1e2e20ac40d874f0a62034406981130e8a19c21e1d5a5078615bc44c43c387d60fbc281820d27a21c6445382dd0786146c46e84eb12620b7c1d3894a89d7081410692be878756842b788e2876f0edc4c8856907861cbc4c643f588f2416a1e1c3b7132215bc46c85bf0b5a16ec2da8569131a50344b9851b0b3622d21dbc56f11b215341f583ed0d4e0f0c2c485690ac626344c58973092a1cdc4c083f524d6223c1db80dd1256158425343c38d4e15bc46c83cd0a9a15a42b1898d131612543df420184020f0c275856f11b113ae1e184eb0ea715bc46b40f380da03ca275c3c30ad213ac2b783e907de2374286850f11c62264711858909c2051c1da88c88abf0fac1f683ef213e13a484c453586fe45921e1c56907861d4c3fe84eb0166157a275c5350f0e11e427547fd8a1a25e23a9c3c3040216fc2d685bb0b6a15a4a05898d0a361cbc45a8973131a166e112854d0ac6262c0d383f5111e12ac0428981286a552c2ff8705192a263a1fac5631316069c2a680af212204a461043c38ad208041e183f50ac6262a1fac3c30ea60fd43c3855f803e16ec1f7859b09d20ee4151855f053a3b922cdc01f0b760fac15183b911e63b821fac2ad07e9118683c84e920e10fd628583eb07de14d404984eb006a11e41fa87cf0faa439442084610b36168c3fe868120bd1ff62748681209d13ae1f483eb07de13aa3a9c563132513ae81d84e9206d0f0e1008575034e13ac3a9899d131a26141e18e230b120ee44cd87870a6a566c48a926508fe25e21e1d59b122a0f0c45e81570a26087c4b584ab112203343a789790ec63eaa3a9c4eb034e08042a687530fef0ee4935478787d60fbc78284e91e111d4e112854d0abe16243df850f0a161e1ca0688c112362624255823d07861d4c066919106920de483b89408f0f008c00c801f0022388c44f88b3115a12ac3a988b10f0e22fa3dfc5890abe16fc2d685bb0b6a264448789811c4622d428c89690956223c4b9898f0f0f02bc6c3475391062252275c1a70402153424a899d131a25e43a9855f0b12245471188bd043e13aa3a9c457077214d61f583ed07de411c2749050892b069c1f483ef044a1d4c3df849512fe388c27085890252051c39b8925076e1e1a24ac225034e12542c485351c4613ac4c8449588ae08940d387370b1e20ac40d87f70fea12523fbc737044a06fc1f483ef09c204a40a38787076e3b9a29ac55f0b12388c48d44958a6a14c438284e909291efe2df8023003216b400f85bb0b6a004445a88b108ae13ac44f855f0e6e163c381882b0e0a1fd440d849509d214c2275c45707863cbc32880d50fee13bc40e84eb0a611d4e11281a70aea06fc01183e900220fbc0b8850f132225cc270812902a21efc2af8589121e0e0479780d52ade1ff43a9893a8f7f08940d3873707721e1a100c54d07d60fb41f7850927a2140cad095a50d161c4438c872102a6083410282150a96129c49b88a706561edc1008997131215bc471856912fe267422b87be84030fac1f785092b4256949e887110a06081449b821507da1c84253820d0e32152c2df80230032007c0088fc70a3622e4459820111324afc45882f51f5e2292100d5a50a360fac1f78503042a0fb49e88721094e22cc10687190a9622e43458153114e0cac3d787c10f6e08940d38201127e227a7e3c56927a21a2c1f583ef0a125684ad287110a06081449b8153114e0cac3d787c10f6e08541f68721094e083438c854b117a264c4c28fc711ba087c0d3893f040224527e3c5bf00460fb495f897905ea24c47d7c4571ffa0c4c7f6493fa6fa157a453c3eb07de5694ad08509114e250428d8569127d24de1a489368f7f20cc3df90969eb73f1c1528f009e77088c0d381cc9e5b3ff477884791ff13b9e011801102a256944954ea9855a0a8c773496d84261caa4b1c10905b5257e2eb909292b71a641a04955a1ca1f3c7ad493787ba24da4a2c31306223e023bdd0a50ef641ec23f8f1a916f3cec45b907b08fa3c6a491cfe5060640b23bdc4770ef523de23c8f3c91e7157c14e48b788ea120c796477b890a3cb2278c8f70b5a0fa42da83eb09e2186c75145c185da0d0419f87192a9d13c647b85ad0b6a)) (q (ReplayFast.packedGroup 6 0xa4400b82412322008412b82df11f1008612482471f1216bc2db8021049a04bc13b891d1f9e09164558618804309241258fb90042003c474824506e6239c0a883011ea10b7e11282490766092c7dc82471f12005c12b82df11f6239c3278e211156226c47e851b289223d216bc291049609248de801711be193c16b83ab1126233c71088ab1f0e0dcc44b88e10692230c465825702aa1a3c15d42d7802e0adc12382491f120b4c4618257025e232a148c24b049246f400b801d001e02ec14882d7119e236c44283cd1126388445588e111320fa446946ff849232aa1e6c2491dba02c446943b18c9e1ccc37f916285af09241d98edd015a02cc4454291802e0adc1e682d6825f16bc12385b704923e2413b82731f9e04bc7de428f8a3646c211cc2370471091612582472b0504be1bd8618802f09141d8812f12ba005c14782d1096d04be1488245002e0a3c1d889830496091c4cc864d11a2042408388f9110208a445d88a5025e0d241a991b7127922961d882451332190c4bb4881848a005c14783b113061934148824704922b148f842918762091400b8291129222041d5895c9103005c16888808763005c44080db25120b441d88291114a250c1d78561124122961d583b50ac2247a1d8c8a51102005c123824905a2041c084828f049616bc00e85bd0b6e229c4b088ad085611bc4a986450c860ec43dc8619089a1a9c76f83ef005e09d412691490cda3e42456c5af048e16dc30d9478914f005c44080db2512041c08485af114e44bc1d848a7802e220491587c7109649ac39b88a501b64a24323828f0506199400e85bd08de25ec2a78555132a48fc46f48a5802e220406d92890c8e0b4447d88ed052208c447583ab23e2190c47a489d8c0e199244cc8970a362382449c893075e0eec4664893923e0ecc463488782c652da405c7330c9a47d44054881802e0a3c12284b690cb033c97347818c9a4c2a3bccf9d04ee40ca3bac3ab077223321d8c2490a610e8e0678898868308b4a234291849609241d183a5041e1c6c9444245802e091414842e79fc2521a172ced104ea3902122c2e50b7a0a3c2d794e10c8a09149d9834101620b9a1a0c88501660b9e321824905ce3bb2122c73b0b7a0074237824b0492224c4c38fc124f2237c101824526720e8c4b08995129a154c68742e785463c42172c5bd051e007423781070b7a16bc32285b70492003c25781090806186c3bd82e511e223ec76f864308764eb2172c247049235e2148c5af0b7a091c2db82490522191447a8107095e042430d8d788523222c9d9897b05ca1cd414842e591a6005c147896f0c9a033c05691bf055e4bfc148d23312a50a3e07386592511093e123824f1da609dc787424f848e09241528f8904ee3f3a00bc017039b16bc2de864482ff193411891f0802f005c1248f1129c2005c12481071e21005e00b89070756229448240eba0d20c0c7f840878aaa49aa00bc8e5114e22741a0890301d62294482888106b2073400b83810f01005e45380eb002e091c124800f049e3e2413a8e6f02fe021a127c24f04a22204452890501d60d044818291051e0ec413b877505ce0b9412c4775849616bc2db86191fe50ec6453889d01d6005c123800f02fe221c043806d1cc10736125824704923f8c7de81cd1f250d061a083730f010d06125824706820cfc3888395840a0f720e6c291051e0b9c1728251049e0962075c8a5120a07341d8837312060e0448c868f11ca0dfc44e834901d62294482824704920b5448b952d0e5a181c35b88650f5e4cfc1ca8f8b1ce603fca3343b184960ec418d89008763229448283b12b5223120e6c3af120103ae07588a5120a092c0e6890106420ecc0a688c4839b03ac45283af120903ae3c080eb118a092c0a6832082ff239448c8247049205fa075c24b048e09240e68919114e2274456890106360c841a4837302522394481815501d605fe48b952d0c0e51e47e782a501fe3c3a075c8e5113a087c443806d02fe1dd43bc877f0eca03aa456c8a7037e008400782fb02a2092c7ac48a79c421e06480824d11c907364558901062e48cc48981cd0a9a154448883978dba20a20e6d233122608944558901114a24140d28247039a1e043d98397070a4ad497589030d2e24341869216872f1df43dd87810f6624044528905034a06fc010800f113a0544453834906f6240c0aa82df072e0caa455c24b07020c6a453c24b048e256c18f890312020d3c16f812b1ead229612582492379227e32a82ce91331cc497348958c0e2142448c3731aa1223e38c87112b560e9a446c56f029a0ddc41486d9064106060aa87770f66060499f812925c1220e003871929823562428c2310c9a1b1a40ec2c105a51ff60f087bf813a496a096c039025a0fe23c3cbc90ea721e45da474f8082022a3a2c73725cd1b1e39a921e8ce319c47488437208119c6218842f1d3519762e983f8800f001c48445bf845e49da2ddc73325dd16d61c282da8b5b1ce4906459b8e8209041ee45898e721b1a2afc7411aa114c65c893ac89e31c6c37944ef853a0ea2275c23d2321125638c86f288c3423c78f847d20fd0f560d3855307720f521f7d0951e6a420c23f8f2287db3c0c23a8f0687d708a4a2343e9845e4ebc0588ac087bf04ac69a43c38c160d6ca1143b7885612e2100c56f09c5) (ReplayFast.packedGroup 6 0xcc4b08d990d561d6c882898126d236824c0c93109aa344a355c02d12fe1aac9ab8977850625ce22680b492c300cc2eb91df1b424f5c6d589611b0125c64b88d268e9300b413a874892e30864105819f1262344c26b8da10066136c4ae8dab1b3210ac485c66b121525862e9897092bb086c10c87150af615fc10582130e461b244b9494782fa251a41ed5310c891ace0198ccd229233a2203c0330af615fc2c08bdb080e2f82340c57f0afa330c9e38cd88a5f377c6748e0304c300b413092de89db10ac21c896084c345544bf40338066371413082d9855e0a8c71c8dbd1afd09861888e270d66364c6a5897705f624c4689808d1a3a010c0f08a8b09b6064c6ef8ce9087609841578e3880670c4c6dd831309da1acc6c183171a5220f44bb82fb1262344c2c082d9007e463c0c98a8b1b62078426d8cfb1b5e00cc21692df0f9e438c4ad8d5300ae4ed216cc313062e34a44988d1305b2136c6d742d986260c5c69484ed199210ec70a87d90ebe14bc0b887cf21ae17543598d8312ee15ec2bf8681064a0cbc6a9895d009a097c9af9363056e0dec16c468186260c5c69484ed199210ec70a87d90ebe14bc0b887d5108220f42ea866b12ee0bec1c686a70d0114be3598d8312ee0bec38e821312fe14bc6a9497f805a013413a807889db1acc6c183171a5204644bb82fb1262344c05a808d055633ec0f093e709b6064c6dd8daf19921ab470a8bdd09d914be19791890a5e4a7a41ec83d1c320c4c6db483d9262344c25d84d7107925de4bb8dab062636524bec01b053d25ee4d789ab0a1a26ca359c2dd0d6525e60049212852b0a541d44977861a0c1c6e24975a39609c24b9ca671b4525c618291d292df04248ba496d92da0d941af8a5692db28341b08b46928f086c10c820b0426251a4b5c03f02a11ace3598dc505fe364a4b4c5f10c35259e155939a837315fc2c081b892c331942bf85811ba6372421f93bb1999257e01c91e092bb354c13a8cc892b713a43a849258326023a41ec57d0afe20f49e389251a7125662ea830328f5254e2bf857d1b124f1c6fd494f8d4e187a4a6c6050c122aba4a5c10f1b25252608382d4928f368c66e81751a79250e4af85d724c64c6a4a0c17702f2331a146c255051924fe61d8ad6927754e46208a5906d22eda49bc0ff007a4ddc045493586da2a8a499c15725dd24c638e87150a9a1bca495c38525d5249618b8e18907b20f46a583031a452486026804f04c5247e0049376923b19ac336891b9ba24f5c6c249198252137a1bac345068e0dd417b488f8a9e45821cacecf1f120a94769434386e6223c9ff83430e1e0e5248bc3171d9524561c08f86922700f45e64911a51a383a487c90d1502143453d490d8a1e4f92485c5d71bad242691d82f88d371a6c0b385028fa31ab421c83f30faa1f44420884521b5241e15e870524d92416a50834692071a5c36449018e9a1c4446d48fd9126066202ec06100b923ee30a86130b8523d6399923691e702b492c48f1a0ae11ec83348ed8e7a1bca475c64d0c8647c2474c8370f9652ea472c73d2381238e29988e187ce4d8246fc0e500492376441882891b7132c953856327d523669758d5922b622ac6ae4703834e089438148d7845e470a34dc5011c1e1a6c17a48cf8bba448a466c001000a04c2465c099280123261129558918f00ac9c045f38be64272462c14d0645001e00394f29183001ca5c46e1800e1b82234c00708d122fe0039510836b001c0da48bd800e3f522b6c0070ad922e60038932916b001ca6048b3800e5332458c007240d22b600392189157001c6f748a9800e4ba209bc007026d229e00392aa914b001c862489b800e2f5a43ec00710f9226600390f290bb001c42e4897800e457a44ac0072299031600380c482cb001c0b24893800e4332445c007219d009600380248b87001c2e146779a3e050229cc6770a72134a444c5511785221676882771df92206108896c85bf16ac16f487b86da22521e1c68f07851dd6115913287ef11e41fb474d8dba4202170c231223105660ac82e081eb17dc07a46ff86f252ba35cc15f170d16fe3a095188b6f1a4c6ac43e988824d2a1e6c1192a490ec600382b7002e471a076c22f01d90b7e2d993cc85af0a0c3a642b986d21ae200ec01d039a528a148c54f2401093e22b9254848b02c4321916683031ccc2df412f8a3649d4010c35d030220ba00ec01d0b5e16f4124944b048900761258249237a007446680170b5e16f4a258645292e0a2c37f401d803a512c010824b049246f400b8247292e04bc12788930eea3b3c4a182572a2a24d2127c5af0b7a0924122c6451e2104be00b85af0b7a092414583b30c8a3f42010c24b049246f42d785bd0c8a512c47583b31e210076010824b049246f400b801d048e003c14588cd12920a8c15282a7025e02ec4448ed3019a0ae44a68733237d04be1258249237a23341258249237a16bc2db8107048a250c475824d025e093a122c017049609248de9265129904be122891e8043092c12491bd025e23344a4802112861dd404389468043092c12491bd002e0074007802101762224a4b83b1129900861258249237a005c120894d23221ccc47580211126388445583731152253c49a851b10f5008600b824704923e2412b8020825f005c15b82d30492091c16b83b31f12))) (q (q (ReplayFast.packedGroup 6 0x328449887150e4608ac36285ff01a6328a076c57f0afa15ec650807500ce24c4397851b01da2a0c04289e083730b640dc424b8af615fc2c0824b19250b6603a857b0b02113c25941b99ba601d401989310e2a15fc3918581037210ac9dd8dc905b2101c28585170a32050451986c9070a0d2443c8bba85b306e403a842b05b20c9c1c191fc864f06e427680b50856187a16cc2190e2a15ec2bf820b0e461b249808a6683731c542bd857f0e4606e416c8a670d920c9c1e987150e4615fc2bd81b905b2299c3628075265216049dd8dc90afa31a42748dd109a60f8e2d985ab0c350f4e1a489310afe21e44a0432780661aaa175cbc90a1a2f1a16ccddf05b21ab405a81b9129d0b6601982190e2a082c39182d90d924f540cd42d983720a340b880751bbe247401983490326138469684bb12360bac0a0838505b22ed2175c0750326138425d891b1a5a0d240dc828d02e2377c48e80330432082c981837f186a0b6616c810f006624c442c885f0f5a1dc41758003075a0f4a146c0330e2a15ec3918c73253a2f220dcc28d02e206e46ef891d00660c9c293881110b60b62193cddf00ea1ab422880b4851b06e46ef891d00ea00cc38a857b0afe1c8c2c0828d17b6324c53e8515193a1b243628377231e47e46e48d55081e1f8442082d98baa1a12146c1b91bbe247403a80330e2a15ec391857d0b02114422480b50d8a37242e386ad051a32bc311845b08d63732146c3e30d0a216442f878d102e102428f41b980ea1c5439181b908a21b120dcc07508a206e2125c57f0b02243a0dccddf123a00cc2bf8581016a171c356868510b621144b381b904962434540424b9bbe02d435680750af615fc0cb810913c9065e03a80671262065a0dcc0750af6160404284b6832f033c46b413188a201d614680750262333203ac28d19ba01d44988d1307e233a4358824b09ae065a098c28d19ba06e40988ce884970a3467481b919b219ac125428d8e4601d41a487150d920864105819f04fe00cc4988d130af615fc146817d0372299c9a982d91bbe136c6a584bd12e50b6603a827f00664d4c4988d130baa4bd43a480051242013c98a80b5064e548c26d8d30851b01d413f802d069200cc4988d131c4e06e42ea935304a6374c3ca84db0ee2251c69e88cd25e901d603a82138b32041c47f407580ea084a125cccd00761aca109c0331262344c67485d5037204c4666803b25be1f54420819709ae4dcc66c4197837204c4666803b25be1f544208cbd09c212ec6e086808263175401989311a26136c26a8cbd19b200dc33581110262131c2748cd11972548c05a82ab0d5a0a3494141318066044e3ff811280eb06e43aa8197049600cc4988d13042601d426d8dc51bbe4d4c14182d9016901d60dc80750b0a179c2bf81310a5e2a22098c1b9026219a4297c1771a9504c601989311a26135470c8d4b022213a401681770261084e0dc8755032e092c01989311a26084c28a852f0c32135470c8d4b022213a401681318262380c3b6874712fd18660cb81b904961d5410985150cd214be4988d1309ae136c70c84e90a5d084e0dc80750b0a179c38e857b0afe084c30c8a8502ee352c18c814d1b8a0e9c6148b028c3306e403a85850bce00cc4988d130af615fc2be85810a362a0c53d861909b6135470c92c71a96044422b802d0262382c3b583e9089a438ca908df68c3306e403a85850bce1864334c0331bbe352c27085d7233a4f5c4a546198e3a15fc1098319029a37141d389f90766293a2f3c219041651da2c2c0331262344c10c857b0afe082c2be81411a3e05c40cc812909ae44e426d8e190a5e1014274845317be2f8455c82d90e5e14960d3957e849700cc0cb875500ea092c0a086ad016a132638e87150de20a568c285d926b1092e0cb87550496051c0cb8755037200cc0168295016a0aac356828325050a56125857f0af601d438e821306320e9c9af8275052a0dcc2648d53055a0abc1518cef1aca532c6a644c99262344c26d90b70be24624009918505a20b04a7b8af3292e346a14ac71d04321c54391838f068e17c48c286f08497092c2bd80750afe0864105819909c225dc9af424b9262344c26b93d70641086e2d5861880eb06e4019871d0e2a084c391807506ee149410d86c50b3a19a4336866b0c2616142f381770e9213246c58d5b04964e4c6f188fb002a0a5417c44c98afe15f49eb84d30992353a2f3c57f0afa31aa2c2c9311a26135c18c8d8a8a4b25842c2421b80ea0e0435387150e461b1422681b9006651f401685d50d0a21843cb825304ea355416d881d1ad6041c1528cfe80eb1a9c0dc80331262344c2bf85850bfe00b422689610baa260448e868510b2217c43090e30ee21d7440b879704a609d4193804f043601d469684d71ba21494274817b0822147c5f191610bce514a4c0c6a712c21754016803323ad25c6420868892c30b646e24075806624c42bd858102ee23345188a371472350403a495d82ee4c7a355c6ab145925061c183810eb730bc2878a568d5700cc2bd857f178e143c5e4421b82e20e1403a80e905b506e62bd8581085612c20cbc21b04321c542bd857f0416084c3918cc712e204a40cb86ab0856368c53384350d9a06e46cd46ab841608644b88129032e2574105821912e2331c10d82130d5625046d146ab805a) (ReplayFast.packedGroup 6 0x1bc5ae4c218812186a5a5c0a3053d1b9e505850f16951b8e37386e311f5307e2ec864497bf1cb435e4bdd813a129a5ecc4b309c1232e02188ca97af15544ff4bcd8bde376a5e1c13f00492ece31888ac8adb02dc2b64b91a64e138a5c3c11d113518663a0861896d7169c21449b3802626ca579c03308512b163a08472933f104c4cf4ac18066109a545c05f04d51c9e5078aa302562c9221bc4370e4e10f4a2045898d320ddc2c44a898e7211ca542d36f27cd2a0e28793b094f7092c1384a4f844a08844e144379e2a3c7c21b8e4493cb0cdc0dc49e3a5ae42ca4f0cef90d5a3bf24bdcf791efd1a867628ecb08ee3b1a212c59908491a76350869d0b851006200897a8a9306d42a449df853e16e417c49dd8c7206e24dcc43f0866391a4d9c01b02dd26ae9a98f1a859b0adc00b83cb0c660b344a9499f9ada12da4cec407218d1d6e3ad8c3093370074062898689ff018427f49999d0a401c21d900a932f2b7c1d98c1e932326444cb906d0d6241824cbc6af0d6a41924cac23303c525fe05980b1137119c6338897f206d264e79e93fb1e352646808900d0d5a402a2fec6f30e3217f4062498f8d4a14ba4c6c0a5273921be04c80ba89831304437498b8bf256c24c4d35d080e0cf42be85c2930f1ce437848c784e222e40b281968fb3083c10381e68ebf2d442868b4a83b3077c0ec8196825b05dc98e812d0fb200143af88c6930b399c1c84983808a42b24c0c16f032d25fe826843d1d2525de18b935292e7404418b8f6292cf046444d49618bba4c924a9c8b30431253e25384b69297177432240bf808a02fa403c5c9100d06560ca818d0979251e0ca818d032d250618b8f12926312f405f49259172065a490c10301ee065a377c0c50ddd247625e80249237224c89b4917ab0a0502489c01509a5243e0548024921b175401b93c091ff53bc28f48bf917e1402474c8150a3d1c9639287170d910bae175814091b3142c2878a0c919b245c7a548a5862e419244dc40705e9225e1d0829e90d31b842a442a187420a823b6c6dd03790bae3b682ea90c30abc40bc2ad1e7d1db628b851117c11dae3a086c88eab06dc0d980248ea7142c5dd44ff89fe2eca366c0430312063c25e86cd017a07541464749814a11c23a3c50f28911d161e48161032d1cae47492748e4708ec06d819686870bb41a1471d8a1a146c54147158bb2527a366c01d097a010c09b80bc8d67175c98d43b187620b3a131c2c10c79017e02f805b032d01f602a807d00a6098a355c5d323c50ba618282e88d0b07540cb46818dbe1bca33ac0a3032d19a60cb88b90afd186634b86cc8be71124283405da1862c740a08357164100ce019805c8bcf00cc4894599806617ca2c2c03311b1160601994d68aff00cc8e840df8066037a2bec0332af115ee019958c8a5f00ccac3452780664982276c0332aa513260198d90897b00cca0344b380665352249c033293911ce01994e288b700cc88844098066381a203c0330ce90f4e01992b8874700cc452432780664b1216cc03311350aae019929a851b00cc8d342638066437a125c03323290876019915a843300cc44b42138066444a105c03321f504560198114837300cc395419780660872098cead1d42120c72440ed806653548cf40d391661b2205ac03303aa4742046c03300ba1092019c033042502160808afa80eb0424492403380ea02144b7808500ea1c8c38a89310372034c21684c90d920d243538451006603b414683850ea5021663780d3010a13a44988d13016a335404684d71a1102d60dc80d3010a13a405a8ce10faa210409882ad1b8a06e4069842d00661ab4a2f41319a124f5c68e933b19e5034e06980b5037210e413181b9006609dc9a940d38b0201d4228857b096502160dc80750af615fc216824b01a6021463484510af606e42bf83f10e2a1c8c05a813119ca4f8c36284e1195204a4356808d1a3904c605a87150af615fc39186c51c161ab46544085837210b412580d307e201d42bd857f010a065c09880b504164d7c13b803b25be11cc3ea8109235a1384705884119aa12ec99d8952841716042be819708da004c00593cf00e904c62bf857b010a065c0988a66832f02140dc842d0496034c03a819708a206e4216824b01a602140cb820b04320aac0cd8349006624c42bf8bc706fe21e461742ab837210b4019857f0262051c5e3419782e201d405a819719aa02340c982d90d6a0aaa16ccd9f19ca33da155c03327a9065e0dc85c9055610b40198ce1233a35143e74085837210b41258075006615fc16c80ed178e02145f18197139904d612b8134849700cc49887150af615fc391858117b2324c630824b0d920d241c088791885092e2bf85810af6324c0198bd900ea24c410c820b192e092c397808513be2dac0a3822f0336163c1bf883718861f2c43440d3837210b42bd857f0926034c19392c7037210b41e98075043215ec2bf820b080e32a4634808513c64c0403a80670af615fc1a4837f0746311a203c1b9085a0f4c03a8067043215fc1058c57010a27740a3819b06920dfc3a28c3887a700cc2bf8bce864f06e4216849301a600cc2bf82d901da2f3a16cc0750e2a1c8c4b786c481db0864105930281a706e401982190afe082c2be847908ee115c6338bdf01da329406993031505034e2bf857d0af6)) (q (ReplayFast.packedGroup 6 0x14dc2724f258dc60e926e2c42b1b893c8ea26906a986730d43038c329e374b3c5c048618db21bca40bc8170562218278cc6970ac21ce444181b89e2f1b1425988fa9e2b175485a4d13a92e344a788c24d16993c262ec861312a523064ee88c1082a3b92783c31905bd3c1618982ff1ff13c0e65394749d5f181c5679484856b02cc15a4a6394ba1434531453b89ca14ec2704d678c62359a2a5c1b50a9537460a08eaf02822c741ae8a0495a30bdc41f84c8823b04746e8499795a2265a334c247066a19a2776c391070e1cfc762c6990d893abe1b88ec49c3338647574b3396460da4506497b86ca2cca350c6a112f611fc2428f769dcf27444d2850f139938e65f58a390a1e2f8a6d1cda31c713b964ee846a9dbf2c8493f8b2c978f2f24516850f178d2e1639c84088eeb2f4c5ea8a2f0eea2e1271cca2f06d62eda694c121023a34a41794bcb828238e45918607179538e630594b29bbf38e4a318b670c0a2da229dc53b09a5375e4ee8470967f008c1a78b3e8c730d941af834d147918d631a8639043a54c26d1c36506be296269ac73d1b45277631a89dc830704ac0c1496d9bae25b46ef8bb4994734d46518edf1dc30dbc9f84edfaaee2d4276eca89070d3b3e2878b28988711cc53d4a5b94b6143c6214ce999d2316a765c119285d3b1ea418b649d8b0d6c5144eb78c0e327270cc60b1c323152757ce19169d3ab645992ea9d53397460f4e99840e129a743c449129d243e45c890e9ceb15842974e6fa78e13822b3c56703d5124e2498c1e9ccf0e6c9b282f89c4f399c50c8e27169d399e96895329cbb16c42d4861a9b8b33a46e28a749c931c6438786c4843716cc10d45398a720872723c6f9096d2c36327944e929b2534586860b155938e65a98c5f0c0e3172713c36f17050db61b693de9c3318243028b509c172bdc3038af88abb1394270855d09a533b6676814086030c0418882ff1ebd0c067f983011ee123de85188f7211118362e4860d07f104b621d812c80fb004c03e49338a1e24ca479c3b911e51c0e2a8870286eb05841ba48bd803a22f2703c5f721e12ace1da8ab2970f085c5c34d6b8e6a481216fc5b905bd1c8e1e587228d031cf434049618cf235aa0b3c44f12c103d60b3941a80c3018407a4e0382122fea6fdc72d240537de39986629bdf008cab5462d8d464a92249c62d0925379e18883131ed5378e0059152863b138418e932724764f1a6efc36b1459314e6298dde99b316c4009913e98a733641b5837118a5377e5a68b8106de285a6ebc96d164521a62a584d710d122c69f088b09ba71c944a947498e92065a6e8c121032d04c623e81309b9b379c7b783011fdd37268308e9705ae412a623ca5f0a26311a581c9fd0a262c0a6e2c51319012e465c883208a0b222c2824c3b846a15940f44a57a62630ec52b4dc1845629626dec74d037936ee6dd8e4908ee393a6ddc48508f23aba29cc53909c933a6674850b0a3229c2674cce914c936de4438163231e067a6d8c8b31ab136beaaa823b00be1c8c89f4daba83a229a236c0a508d9369e02f913e817302dc05c80249b471b740dc4d8b84ae362c96c4bfb97f60a0ca0a4da19b420a0413f8e9a9b4340341418e849b13362414082731f49367e72a82751e99366e39883d09b333a6c2198e929b2b45647434d93a0520a0c7444d9184fe09cc7324d8b8f4e3692125d35d049514269d4928d0a1133ee2cc8ac0922324449d4436d99f6295c1b68a6c9b133e4c13b900c9b0f3a6414190669b0b390c1528e6e9b070ab41518ee882cb083405481649553153c2aa8aa89b030ecc55a4acb87560ee45654d7fa8f235e672e8f8b05523f826b5c39f02420be2559c3ab07722aca6b2cef3054a3ef26adc3a90366226c1d24d559f9a0a947864d539e063c4c4858f089a9f3aa4a474749836a1d226a6c56f03d50d5650b8b4d06aa2cea6a5c6e7169935165118257148d260614689809a7b095c6d24d2d969a2e045a18aab0e6251425b0c5530aa2316a595cb790aa62aaa593ca0f16d22d949788b6092a32c9458f8b27165a2c3c4a88b2a99df2d4c6778b8e98af315c6968c5e9a733f0c1528efc9a6b008c69a835f06ce298a69ac14106e20db45154d319f7e0a9477a4d2d8a1a316a694c3c7032d0176861805c9a4f0abc1538fce9a470a9c1578f889a1f343c73a4d1f9f7a0a9c8074d1d822a0c9c27048078076179413b88069a370a9c1578e6e9a273c44156953490c321847854d0f85463a72684d4571fb531a6445816518d133fe20d802499f70dc41b58c3499ef3f14151900e99e73e341518fa699df095c5fc4ce98a1e315a672c63b05350136027804d1f41338631d81b899bb09fc75b4817902e418a66cd43b14bd33561568efe99a30abc1588ef2999b40d480c890b204933265a3943d16b1331e5a3927f16b1330e1589156997b525c7ef4cb996b228342878b549957403c7798485200d32a607684e0994b0f240b686a3032e0e840dc4ca3940a282c1b18a1a80bb01740a0836d2aad2ff65fe82b1054e3b6a650d1172055325ea3c82af0f71325662d926b185931be5078b6516d21cac5a444fd89fa1382635c16d0d460bb41a345398a721382634c5ed0d49319e203832098cb297ca1f8c5298c330b493f8c5a9877145c5314c39887610d46d34c2f942e23645094c29938e) (q (ReplayFast.packedGroup 6 0x56a455586398776264217ec17b06a64d7c2c382fd0b1a0f3a2f6cb8106d2285a1e7c3cf14360d4450343cf86d22cfa1a9c141165a146c50242fd8b0e05ec9af858d0b0e05ec1e7821b26be0d4c2d282fd0bda190cab445eda06a0c5c1818f6923b23f9a17ed1850bda17bc28081ed05f90d4e5c08a17169a2cec1da8d9b0d1e05541a987c4879f4d7c39e834f2b521d341e7956915521694321903520620c5c18184471ed23f9c26b869a8b4b55845c143cf96fe56a455583bb201e190c5b2434fa30a0f74102841882f705ec365434d85162d0a0bdc34d0bfe05ec1a783cf165a24e4a2d85a515124c1a2d2c939165e1d04ad48a990de218fc592855528890f3e1a7817b2ae90d3e0bd834d1d1200b47af86a7205a175412989710f250d2e04d82c5280905ee2c3834d02f60d3c1a58b2d140a4c1c287858d16510d2e49c945b079e282c1a58a89140d0f3e4bd83610b1a352a1a7c34d069e2cb4502850f16662ca21a7c74102f617fc1a695a91272516c36484730d2e0d3c50b85a514310d3e1a78b3b0a1e2ce20bdc5ff069a05ec1e78a17143256a42d2c9eb141e155447a864323fd0f3e0bd87410d921a5c1a683cf1d9e2cb21e7c17b0e821b241a686971272516c23985ff2b523b1c1e7850f16ea2a9c32185550cc21e0c06843cfab5217fc5bf8b3b16e62aac3218661109e21543d98785242e03445a1854d0d010d4e3d9832b05ba0bf20bdc5ff069a05ec50b8a19141644543e3884b06a6283a0bdc72528b6161c3098615069a05ec59688e70a1e2ca434b821882f71c94a2d89390bfe0d3439c8a890d92169434b817b1a960ed41e78ec70f8e212c31c850f06a62dd231cc3cf0f8e212c5bf83538c8619821a6c6cb069a161c4508d91114653448c482c906a61d0416882c100b6432412386150d9222ccad4925f0f9a18c44a743538c72249c51583531451249e1b583591745228e34c876b0d320d342c388a11b22091c30986151a1646ac10c48a18c261854a3688a123120b0481148a1848e1a6445091ab05920d92450cd0b043116967478303062e39dc4b38e52869b0d34365453184fe14c21b2c59b05a90d7e10a889e869b17fc1af87410b4a24e4a2d86c908e61a5c1a68e3906ca28dcad489ef044a28bc32185550f6f47fc8b0436586b22ea42878ba6869b1d04239834d06ca291c52495a913e20eec3db89a72452155452047b7ab5227c41688a1d0c9e2324520435f8b4a24e4a2d835f0f6e28ac1a98a8914511ede1b5835915122e8a1afd45b0b4a0d7c1b2834d127228f23dac2a31b411696126893928b61b2c2ff85a50e821b24239868b0d2e38e44508a37145228cc0ad95a913de166c4d280ad0f6a0cb412a80c105c91ed63db87b51066212c8e486610a9a18fc94b48a18e821b2434b88a30a1e56a44508ab891471a5cad48abd1143166c773806d015a030472045a584a2161c36586130c2a516c49c824d0d4e1ce454486c90d161a5c71c8927146e228c4508a2b145228cc6e9911502b61692493c7390d921a5c345893928b62a24353892d0a1e249c4948bbb174e034c4b69114925b1ce4364868b1272516c54486a7125a24bc5df8ba91ba608a4a23896d82aa169631187c50f660cb4195827504b63a3c344866d0b49245e86492cd296d16362238e0e8b0f31942a68587122e31d44b68141165a2814397822b0b1a20dc3e594bb16422814596822b1646050463a861f165e2f2c75a8f3100de193c4de82d1161d25b64b68587122e31d4aba496d8b0e245c63a8f5e922f161c12689171f1a0504536860b122e187c3b7c27f1d69161e63286cb0bfe25b42c3958b165a2cbc2a694450c862c922c3c96d0ede161caba945b127228fc50b850b14272ccc5094a3f8a320d3c7c88ac5167525b6365876f0b0e3194126896d147e28dc2ff854d1472511459ac643145d28fe0398d910be2397430d85d919ba0ac41538e4b103e39c24b6d45b127225b451b8b331f4125b628c836b06b22efc5628ba89247030440b476f8b0e25b43a0876f0d321b223b7cba5166a0d341b28a3e8b0f2f1c491876f178e04347dc8d0b18ca153449c8f5f165a161c59087411841248e5e38c650a9a3ee45918b590b0e2d1c3a086cb021a342c9f98939205a248c2398317080e0bd408c8f649f730434a3689691b252f1e632854d178e3ee449c945b0e4a3f1450b850b14261a5c7de81b89f8b14647dfc51316662dca7dec8790e82282a7dccbc718ca153449c945b0e4a3ee41268a371f421a5c0dc874110f228aa7dcc5190a2609345998be0978f2f1c7d7cb3319712f1e1268bc716671a5c9754a6d9666008c536836714593eae88590c90a02140c2fc92cc8edf04347449029087a4054881876f1df13e862858519146528f65448a3c8abf27ac2af8a0a9f230d8428c8b4c9f1b04346c991b928d93e2e94580730c123a2a5aec64f28852cce5998b5c9f131d0416d4f7f8bb63de62f7861a966b28341a78b349eef04841d44ba5974a28b41ac8b229ebf402c189902c98cb319425c4f59823a0bda7abc59b0abe0302632c10718ca1b2c72e8c1f0ded3d2e77982b1201d31967ab8ca30c3e3d2c7ac8c75122e36841da8a5794ae31927acc10d273e353a7abcf870971371624e8ea299d337146744f4d9d0a0ab47204f4b902e31d412689169e6b12bc16d4f2b89c2) (ReplayFast.packedGroup 6 0xc7c72f8353029a09bc5338f8b18e64a2c5748fab0996181c26b8c6d16c240ba137ce5f26ba114c864950f04de47ac18d8da1067a2b3c2978f8709ba23b44cf86dd278d0d4e26d85dd0c7e053426c8fab14ce2a1c32286db11da404c16d941107d612ac3e3884b261619843268eb6863f0d742d285ed0b1a187c21580d105f60c7c6298f872b5255944d786f7064627f452880ad09ae0ecc0608d52863f0d3c1ae85a50bda1634548861f0856034418f84e70a4220543ea8353183a190c1f98d9515aa0b041e7431f88560bec18f86f709ae1a0c666431f89c20c7c2728563278d1a6e96685068d13041c16d458d869e0d742d285ed0436187c06882fb0dee0c8c2b784d7029e04fc34d858d0d121a0c9c485008d37314c1b8817d1f0e32c48bb8c8f0182190c727468981a20c6c1a782fb0b1a1a0c20d910b05f21b6444c956505a51a0e5438643258d17b6226861e8b4b0a541aec35d0d95167681982831d19161e1408e5686bb4bac34a835d0c3617649c4435d86ba22ec06892eb0d321a5434987190e72516c1a7935d0c2a23ec2c3941f14be24542df82d50406081c4cd8633059e0ea462180152b21161e9758719130e0d7445d80d125d61a4c47d86330b0d0d761ae893925d61a5430d85d9130d1636746903520324094039890a86bb184c30a80d128b60d3cab7835d06d605f41ac8bf5127a300448a8f571ba6275c4cd8633016238fa1aec0d10c2a0d749cf8587889a0c722afc6890b3a1a0a18ed2eb0d2e55bc18e92eb0d2655bc49c86a705f604fc0a7831b05f244b46988f5b1e9a174c8ea8e1486bb184c30a899a86a73a3481a8e1520310d3e068855f18ea4d7c1a785a506ba55a434d86430aaa232405988f50c9a193c4168a1106a6280a1aec34f0abe1694068851b26be31d4ab4835d118a2aba1aec6430aaa232405988f50c9a193c4168b7116360d4e3f884130df21154245434f8abe2e0450b834f06a61ac435a817d1d790d4e1a78b7f142e157c5c08c752ad2190c1a98f87169a12ac114878116d90d4e4e182db016256a4060817a869f285c2af8b8126be31d41a986b118a60d740be81791cb61cf459d834f0936442a1a9c55f2a622dfc47c8a1726be2bac63a80d1052a55a432182fb1d1a05dc7b493532032176c1a9455f8d96157c2c38a190a1e1e0a2c3c5ff0abe034497586971d8e190c330885510ae20cc3e585870ede17b47c386e71c661a6a2c3c22b0a1e45842aa876a8abf1b2c50b855f1f7e2d622afc5ff0abe285c0be88f916ca1634a2d8f87116a161a2c6cb7f0c86270c058959f0cc1161e54483548abf1b2c2af858711b2284c28c8fae8b0f157c5ac8fbf142d157e2ff80d1088e157c07484b728b616342c38a19141e190c3b7d5430aaa1a6e46289ea8b0f03a428785870a1e1a6c321876f2a851a6e5998ec68b1b03a42ff8a1716fe2d949b880b10c86198442a88570ece1f2c0788341018e2d3425387411aa244940608efe8abf03442c685ed09561a6c50c8a0f1422193442888c90abd1a6e287869b0f072ccc5ba469b8a1e08ac068869b0c86198442a883322c21dbe2aa8b330ed72314553469b9d8e2d7c34b88510ed62d222f6c9a30a1e2ccc4e0458d942e2dfc4e18b650c86198442b87cb07d624545a6458796ea1a5c7c486c88833053c5e143cfaa5246220bdc9e11e0104b6126812c81a305ec1e7814101a217b451c8607146e161c20c8ca31ba2163434d8ced0edd1a6ea94948d1c1e0b445188405228226922c6ca390b1a36448d785d9166a33722c6cdd10b1a19da20cc17b079e050406885ed1472181c51b84192052397c33b8fab099628d434d8a2f0a9e21e4085919114551a6e72f82d505821ed47e1441981a205ec34d817b2a620f3c2f68a3901a2161c33b8419052a28bc3218c171f5611342558107099611ac77b44198832269451c8a2f0c8602c477f872585b656a40604419a30a106431cc20523220b6a2f6c17b079e050406880230bda2fac28d810d0c72364a2f6c17b079e050406886070046161c2f690291cbe3a2c33b851b1f5601b40bb89d11ece1364229950f020e34e22f6c0d102f6008c2f6869b821a18e68d7946c8bdb05ec0688023079e050433b851b052a17b45e9864325b517b60bd829501a20f3c5e98643182e3eac24dc4d70ded110ead482da879f0934068435389b2110c45f42fd895610a2068c17b0b0e034417e8353194656a454c873d140a2cb40a09431079e0ecc1ee8b1f04821a04ab289bd0a9a18fc0569543181e1abc0ba8f41150a3e021e7c14108564d4c4c8844d20790d4e17e80d12ae90bf60bd82fd06a605045968a050e562c821a9c0d11ebd0bf606882fd1ebe2814597822b2b522a64592895701662c3c77c82d101810bf659695a915560eec80540d182f6161c9af835301a2328c1e785ed291a54a47078bed0b4a101416882fd143628444d186b522810bf6399822b0a362dc45be89c70c9a033c24d85512b522aba068c17b06a6161c17e86390b4a034428d8a0b05b60ed4118956911d612ac50840d182f60bf431c85a506a64d7c50d8b5101a208ac88a922d0f922df4419888f2ad118e60bd83530b0e285c5bf8b4d076a08a416d956911d612ac5b642fd85fa05ec1a9869b0b4a56a4068851b0c7227aa068ca1b155e08acab4855522c2451c068469b9702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdb411d8217052e163402e945b063a1ae40ce82490746029c25343a3852e12c2053c0a7114d0a5e02e80910412184c30a819d063a0db435c8e2305a60b1435f86d90492254c1248296849f2c5c5b28b6d049e2de21b6c4b901220b6c11e819f00ba0b54160874104920db40ce42178122058c8a2918d05b508261048217033d0d1613382d280bb02440ce831d043654b419e82d305b61ae48c6816129a2017416788ab020e0d1202ec091067a0b6c8c6816104761ae49ae819d063a0e8c14a814700ba1a0a1b2c659096d0c7610391ce80cb106c032427f965205042868b2c81c7108c0718091063a397c8b8956d26ba0b6c35c87391885038e18e80e326ba09fc2ec861b12722e1213fc09108464d748b5836501224d740ce831d084609fc16982db0d7208ec06d945b0b4909fe13f86828847108c18e458d8bde2b022c3c5dd0fb50c76048916b26ba163418e82e526b636ba18ec091033a0cf4169858d02860b0418e833d05a6163416085868b1b397c30f80e381c60cf49ae809122d60b4c16082e50d7246346d781610b6242dc4a5831d820e0c722c3c0c10639038e0718e5e86cb17c46d782da868b16345fe40e381c602442f8916b26ba36bc172c33d05b5038e048833d05a60b940af80e3088e0192172c091067a161c169861505b6036c307918d05ca0d9418f871306890d960ce82d305b6036c11d935d07460d921a2c19d003a0d122d2c3a3063d16360a3805c8b0f0cf416d829505ca041c13f42e5820e305c15882e4852f0a5c45344239c4602421b6c615068b057c10a80d3114e195414bc297059d0cf6275809084f3196437c80e70f4503462208e0e812309e436585a501a20d1413c8091067a0db46a74345812209e41a285a486db516c49c834511421a221a2cd0b28b6176400e88510ede18cc7844279812209e42d2858d1a9e0d0e319894a84f3034413c833d0b1a02446a742798b1a16941a1809101a2161c13c836d08563a8c07e8f8705a6218c85585c1068a520418f860f0e1a169c9204345a156108421185f706891c969598d4e86db09e40688091068616942c685871a9e3e1c431836d21561704229870d09564e7c0098b6a8d5f2594552427985b6034404883430b1a161c17d82788c1f4e7c89782ce84f309e44c982ad24d109e630782790e4a56a43cd8ed51e8238bc357947e8f3702cc05889b48c1f183c8304725a8ea0ab4aaf460f855a3cf22c3ce8920523be47cb90150b0e0adc16a8f8705a5161e30784bf0f3602c43d54279a8d209e42c38e648b4b024440b858d820e1c921a1c61f089a0a540488817020e0344048912b0a62187c21582fb21d636449a98343211509ee32c834e84f309ec13c8eb48b0f0a1413c8fac8a63342415782a71f950d3e07382ce86870abc81e433d85821b6416983430536336414c431d8a622ff218dd43918b509be65c8c2f0a32144c5b9409181a20c8c048834f1cbe09bc04886cb069e36842c380d106360bb418e85a5029a295428c87cd067a00749ae8f870e7a163416a8269059206e406286dd07fa4c2422986eb09ba267c9e347cd829a2b4a2d2c6b10d6a16922c3c091069e397c068832321920c7404886cb10c6034418d81190f9a114c5338fab09ae161a3e6c31d0122034418d86cb10c6046426d85868db30b04aa245878db223b219dc1b90b321a9217ec013002a526401942ab82d20bf42294103802606f402f40918f9a0c741a780d102060aac60b83230122348c13c8d1a8557040c3e6831d04fe0d3a081c0d1063a1f343f1883d0be254b4a98935d103e161c191831b0086046443e8103020e0b5419d8d51046e075485c82ab04e10cee06887e3063a1f3441e935d2a5a0c6c191804302322264081c86305b60b4c133833b0206247241ed5311a2637fc16090ca8fc7034441e945b114621443f194c90d111f8e3f183229147034441e945b12722284344883c91431d04a64847329a24624168925e913303042b882d1248d214618f87410b360f74acb82d4907b0d3c18e87cd06cb344c1b2827f84fe305a1b2c81d05820d9213fc27304fe0ac471e47cd8bb21f3441e85d926ba034449c945b003a0c8c18d876f1e12010c08c85b90c6644b454482f88f9b0a542ec801d0ede184c1a7935d28b60c7400e89530c6609fc3dace3f055a361218ec31d064603423c1cef5200e0acc80c476f8c3e3974756459d840e227a2c3c2c912910c7618e834f1cbe03442ce85870ed705349c140918086041c0a68090863b03440a6831d052a4e0c341431d863a1a0c373cf570d111a0e66885ed99aa3d2a2cec81d05823e1c16a458d94ce2bb47d583b90766135c52b86811849161e69c82831e990f3e08e82f881ef03dc081811486bb0e6c0de431f85b60f3c169431d8bb24d7406892eb28b61c6434a801d1052254c26d8633063909be1a780d106ba0c7c1378c530b1a1a0a137c34f063e09bc2ce82af1b4109be18f835d069e03441378c530bda161c341ca9306b6291c1a18a512b5236841d989fc8b0f05f40bc85868bdb1634549835b148e0d0c5288da1076605344fe45a584fe3af22c6c37106b2304c1a18c2b2b5252446d0426f869e09bc548835d1526181c18f8e5f1b420a8c1568fc31a923bf21f9c06d044e47da1e7c0fd059d09be068826f06450d4e3ea86ad11d109be068834f06ba) (ReplayFast.packedGroup 6 0x18c416d83c50e7a0de411e86f30afa22b426a86a5088a568a1e5c33f052a066c43b87612ae255cc5e18389078a08f44c482d5031a020c03f801d08920f2a0cdc63903352f0e19f816103360de416d419b833608f416d498988a612dc25184130675105e7b084e109ca23a47658563291a134a19fc2db24660b5419f838d00ba378c22484b702ce384437c433f97860b6c39e83c5017e030419f85dd0c8a4e7c2be86a3073f19dc6a7433f85b60cfc5e180bf073e19dca4684b6873f0f6416a873d078a03043b0839f1a9e0b0416282c3275228fc654439f86620ccc1cf84b6867f0b545e182db0e7a02fc9ad801d232208141038bc7067e105c2ee912f1312183a19fd191040a0b54060833f0582353a5d2c9d317d62cbc5ea8a3901622e925e3c67700ba1a8c2f9441785b6464416a841705820b148558a3f1cdd105e10382030ec2460c87a82f709c6003400d85632a6e12dc32c841697870b6c39e87611ec225cc1c68333066212dc1e282d507b20e7e32c80e7073d2eee319926f277e06749f7475b84561d6a5d3c2f505e604848c1497f956636045d749318e6a0f52463c0b1136d02fe46380bf008642b40f084f103b64d6c16d9379078a56a4498897f05a902fe46380bf05b52e9639790d4817f08dc5d280bf035a15bc0f34ba58ade1392463cd4d0286231a5d1c5b10d49231e16d95a9071a08dc9ae82d51a9a1d8400e856f2176430424a892903d20d1c0d6826904ce052c4634b859b063552560cac113c12dae20986f8869f4ef4a9b865916d60d3a20bc01d096e129c765841696d7004c1384b5f996249fc62a4973860e379c4b94b4781062cfe03f802496172c2c2a98cae967312dc583c447094d0be68c182f8861715542a78b06860f0c2c183830d1ee92cd655a836f13dd2cae08e82f0928b01b493348a5928a229258ac041004e3acc13b8e6295cb3ac40138e4a95773fb4181905a8beb17d45e848a5914a3dba3afc8790ebd27d65e9850d179d17d62a7855515750cf62fa833d15ca143c4fa4b0380ae1d3a4a7c94f09712bae5558aaf0a1a2a9a02dd0c90df2016a573c73b018a509a46fc01d0882237c25b494f8882253a34ec69d07112b561e382f0959701642248dea958b45cc28b851914f12b0618982ff1e59001e00e9375000d2ae6081913e94ab137452a84d294db3a9c1818e7a94d30e1430f43a985e219e41d443a78dc60e9a52ec50d17c5295682984e494a3137487a88c4825f08ac0974a47a07e11e482a46638e5a198a51fc3c51a6a158c24a4a3d955e02bc4e34a35994e0fd43568f0f2b1241021fac3f5208903de9f380f70be128ce2a7855515cd1a7634e890483c7083c10381e2946312942294a298e26114a509c33106660e7e1cf8881032d281e50383131d7a09d47db4a0786260a0c13b8e6a83bb1ab40ee45f59606146428589f880b74a3413585f500b6129a4f0ceef12e211e41fa83031fd9237e07084a6882f105c01240e181c2237a389c57d14d206e2278c71309e1275e63792c717f5270608e84ec934f2aa459549a39ac20c8224ac711092922b64568198920b24141c4499fa9164ef24cdc64f0c9a2c52079c22701e525b64b6947887eb0fd478949938bb23de20eec2831d3d075e0ee81d7032d25fe92483b092fb02a4445497b818a1bca4b8cfeb060641121cfc197073e3d624b6c2ff06263a0c1419002890711f4241903891f323e4a234967aaba442c1c449538c0e19824a4d08f1e8611e4853493d89562bba493d351124d24be8e5826a925b431c17a815d033124a60f591811b1d239e8ec8b87033103ae47380ea924f09b4545896104952476091946e921702bc07748f9a42219822c0c8f905e620fc2c048f98752356c107883f033923a627081ed1ec1239e18982ff2001231646288d986260bfc7ff48c5a0ca0c0c7f748bf9a520bd245dc37312c51d2613d90c90df10f2e1e584b70df218c4250874891674e1444d8f608edb09b412586df26ba09b41358a8b0496004c00a876c9147028c44b439d8c760e744be84ec91432b2c60c8ad68a23323c2888c8091330314378487d8066065c04f80248ceb027c33a4863897a496a428c97f213520f62138ac1002606f240fc993103e393421c8e44903f10ec21f8f1e8f371e6c55180ad137d1f8e68d8d0e81cb05ac07247cd812e2f72072c0e528411eae98c8ce11abd059610a816489ff13fc3d58483090a40c23d5ceff09023bea3d1d183247611b23b7c221135d1d6e117822513411afe56a90188d7333dc1578d1e8d371d6c344cc470a32142c52e4655988230f428d8a588be34dd49f345a596b22d1c55085a516ad17065b28b4915462d8c2d2c55110f1163625e80bc89ff406480b84871de9108e707869a867b2c0c5744103802a040a193c4e1064e157202ec05d22ca3cd2172d1650d1102460488bad00b9067608e82f481c715a437b4091a952017602e86cb012206740a38143067a0174071916b003a0b9435c918d114e058421187bd05a60a4c8c1442382822a6459083b913210e8eaba8f5e86db4e0c689431d820e344a14bc4ff094d085e90e8cc88413058c7078ddb04e1029e71182da80bb0824048805d0d7e1ae4a6880a7042e516c18f42178122388c02e4209814e0174048831d05b60b5411e901f033e057ca68945b059d029e048916b0412)) (q (ReplayFast.packedGroup 6 0x25ec1fe84ab0316007445483cd0476082c2c0801d11520b4c37b8761271e183a2c0c23b06f20b441ed858081d7067426d897b07fa051c26c84af031608ec22684ab088203ac98285fd0bea21d4372939d27411b9608386e48bfb041c37b939f170903aead18107003a08ec37b84f101d60de416883db0eda17f2075c3490c7e03ac4628645092a267ca858d59157624fc286830a95770cfc55d8ad484ff09fc76f4b01991e37ec63d4ad5987a3234a558c7a9507269c2e045f58bea2a0c5e844ed90f213b24bdc19d09b60514a6986f686bb028c1ae4969843a187a372cd130a8b4bb48bf829f0dca15124b0d4d3102d1d4e73e83031d5513b63a98bb487530ea493f84ec91671814a5e483f8bba1914897935b29a618c400492ae87ab2ba461883d518d9160659389610b011d7e2ee860ba6b625ea276ce1918650ea61d48ad516bd0ea6305860718e10e6693f8f1a833b041c0ce4383875224b20cec23b02120664926801d22da1d140ce838307fa0ffc22682f90c8a4e7c5d94383833a08ec0848199249a45b43a295510706176c5348e5d27e625a430f821d063e100c00586df053d0e0e17c85dd273e4d6caaa8d7e85f3344c36c8c96833b08ec084924d22da1d14aa882f9089a176c53493f307c625a4a63861f043a0c7c0ce86d105123d845908b2f15320e6436f8b1e85f30424926823b0332057c8b6874505f20e0c1fe84ab095e13b416883db107e3d8458744ed85a60e242768c2e87070be4084924d047645b43a292f906920e0c1c2870f27a622940a08b1d15322f2c59191e916591c3e11d92788707493411d819902be45b43a282d307120e0c2ee84ed9ab2262c3074383a49a45b43a283891c9206640ae92f92aa2205c1c1873911650e0e5908b2915322c8c1dc850b16022cb439f8cfa85f308ec0848199249a00740af815d22da1d1497c955106920e0c1bf832118a60ff41ff8f3511fa13b43b0939f05f113b616988171a262bac162829309da4c9c38784df25a615342e080b30ebe34b2629c23b021206641bf82d30706493497c8c532aaa20742d8894b1a25314e11d8c530bba183a629c81724f24f4a587cb0f164a2cbc54c8b2d170f193c464483f925a20fc5c34c4784a6515478a4c3b8e3e1bc2593c197023a2c9a617ce49130d30ae0ce93bf05e52f8e1398fb29603366421f843520992b563048c7281f70de411d892d078a08ec07d819c8aa7154c6564a8397c6154c5f3430b8b060c2c0e0493f927e31fc578493f8aaa153c58042118b0624fc2aa8210824f085409380e08edf087c3b74a31964249ac59649f58a4e344a17ec2fd085125c64fa814092d74b1c40b489b854e3f22282cea51d4211fc72244cf8036133c2824695918a431c45245b79d96105a2dacf0512e1105e56a889a83370b6c0cd83c50925066e02e85b500ba1ce472486f300ba356434b85b7184a15bc2b1819b1a2e25ac354419b8ade030402e8c250e723b141c39233096e158c2a68d590d2a25d434b93850b6e4dfc1a48453146212740cd83d901da13840948417140a2ca458e8a831659105e5fd82e71dce02c4a6f419b882e431c0cd4c2580ba30861c082da983b095c8394c1989c2158c7838ecb09a52a761dd83af153927364e68140982f15cc2bb857919252f8e2fa8abc97bb27f49618a00939b274428689cc95773bbc23e8aba966b3a5c81e8fa3194e4bca56dcb350281243e72a82831ee11d76a0f94168b972c14584421195ba153c56d40798eae172c94040058eba001403c413b83d642ec09d890e816b084405a47bd8f7a25ca003d25f000d1e8e87c87a2964f028c7334af3836230ea563c3c51a6921a62a688708dc31b84434474784561d1a05ac2030169278e1a489e295673c4c3adc2a51fa516463ad85908bfb1cf42fe497d841a08544be44c9878a13c4340873d09912a3e45c81e893130eec55983af158d24260058a8e916f052c09e802485e70bd47bb82f2867f0eec1da8adc852b554419f405d80ba0a54200ce2105b50ce61568d64852b0b6c9198909018200749ad833905b61cf4579812900ba12dc14a8de308920b5432c86f9147e54da14ac295096e1cf41e287610122114c1a48373093a104c86489890dd622dc9af8401258e02c417348b797f622dc59349ab855a26aa5e7c2ad28c20a8c23a8ee2869f4e5c1a747d18b8e1f425e3c63327de49ba484c339029a017219cc339073b48cc16d433980ba0ce448482db06e61cf49cf85dd26420c8414a876105aa0f6416282c3073a27044c482931c223a1a5e1c4b70df20b52484c4b700ba0c8419c82db06e60f149ad876105aa0f643a480e7023a24241a74ba5873a06e219cc32300b902fe39d942680bb017443b80be833703044b68ac115461e6c1dd8eee817f017416d84eb06f2066c0c98295003a4d6c39e8af303160f143b08bc280bb00749ad819b05b61cf45798295025202fc8f6923300ba0e3422984b7291a128c5188a3f071a1cf41e2829507b203b426e854d0a5e0cdc1998339032e068c5e381410cee2fec5d28a99164a1e6c596872d27e92f1e462896d26bd017605f819b23da01725e1c9890e321bac36e84b7226a2952579c5dd09b625ea31cd1bd0c664fba1e5ca9907662c7a19fd16d08a64be4579419b867e02fc060935b0ec200740cd83cb0bba0ffc322939f018a) (ReplayFast.packedGroup 6 0x1696255845326b610a21d4c4f90bee19cc352439987520e6466345818ec24d6c4c744ef9656476433c85b909dd150e17c92b31af105160a28b228a7f1cec90744278b32109a282d189088e5072276c61328660872072cc3901c9127e6dd850488cf46d45ef446192921ca423042a1893e029605284671101028e05188810c760a821ccce1907520e620d0c5d70341091e9c6910880c7091c031802485af412474a82d720b9126e9dc93f288df029423744678a8611c21fac561063d0e6e051811d0736277a1e5d5651b790e2616489e486eb028c1cd93a71eb1007e08481072526007a15bd3c9281d08ee1cd8b2a84170bfc1898e82828b0eec550413994ba050207dc22516b9039673f8a6d0ea60c0c2168eb8803f041c084801f012101ee5888aa116b62e1c5ac401f821208ec93c80fb05a20e141bc83c5003e04e40a2818b028e08ec00e88a9041601ec53491892a62111c60f941d06e901ee07d83c5003e05140a3823b027201ec00e88a904160f6c1688379031605c415b80e5085612ac4978581178e46f41c48d670ac60f2ca3c8951166a27841fa438980f60b445e391bd125e114c255801d04760e2420d81b508ce35fc54e895088cf51e4233846d934e2e12233cb6515462d8c2a88b8487eb3bbc2da875b0fa25212072c2b701f60f1400f8145028e08ec09c807b003a22a410582d106f2062c1fa93ed218e039426b8d6722de3eac38c8bc7074a119c1e5c49b1afe2b041e54467a4d251e45918ac116a5039607d8379003e062c1fa93ed218e0adc1e28145028e08ec09c807b003a22a410582d109624d6c1368bc701ca46f40da846708d9126e6bf8b4088db49a4a3c8b85134e2d4a233cd7f083f2a741e543f5856e03ec1e2801f028a051c11d8139003a22a410582d1070a0de41fa8d6709621d8402d8bbb1afe4f4c6a743f5856e03ec03d876114aa0fbe2788a3e87130f1426e84f1147e03b21bac8a70146344a15bc0fb078a007c11d82d1031655944fa42498a7e11b207dc70f01f5077664a8ae316c2316207dc01f01f6062c12481dd179a17648c2861b088e221a0eec01f028e03ec16980db12ce132c26b823b09e212546ac838903ba1dcc372831e83bb007c0a3807b01f6259c26b818b05a61c8c24a8d5909960d24482881d237a24746a78671170a521454185f503ba2b040e0427f89f21c4a124c01f028e03ec24d896681f7092407d801f03164d74223827f053f124c689427f85a60adc00b841f0e45097e4418986849303ec255801f00f6097c87c824908a6468409c81450316051c1a4823b04fe4d6c3b09321085221f4009870d03760e6c52a854d053e0ceea3c8325855a0b9a14fc5c1053e48c443c8ac116410a7e4f08a3084ff097c07d84ab00f6007c22991a103160b4c3918c2f028e0e24051813927120cec14f85b906e9097e07d84ab00f6007c22991a10856051c1a48d1326b610a40258013273a0b4c18f82b7270a0e2419284f10a9a35fc1ca8d4f14d62bac13f825f0776435ca4283f5146a21fa16fc15d06260fba07dc0fb003e062c00e82d30e460b7c20fc81d014636aa16fc07b003e062c07d823b003a0b4c391813909621be413d80df114e099c1be8471295a0b7a1bec53f0a82137216fc47110e606f207dc01f031603f4169935d0e46057c16280a301f6397444b896881f7007c0a3818b04760b4c39180fd02be028c15b801726ba27a409c834900f605c416f837d083e108424e80fb1ab21d843868495218e1ba42a685a508ce380c4b684ed0bbf2efc1dc8abc88cf39a45359231103e21e40598a9e81f727a407d84670742261a20fc5a70b6236c216fc01f028e062c11d82d30e4603f40af82b7002e028c453935d13d204e41a4807b02e20e2416f849d083e177c386839b0dd216942fe8e0312da0baa2fed3d311b209fa2d2d26928f216922efc9e901f60cec233c83d1142158c438433b856e005c1cd88730bbe1a7216fc4210bfa16cc1cd8d8e82bf27a4167827b28110576661905881f751e49348b53198621d200fc23b25f201ec00f83211832139200fc23b22da01ec49f838505a20f6c0ae80fb003e057ca9891930535057e0cc816102be45b4aa892f922f2114c5ec833b2326339207dc19902c20b7c496401f927e0e1411d81990c3e0574168816125f20d2403d9279003e0b7c07d401f978e007a0aec23b033224fc1ed838500f6012400e88fd02c2057c0ae916d2aa24be41c188ad0d52119c25588c12a623cac23548c1a2f243742298bd90b4e17dc19d86dd1181119e1a4861f08cd1aa611d819902c2554497c807b285612b48548ee508d62f645d144678962007c23387610d5124fe11d807b03320584926955125f20e24169893f058a139439c8563195124fe0cc816107120074aa88049115a24fc87e86c10d863cac13d8ee4927f05841c4924d270a0b3caaa88bda6b6344a43ad0431d3a09847d3401f803e0be49e9401f9b9a007a3a2c0fd032d007e5e5814105f22cb454c801f165119c64c4897e886f10dc15686708bfb099c97285fc8dcb0f243a2811d06b91a7e5f18f9880f7042403d40eba776443c34f916e80f701ec04840818df24e5c13d407b8dca03fc372808100f603ac0a1823b11791db69ae81968dcb041c94980ea8bfb1084a0e419d8b8e35ea075c19d028a04e40a380eb09b6))) (q (q (ReplayFast.packedGroup 6 0x127c0ae8275055a0abc76c407b808e007409e88a905a2090444583d300f6053400f80f98c5a0e3203dc241078a011c00e813d1152222c44a83db1f8252dc026c41b083a12c2010c13f00f60134023812904820f141a4801f003a04545068b5b0e6624cc5aa8021028a03e40b5856d0afd00861688115004204fc2c184b08043045409f807b004201340238241078a007c06e857f16a608e40f4928516ae06b42a782991709045603d801f008e09041e280fd022a15fc00e813f0b0600842558107047207a4547928505a20f6c08481ad229e2b444a8814b09b2294456095691d8e0dec439861a8297007c02383c500f6090407e857f003a0b44010810721820424547814b071a141443f414b803e011c1e2807b048203f42bf81150042041c255813f0b060b4494283db15a207a40d6837b0a124d7c392413f81fa01340108d6d16b212ac00f8047078a01ec120857f004235b41688b17020e08e4942834d049d01ee1c0814d004235b403d8319003e0b4408395690dee12542b08ac7178e11b203dc2d10632041c40b8107178e353a010c07b029a15a403d8381004203ee07d873326d903ee5bf872d1701008603d813f02960b4418c829d00422aac1d98b43036e1cf431c83ca804301ec1c082d10a9a0dcc010829f02520d2400f80fb13d62a6c0aa828e81f701ec1c082d10296153414e81a30252424405982b301f50a7e58d8aaf06622e0214ec54d00f60dcc1c08021008e04fc0a582d1063204a41a4829f053a2c6c55783318c9e23245b4429f95560ecc8c98b42853b09041e2801d1152065c0a9854d003e0a3c8c9829c8043007c50c8b8316fe2cf428d822b0042421a14ec9eb076628220a5c07b07020bec02680e90296136c26b8fab021209ae17d9353208a1754352414b803e4d7c26d9353207901ee2b7804704820f1400f807a81ef007c0f080f6828b007c07c80b51241028e29383a1014618dc85f404d8856013426c84db1ada052c08381448297007c63a826f0e82530c7bf951a828b10ac023896100990396083881680f703f42bf404d820e10ac026861f06f60f8c86382d1123a10ac72e93ef053501360848107103d011e919800b008600fc16887250832126c19880470012007c63a826f06f61a5c13580e51646052c03d81451ab203a472e83e3053a431c68987b5156616d44c9804d10a5039600f83310016010c01f82d10e4a126c63a837b0832011c1e280e5140a052c4f583bb24d2397414e829e81cb002c0218725007e011c28c8b2d02962aac1dd92691cba0f8c14e90c71a26264c072449b8956244c0058043008e00fc22382d1001212bc07e84ab093610a42d285b1125d126e19883db00860b4412083c5003e126c6a78d1322ba13b46ac852f158e55a45c2814b134d13b634b86a31179126e0058299280a1d6c65281b90d2e22f2198c03f00860b44005800906624a3424d84471281126e168928d09361d6c6bf89931a25126e168928d07b60f142138425094625a40dc94790d46150a20cc00f0016002420c4331807e010c168800b001209041e2849b041a0854276833107020dec13584ef2ac635fc48ecea91a250cc624d84ed008600fc10682d1001e002c004801f0c3e247419a83312ac635fa276c043007e0b44023800b078a114c24984ed126122f60a7838c89db010c01f83c5008e114c24982d10956002c276449b8936010c01f84ab095a0b44007800b0012007c45e891d28261c963928816917b0b441bd826b127e3974754892e8937010c168804700160f1448988bd0c3e397424d86c1296e0a7410e83e31a261bac5638a54917b00fc02182d1001622f44a0c2e728f235fc15992b30f7122f602182d1001600249cc88bd227d24fe2a19478922700fc023845300860b4400583c50926244c1bd8931aa6224be14e8d12923b10641c64913878a124c02182d10016007c0a7838d09db344c14e863b09d924166d18b49141e0d845924231846230f41148a74846308c46e048d98c2a530a460d0d101dd22de0478090915b17bc22394c4860b0c1488348a7a6d613e4453844d0335229e75484f881170dcc4304015801a0054045486190c20c8244bd3b3097122064a594d30afa00244c544f9984a13e243ec33704d913e625c887d096a220439d9489129618c42be856924f2137c103883f09f2129a440d34f10fb21f40cd805d09b621fe724882890fb0e7425c481fa4d20ab440f446188c249a243ac05f131521ce8648a8b041a52da1aed43715d90bbe0d4887306e60b4c43980db0dee15841908f9b05de0cc4167810b032e158c1ae48738ac2007c1c782410e7a559407e89c1064103ee00f8b652ad22a8c58980fb16cd20f65938e0717491f46141849e8ee7007445b475b8c760a72230c8a1132e2b4c30284608ea743048c085268e53250476147238e0e466a389c5db08051c3e5e98beb177e2af44988be68dcb54ac20146a998620ee4574461b8836186a352cf9f28ba3a422a9d4850d4a154c2e5860514660f52352c01f0382077430290a08d3b42c41588f3c8cf30cc41ba81968ce73b54a2e8e4a8b970c2c58545538b962c142a943ab8ce62b341d58ad88ce70ecc1dc8c1a8c37222ca0e4565803e3142269c4e509c234742b281d91116134a2fecf59068d1706270845304fe17022fbc49f02ee1a822e0c9130851) (ReplayFast.packedGroup 6 0x4241089183041a06cc0db941d004a0ffc2298211078e1d8400e88ab07ea307a108c761003a084460f88ab26ba0fd6a98831f0926166a108c10901b2041c07e810b09561bb42b186eb0ad24d7410886cb270a114c54482cf063e136c4e0838107e908460848091003e084418f8561072108469ae810901b2041c07e810b09561bb42b785630ad20b448ae852f042216041b9834d083a0fd67b08d7f12a10846084801f2ace550422989c11ae10366236844101b2158437684290dd616642b181090ec2124c031939f07ea0b4408382110ad90fd6031939f07e910a61e29321063d0366376801f26fe124c06c82410795036637586ed003e4dfc2cc859701b2037406d842922ba559c0dc4597803e4dfc24986eb0dda15bc2b187610b320f2c20e82d1088215b608484ab0b81154e13b85088a970d3433c912f1a25150e00e88dc869b101c1a645098a120ac41578ed28a133e9c1568ed88a0b25cc0a044ef8eaa460a235c01f1f821d0c16d43bd8e321c44125887c86671c441998416876315bc39e8237029a2244ac7886086af1cd41de83570d1e4bf41a042938336024200dc01b00160a4c1d8446188764d4a225c3490121022602c84450111106e084844b294d0ea69c18045196a233c9bc94892766237a1a7c34f1de23fd408382af054640141d48fba8757065489843a9a9961884060439980ae2f921bec1770876257a0cac1951bc50d3e1568ff4851b25e40298009016a076c146405f80be5342193d22f06810c965d7924f17790c0e2a7871d24f64d0a0ebc6f703ae42f461d42fda4ea146c35d42b780de26fa0afc15f0df10a7e3e9913a852f07a40d6877282d719340b54215842a0a5a031c2b70bba018c14f819b246612e2175cfa906063e3a14fc063053e52a425c42b780c60b6a14fc0630bb21b2c02e426b853e02420d7cf9905021a7a03dc64d0c9e2e62031c109012201ec257806100c501ee030810b020e042400f807b0bba17641358d590d2e06bc93c826f103e085a0d7c1af0bb209ac6ac869706ee0184169935d0216041c084807b0bba169c5d684b1056e21d402d837d069d0ade00f82e71c060aae67480b3067909ae9ae810b01fa041c0d785610692018408482fb003e01ec2ee85d90b520e3c13582ab103a0cdc8f5852f0b2e007c07482b713d2299c6e48ea315910ade2d38423270e11845648d87056e31841cc88f6856f007c52b82b717da154a155d35d0ac2007c18f8e0324f2299c635816d1696065a135c01f24f212c463a8c6f042e0e646e288f680c304240d7801f0bb216ac2d383c5048202441c0837305a209b4030826b095a158439e8107055635fc63a8d4e8557037431e8bc7107a0042135c061048249e42584061835e0b442ec810901220dcc1c08241078a17742d584ab08a64ee439e80fd00c220f45e340618bba06bc08485d90122041c8dd80fd05a212ac9dc84530b4e0dcc136838104820f142d7826b0dd639d42c080610752106c0cb82ab1ace152a155c5d9035e042404885a706e60b4413684ab2772041c07e826b0dd61cf41e285dd0b5608442e0426b8e7a0dcc12083c50d02270419082119afe0082031c1090bba176422984ab02164d7407e8d1d020e0d240d7801f00f616bc2d485c50b4e0b4c135849509ca356418c814f071e0aac924881d2342018c8f58bed01be353c5c281c115060bac4cb83ab159e21ec10842eb946a525485042aba7520aac1a3426b803e10ac1a482fb01d239d42b1846b05d60ddc78c897505fa0c94a3c826a864b15341928326873f30f40598adc8677007c43c8a5b2b661592193cd4b10f248c217ec673055a3c0a175c01f071e0cdc35189d705d62fec4d58ca685d7007c19d935e835f04240d7427f89de2eea0d7c1af0dda1bac2ec846d07960f14168801f05fa0e3413f80fd021613bc03d841d020e17742d5839f05d509fe707827f22150bae17588a5064e299a277c679178d0bae6a7832705d50e7e2ec81af0dda11b41e5801f05fa0e3403d80fd021610741688107078a1bac2ee84af14521a8c1998bc71ec20e7a17ec07b08da17640d786ed079603f4085841d05a2041c1e285dd0b5616a42d393852a7e35641a6826d17761a5c9f78f6109de12ac22982fd09c113be40f84ed9afe2c8a20ec3c5003e011c2bf43cb803e0e447628386835f11b40d785dd020e046c27241af821206bc048433f8bea0cfc1da82108383172c0e041af803e17641c8838702931a646ac407b8ade1774272841d0ade01ec1e585d90b5e16a427681af16960424810849509e2356409dc091003e0b4c1c8838f063e0524133813a89db10742b783cb046a07a224dc01f070d11b60848090883b041c1e544198e2e1c7c379407b8796041c2b783cb0bba042404881eb00f613721e5c2db0bba110c0cd917d074335b425c434d942622fa198c5ab0b4e178214fc44909710a761e985fc81d703acad1428f803e0b6a127c83103fa488a113c36b07ad0616113806f0a3a1cc41b7818525cd05ae067822706de506498587c90ece1fec92180f082971ccc9058dfa828b019c048411b808e09041e2801f01fa15fc1ed82d104820f1408d84db0ea600743af8d12823701ec2b784dc80f701ec1ed801d008e09041e2811b1152135c57984f101d901ee120807b016e06b42b781e8827f007c3ba8bc4822b)) (q (ReplayFast.packedGroup 6 0x78e1ed82412592477417882f70b56078c1e2854a87cb1cb444e43bf8bc610cc30841138ba2044a12ec63f08320f94312847708fe174420e846f1e3e32f426d84d51e7a3b2479b8f49006e0fd4088866b079a10a418b84590d0e243479388592a1e0efc3c6825d1dad11be20c847708de0abc82044a582020302002c037121a4c540028794885313a4214449382ee000a237c2a7055e041c4c18fce88530c5c2e881110cd6044c263428d82020f1c146441d883211ec23f8f43020e11dc84780450c7e42b4ac988f081d7040422781b309aa568c0758acb067612944a7428d889e4a8c99a814d05191066157905687eb0c5c2e6866b22121ffc42c8686879b1e4c4208795006e0c5c33593b715fd0f2e1e6899c818718dc06140f7a6ba03da146d35d0519089e114822682bf039c0af43c7a6ba1b3203ed35d00f902d610780b4875f007c7154213a6ba084a199c721066503e608480f88753041c1d440898082022210ac72104290e9e112876e8747076c9ae8684873f0f24334439585f623a2098c54d02610e2e00e83a686eb4d744314331803a3c92180c2df23790bd61d7925285cf08942aa80b3274a4582127c24f25750b7e031939e84ff2284a3c40158ec2035c754827f011e00542758e2306fe0de40c98ddf178a0bd4180427f9d522d4c06b833f04fe0b7c9d9885105cd0b7e06b84b884ff035c19f82d505821ed425c82df13b614d45e240d784820f143b0935b1f0e0b442498331178a0b7c95980d704fd0b7e16f83bb075e2b8c94a8c22866331741688b8f0c9e3e1c1a4801f14ca24541b98c5f1bbe2fe4677826d0d1e05547d282a305750b7e1e2935b05be0cfc1208f8705a203fc2498b5328f2369c13688cb06e60cbc7b08bc485bf0f1416f84b922ca124ca428ddf1c46023c4ed87b485bf0f149ad8f8705a2124ca428ddf05be0dec136839485bf33bc1bd8dde8497092c39787311861092e63987371869084612582df020e084216fc2df08960cc47b5819b06e90b7e16f837584220cfe44b93828677040400e804100b21b9404484a502c608fc87088b90b190cc61988f850bba0cec76682a5273e3d52198c3310677041c4c183a91eaa0a9c7c2433185623b32195c09d003a00f400381b311260762176c0630c890b7e16f844f1ef50b7e21582df10921f5c98742df85be3e0c1f8810906563e140cd8f6b05023e0435a931105d90cae1588ecd054e547c7aa42ed88923df216fc2df21b23dea16fd2bd08a20f8c0849175002a0fc416f88870aba12e216fd2bd021245d4228957b12560b6a166c03d29f9092e7c282af1ee9084676682ad1ee906f6083938307524ecc25c819b088506de44b885080f3179403c41b3a84a4cd4029805503b1065e8b284b8827704242214121846600744ca92c9168e45b208bc233003a079c0f5916d013206ac01e8b3e81f3113c3a740c3858a196a023c01f003a011c061802500ee041c0b2849510fe018c106935b273e2b9c07c8f6109ca353c22085070ced03e608480c300ee018c9cf80470c8a43dc318801d004a182c39e810702ca21fc20c84f1092a04ec08b820f0406042400f890912f215fc0de83ff11b61692061c047003a042400f86f72946097c07185630186065c26b8a850242442c07c838b0121048609082df1189065e00f8197020e06ca0cbc15101f3007c168956501f23e1a0a8c1090495030e071801d04be528c9c486f7008e007c1ff84db09aa3d8410881b30cee030c04d8530808f02a437b804709b606da023c0a90dee158c071801d04be528c00f8ecb059a4f1c2708a8502a2048416f83a3008e065a16fd2c705be4e5c68942cd803a02a412f86f7030e042416684d7221616dc39e82d789360242166c4e121ea5594125c0d1012106de05480e3003a097ca5193890dee0ffc1fe84d5036e08462208500836f007400f81b301864dbc2b8809b09de0bdc2d988990e7a03444b986770a6106ce09088a5258e2a1c321906f055a2332090c677102d034600f8390815302a40d980d08153009400e846d063202a41ed868106e6182c2ee8b90815311b418c802500ee21fc278801f071e2614176831f0c664e7c8bf8b4b0bba02a490a89a281a3009403b887f08321d84083810902ca080c10781211eb222fc49483750992199c0db93c701a213940cb8090836f137c0cb84af003e328c6b2833f170906ce0128631095611bc9de899f0f4613448864197803e54f20b2c0a9004a01dc43f810700c61d843228631242a29541ff810900c61914318939f003a182c39e8419003e042c07e819702ca0e3c04840a9804a106403b8495003a041c25588db00c64ef49cf81b307fe25f426788a90a0e02a467f41b38212137422984fb02161d12012c02500ef11b4025d35d09250096236802526ba1bac376824b0ade158c2b4854d0c7e042400f80e908560d240d986a729864e1454486c512ea310c864826d0d160fc42ee84db09aa233c025857105a21be41668e3b28220f2c17d832105ba353c19d87b5036e0844a428ab305ae171c2af895d10be3b0c4878076836f0e7c0db421187722bf43c08b08836f30f45fa8a5f091a05543d8832a83674d7437586ed0496007c06c857d1cea19141c8833104820b4485f8ab881b3007c19b83bd05a20e3a012c10901b200941a18633183e114a012c0d9003a) (q (ReplayFast.packedGroup 6 0xb669ae82d8843b4d7410e4219a6ba08620dcd35d03710b760d3888880b301645f2428f9c460a3a0cad35d032a4aa215fc22b043e2bd215ecf310c0a1c8a111c2210446296400f89d885774d74119892484ef16542724265958a0c6a120c04101a9056e15d8f7305da056c7b682bd05763dcc15389831ea1056e15f8e55057a0aec7b982b11d8600f485682dc80a309dc2f480510076173c1f0886b100e09049b387cf0c820a9c87190d70f1a20d42088e5104ca4a1c1a882e302b61e9c3fc42ed85623b0a15fc2bb1ee6051415f82dd854e3d4215fcf6f00ce0af416a82db05860b0416283d907b6367c15f82fb08c10afe9ae834d1ec2118215ec1071d860aec1588f7280f74d7403d42bb857606f476142bb854a0b7c7a840a7821225bc05392bc84df18c4176426d85a6008416a4135970a2f3c09a83ec848f0d7496a919913f909062e48be8842b0abc1518f52808f011ca2c41f393b601c403989a883c7007c50c41df8a6e4e5a050c1df013a14dc99880a10b72134a0a9c01f05de0f141e4838e827f044412341358906291a097d3970dd245fa06ac059088a447203dc0ff0755011e157889a804300440238011095612bc168801f00f6008406a8b7f19362e74548846d06e6362c60840d58212078c03d872d0042004425584af02120b4400f812f01aa0242097ca1714ea29f45118d450c860afa06ac349004201ec00884ab095e0b44097899b16da2c5c5b28b3b01aa190c0aa8663109e215442687b30ff6452c3fc8f2f057a0b745bc828b0dd22d0a097c02100f61a9c00884ab095e0b4409781350c862e4c10a8b00826b01ec1688011095e12ac010812f0d1e05541e083490e5a1a9c4a9884f109a1ecc0e687f9172e0b742bc864d10761b4409a8b8d074a42fc16f9531027d04d636a8b9b0ac228fa097cc01180e2e243268dfb01aa215442687fb22963cbc15e8c0b05120a2c91d8bf0804301ec00884ab05a23e1c1b98135004208ac93a851b1062212c097826d12a6052c3218bfe825f01ec010851b04560b4400884ab1f0e0dcc09a899b289204bc59b402185a20044255807b1f0e0dcc09a872f020e007c137815303e6089415d864d0482215442687fb0932115417b82f1141e280c0108e6d1e5e159c50a42f7948228744f88f2f247e2912178c1cd076227b215dca2114de290c508864313a909be4158831109609045108a43039a2842120c64d1bf6198c3218a0e82a7007439e91610a9a1bdc031860a826b0d24397801f04de090450c8a2514ee29240a986510d1e095c09a8a531b4a115422b828b0f522a3415d8833247e07c45eb858e848309bc93a882b22960902137c01f14fe2dbc1368c088483007c1208a19144a34f4524424184de4a1c145812f167a09045f9426f963209b45c5424184da2e2c1208c0284db49d441788670a361cbc839868f2a924b2a120d27510561fd48a5882f0f66090460e8c091e5e3032120d23b0dd20a2416e9287267e30220a9c01f144a29dc53f8a4906b6095c09a8da508ae1e9454687b30dd20b74194407b802212ac25782d10482007c03d891514f2289c5408a93152a286c32180d50e662754a328a4a80f704240a9826d002212ac25782d1003e2da45c18b81163601ec115895711920ec4a49426d8212078c1368011095612bc16882410b7e3e1c6478cb1173e304c64e83490c86055412b80d51b4a27543d286fd24f909b613689150ac20ec451f830a84db0044255810905a2054c115826f04da2e8460a8c9f02aa0d6412b8da50f4a1ea43d98833065a1bf42c7426f99222e5463e8c0522c203549138e3484db190c03d9200842b073442641e386e602420e6d14b0f5e2fda0a9c381012104fe083810905f1035e06b881681cb39340728ebb05be39cc1548e9a823704242254115855a3d1a008d233002103961598e9a80230044258406194ce0392008c1150022187c12091910e7a0074083810905a20f149ad876100c2170c2be83bd05be12b400f80d71afe31d2008c24123220044256810702120b4400f838106f6045416f935b28e21d845d3826d1ab213b434b896d04de1a5208ac2410e7a041c16883c52aca04546894011802204fc07241158c7a149c67293f7042a06e2008c109027e12b407e810705a2090400f80110c3e31d45338091078a344c08d82f90cf22442008c109012204fc008810705a20dec68986d90c7a073408a815305f10736168863d021202441c083db002212b4083801f004209bcab381cd02ba17dc35083111409073636281539cba4fe4389413f895a03f4083810905a2007c1e282df26b651c43b081cd0e7a04fc04880610b8615f41de881f1afe20fca618c74827f041c06bc2df1a9d004616884ad0482007c06b813f16ca2c4c5078b5316ce193c28c822b293646446ef8381002104fe06b82d1095a041c084846d02360046008813e82370e041b9861f05f1035e16884ad020e042412083c50c7e0b7c9ad947101ae1cf48c8811b1afe4a3444084368237007c5b28b13141e2d9c28c8b0c80230d2416884ad01fa041c0848241003e0f1468980110e364fdca02865305ee42fc33a802116ca283c5a98b6703c6054c28c87270b750046168863d020e004408d82f085ef344c38d93f70ca642fc33c8c2b07c60be2178c3db01fa09041e284a3069a3d8209fc13f1649) (ReplayFast.packedGroup 6 0x120c2bc85750aee15cc12285c50bb638c435682830a3e203c40a90e5108e118c2cf8610848b009c2bb8573048a385c26c8d4702ee14844098823061f0c3c26a8e2c848b009c26287db1a8d00d604a80270906174c01a8e2506a611e47188e0904de37d4a93824519ce385c154c43b23cd09be01384830aee15cc216865d0f9e1f54871881508ee1484673817123f909162bc85752a4e17bc24e8ce7084210ec2658c6283ef15e42bb81f70fc209141a18df0848b15dc2b986ad0816147ca788de483ef15dc2b98805102a130c28f86ad1c25025604a842b004e120c1588e251bba1104226844f1bea38c4673840b0b8e1ab4871884305060efa0e3ce1f0aee15cca768d42812b10ac0138483006a071c04a83531c4a37a42638498812b071c04a80350856009c241865d0f9e438c0fb84851c6237d4228847719cd07de2bb857303ee12ac2548245099632020fbc5790aea15dc3158c76838f025421584830ba60fdc01a80270af215d4223865d03ee1f547188e05104a12142ab849d038e38a20fbc4830ba60fdc01a80270af215d432e83530faa38946fe8825090a155c24e8e1b038f14dc63c40958856120c01a91e7004e385c24c87cf21c602546f284471c260d4c70640958856102c23b8e1308a2335a013c48303ee009c21581c7062a174c04a8001006a0fdc8f3826f1bf1000621585790aee341c8f384c3000200bc4008cb70fba11242068d00812b120c0fb8027038e0aa421583f9033633d42bb857300c60b7c686864519e21ac4318851f1a0a203c872809487f315e42ba857307f10aa613782a887f312bc2558c990996305a154c483038e0c542e9802708560fdc1568db2838f1774013842b03ee120c220844d0552448c0e342a9889a110421585790aea15dc2b982a91bd234046f880930d5a147c407881121ca216c23185a303390aa62ee932d0af215dc154840b068710340278ce285531f843ef88150fd6025415493a305be35da154c2df1ae5071e2bb85731c0a37846fe81c38d5a23fc2054179821232da013c1c3004e07dc2418179038e174c23c8d1108ea1acc2ba857328e5071e2ba857319fa375423e94e90fda20942ac81c71b5905e624181f7004e070c0bc82a9062b0b7c25942a98552018c2e983431a1a10b426485790aee1fa487287dd0f9e189c20642a99b8e0d0c680417980c6070c0bc802703ee120c18a84d70552373c26188030fd602549cf8d688553120c0fb802702f2070c18a84d7068634341548d06862b34ac1a18cea8553120c0fb866b098620143ff87d510b238540ce8cb70e2a34520e1c26f03ee341416f8db3055235ba0bcc02704de07dc2418179038600c418a8dcb1bfa0d4e2bb857306a50c5624181f704de009c0e181790b8e11e41568dac861f15d42b9847d29cd070e0bc8cfd0072171c0e187d507f210e468641c3908233e418a855f0d5a34320bcc5770ae6070c6828d150bb2307c9cf912f0c5e1874678821d0d4e02546868cf50fda05e440a85228387124c70285d9183e44bc317861d043a1a9c6fe8d9d061e070c6d944938686024c6ec85d90af215d460f912f0c4618bc30e84630d4e08743f68d9710820c3c2af43438ba611e2013c1f7004e124c1528ea9068635da249cea91a29009e0fb8587004e33ac15283431a41009e24181f704de1774996802709a6124c2ba857319a6337c23e950c89270c5ca7d87950ee213a470081c5092637f2274c5750f1e1e4c42090e50af2024ca74846308fa168c0998e1a89a7341465b94fb0f1e4394264c095273e33c2013c48303ee534c2ee932d0b8e13540138d0d1a0e132465b40278906009c26880058b8e38341418317087e05dc00244d18aea442440484cf8f2e53ea264c3cd29f5009e0138cd688f311e44aa94e8898f409c205435388720d4c32e41c38aee15cc0e181790a4648e400144bd904e156a259cd69054636b20ffc73f120507de08384b3015618fc9c187090aea07dc0ff87010ae64ecc91f8cad22ce279a259d1290182128e47282da8907120c6be82a31b85120e24182df1c6d0916384857503ee07fc3808573190e279c1228cac8933173c9c544778af215dc02784310819117623b845c89070abc6e1447f88a212e209bc08300fe04dc48d4259820e0cfa116c22d296104864ca81ad0241056639c8883037101a634783c10c0e08bc2b9872d0c9a202c6fd91f71a8243a4014884f10aa01a43d988670ff6056435b92250cfe19f4049852d0c5209643a592fb0dad0196133806487db06e436e83ec88df1d5c623446196a249fc5c04445888a221222dc27305023ed2222c27305023b5a075d35d01d502869ae80a0886f4d744a343cfa6ba0f3a19dd35d06750cae9ae832a83674d740d940a3a6ba028a14ed35d0539017e9ae805e88534d7427c4427a6ba109a212d35d0cf10d369ae834c84774d7411d439ba6ba0e6a1c4d35d071110769ae853888334d745d241d9a6ba0762081d35d020510469ae8dd6823b4d7408e4409a6ba18d2203d35d13b90fd69ae8e7487db4d7477243e3a6ba3c5a1e4d35d13010f169ae8c6687574d74212435da6ba29ea076d35d01d902369ae808c80674d740194351a6ba179a194d35d0b090c6e9ae857c86174d7429742f9a6ba12f217bd35d09650bc69ae90e085df4d7422d42eda6ba1022171d35d080d))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc036851b06e2526c95d8ffb0e1607f40fc8172822709e416a41059a4633ca080ca0113e60d8c4f740eb85860a6206ad0d125c502f600f82d480570c7c01582d28143007c2004095870e09a418f40858d2e086203ac18b03120242027d01314c600ee287851b18950006000835680730004874403580024c8a015c389071d00a61a68f60804f08f497c400784260f1c954803b2545001600f83c6800300a4002800719d6009c68c8001090600d468384d51a1a344403a8d0507d234040e1802b1a2a436465b4035805200140038ceb0906009c68c857522121ffc42c8f5d19f1001e01480050002120c01c8d070cd6130c68687ff10b2067499b8d14800b0004013800509aa02140038e251c3601d46fe80352a0e336a01ac00107d237a40278d3b090615e49ca84cf0fc9001e000800509aa021402780270906070c00380351a7e351c697807507d234ca01ac483006a133c40c40078906000400284d5010a070c356804f012a001c69740958002001426a802707d2025466f8cd300ea339a04ac001008a0352003c027090615d42b98ccf1bda37d408080751bc20c5c003855f037e12f442f4085809e00048f780271c62350c70f8e2900ea38141f48df10056541c671402b8aee15cc0bb843529d60212002c04f000247bc2418575012a00146a18e1f1c2600ac0bb8317027d00160278483000a34ec2688e0c800b013c2418035101e1ffc26180051a6d025602784df000247bc24180951c26383466b81c3089e4cb46f280a10b4e03ac99740958002120c26187ff10b202542278936812b120c335804f000247bc6718cdb19760c5c099404f800247bc013804f1c620abc6df408d817a062c0c882f8809f00048f7828d009e0234241866b0aea15dc04a8105268a37a2082c4bb087e07da04ac001004e120c1f484db0986200440880351bfa386c03a8e24806b15dc2b98034811b120c335802719c6336c67386ad09861ffc42c8ff6810b15e42bb94e4809f009c01c8e17055e36d201cc4d9000300e40898001004e120c042802f020a04f402780952a02382423a808c809f00040428039005e0414089813d0086009c716804f29fa3802046c4830ba60232042c027010904f600084e48073044c0008029004e00e467e8ddd1baa332c03a82cd1b9501d623d88208077015402983a2807305e4089801d0002009c03a8e2d19be00e469f803b009e380404e87bf03aa076c09e82d88073009c0008e2d022600e402782cd1c0101d60bc8027090601d401c809519ce00f40d98e3108a2389413782448367120c01c8095004e0d4c712407582f201d401d8027090602547124075804e120c0d98d4719ce00ec1a98e3108a20e6403a826f1ac636a46fa8273061a549c4a184751c1106ce241803b012905e6000803b0209044e0898107005205e2089c0010052044c0d940958ba60252089c02f022506ce0838cfc8227041c082c4830ba600a40138d191a220256240808d853e155a000c02700020216a818ddc800300042418085012a336c017808d1a76044c08291e70d5638343e7853721c6454423b849d1bd104162158431087a37a41958e1e811b336c01780271c4a06cc2158431087a37a470f85ef009e37f43fe849d020a02320d9c48323ce53d204ac0850002120c0d9830f012a010c0f084d72436334c6fc802f055102561878483062a071c66980951a650c5601780391975071e08284830aee15cc1a9834323ce19743ea88150a3e1ac418a8095038e34dc692840926610c5618a8cba868710ac21d842d19c6333c24e85ef011b092404641b389060214000830f0366334c3fe8cbb00720d4c6718315085610b4667832b893a22b412484b10b2a00ca18ac48300720d4c67185770ae61aac8f387d519ae2054998851f0d62102466241b3890600bc70a843b012a1f3c8f390e308ee06cc18a8d3326f634da18ac7fd2a250c3e2418027061e00bc21d8095009e479ca82430f804e0c5467341b39bc21ff46974085800200f40808085085606cc1e380a1022610e4216830f1c0a106c6f0430f82020f1c013830f1a8e0c5601d804e861f00f40138039009e38c4122c41b1be9044e0138e251a7637f401c804e814304040d98007065611ac25084b0810b009c0508e250002040400e803d0906021469d803923ce013c70681131bf90286000810115f609140138d47014234cc22e87e71be502860008101003a00f400380a109c1091624180010202007401e80270aee15cc09480390d56479c1a987d5102a14840b881b308a238c4709804f1c0a044e0508006800300a40138d1919fa00046758039009e341427081df054e33c204ac5770ae638540bb843b1905013e22e87e707f5000601494f90052009c68c8483097600042618113100a0c343ea8cf51a1a385403a8cb6806b1ab421f851e80530ac40138e25004e00d46ee8483005237d40278ce7038638c42ed8094838715dc2b984330385013e01380351bba00a46fa84830af215dc2b98435009e10343f088150a3e148435681771c624cdc6a34029804e00d46ee83e91c1200a41208ce6812b009c01a932d1bb900a60498027006a377404a84830af215d4014845f0fda201441284c31c2e13641878d468053009c122843f1c62176c01484830aea11f43ed8e2d1a8e13540bb8317027e385a122c093004e) (ReplayFast.packedGroup 6 0x43618883130421040e32284b70c621be206cc441119e01045e180d9019e252c3179489003e008406fcedd0721036606788a7020e0b7c6a780cf114e008400f894b0c5e16f49ad82df08825224467844d011201041d48b85063e0b4c41483ff015250b406c838f0602108c133935f150e4b1c2a483031d5e0702067c16701210226012804100ba018c16f86ed027e1a6404486cb08fe0242044c6450c6244bc3758761096e00740cd88a7129e136c26a82f3041e0ffc0934041895e0e72018c10304e1000e06f80370006113c0848b0321b2059c06785d5062e00c40448793108201040bd855e8083113c0b390d902122c0c01b85d5062e00c4044910300820432044c317006e0abc6c4846e80830c5c08490d90082022477e90ad054e3f0a044c79310821ab42af4031889e059c77f90330ef2440c3ab8791021a211496b83bf203a14a419d84b88007037c2278147019e13540848b0321b2059c1588317006240cc3bc903120561d5c07281c50f2a10cc3b8901d000605c40444155889e47f20a3c2b1089e042458190d902ce037c8129033019e171c9968779121a0f3408640cfa02205147478167206a033c1598f00819f0514747810902ce010406740f3820e21ba06fc0f301be3da2079c2af1ec5037e16f81bd1e9e0a9476040cfa15a1ae2063c05d2ac902e63ae835481270d24ad4846d05b502060048013068a22c2034c2352522007405c829703d5012e0d2828b120d00060008af1009601a428a850d13ee21dc57a406980961a9c5518e0b15ee01a40008af10d1a2f7c43687cb01022b5c04989bb0f160822049caf700d2012c0008af10d1a1a9c5518e0b17be21b43e5808100422b5a040c06906820fac14c89ba80d302040348ac28103012c1ad8aa280d301a456b804b010227dc5518367156e051c099408183e2012a034c935009500060348ad7009605844fb836f0e6208a41eb800115c614744598af680d3012c109800115c6012c0db89f704322bda000c04b00022bd40348ad7018e1cac4fb406980022bd407989bb00961a9c46a8af7012627dc0b18081047a2a8c80f91430332382c561834906fe439c55b8ab100d22bbc20980e70df2568c17880df09b21504229953108e1024e57b800115ea03cc4dd804b0d4e2a8c705813c800348cc56b80f3018e3634025873113ee0dbc1eb87c710961f243fd89bb09522bbc06784e711aa2bdc139864d25ba48f49ee8d75045a18943008603080a4c5c0498e0f0fbe1f7456187eb10721b4c00040f380962bdc00f89f70d4e03cc2578af524ea20bc4338aa304a20f92079c01f13ee012c42a883324ea12bc57a404b91a62be4137858315ee1ccc1478155050e27dc15f850f0a322bc45718aa301e6215442b88330f964584113804b15ad03ce0798af904de055414389f70a1e2bc434b8af70e660562079c0f304de055414389f70a322b8c57b864d127903ce551826f15ee26ec57c8155050e27dc2878af10d2e160c15f873300da03cc577864d22361d9c42a81598cca17fc6ac40f3850e27dc1378af715f205542878af10d2e146457188d3291a2b0c0798ab10cb205620aac2451376055414cc01f13ed0556147834904de055493f8ad682ab2bdc137828f15f20dec561815506921ccc9778129051e2be41c088a5156d012e3a088d90d2e15346ac879900961bba122c28f069209bc57b873315f20b841228ad6851f0a3c14389f704de2be42878b3315e10a3e14c8af90b362be43a0828713ee09bc4dd828f0a1e240c578428f84de2bdc14389f7051e2b0c0aa873315460d644a24299850e27dc1378ad724fe0dac551428faade2be2143c28f15f109be57a8af724662a8c13782da84e726ec57b873510ca2bba137d23315ae1cd443b89f7044e1f1c42584af15c635ac2568aee84d31434971425195f20dc470587070c9a2f7c577851b09522bd2122c349070a0dec4fb8ac3154601b49a64219a4662bd415f82bc842707c4104c1b713ed07c61b88aa2836f2a8c710824d156d031e0b08ad6810301fc04084490411020657b81f115f22a8c0339581158602041ad8ab1039a095c3ce8286810308f40408af703e22be4551801f1376019c1ad80c7036e235c57a41f1847a058c1c292c11b6e1862063c3c115ee2a8c00f89bb11aa019c215816309ce12a41d785f315de2be4705868b0c9a1cb48fb8dfb007207c442788550f3e1ecc3fd82870ff235d4912875104b6094433786290f11020600f89bb00fe020c00e80c7019e0bc457781b5082602020dbcaf9047a2a8c00f89bb00fe020c033801d0a9a35b457a822f15ee382c8fb8aef082652341048ac321ce2ac407386f904f60bc40da939682c3007c4684133847a058465f40e58d5a00dc18b890d25061e4c2d088410265030e35380e90186017430f40c381d2030c03182d505b6448c072809122ca112472340e580c6448c0cd83d908821be493c84b68187181c074808f018601b475a851d067e06dc72640c381d222dc047833f114e030c038824d1459030e30380e48023030c0089480818717aca3880c3063907e65178643147107de46093ae838f137417b8a5483871c6434b8426836726e479384351c99067672782af1c85062662b85110a16145c642408d808602342f841798dc24f2a0b9c6df074a0b140dc413f8636307c6ac413d845e)) (q (ReplayFast.packedGroup 6 0x2abc91a87c90ece21dc50d80c3138e30a448540c380962eb45c040ad809615a45c0404b80962abc056855516d102b60618b8300962abc07a89c7245202b43fb83bb181e2d440a08e211436031c61440f59706012c55780f5106e23d207ac7cb1c6600845a840c3968a2e0c0258aaf05ce2da2042c1a71e39019636e856311d9012e02582db003e012c5a88583010a024c1698963071e118443c80db18ea4d7c2a6806902da0192025c02116d22e0c3218237138e500c11780b100962df49009161181e550c382864b0c9220ac416883110361fc43b2848d09163ccc21e917b0b9200bc22c81fb0196210c1f38532810b56a423689c7010a2df45a887370122019c06190d316d1030e2a78b68810b56a42c18443003e024c50d8461245a4d52025c0e90aaa153c55784a316f900d604294db1645003607a803514b229dc02593b3000238cc3e487850772088c2b480c314ca1cd493c853f1352030405688f303f607240948277001a003c8d48d591e7a181453c40f5806a296453b804b2766000471987c7109615a40618a650e6a14fc4d49245087e43b4330404b818600d452c8a75009600041dc87f7287a15441328ce914e6037634b88da809700d41188a750186299452c8a7701260af4a678a7919d21ce448180f5111a012a061c0c3095e00d452c80c3276600041dc89a9015a12a40cc40c382c229dc01a8a590e6a29d411880c31352074c00083b91c6623cc0569229287a1f240fd82dd0a9a4b1c3c28a730392132c48c40c394ea058453b803514b21cd40d98001077238cc3e4883301864b1c255817f2ab618fc4808a72818706cc0008a75006a29641dc943c806b283c53b80350c0e182453c816114c900d611283d9006a29e42df80dc806b037453b872d044a1cf41b98a410d1e030c1688a1f0c9e073412b884d0cbe0a9c31f803501c71b4437840c394ee26a4061824701c629d2123c9a9044a0dcc52083c3048e2992112d1651f0e089453c8161097108967c389a90e7a56a40008a75044a29dc399860701861d3437886f714e61b442a6955b0e063504938845514de287c13586f8848f29dc0b08a791352030c303873d03a600048fd872d06921d3437886f714e61b442a6856914ea4f6c3818d41224e193c22a8a6f14e22dac50f41d382c2070e02e94a2836706cc52c83b101b906ce9d9816114f212ac53a8a7714de21ec507416182c2070c0d98a4c82c3074c0b0891501b9058652c81d3095e00041dc81610c7e12ac0bf41d3808226a40d98a4d0dbe29d453b88af04be20a431f800d03361534aa185ff0d95070e36f92b705be261a0d9c8af036615bc46e41b3808229d400088af110605841d9882914ee1534012922913510586457825e81bb28bc1268a0e819f1cf4ab28b310de1012e5178a59076a29dc39a890507a21f1c42587c10f760b4c16d8a0f0212012c53a88790a9a0244278838701be1b7c36e8a4d14e615449298001051201a4133831e809729dc25784ad14ca35ac537401580961d8a006c00f019e1b2c06e80cf0e7e17740208403001a00243ed9103001e059c1238021002a0e141c08d6d02c21b140e184d515ca262c19981d303662c54592424781ba033c2d682da819f037400780cf0ad214fc43b8d6d08520e4206ec0d90bba440c00784b9003e0b7c06e8247298609946ef8fd9054a3cf2123c4b9003e003c38882471ab20992123c2df0bba440c6a740dd896212e406e883e8387070c362417f94ee29bc52c817f14e906760ce82b1055a3a72019c49d09620924a5285950b2600cc1d54099812e026421b4245a5ee3b8451c8363152908ce500836115c108b67a282a51fb908a631b863b0439089e19a876c8433062c0c8876c8097452c3dd804a8427084416f868284230ce4108401180222ff2108cedb05463bca104d48505460ab47754207864626443658504832f007c0cb41f39e460456157811483e3017436581b7a322081c2ec81f3036e07c20f9c1972322081c2ec82d50cb2448c58341f18c1e0b520dbc02105aa1cf40f885a90c5e06dc1c490c92466040a0f8c6450bba06dc0cd84b4836f459425b417b858209b2043c6610ed2242a008c011036e1b2c2b781f1010e2144060817b1de62bb41dc81971869021e0f8856f00221b2c0a281b7003e3e1c2b485630496099452b824707aa0ee404341f180221b2c012805c838b231c000401180220094008805d0dda1bac17685d9003a516c6e984730c6602448cb810905b60b542ce919080231bb437582ed0bb206dc2a686170ad212e4008801f1f0e0c2c34b8145224a1a6c00c856f10f2070c15586a90ae23bca0dbc569085612e40a28f87003e06dc215826514ae15bc12383b901664e0c77941b78d96003c2b785690dda10ac0a289030972007c7c38109067a1a241dc89988023004425c40f980ae03e20a2c1451d1206dc88f9131194106de16f81bd224106964b780908333296453b89a92a9a29ba0b1cd6d1e6905864ed81f3056e283a0acc23302864be20a3c163236504fe39c874c801f176c226800f264a0242042d4d929b9003e22685db0806003c004813f0bde37ac98680850c2d04fe09f844d0bb6100c00581590c3e1ce410e81470e9a1b6c2384159827e11340088fe90971051e00c85ad24f23a6425a413f889a3aa2093c0ff06a100a617d802912e5) (q (ReplayFast.packedGroup 6 0xc7c42e8e4880b7009416f802105a6022400f809528e20c7c1c383371ab20e42026c6df0ce1006611a82df004a0084044831f05a6036c9ad93b324921db40d681b12a6e12c400c805b02be013419b830b00d10226a148025004245a2040c1351bbd01ae36581b705b5019604b91a2802b02e40548065002a150c25c406581720054062808901d500560328a190142019450c806b00f22ab405c80fb165e0eec05489c516fe08bc5b38015015e020203cc143011501ae05c80c480cb02e405484b9017202a40258b7f00ca2cbc15c8b3d138a146c9d7882b0fea2d9c0358b7517da383ca468b7b080a2dbc22b849680d701946f780a901722dfc0b880fb1266070ca8e40658152271405c804b05f601941a480c5085603740358b67002a02e40548b7f0a3627141179353022e0bf4857908d1a0601e426a8b751f563ec208bc0a9138a02e45bf851b275e20bc3d985d50922094c0fa879316ea21041128959267e2cf206ec349015227145bf851b275e20bc3bb822f259647cc59e822516e9031605484b880cb02e45bf804b0a36051405489c501722dfc025851b275e20b43bf8b67002a05c411780931c4e2ab403280af16f607dc0d38175039502e691982db015302a40108b4e81532eb45bf80a90172495ca1e40b9a766024c5bf927f0153078c28d804b08da02a41a484af16fe2d9c00a8878815316b45ad81e316fe14641a4927f16fd01de0c4916f04c9018e012819a806318ec451402b902e357c298402588da008416f80770172009406280a90642053c083802b092a12bc2c4801d06920594255820d131a0d1c06c91cb036a00c45c2402b804a01dc16f8063018a16242b0801f0dda00aa062c01f02920e42031c01d26b6018c062403183822a0c10481350c0e00046448551191900969ad80b905be126c0618561004a1b7c36e810b00620c7a012c025105102e601082d301b608d416f801f020e009403492a1285a125406e80b8819b007c5308adf02562f02045c56f022d02062c7925d1e390106142827d065900562a68015010256a439e8237092a01040458097250a07a40d68411019a04d43868868819b1cf437986f70db6252a045c015010208dc2a681e703561f64ad480410e7a13c4014808b0199040e8fe809081bb0b4c0b48267063e0a746458d5c8103005416982db046a007c2a6806909e24a4404080b904ce0c7c16f86f681730e1c446838e81030b6c083854d05b600540348495010208d405c942d23021ef4066c015276655f459640b985b6041c579408f86d2012a020c2370362010411c406f824e0242020c09703cd005605c8041002a01bc2a689a7011e0b6a05cc54d00de0fbc4d3408f80ca007c50b821f16fe2d3491892350166190c47587c50f921f0c5b6880d0f661e143f987a1056a0a2406681a3037607245a1812902560a2c5968b170ac209ec12a80b90096023c9d084e308aa0fc424440b98dba1ce406e847316e602e43488b3a819b2dfc91a87c5101a007c50b86dd21fe023c414804a811f12ec26584f316e501be2a6853f0a9a35b416d4041802a2aac0208bad2466012c0378aa1136a21dc4f58185153d01be43b89eb246612bc2548aad153e26d40b58aa480830054555806f00822a82037c01515561534a5a820524662a7c2d689b510ee27ac461842b00de023c0668aa703fe542434b94b727da0d245e6800f065203149c38aad02620c9a066c51301821e6c72540158a9a155455480150dee18fc4f5822b0dba2ab406681030a324cf441488311096051a081c6dd1542040c55384cb0a8e4e84255898c82072a84556863f0456143c25586ae819b2ab4399863f13d608ac2c189b5019a2a843cd824303022a9454b865901ce062c553850f02ae1d1c2c88707105a20c427a87f10eca212c20280ef0cc2129c03593950206115487185c526c212220c5c4cb1f56104c9768278819b160c1db4015955215542a6801f136a08bc1cb804b032218fc55680cd1542005499e88311096062a066c583072e012c00f89b5019a132c3cd8aeb03ee019c06c82928323153437b418b9542051e4a68661155903369d088cf09b9005643b801f0a9a1a9c28b8b77138602dc4d38aab09964f0c0a38a4f015e47349768fab0e42083c5a1854507660b3c58b80cd002a49ca05bc54d016d058e1ed8962829b007c0c8818b06e902de0a1801f03d6566408b891f17ca545a04bc10729fe025c0ed82f9029a43f405b809b03c2482411884b6829b02dc0ed82f9013607841168097241212dc9c287cd082a4924118409782c602dc0ed809b012e004c0a18043096e05341c6839f046309ec1364163845a07840b1422d83c208b405b8143029a0e841c8422d816e482425c4225896e523425c4223845a0a9c1588ee883a74b5c4f1814482e71cf40b9413d8c0e04f20cac0ff032903ae00e825e814b101c052409f813e03aa0e6c109297d0586107816081eb083c07a40b5808602d20e2c0212559028e10180a283670b8c473419988b61de20bfc407054104c6055813082c3080c11d40f584060e6a063c3cf0641030e00f838e815b02cc0e2404b80962e049198b6900962e049d98aaf28d62d440258b81276602b45c180c3138e28f4aa684a916e102b6063804b17024ecc557873b16a20eb45a286df015a1bca063cb6916a22e0c0258b812766) (ReplayFast.packedGroup 6 0x2efa00bc01f0042005c0198a2b049a282a00bc1070042005c019804d156a2f04115804f004a2eb4084803b176e190c46485550166193405d8f211c9e2ee4142817d087a12ac10b403b8042005c019804d156a08ac5db802100662f040278025175a042432188c90aaa02cc3268f211c9e2ee401d843b00ed01360108033002e2f04115804f004a024c083856f176e13fc0268871177a4e5c22a854f111e4a5451d8324809b00840278033027e034201dc02100662f045d68643017625945dc8edf095618245da4017811a013c0c880170456017c061803b0d321ce476286c90bfe526c3238a890dbe02e200bc22b00be4584418884b0e66030c01d8739004200cc5d685191d8a17fc05d86650c8e193c54480170dba013445a81dc80bf030c1158021175a017c626808d26662b7c03983df0aa2069c37d877d0efe206c41685330b1612ec8858564811b15bc027803b01fa08d402f80c3004a023401284dc811b357439c80ed02da075c272405f809e04fc01dc0c3004200cc00f803b048a315428d9275105e20b43bb880d0efe017c626808d26662b7c8ed80b3187d023601082351c3a06c407e84bb0eda13cc0b68c4880bf008401d8c55175a4f2400f8033048a030c012807300be312449981f5025212ec100405f975a008462a93c900e603f411a801f00660914027816d07a630fc1c8805e80e70084019933315be0334292403b818608ac0108bad003e01cc989851b007612ac5f68c450caa313c3268643052101ce11580210066007c99e882d0efe0284046807304564cf441787770e66008415e8ffb030604a40d48ae0811b08ac99e882d0efe00840198bad003e028404c84ab011a310461b814b18dd02360108033003e023204cc0210066007c616808d87220232039c22b267a20b43bf80210066007c03980990143024c49d81d10141026615e804a811b4cf4418884b009e009408480e90c86255c74690190cc212fc0838099011a098c10840c3804200cc08482d6817f0084019815080ef12ac3c3405f804a041c04c917f0421013e08480be806700cc2368019009e017c30f89870dbe1b0c3a68021020e1bdc2a6834900c22eb4084801f033a29ac00688a100e60772019c46d0032013c02f861f130e1b7c2ff8061003e2eb40109411004a041c01986f70a9a05744cb80bb159d017e00f8bad08da013c083803300324e2401281091ab2017c40b80c518e9017e2368019009e4e246ac81530dee041c26b8bad00be01dc34e405f9bbe013e083803308da006437b854d004a06849c48349003a01845d68109003e10ac12f80c306e65044027805f14d6344c40e934104fd017e17d8025021203a424f945d1a262074284404f804a2eb400f85ff088e383c02f877b150e013c32188f880bf007c4b54033820e11b400c86f7018e00cc02f801f175a11b400c80c32826205a02fc46d00321bdc063803304da042c5d684b127121ce44c38d5906ee05fc36f805f04f1031e23680190dee4e2400e85610956097c87c824907da030c39e856101fa042c113831e8177190c3db40618212024400c94a2804b0184012800f185e04240488061004a008406880bb02a50186030846d001e392400c898680c311b40108019175a007c06380d102a613648858060818f11b4061c021018503163e8825d03dd02fe00c80908177136c37b40af81360d2c169875b07b606e2051c32f07b20f6c493408d9da23e742428f94806b2ce425c4009815e008401a86c107020dec046800f0e82007427081ed01460024114829b058a0f8a004c0bf001e023401a84e509c20dec00c8e23003a0f6416a805f04f6031406380090eda0b2c20e856b26ea344a004c01d09c2031c13d84e5023e26cc0b780090ad602ec68940c7899a52dc1af88fa818b111c01a40bf86f60e04046800f006a13840f680a30c26083c09182d5017e03142dc889f122e14ea062c00f011a0dec1c08035003213840f680a30e8202fc16a86c1003a0f8c32c84b71f820db205fc2291695028e01a86c10e820074198838b0dc6083405182c5043902e600c8531045200aa01ac37b011a003c1ca8019001e008471191fd07020dec04686a7006a13840f687e3033a08a46af8393017e031406380b9055e056a063c2af1d3d03161578e78817f396475f8e8101730c14877855e811b0234057ce230349023605783810172025c07b808c81730064a518e230702242400c80cf1a2502be05780190ded02be8b2859b015e185425c40af8e820f74101859b22ca003c00e89031272516c36480d309ba071c176869302f2119425b40a9858a1062050cadb02020da4119400b8026002c9e74099820e3bda04ac0e7160d022e10a815a81131934396866481030dcc063406982860482031d25f284a0264954405b812e053454240198032229c02d8ea900d2018c9198eec80d321dc031c0190972016e06c806280330064034805b0dd602fa034c01905be0084044831f05a6007c04a85f907e9016e16f802101120c7c924801905be00940108089063e0b4c06d810b0eda12c46b3830b066e1d2200cc2df004a0084044831f003e01a430f8019020e17ec4c285870102082200cc0250042007c034838f0c3e016c17d801912c603a40458bad06925044a098dc9132e2b3c56482bd15a5022e16f91ea80d320a404482df0042)))) (q (q (ReplayFast.packedGroup 6 0x145c302822f02260d242758020809b01342a680ed0ded013602a800300a24724418884b009a254c592405180ca01360018027008605040288099009a02ac05680590a3601a4046404d8006009c021814100a2026402684bb00c2146c068808d2b46104c02740618006009c021814100b35114303807c80a3145c07d404d8006009c028804d00a60424030405380d62322028c0ed02124e0c2b18f44804f1ccc8e495af2a8602c4869882b105a1c14326864b0c9223bc40d87f103f60324065802d0916123421e85c9007214cc23180270fdd00e6470928f08c5009e3cb852a800700845968003069213ac0218023146d000e5f58b2d000603b4010826d07b6016451b838506f205045d4872d0c0e0f04347802717b619340718038804f2fac0018a37070a050430383d907b6014404980ed01ce19645e9834d0162190c01381f31a2604bc04a4027800628dc1c2814117d60de45d4809312a6213c42a876701de1ecc029805b004e2f8413a869080b3008400183d907b609b45f58093165a014c02880ed00da01643f18bdb02f60b14161834d17a604bc32180950f71014e0298a3700062cb40288beb012601645ed804302820e343c5948d17c101660498beb07e60156021814080a7000c4b18b2d00a2019c5f5809301da0e1413681410c0e014c5ed808923ee21541108767157a03bc055806880a701fc041818d01ce10dc06d80f308a207ca028c00300e22f245f58b2d0c1203b40108051000e0154010805117922fac5968609000e024c07681c523fa063408a814101562f9402c8063073203bc029857b0ece037442a808917b501c65e480710125000e0488003002d01c60388b2c80a3002430f400b8122000e005800301c217b2001c003055e1144003403385621112001c00300660abc1f880e1001632aa019c003055e11240198f9300a24022019c03300160842074c2ff069d033613a8508803f082c00f40bd878a020202bc0e9059d01561578eba803b007c141800680170244252809100060fc401e81cd05ca013c00b800b003a03dc3e6400b807a002c06080eb0d9e033402a800503b21392019c05705824e6405e800a8007000c04880330f06547c35f40038236024486c844f0d9603e40a2800309b60a3412091fd09b2045cad1818927a6111424381ae823702440b390d901f21b2c0e981990095040e0cb8102822f08fc08b8075033d045e010819322c9044e9ec933d0e0e119a087d389227901ae3828db8808701ac4c380431c9101ae00c806a80a310bc02840958cb20252085c14302990426a5193b301d9041e212832f059d035606a8f32820348cc07640ff81da03f6919802081f71814a2240f781b209b2076c01701c30064070802081d700f49e740e987120d72000c001238903960008922806b000401a40638002018a035c00100d502b600080ac81c300040f840df8002308206ec0010225007600e813681b7007415d40d980020d92069c001074d034600089cc819b007407040c780021e6a062c00106e9030e000891e8183000468b40bf803a31a205cc01d11f902be00e8468814300044d8409980022722049c00113a1023600089a480fb00044de40778002274a039c0011385019600089ca80c300044db405f800226ba02ec0011341013e00084b6809b00044e7403f800226b201dcd5f0c6e1eaa01bc55303e500ce0de8212803f007c0ce82df0f69007e12c842b0002030474b801f03c2056c74f803b000e00cc072401f8dee007c000805d04b1007e01d80330dce0064000801f02b601943f1401f8dce006474e86a70076001c0008037003e1f8c73089830bca3a4474b926917de190c306403b80be0184026844d1d2210ac74b8e9f261e1f3c87180191d3a013c2eb83e1088e3a4c0008d1b049a026c00f80651cc2056c3a8895b0076139c74a8e79024a00fa030c04d089a3a4474f80191d3a013c215800112ee056c0328d1a809f013c02fc44b1d09013e00c819c809b187c021c009004100fe2158e9712b6103c74a848f0cf600042ae84b680771eb408782e90cda096c66040339b4251e400c8e9d003f00640ce801f1a350096036824f24e9008600082da802f000425c4007802e02ac003900d00323c8a00bcf0f000e403400c906b0002005c8208045215a349a00bc0210136000485680c12262010c0df8e9b02b6005c8304021800e403400c8d2720d5001e0038349040d001e22580250042001c0f94021800203040104025869204ea003c03f01fe001c03e83c7279d008616f8208803f0b041de80ae802f175c096837c80230f6c1bf8379082d001600281db03aa049a000c0bf0236005c027804d009e064408d8017003e00440068bad191a0fac3e087bb00662f4c39c804f00024e440838c270ade4a5c36e8c8705ea0a2411140018236005c00f8011001a2eb464683eb0f921e140198bd3076a013c000812b1e7604fc643401180be00840278033004a2eb4030803b09ca13842b1870f0022034439c80fd0216061c0144011809e00940838ef703be004201dcbad0066008400b805f00c200ec0278025003e2a1448486f702ba158c29e93970d72007c019806100422eb4a08805f002e013c24d80d101be1ce4762813f0c8e17fc38786c7049a005202fc017009e01360c8887880770ed42ef4017975a008400b80331e22) (ReplayFast.packedGroup 5 0x4c17781e4804b0094014802d032a344a000c0ed2aca1cf400a93890dee0244026802b00760004689403b8e7a1bc40c39565013e00c401f8219001900ae076873d0de21b6cab2802b0dee061c9c4804302e201b40bb803b1a26027c01f84d726be4fa4027403b805e00ec045404d833a00ec3f140418a621f8c0bb808a807f559401440398206008201ac0fd007e03b4689950f007200d4027403f804209b4017801705920b1c014c02507b60f6401480bd000500e613682c70592008407f82631a260274a839383018600bc048823713160f6c02b80a50a7a079a011c0030046023a01ac6f904d900be3b5805b005e02d4542823700dd00be0a1823d00ea0312016c2c304d9009e3a4804e804b25cc1918002802f03f407686df00021bd2006c00d002e03f454880250aaa04244ff40258212005c01280fd152203b405889ff27061fdc530802700863c3454a85630e5e02145464027876655945294017802e009c321872d004a04240589383002e03f407689fd009e461c511865901ce285c3038f47010e00d413a8d1304c61422013c04301fa2a4a00bc1090c8600bc01293830162009400b855524520eec01340178b06005c02780ed13f600e42a686dd252e280401f84bb21fe083401693a11e4212741fe83ff015e2f7479f402d8b0600940278017007203b41f88869093a3ca4016883104d2140c4fc402d8e661d9442580ef0cc2254c0168603098100fe500858301da009479c84cb13f22f74134868d01aa20bc0fe91e4807300940c089ed0856123c1178733239202ec86995af11de20bc41687070c9619240fe80c9019600b440687f1091a122c2e4845500721be4202841309ee27e2017c583004a02c400b842b045e1ccc2a78d57105620b4418881b0fe21d9442586430176434c6fb80f1091a172401787050c9619240fd80c90196238a012c0a102120174012803f034e010400680fd00be034c3999161105a1dfc3f880b30c86014c05d9091039e12342e4811107760c2400b4041804a00fc084805d0aa203f402f402581fa158c02f80ed02120174050800d270602cc32185551e89005607e8016800703f40108055009a01dc5ea80b1002a000c11780ed0d4e1cbc0128a3900822afc2aa858f105a1dfc9a395651761010639786a700ee08bc0a18051105e20c43d988670eca03bc078806703fa1bfc5d581590d1e0d6c02081390d790146397822f016e163a012c015045e37bc012404d809a190c0328051008605040268643000607e409e8b2480a301640288043009a190c0768bc5009e0394087897080b30134321805100f22f12028c04d0c86019400180430282)) (q (ReplayFast.packedGroup 4 0x4a012c37f0041008e136800501fe0054010809107b20f6c00e800106fe0de40d982c50cae1964689805b0529007607f8035000a325a006c0050039002e0028047020a010413087e2800f0244002c00b000a00040c9801501c2008c001810d1ec241bc4b1815b026609b418b82a7000e3f4a005c0150046000c0058307001a063c8c893aa8047008c006837f12c5008e01c800d1c424eaa006c001000b001401040078586058421b4005849a00d4003800306fe040400280a700660662003c155000e4f148fe80e1000a029c01b4007800e47f407080c1000a0c8c190896302c622ec1ec8d1304da02a407a82c3079213f43b64007849a000a002c005002a01ec0054005804200148fe8349032d0016053828106920384002875903320abc0034005804200f42528005196611ac099826d2a0e009a000c02100860094000800d004605141c680fd00524e0c063804f01da0f64136938901b2039c0838f0b02e6107a000c0fd0052010c0259493001a146c0008072805356a40128043071a03f4076802926be00d4880856f2a8d00a6076826d046e000c29888170586109404b8dcc804b00841d8800d01fa00949c180430096146c06b402580e600045554013809202fa000c02101da06fc39e95650002061c3788025005e344c067809f0062) (q (ReplayFast.packedGroup 3 0x4e0128002802300247b0400f800a03340ce400d8016007c13a82ea8017002418980e88013001404880110016016c01083d9000a004400480450016000c007810d001a00041bc916d249a02e408e809b0705004600280910042002c0018009001e005400b8011000a004a00bc3db065e028c16483ca8023136c6b68119000203dc00840158032002c001810d20de0ac43944013940e0032005c009001e0084003837f003a0002004c0050046002c001824d000200840488009047a0de410d892c8017008c1368005000e006418c8035002a008421580df06e60f641ed800b04360b0c16280f5015202043b6801b002e) (ReplayFast.packedGroup 1 0x7f8007000200840048005006a00340048003064200bc00740018002004c00880010216050c004800b018e3bba008c0010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31708 : (runProg 6 (evenMask 217) (s31708,get4 s31708 0) p31708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120 h122 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,(R Z7629 u122 122),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4919,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1758 106),(R Z5621 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2652,Z6615,Z2652,Z2652⟩⟩,⟨⟨Z178,Z3915,Z7746,Z178⟩,⟨(R u18 Z985 18),Z5034,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1941,(R Z5803 u102 102),Z1941,Z1941⟩,⟨(R (R Z2986 u42 42) u62 62),Z6816,(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u104 Z392 104),Z4314,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u18 Z1296 18),Z5178,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2236 u108 108),Z6067,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3235 63),(R Z6981 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z588,Z4628,Z588,Z588⟩,⟨Z1433,(R Z5308 u84 84),Z1433,Z1433⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6404,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3454,(R (R Z7166 u108 108) u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,Z7665,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4958,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,Z5661,Z1812,Z1812⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6680 u108 108),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4066,(R Z7808 u108 108),(R u65 Z233 65)⟩,⟨Z1075,(R Z5063 u84 84),Z1075,Z1075⟩,⟨(R u104 Z2007 104),Z5853,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3062 127),Z6840,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4378,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5224 u84 84),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R Z2264 u42 42),Z6111,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3257 127),Z6999,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4733,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1493,(R Z5506 u120 120),Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6472,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3528,(R Z7344 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R Z7694 u94 94),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),(R Z4982 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1845 104),(R Z5723 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u22 Z2757 22),Z6719,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4116,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 Z1156 88),Z5113,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,Z5972,Z2102,Z2102⟩,⟨Z3106,Z6889,Z3106,Z3106⟩⟩,⟨⟨Z496,Z4464,Z496,Z496⟩,⟨Z1389,(R (R Z5249 u84 84) u102 102),Z1389,Z1389⟩,⟨Z2339,Z6156,Z2339,Z2339⟩,⟨(R u127 Z3297 127),(R (R Z7030 u108 108) u122 122),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z686,(R Z4778 u84 84),Z686,Z686⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5539 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),(R Z6524 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3614,(R Z7429 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R (R Z7724 u94 94) u108 108),(R u65 Z129 65)⟩,⟨(R Z939 u17 17),(R Z5009 u120 120),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1896,Z5762,Z1896,Z1896⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6768 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z4182,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1238,Z5146,Z1238,Z1238⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6016,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 Z3162 127),Z6937,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4542 u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1406,(R (R Z5279 u84 84) u102 102),Z1406,Z1406⟩,⟨Z2378,Z6284,Z2378,Z2378⟩,⟨Z3375,(R Z7106 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z715,Z4889,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5573,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6571,Z2594,Z2594⟩,⟨Z3647,(R Z7487 u122 122),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R Z7634 u94 94),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),(R Z4925 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R Z5629 u120 120),Z1782,Z1782⟩,⟨Z2666,Z6623,Z2666,Z2666⟩⟩,⟨⟨Z189,Z4002,(R Z7760 u108 108),Z189⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨(R Z1947 u40 40),(R (R Z5808 u102 102) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2991 u42 42) u62 62),(R Z6824 u108 108),(R (R Z2991 u42 42) u62 62),(R (R Z2991 u42 42) u62 62)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4328,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1301,(R Z5187 u120 120),Z1301,Z1301⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨(R u63 Z3244 63),(R Z6986 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z593,Z4644,Z593,Z593⟩,⟨(R Z1442 u84 84),Z5439,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2475 u40 40),Z6420,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3460,(R Z7296 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7679 u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z4966,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,Z5694,Z1817,Z1817⟩,⟨(R u49 Z2717 49),Z6691,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z244,Z4074,Z7813,Z244⟩,⟨(R u22 Z1084 22),(R Z5068 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2061 104),Z5858,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3079,(R Z6851 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z459,Z4399,Z459,Z459⟩,⟨Z1363,(R Z5229 u84 84),Z1363,Z1363⟩,⟨Z2295,(R Z6128 u94 94),Z2295,Z2295⟩,⟨(R u127 Z3261 127),Z7007,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4742 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u94 94),Z5517,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2526 113),Z6487,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3542,(R (R Z7352 u94 94) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3799,(R Z7699 u94 94),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4988 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5740 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2808 63),Z6723,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4136,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1162 88),Z5128,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2108 u42 42),(R Z5988 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6898,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z502,Z4498,Z502,Z502⟩,⟨Z1394,(R (R Z5259 u84 84) u102 102),Z1394,Z1394⟩,⟨Z2345,Z6164,Z2345,Z2345⟩,⟨Z3320,(R Z7035 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z692,Z4816,Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5547,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6536,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3618,(R Z7434 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z147,Z3861,(R (R Z7729 u94 94) u122 122),Z147⟩,⟨Z961,Z5017,Z961,Z961⟩,⟨Z1917,Z5775,Z1917,Z1917⟩,⟨Z2912,Z6777,Z2912,Z2912⟩⟩,⟨⟨Z353,(R Z4202 u84 84),Z353,Z353⟩,⟨(R Z1259 u17 17),Z5153,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,(R Z6028 u122 122),Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6942,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4568,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,(R (R Z5283 u84 84) u102 102),Z1410,Z1410⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6311,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3399,Z7116,Z3399,Z3399⟩⟩,⟨⟨(R Z721 u94 94),Z4899,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5579,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6583 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3663,(R Z7577 u122 122),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R (R Z7642 u94 94) u122 122),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),(R Z4929 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R Z5647 u120 120),Z1789,Z1789⟩,⟨Z2671,Z6660,Z2671,Z2671⟩⟩,⟨⟨(R Z193 u84 84),Z4036,Z7764,(R Z193 u84 84)⟩,⟨(R u22 Z1032 22),(R Z5051 u120 120),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1989,(R (R Z5814 u102 102) u120 120),Z1989,Z1989⟩,⟨(R u63 Z3037 63),(R Z6829 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4350,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u18 Z1305 18),(R Z5212 u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2250,Z6087,Z2250,Z2250⟩,⟨(R u127 Z3249 127),(R Z6990 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z603,Z4688,Z603,Z603⟩,⟨(R Z1446 u84 84),Z5469,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z2479 u40 40),Z6440,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3489,Z7330,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,Z7683,(R u1 Z40 1)⟩,⟨(R u15 Z768 15),Z4971,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1822,Z5713,Z1822,Z1822⟩,⟨(R u113 Z2732 113),Z6703,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4088 u102 102),(R Z7846 u108 108),(R u22 Z263 22)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z5093 u102 102),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z5869 u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨Z3087,(R Z6869 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z483 u42 42),Z4408,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1370,(R Z5233 u84 84),Z1370,Z1370⟩,⟨Z2317,Z6136,Z2317,Z2317⟩,⟨(R u63 Z3271 63),Z7013,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4748 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z5529 u120 120),Z1506,Z1506⟩,⟨(R u113 Z2530 113),(R Z6500 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3574,(R (R Z7391 u108 108) u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R Z7706 u94 94),(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z877 18) 22),Z4998,(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨(R u104 Z1863 104),(R Z5747 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2826 63),Z6735,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4148,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1216 88),(R Z5135 u120 120),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2116 106),Z5996,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,Z6920,Z3124,Z3124⟩⟩,⟨⟨Z506,Z4516,Z506,Z506⟩,⟨Z1398,(R Z5266 u84 84),Z1398,Z1398⟩,⟨Z2352,Z6248,Z2352,Z2352⟩,⟨Z3326,(R Z7071 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z696,Z4822,Z696,Z696⟩,⟨(R Z1628 u24 24),(R Z5554 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6548,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3633,(R Z7442 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z7733,Z160⟩,⟨(R Z967 u84 84),(R Z5023 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1922 u102 102),(R Z5783 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6788 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4214 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1282,(R Z5159 u102 102),Z1282,Z1282⟩,⟨Z2204,Z6043,Z2204,Z2204⟩,⟨(R u126 (R (R Z3225 u94 94) u122 122) 126),(R Z6970 u122 122),(R u126 (R (R Z3225 u94 94) u122 122) 126),(R u126 (R (R Z3225 u94 94) u122 122) 126)⟩⟩,⟨⟨Z565,(R Z4592 u102 102),Z565,Z565⟩,⟨Z1414,(R Z5290 u84 84),Z1414,Z1414⟩,⟨Z2401,(R Z6330 u108 108),Z2401,Z2401⟩,⟨Z3418,(R Z7125 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),Z4908,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,Z5594,Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6591,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3672,(R Z7584 u94 94),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,Z7650,(R u65 Z27 65)⟩,⟨(R u79 Z753 79),(R (R Z4934 u84 84) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R Z5654 u102 102),Z1799,Z1799⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6672 u122 122),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4052,Z7774,(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),(R Z5059 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),Z5828,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),(R Z6835 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R (R Z5219 u84 84) u120 120),Z1317,Z1317⟩,⟨Z2260,Z6095,Z2260,Z2260⟩,⟨(R u127 Z3253 127),Z6995,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4710 u120 120),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1471,Z5486,Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6456,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,Z7339,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z7689 u94 94),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R Z4976 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1832,(R Z5719 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2743 113),(R Z6712 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,Z4104,Z284,Z284⟩,⟨Z1142,Z5109,Z1142,Z1142⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),Z5956,(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z3094,(R (R Z6877 u108 108) u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z489 106),(R Z4436 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1377,(R Z5241 u84 84),Z1377,Z1377⟩,⟨Z2327,Z6148,Z2327,Z2327⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7025,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4758,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1514 22),Z5534,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2534 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3579,(R Z7412 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R Z7710 u94 94),(R u65 Z118 65)⟩,⟨Z925,(R Z5003 u102 102),Z925,Z925⟩,⟨Z1880,(R Z5756 u102 102),Z1880,Z1880⟩,⟨(R u127 Z2852 127),Z6746,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4168,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z5140,(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u106 Z2171 106),Z6008,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6930,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4532,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1402,(R Z5273 u84 84),Z1402,Z1402⟩,⟨(R Z2370 u42 42),Z6264,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3353,(R Z7096 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z706,(R Z4850 u102 102),Z706,Z706⟩,⟨(R u88 Z1649 88),Z5560,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2568 113),Z6559,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3641,(R Z7480 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z165,Z3881,Z7742,Z165⟩,⟨Z978,(R Z5027 u102 102),Z978,Z978⟩,⟨Z1931,(R Z5791 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2956 113),(R Z6807 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4238 u84 84),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1287,(R Z5163 u102 102),Z1287,Z1287⟩,⟨Z2229,(R Z6059 u94 94),Z2229,Z2229⟩,⟨(R u126 (R (R Z3229 u94 94) u122 122) 126),(R Z6977 u108 108),(R u126 (R (R Z3229 u94 94) u122 122) 126),(R u126 (R (R Z3229 u94 94) u122 122) 126)⟩⟩,⟨⟨Z581,(R Z4608 u102 102),Z581,Z581⟩,⟨Z1426,(R Z5303 u84 84),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6340,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3436,Z7135,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z731 15),Z4915,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u42 42),(R Z5608 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2635 113),Z6607,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,(R Z7596 u122 122),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R Z7631 u122 122),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4922 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u102 102),(R (R Z5622 u102 102) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,Z6616,Z2658,Z2658⟩⟩,⟨⟨Z182,Z3976,(R Z7747 u122 122),Z182⟩,⟨(R u18 Z986 18),Z5042,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1942,(R (R Z5804 u102 102) u120 120),Z1942,Z1942⟩,⟨(R (R Z2988 u42 42) u62 62),(R Z6817 u122 122),(R (R Z2988 u42 42) u62 62),(R (R Z2988 u42 42) u62 62)⟩⟩,⟨⟨(R u88 Z393 88),Z4318,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u18 Z1297 18),Z5179,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2237 u108 108),Z6068,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3237 63),(R Z6982 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z589,Z4634,Z589,Z589⟩,⟨Z1436,(R (R Z5310 u84 84) u120 120),Z1436,Z1436⟩,⟨Z2454,(R Z6408 u94 94),Z2454,Z2454⟩,⟨Z3455,(R Z7171 u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,(R Z7673 u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),Z4962,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R Z5663 u102 102),Z1813,Z1813⟩,⟨Z2700,(R Z6682 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z4067,(R Z7809 u108 108),(R u65 Z237 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R (R Z5064 u84 84) u102 102),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u104 Z2009 104),(R Z5854 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3063 127),(R Z6843 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4384,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5225 u84 84),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R Z2265 u42 42),Z6120,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3258 127),(R Z7000 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4734 u84 84),Z618,Z618⟩,⟨(R Z1494 u94 94),Z5510,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6474 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,(R (R Z7348 u94 94) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7695 u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z793 79),Z4983,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1847,Z5726,Z1847,Z1847⟩,⟨(R u22 Z2769 22),(R Z6720 u94 94),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4122 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1158 88),(R Z5118 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2104 u42 42),Z5980,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3115,(R Z6890 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u106 Z498 106),Z4470,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1390,(R Z5254 u84 84),Z1390,Z1390⟩,⟨Z2341,Z6159,Z2341,Z2341⟩,⟨(R u127 Z3300 127),Z7031,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z688,(R Z4780 u84 84),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5540,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6531 u94 94) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3615,Z7431,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R (R Z7725 u94 94) u108 108),(R u65 Z130 65)⟩,⟨(R Z940 u17 17),Z5010,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1897,Z5763,Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),Z6773,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z4184,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1239,(R Z5148 u102 102),Z1239,Z1239⟩,⟨(R (R u106 Z2187 106) u122 122),Z6019,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3163 127),Z6938,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4544 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1407,(R (R Z5280 u84 84) u102 102),Z1407,Z1407⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6287,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3392,(R Z7107 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z718 u94 94),Z4890,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5574 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6572,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3649,(R Z7567 u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R Z7638 u94 94) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R Z4926 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,Z5643,Z1786,Z1786⟩,⟨Z2667,(R Z6628 u122 122),Z2667,Z2667⟩⟩,⟨⟨(R Z190 u84 84),(R Z4014 u102 102),(R Z7761 u108 108),(R Z190 u84 84)⟩,⟨(R u22 Z1025 22),Z5047,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1948 u40 40),(R Z5809 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3018,Z6826,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4336 u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u18 Z1302 18),Z5188,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2247,(R Z6082 u108 108),Z2247,Z2247⟩,⟨(R u63 Z3245 63),(R (R Z6987 u94 94) u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z594,Z4676,Z594,Z594⟩,⟨Z1443,(R Z5440 u120 120),Z1443,Z1443⟩,⟨(R Z2476 u40 40),Z6428,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3465,Z7304,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7680 u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z4968,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1818,Z5703,Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z6692,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z4080,Z7815,Z247⟩,⟨(R u22 Z1086 22),(R Z5069 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2063 104),(R Z5860 u120 120),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3082,(R Z6855 u122 122),Z3082,Z3082⟩⟩,⟨⟨Z471,Z4400,Z471,Z471⟩,⟨Z1364,(R Z5230 u84 84),Z1364,Z1364⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨(R u127 Z3263 127),Z7010,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4745,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1502 22),(R Z5518 u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2527 113),(R Z6492 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3543,Z7375,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7700 u94 94) u108 108),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),Z4989,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1854,Z5741,Z1854,Z1854⟩,⟨(R u63 Z2811 63),(R Z6726 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4138,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1165 88),(R Z5129 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2110 106),Z5991,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6899,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z503 106),Z4500,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1395,(R Z5262 u84 84),Z1395,Z1395⟩,⟨Z2347,(R Z6168 u122 122),Z2347,Z2347⟩,⟨Z3323,(R Z7036 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z693,(R Z4817 u102 102),Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5548 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6539,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3619,(R (R Z7439 u94 94) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z152,Z3863,(R Z7730 u94 94),Z152⟩,⟨(R Z964 u84 84),(R Z5018 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1918 u102 102),Z5777,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6778 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4206 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1260 u17 17),(R Z5154 u120 120),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2193,Z6031,Z2193,Z2193⟩,⟨(R u126 Z3211 126),Z6943,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4576,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,(R Z5286 u84 84),Z1411,Z1411⟩,⟨(R u106 Z2387 106),Z6312,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3412,(R Z7117 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u94 94),(R Z4904 u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5581 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6584 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3665,(R Z7578 u94 94),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,Z7644,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),(R Z4931 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,Z5648,Z1796,Z1796⟩,⟨Z2681,Z6663,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z201 1),(R Z4038 u120 120),Z7766,(R u1 Z201 1)⟩,⟨Z1063,Z5052,Z1063,Z1063⟩,⟨Z1990,Z5824,Z1990,Z1990⟩,⟨(R u127 Z3045 127),(R Z6830 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4354,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1306 18),(R (R Z5213 u84 84) u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2251,Z6088,Z2251,Z2251⟩,⟨(R u127 Z3250 127),(R (R Z6991 u94 94) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z605,Z4696,Z605,Z605⟩,⟨Z1447,(R Z5477 u102 102),Z1447,Z1447⟩,⟨(R u104 Z2494 104),(R Z6448 u122 122),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3493,(R Z7332 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3762,Z7685,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z785 79),Z4973,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1826,(R Z5714 u120 120),Z1826,Z1826⟩,⟨(R u113 Z2733 113),Z6704,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4092,(R (R Z7848 u108 108) u122 122),(R u22 Z267 22)⟩,⟨(R u22 Z1096 22),Z5103,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5914,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3088,Z6871,Z3088,Z3088⟩⟩,⟨⟨(R Z484 u42 42),Z4415,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1371,(R Z5236 u84 84),Z1371,Z1371⟩,⟨Z2318,Z6139,Z2318,Z2318⟩,⟨(R u63 Z3272 63),Z7014,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4749,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1508 22),Z5530,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2531 113),(R Z6503 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3575,Z7392,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R (R Z7707 u94 94) u108 108),(R u65 Z115 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4999 u120 120),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1868 u108 108),Z5748,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2846 127),Z6736,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4154 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z5136,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨Z2135,Z5999,Z2135,Z2135⟩,⟨(R u63 Z3136 63),(R Z6921 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z512,(R Z4518 u102 102),Z512,Z512⟩,⟨Z1399,(R (R Z5268 u84 84) u102 102),Z1399,Z1399⟩,⟨Z2357,(R Z6252 u94 94),Z2357,Z2357⟩,⟨Z3327,Z7080,Z3327,Z3327⟩⟩,⟨⟨Z697,(R Z4823 u120 120),Z697,Z697⟩,⟨Z1629,(R Z5555 u102 102),Z1629,Z1629⟩,⟨(R u49 Z2549 49),(R Z6552 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3635,(R (R Z7443 u94 94) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z3871,(R Z7736 u108 108),Z161⟩,⟨(R u18 Z972 18),(R Z5024 u102 102),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1923,Z5784,Z1923,Z1923⟩,⟨(R u113 Z2952 113),Z6790,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4216 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1283,(R Z5160 u102 102),Z1283,Z1283⟩,⟨Z2212,Z6052,Z2212,Z2212⟩,⟨(R u126 (R (R Z3226 u94 94) u122 122) 126),(R Z6971 u94 94),(R u126 (R (R Z3226 u94 94) u122 122) 126),(R u126 (R (R Z3226 u94 94) u122 122) 126)⟩⟩,⟨⟨Z569,(R Z4600 u102 102),Z569,Z569⟩,⟨Z1421,(R Z5299 u84 84),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6331 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7126 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),Z4910,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u42 42),(R Z5595 u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2632 113),Z6592,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3677,(R Z7585 u94 94),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7655 u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z4935 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,Z5655,Z1800,Z1800⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6675 u108 108),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4054 u84 84),(R Z7788 u108 108),(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),(R Z5060 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5832 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6836 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5220 u84 84),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2261,Z6096,Z2261,Z2261⟩,⟨(R u127 Z3254 127),(R Z6996 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4712 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1490,Z5499,Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6460,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3505,Z7340,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3767,(R Z7691 u94 94),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z789 79),Z4977,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1833,(R Z5720 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2744 113),Z6713,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4106,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1151 u24 24),Z5110,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,Z5959,Z2083,Z2083⟩,⟨Z3095,Z6881,Z3095,Z3095⟩⟩,⟨⟨Z491,Z4448,Z491,Z491⟩,⟨Z1381,(R Z5243 u84 84),Z1381,Z1381⟩,⟨Z2328,(R Z6151 u108 108),Z2328,Z2328⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7027 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4759 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1517 22),Z5536,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2535 113),(R (R Z6516 u94 94) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3589,(R Z7422 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R (R Z7711 u94 94) u122 122),(R u65 Z126 65)⟩,⟨Z926,Z5004,Z926,Z926⟩,⟨Z1885,(R Z5757 u102 102),Z1885,Z1885⟩,⟨(R Z2855 u120 120),(R Z6747 u122 122),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4174,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z5143,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2180 106),(R Z6011 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6934,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4536,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R (R Z5274 u84 84) u120 120),Z1403,Z1403⟩,⟨(R (R Z2371 u42 42) u62 62),Z6272,(R (R Z2371 u42 42) u62 62),(R (R Z2371 u42 42) u62 62)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩,⟨⟨Z708,(R Z4859 u102 102),Z708,Z708⟩,⟨(R u88 Z1650 88),Z5562,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2570 113),Z6560,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3642,(R Z7481 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z172,Z3882,(R Z7743 u108 108),Z172⟩,⟨Z979,Z5030,Z979,Z979⟩,⟨Z1932,(R Z5792 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2958 113),Z6808,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4242 u84 84) u120 120),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1288,Z5166,Z1288,Z1288⟩,⟨Z2230,(R Z6060 u94 94),Z2230,Z2230⟩,⟨(R u63 Z3232 63),Z6978,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z583,(R (R Z4610 u102 102) u120 120),Z583,Z583⟩,⟨Z1427,(R (R Z5304 u84 84) u120 120),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6344,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3437,(R Z7136 u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),Z4916,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u42 42),Z5613,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2636 113),Z6608,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3686,(R Z7604 u122 122),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R Z7632 u122 122),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R Z4923 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5623 u102 102),Z1765,Z1765⟩,⟨Z2664,Z6619,Z2664,Z2664⟩⟩,⟨⟨Z185,Z3978,Z7757,Z185⟩,⟨Z990,Z5043,Z990,Z990⟩,⟨Z1943,(R Z5805 u102 102),Z1943,Z1943⟩,⟨(R Z2989 u42 42),(R Z6818 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u104 Z394 104),Z4322,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1298,(R Z5184 u120 120),Z1298,Z1298⟩,⟨(R Z2238 u108 108),Z6071,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3238 63),(R Z6983 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z590,Z4636,Z590,Z590⟩,⟨Z1439,(R Z5422 u102 102),Z1439,Z1439⟩,⟨Z2466,Z6412,Z2466,Z2466⟩,⟨Z3456,(R Z7172 u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,Z7676,(R u65 Z34 65)⟩,⟨(R u15 Z762 15),(R Z4963 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1814,Z5670,Z1814,Z1814⟩,⟨(R u49 Z2706 49),(R Z6683 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4068,(R Z7810 u108 108),(R u65 Z238 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5065 u84 84),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u104 Z2010 104),Z5855,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3068,Z6846,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R Z4388 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5226 u84 84) u102 102),Z1341,Z1341⟩,⟨(R Z2266 u42 42),Z6123,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3259 127),Z7001,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4737,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1495 u94 94),Z5511,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6476 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3539,(R Z7350 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7696 u94 94) u122 122),(R u65 Z68 65)⟩,⟨(R u79 Z794 79),Z4986,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1848,Z5730,Z1848,Z1848⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6721,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4130,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1159 88),Z5123,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2105 u42 42),Z5983,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6891,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z500 106),Z4472,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1392,(R Z5256 u84 84),Z1392,Z1392⟩,⟨Z2342,Z6160,Z2342,Z2342⟩,⟨Z3317,Z7032,Z3317,Z3317⟩⟩,⟨⟨Z689,(R (R Z4781 u84 84) u120 120),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5542 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R Z6532 u94 94) u122 122),Z2541,Z2541⟩,⟨Z3616,Z7432,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z3858,(R (R (R Z7726 u94 94) u108 108) u122 122),Z139⟩,⟨(R Z941 u17 17),(R Z5012 u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1911,Z5766,Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6774 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1247,Z5151,Z1247,Z1247⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6020,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u127 Z3164 127),Z6940,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4548,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1408,(R (R Z5281 u84 84) u102 102),Z1408,Z1408⟩,⟨(R u106 Z2381 106),Z6288,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3395,(R Z7113 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z719,Z4892,Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5575,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6579,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3651,(R Z7573 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7640 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z4927 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R Z5644 u120 120),Z1787,Z1787⟩,⟨Z2668,(R Z6655 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R Z191 u84 84),(R Z4016 u102 102),(R (R Z7762 u108 108) u122 122),(R Z191 u84 84)⟩,⟨(R u22 Z1027 22),(R Z5048 u120 120),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z1950 u40 40),(R (R Z5811 u102 102) u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z3024 63),Z6827,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z406,Z4346,Z406,Z406⟩,⟨(R u18 Z1303 18),(R Z5190 u120 120),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2248,(R Z6083 u108 108),Z2248,Z2248⟩,⟨(R u63 Z3247 63),(R Z6988 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z599,Z4680,Z599,Z599⟩,⟨(R Z1444 u84 84),Z5450,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2477,(R Z6432 u108 108),Z2477,Z2477⟩,⟨Z3467,Z7305,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3759,(R (R Z7681 u108 108) u122 122),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z766 15),Z4969,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1820,(R Z5708 u102 102),Z1820,Z1820⟩,⟨(R u113 Z2727 113),Z6695,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4084,(R Z7817 u122 122),(R u22 Z261 22)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R (R Z5070 u84 84) u120 120),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R u104 Z2065 104),(R Z5863 u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3085,Z6859,Z3085,Z3085⟩⟩,⟨⟨(R Z481 u42 42),Z4406,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1366,(R Z5231 u84 84),Z1366,Z1366⟩,⟨Z2303,Z6132,Z2303,Z2303⟩,⟨(R u63 Z3269 63),(R Z7011 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4746,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z5519,Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6495 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,(R Z7389 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7702 u94 94),(R u1 Z91 1)⟩,⟨(R u22 (R u18 Z875 18) 22),(R Z4993 u102 102),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R u104 Z1856 104),(R Z5744 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2814 63),Z6728,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4142,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,Z5130,Z1168,Z1168⟩,⟨(R u106 Z2112 106),Z5992,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3122 u108 108),(R Z6900 u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4502 u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1396,(R Z5264 u84 84),Z1396,Z1396⟩,⟨Z2348,Z6236,Z2348,Z2348⟩,⟨Z3324,(R Z7057 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z694,Z4820,Z694,Z694⟩,⟨Z1606,Z5549,Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6540,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3620,(R Z7440 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z3864,(R (R Z7731 u94 94) u122 122),Z158⟩,⟨(R Z965 u84 84),Z5019,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1919 u102 102),Z5779,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),Z6781,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4210 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1262,Z5155,Z1262,Z1262⟩,⟨Z2197,Z6032,Z2197,Z2197⟩,⟨(R u126 Z3217 126),Z6944,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4584,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R Z5288 u84 84),Z1412,Z1412⟩,⟨(R u126 Z2390 126),Z6316,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7118 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z723 u94 94),Z4906,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5582,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6587,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3666,(R Z7580 u94 94),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R Z7647 u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4932 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R Z5650 u120 120),Z1797,Z1797⟩,⟨Z2687,Z6664,Z2687,Z2687⟩⟩,⟨⟨(R u1 Z213 1),Z4044,(R Z7768 u122 122),(R u1 Z213 1)⟩,⟨Z1064,(R Z5054 u120 120),Z1064,Z1064⟩,⟨(R Z1998 u40 40),(R Z5825 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3049 127),(R Z6833 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R Z5214 u84 84),Z1307,Z1307⟩,⟨Z2252,Z6091,Z2252,Z2252⟩,⟨(R u127 Z3251 127),Z6992,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z608,(R Z4698 u120 120),Z608,Z608⟩,⟨Z1452,(R Z5479 u102 102),Z1452,Z1452⟩,⟨(R u104 Z2495 104),(R Z6452 u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3495,Z7333,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7687 u122 122),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),Z4974,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1827,Z5715,Z1827,Z1827⟩,⟨(R u113 Z2738 113),(R Z6708 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z269,Z4098,(R Z7852 u122 122),Z269⟩,⟨(R (R u22 Z1100 22) u24 24),Z5104,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z5950 u122 122),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3091,(R Z6875 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R Z485 u42 42),Z4422,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1375,(R Z5237 u84 84),Z1375,Z1375⟩,⟨Z2319,Z6140,Z2319,Z2319⟩,⟨(R u63 Z3273 63),(R Z7015 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4751 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1511 22),Z5532,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2532 113),(R Z6511 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3577,Z7395,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R Z7708 u94 94),(R u65 Z116 65)⟩,⟨Z917,Z5000,Z917,Z917⟩,⟨Z1871,(R Z5750 u120 120),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6737 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4155 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z5138,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2167 106),Z6000,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3140 63),(R Z6927 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4520 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1400,(R Z5271 u84 84),Z1400,Z1400⟩,⟨Z2363,Z6256,Z2363,Z2363⟩,⟨Z3351,(R Z7081 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z702,Z4824,Z702,Z702⟩,⟨(R Z1630 u24 24),(R (R Z5556 u102 102) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6555,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3637,Z7451,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z163,Z3875,Z7739,Z163⟩,⟨(R u18 Z973 18),(R Z5025 u102 102),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1929,(R Z5786 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2953 113),Z6791,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4218 u84 84) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1285,(R Z5161 u102 102),Z1285,Z1285⟩,⟨Z2214,Z6055,Z2214,Z2214⟩,⟨(R u126 (R Z3227 u94 94) 126),Z6972,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨Z579,(R Z4604 u102 102),Z579,Z579⟩,⟨Z1423,(R (R Z5300 u84 84) u120 120),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6332 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3433,(R (R Z7127 u94 94) u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z729 15),Z4911,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1734 u42 42),Z5604,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2633 113),Z6595,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,(R (R Z7587 u94 94) u122 122),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z7658,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),Z4953,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z5659,Z1809,Z1809⟩,⟨(R Z2697 u84 84),(R Z6676 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z4062,(R (R Z7790 u108 108) u122 122),(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),(R Z5061 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),Z5833,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3057 127),(R Z6837 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4370,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5222 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2262,(R Z6100 u122 122),Z2262,Z2262⟩,⟨(R u127 Z3255 127),Z6997,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4716,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1491,(R Z5503 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6463,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3508,Z7341,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R (R Z7692 u94 94) u108 108),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),Z4980,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1834,(R Z5721 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2745 113),Z6715,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4108,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1153 u24 24),Z5111,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,Z5960,Z2095,Z2095⟩,⟨Z3096,(R Z6882 u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z492 106),Z4454,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1382,(R (R Z5244 u84 84) u120 120),Z1382,Z1382⟩,⟨Z2329,(R Z6152 u108 108),Z2329,Z2329⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7028 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z669,(R Z4770 u84 84),Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5537,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6520 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3591,(R Z7423 u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7720 u94 94),(R u65 Z127 65)⟩,⟨Z927,Z5006,Z927,Z927⟩,⟨Z1892,(R (R Z5758 u102 102) u120 120),Z1892,Z1892⟩,⟨(R Z2880 u40 40),Z6764,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z4176,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,Z5144,Z1235,Z1235⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R Z6012 u108 108),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6935 u94 94),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4538,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,(R Z5275 u84 84),Z1404,Z1404⟩,⟨(R u106 Z2375 106),(R Z6276 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3357,(R Z7102 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z710,(R Z4870 u102 102),Z710,Z710⟩,⟨(R Z1655 u94 94),Z5564,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2573 113),Z6563,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3644,Z7484,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z174,Z3885,Z7744,Z174⟩,⟨Z980,Z5032,Z980,Z980⟩,⟨Z1933,(R Z5794 u102 102),Z1933,Z1933⟩,⟨Z2969,Z6809,Z2969,Z2969⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4246 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u18 Z1290 18),Z5168,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2231,Z6063,Z2231,Z2231⟩,⟨(R u63 Z3233 63),Z6979,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z585,(R (R Z4612 u102 102) u120 120),Z585,Z585⟩,⟨Z1430,(R Z5305 u84 84),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6347 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,(R Z7144 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),Z4917,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1752 106),(R Z5614 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,(R Z6611 u108 108),Z2645,Z2645⟩,⟨Z3688,(R Z7611 u122 122),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3704,(R Z7633 u94 94),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z744 79),(R Z4924 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1770,Z5628,Z1770,Z1770⟩,⟨Z2665,Z6620,Z2665,Z2665⟩⟩,⟨⟨(R Z188 u84 84),Z3990,(R Z7759 u108 108),(R Z188 u84 84)⟩,⟨(R Z995 u24 24),(R Z5044 u120 120),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1944,(R Z5807 u102 102),Z1944,Z1944⟩,⟨(R (R Z2990 u42 42) u62 62),Z6819,(R (R Z2990 u42 42) u62 62),(R (R Z2990 u42 42) u62 62)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4326,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u18 Z1299 18),Z5185,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2240 u108 108),Z6079,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3241 63),(R Z6984 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z591,(R Z4638 u120 120),Z591,Z591⟩,⟨(R Z1441 u84 84),Z5429,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2467,Z6416,Z2467,Z2467⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3747,(R Z7678 u108 108),Z35⟩,⟨(R u15 Z763 15),Z4964,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1815,(R Z5676 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2712 49),(R (R Z6688 u108 108) u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4072,Z7812,(R u65 Z239 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z5067 u84 84),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z2029,(R Z5857 u120 120),Z2029,Z2029⟩,⟨Z3071,(R Z6847 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z455,Z4398,Z455,Z455⟩,⟨Z1343,(R Z5227 u84 84),Z1343,Z1343⟩,⟨(R Z2268 u42 42),Z6124,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u127 Z3260 127),Z7006,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4738,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1496 u94 94),Z5515,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2525 113),Z6484,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3540,(R Z7351 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3797,(R Z7697 u94 94),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4987,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1850 104),Z5739,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2806,Z6722,Z2806,Z2806⟩⟩,⟨⟨Z300,Z4134,Z300,Z300⟩,⟨(R u88 Z1161 88),Z5127,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2107 u42 42),Z5984,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3119 u122 122),Z6893,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4478 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1393,(R Z5258 u84 84),Z1393,Z1393⟩,⟨Z2344,Z6163,Z2344,Z2344⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩,⟨⟨Z691,(R Z4782 u84 84),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5545,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6535,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3617,(R Z7433 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7727 u94 94),Z141⟩,⟨Z960,Z5015,Z960,Z960⟩,⟨Z1912,Z5774,Z1912,Z1912⟩,⟨(R (R Z2885 u24 24) u40 40),Z6776,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4198 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1248,Z5152,Z1248,Z1248⟩,⟨Z2189,Z6023,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6941 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4556 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1409,(R (R (R Z5282 u84 84) u102 102) u120 120),Z1409,Z1409⟩,⟨(R u126 Z2384 126),(R Z6292 u122 122),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3397,Z7115,Z3397,Z3397⟩⟩,⟨⟨(R Z720 u94 94),Z4894,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),Z6580,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3661,Z7576,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z7641 u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),(R (R Z4928 u84 84) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z5645,Z1788,Z1788⟩,⟨Z2670,(R Z6656 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R Z192 u84 84),Z4028,Z7763,(R Z192 u84 84)⟩,⟨(R u22 Z1031 22),Z5049,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1977,(R Z5812 u102 102),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z6828 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4348,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R Z5208 u84 84),Z1304,Z1304⟩,⟨Z2249,(R Z6084 u108 108),Z2249,Z2249⟩,⟨(R u127 Z3248 127),(R Z6989 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,(R Z4684 u120 120),Z602,Z602⟩,⟨(R Z1445 u84 84),(R Z5464 u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2478 u40 40),Z6436,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3488,(R Z7321 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,Z7682,(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R Z4970 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨(R u113 Z2731 113),(R Z6700 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z262,(R Z4086 u102 102),(R (R Z7845 u108 108) u122 122),Z262⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5071 u84 84),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R u104 Z2074 104),Z5864,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3086,Z6861,Z3086,Z3086⟩⟩,⟨⟨(R Z482 u42 42),Z4407,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1369,(R (R Z5232 u84 84) u120 120),Z1369,Z1369⟩,⟨Z2304,Z6135,Z2304,Z2304⟩,⟨(R u63 Z3270 63),Z7012,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4747,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u22 Z1505 22),Z5521,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2529 113),(R Z6496 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3572,(R Z7390 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R (R Z7704 u94 94) u122 122),(R u1 Z92 1)⟩,⟨(R u22 (R u18 Z876 18) 22),Z4996,(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R u104 Z1857 104),Z5745,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2815 63),Z6729,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4146,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,Z5134,Z1181,Z1181⟩,⟨(R u106 Z2113 106),Z5995,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6917,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u106 Z505 106),Z4506,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1397,(R (R Z5265 u84 84) u120 120),Z1397,Z1397⟩,⟨Z2350,Z6244,Z2350,Z2350⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩,⟨⟨Z695,Z4821,Z695,Z695⟩,⟨(R Z1627 u24 24),(R Z5553 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z6547,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3632,(R Z7441 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z3866,(R (R Z7732 u94 94) u122 122),Z159⟩,⟨(R Z966 u84 84),(R Z5021 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u102 102),Z5781,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2930 49),(R Z6782 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4212 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1264,(R Z5157 u102 102),Z1264,Z1264⟩,⟨Z2198,Z6040,Z2198,Z2198⟩,⟨(R u126 (R Z3224 u122 122) 126),(R Z6960 u94 94),(R u126 (R Z3224 u122 122) 126),(R u126 (R Z3224 u122 122) 126)⟩⟩,⟨⟨Z562,(R Z4590 u102 102),Z562,Z562⟩,⟨Z1413,(R (R Z5289 u84 84) u120 120),Z1413,Z1413⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6319,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3417,(R (R Z7123 u94 94) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),Z4907,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5584 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6588,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3670,(R (R Z7583 u94 94) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3730,Z7648,(R u65 Z26 65)⟩,⟨(R u79 Z752 79),(R Z4933 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,Z5653,Z1798,Z1798⟩,⟨(R Z2694 u120 120),Z6667,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4050,Z7772,(R u65 Z221 65)⟩,⟨Z1065,(R Z5058 u84 84),Z1065,Z1065⟩,⟨(R Z1999 u40 40),Z5826,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3050 127),(R (R Z6834 u94 94) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4358 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1308 18),(R Z5218 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2259,Z6092,Z2259,Z2259⟩,⟨(R u127 Z3252 127),Z6993,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z612,Z4704,Z612,Z612⟩,⟨Z1470,Z5484,Z1470,Z1470⟩,⟨(R Z2503 u108 108),Z6455,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3496,(R Z7338 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3764,(R Z7688 u94 94),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z787 79),Z4975,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1828,(R Z5717 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R Z6711 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z4100,Z275,Z275⟩,⟨Z1129,(R Z5106 u102 102),Z1129,Z1129⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z5955,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨Z3093,(R Z6876 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z486,Z4428,Z486,Z486⟩,⟨Z1376,(R (R Z5238 u84 84) u102 102),Z1376,Z1376⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨(R u63 Z3274 63),Z7024,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4754,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R Z5533 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2533 113),(R Z6512 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3578,(R Z7396 u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R Z7709 u94 94),(R u65 Z117 65)⟩,⟨Z922,Z5002,Z922,Z922⟩,⟨Z1873,(R Z5755 u102 102),Z1873,Z1873⟩,⟨(R u127 Z2850 127),Z6745,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4156 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z5139 u102 102),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u106 Z2169 106),Z6007,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3149 u62 62),Z6929,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u15 Z519 15),Z4524,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1401,(R Z5272 u84 84),Z1401,Z1401⟩,⟨(R (R Z2369 u42 42) u62 62),Z6260,(R (R Z2369 u42 42) u62 62),(R (R Z2369 u42 42) u62 62)⟩,⟨Z3352,Z7095,Z3352,Z3352⟩⟩,⟨⟨Z704,Z4834,Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z5557 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6556,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3639,Z7466,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z164,Z3880,(R Z7740 u122 122),Z164⟩,⟨(R u18 Z974 18),(R (R Z5026 u102 102) u120 120),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1930,(R Z5790 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2955 113),Z6806,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4220 u84 84) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1286,(R (R Z5162 u102 102) u120 120),Z1286,Z1286⟩,⟨Z2215,Z6056,Z2215,Z2215⟩,⟨(R u126 (R (R Z3228 u94 94) u122 122) 126),Z6974,(R u126 (R (R Z3228 u94 94) u122 122) 126),(R u126 (R (R Z3228 u94 94) u122 122) 126)⟩⟩,⟨⟨Z580,(R Z4606 u102 102),Z580,Z580⟩,⟨Z1424,(R Z5301 u84 84),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6339,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,Z7129,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z730 15),(R Z4912 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1735,Z5606,Z1735,Z1735⟩,⟨(R u113 Z2634 113),(R Z6600 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3682,Z7588,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7662 u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z4957 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1810,(R Z5660 u120 120),Z1810,Z1810⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6679 u108 108),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4064,Z7806,(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),(R Z5062 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2006 104),(R Z5835 u120 120),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3061 127),(R (R Z6838 u94 94) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5223 u84 84),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R Z2263 u42 42),Z6108,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3256 127),Z6998,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4724 u120 120),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1492,Z5504,Z1492,Z1492⟩,⟨(R u49 Z2514 49),Z6464,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3510,(R Z7343 u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R Z7693 u94 94),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z4981,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1838,(R (R Z5722 u102 102) u120 120),Z1838,Z1838⟩,⟨Z2753,Z6716,Z2753,Z2753⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4112 u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),(R Z5112 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,Z5968,Z2096,Z2096⟩,⟨Z3097,(R Z6883 u122 122),Z3097,Z3097⟩⟩,⟨⟨(R u106 Z495 106),Z4456,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,(R Z5245 u84 84),Z1388,Z1388⟩,⟨Z2330,Z6155,Z2330,Z2330⟩,⟨(R u127 Z3296 127),(R Z7029 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z671,(R (R Z4775 u84 84) u102 102),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5538,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6523 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3613,Z7424,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R (R Z7722 u94 94) u122 122),(R u65 Z128 65)⟩,⟨(R Z938 u17 17),Z5008,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1893,(R Z5759 u102 102),Z1893,Z1893⟩,⟨(R Z2881 u24 24),Z6767,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4178 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1236,(R Z5145 u120 120),Z1236,Z1236⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6015,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6936,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4540,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1405,(R (R Z5277 u84 84) u102 102),Z1405,Z1405⟩,⟨(R u126 Z2377 126),Z6280,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,Z7104,Z3359,Z3359⟩⟩,⟨⟨Z712,Z4877,Z712,Z712⟩,⟨Z1659,Z5572,Z1659,Z1659⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6568 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3645,Z7486,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z176,Z3886,Z7745,Z176⟩,⟨(R u18 Z984 18),(R Z5033 u120 120),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1934,(R Z5802 u102 102),Z1934,Z1934⟩,⟨Z2980,(R Z6813 u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u88 Z391 88),(R Z4247 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u18 Z1293 18),Z5170,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2235,Z6064,Z2235,Z2235⟩,⟨(R u63 Z3234 63),Z6980,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,(R Z4616 u102 102),Z586,Z586⟩,⟨Z1432,(R (R Z5307 u84 84) u120 120),Z1432,Z1432⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6348 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,Z7150,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z739 15),(R Z4918 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z1753 106),(R Z5617 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2647,(R Z6612 u108 108),Z2647,Z2647⟩,⟨Z3697,(R (R Z7626 u108 108) u122 122),Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31708 ok31708)
