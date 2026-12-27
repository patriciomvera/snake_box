import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s24742 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819747494782369816) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 828737101985349640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611409) (lf 945859281344233520) (lf 15906611409) (lf 15906611409)) (lf 13872496543863466164280)) (node (node (lf 11476885643) (lf 9297978754052024352796) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622097) (lf 6936741460621285212172) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510599237843) (lf 9002857885863061717048) (lf 121510599237843) (lf 121510599237843)) (lf 3457297)) (node (node (lf 12013723795) (lf 8043645202929371578414) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 765693303735009300) (lf 31339638497305) (lf 31339638497305)) (node (lf 193520221159456) (lf 9003074065242245660740) (lf 193520221159456) (lf 193520221159456)) (lf 3227987)) (node (node (lf 85835946946058649289785356) (lf 7896161332227578953792) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 828755793683021866) (lf 1581121) (lf 1581121)) (lf 15906726091) (lf 79168327057424))) (node (node (node (lf 1409392645) (lf 113254932578328) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 8560090965708674318344) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920481182758518798) (lf 945864778902454320) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8389615675)) (node (node (lf 1171471) (lf 8855419025868775440412) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 1062926485121531916) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 1044953873154637880) (lf 1761367) (lf 1761367)) (lf 3490079)) (node (node (lf 83418980840616371454885892) (lf 1080963973643681844) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136352328261800) (lf 1062930883168043028) (lf 136352328261800) (lf 136352328261800)) (node (lf 1990851) (lf 1062977069904658536) (lf 1990851) (lf 1990851)) (lf 3162467)) (node (node (lf 121508719730837) (lf 8855419056655101018196) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 7231970447087142141994) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 7084306408210998558736))) (node (node (node (lf 10134560903) (lf 1116998268757737496) (lf 10134560903) (lf 10134560903)) (node (lf 3959808043) (lf 7748515291257270468616) (lf 3959808043) (lf 3959808043)) (node (lf 7583965201) (lf 990907372917112880) (lf 7583965201) (lf 7583965201)) (lf 16980484317)) (node (node (lf 1187857) (lf 9150404808059149271080) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 972880883000770572) (lf 64325255864341) (lf 64325255864341)) (node (lf 16644776150) (lf 8560181066288524214332) (lf 16644776150) (lf 16644776150)) (lf 3424565)) (node (node (lf 14429642899) (lf 1117005965339246644) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 972885281584218132) (lf 4362575931) (lf 4362575931)) (lf 2007269) (lf 3277173)) (node (node (lf 1319055) (lf 630578717843881992) (lf 1319055) (lf 1319055)) (node (lf 4765294601) (lf 8560226092389193351210) (lf 4765294601) (lf 4765294601)) (lf 7852679251) (lf 954842291477315600))) (node (node (node (lf 756683911430455428) (lf 783712100559470620) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365937) (lf 1044953869933412360) (lf 7315365937) (lf 7315365937)) (node (lf 120410953375891) (lf 8707691962986127622194) (lf 120410953375891) (lf 120410953375891)) (lf 2040001)) (node (node (lf 114909770817677) (lf 9298239969427482083368) (lf 114909770817677) (lf 114909770817677)) (node (lf 101167352037526) (lf 972891878117212172) (lf 101167352037526) (lf 101167352037526)) (node (lf 8389369941) (lf 8560181070686570725444) (lf 8389369941) (lf 8389369941)) (lf 3473729)) (node (node (lf 6107389979) (lf 8855364996966898057270) (lf 6107389979) (lf 6107389979)) (node (lf 8389107765) (lf 8707908119275567382548) (lf 8389107765) (lf 8389107765)) (lf 132506789404841) (lf 3506557)) (node (node (lf 10805813393) (lf 7748299118475156291592) (lf 10805813393) (lf 10805813393)) (node (lf 14698504331) (lf 1098976173398310960) (lf 14698504331) (lf 14698504331)) (lf 112434676557187076642734132) (lf 9150539902853831098384)))) (node (node (node (node (lf 1106053) (lf 1116985074618007576) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 909801896485978120) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832672909) (lf 1062952873400696880) (lf 14832672909) (lf 14832672909)) (lf 16712114393)) (node (node (lf 1155085) (lf 9297996768450533867548) (lf 1155085) (lf 1155085)) (node (lf 3288670225) (lf 972870987395973132) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785941) (lf 972885284000137272) (lf 121510330785941) (lf 121510330785941)) (lf 3195157)) (node (node (lf 14161436819) (lf 9150512897748741242926) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023593) (lf 8560054943508725055508) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 1044953874094161990) (lf 942181) (lf 942181)) (lf 3424599)) (node (node (lf 86322065875085) (lf 9298113881832055013440) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806208975238511067168) (lf 118758664699946) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1941613) (lf 1080943082922508304))) (node (node (node (lf 10000343173) (lf 136347495333912) (lf 10000343173) (lf 10000343173)) (node (lf 12416524455) (lf 972878683709046792) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 1062958370958917680) (lf 113813078204559) (lf 113813078204559)) (lf 68727329366109)) (node (node (lf 5301739535) (lf 9298239962830412316700) (lf 5301739535) (lf 5301739535)) (node (lf 133053390700723) (lf 6936804511016068513804) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311441748167) (lf 9003002001051137835064) (lf 119311441748167) (lf 119311441748167)) (lf 3326247)) (node (node (lf 85771907383428) (lf 954865381221548084) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665754) (lf 6936804515414115024916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047258181) (lf 3309923)) (node (node (lf 8117414157133615939732) (lf 9298239993616737894484) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 972880885014036522) (lf 1630279) (lf 1630279)) (lf 62129454063665) (lf 9297915697060171284496))) (node (node (node (lf 13355835527) (lf 1117005965339246616) (lf 13355835527) (lf 13355835527)) (node (lf 102266259726474) (lf 9002893888271801679880) (lf 102266259726474) (lf 102266259726474)) (node (lf 132505178595473) (lf 120960775323696) (lf 132505178595473) (lf 132505178595473)) (lf 139104664527037)) (node (node (lf 44533509398537) (lf 7822284270745919422504) (lf 44533509398537) (lf 44533509398537)) (node (lf 11363716799950966136852) (lf 7674728317161321299980) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12765696388745191374874) (lf 8560226102284798001212) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3522871)) (node (node (lf 963870385950048390) (lf 1135023662652096564) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064504349) (lf 9002893894868871446548) (lf 33539064504349) (lf 33539064504349)) (lf 7047274535) (lf 3375481)) (node (node (lf 87971266216078) (lf 7305541231908302716936) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047094341) (lf 8707908131370195288106) (lf 7047094341) (lf 7047094341)) (lf 16443662515) (lf 7084369458605781860368))) (node (node (node (lf 92368641532036) (lf 819740897712701468) (lf 92368641532036) (lf 92368641532036)) (node (lf 1433647) (lf 8707908112678497615880) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 8560181060790966075442) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3195139)) (node (node (lf 936828446616682632) (lf 954858784151732270) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813353) (lf 972892977628856332) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853205) (lf 8560226106682844512324) (lf 14832853205) (lf 14832853205)) (lf 3178821)) (node (node (lf 14698127515) (lf 9150666024534118629430) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 828753594659766310) (lf 139101174472891) (lf 139101174472891)) (lf 136905372803241) (lf 3539327)) (node (node (lf 319523) (lf 8707529810309797806088) (lf 319523) (lf 319523)) (node (lf 14027415749) (lf 909828284765110320) (lf 14027415749) (lf 14027415749)) (lf 9298276040563618513108) (lf 9298239956233342550032)))) (node (node (node (node (lf 1138823) (lf 837765192095219736) (lf 1138823) (lf 1138823)) (node (lf 1035923583082487942) (lf 990866690986606600) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 990906280788394124) (lf 936856480001851440) (lf 990906280788394124) (lf 990906280788394124)) (lf 16712016089)) (node (node (lf 86321394720907) (lf 8855301932278463594524) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703057) (lf 846753699786522636) (lf 7583703057) (lf 7583703057)) (node (lf 134704738771141) (lf 7674737348549831868472) (lf 134704738771141) (lf 134704738771141)) (lf 3375385)) (node (node (lf 46730922074131) (lf 9150539919346505515054) (lf 46730922074131) (lf 46730922074131)) (node (lf 94300641405253634983526424) (lf 846758097833033748) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892581) (lf 9002956978249003581520) (lf 1892581) (lf 1892581)) (lf 3318163)) (node (node (lf 121508719730843) (lf 9150566950839874437184) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115490054304) (lf 1098971775351783466) (lf 106115490054304) (lf 106115490054304)) (lf 16980484331) (lf 6420169578360718196752))) (node (node (node (lf 1155205) (lf 954863182198259736) (lf 1155205) (lf 1155205)) (node (lf 128105521160359) (lf 7305757404690416893960) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813011087502) (lf 1062960569982206000) (lf 113813011087502) (lf 113813011087502)) (lf 14020088513050675347548)) (node (node (lf 11745239183) (lf 8855220874082240544808) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286643) (lf 972878683977482252) (lf 33538930286643) (lf 33538930286643)) (node (lf 118761685926086) (lf 7305793462074738245692) (lf 118761685926086) (lf 118761685926086)) (lf 3457325)) (node (node (lf 116558702747780) (lf 927847081589604404) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399583387) (lf 8117396136133673811988) (lf 103916399583387) (lf 103916399583387)) (lf 15906709733) (lf 3285391)) (node (node (lf 270359) (lf 9298276025712291807322) (lf 270359) (lf 270359)) (node (lf 127008023044231) (lf 7305793452179133595690) (lf 127008023044231) (lf 127008023044231)) (lf 13577312605488242360368) (lf 7084333429808762830864))) (node (node (node (lf 7305658333200028598407) (lf 1135023662652096536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 8707754990291166740488) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102157552558725185994768402) (lf 1044956066809086000) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1007735)) (node (node (lf 82209907429036952849072140) (lf 8855364989270316662824) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 8560172032700990390284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960977617050) (lf 990910677894529084) (lf 120960977617050) (lf 120960977617050)) (lf 3391803)) (node (node (lf 10330428900450345598996) (lf 1117024657037197364) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 972892978165727252) (lf 68723570860061) (lf 68723570860061)) (lf 15503777959) (lf 3539321)) (node (node (lf 4362346525) (lf 8559919828922833928200) (lf 4362346525) (lf 4362346525)) (node (lf 1477237857751449608) (lf 846774590507466800) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 68727597867093) (lf 8855274904083629555728))) (node (node (node (lf 5033271307) (lf 981870486713958428) (lf 5033271307) (lf 5033271307)) (node (lf 96218677297294) (lf 7231790286609372577804) (lf 96218677297294) (lf 96218677297294)) (node (lf 51132995624981) (lf 990910677223440434) (lf 51132995624981) (lf 51132995624981)) (lf 3326211)) (node (node (lf 1204243) (lf 7084369475098456277038) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1062968268711362572) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853149) (lf 9002956971651933814852) (lf 14832853149) (lf 14832853149)) (lf 3342661)) (node (node (lf 14698111115) (lf 9298023806540972556346) (lf 14698111115) (lf 14698111115)) (node (lf 138551351550138) (lf 936839987327270950) (lf 138551351550138) (lf 138551351550138)) (lf 1117020816129425576) (lf 136347495333923)) (node (node (lf 1376388) (lf 765686706665242632) (lf 1376388) (lf 1376388)) (node (lf 15906463941) (lf 990893079265738800) (lf 15906463941) (lf 15906463941)) (lf 1135041812513980628) (lf 819740897712504856)))) (node (node (node (node (lf 1089541) (lf 1116988373152940056) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 7305712368694143107080) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472298741900) (lf 1044942872669356080) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1121530463204868280)) (node (node (lf 9731940485) (lf 8043735265026314502172) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 945832893065068556) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 972891881070002232) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3391773)) (node (node (lf 46732801187861) (lf 9298239972726016966702) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184553) (lf 945837291111579668) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925351) (lf 1098997070428012626) (lf 1925351) (lf 1925351)) (lf 3473761)) (node (node (lf 103914654638221) (lf 8855392031758801862734) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 972878685990748202) (lf 1614019) (lf 1614019)) (lf 1135039063399416036) (lf 8855139796094808195088))) (node (node (node (lf 1613957) (lf 1080966172666970136) (lf 1613957) (lf 1613957)) (node (lf 15637749897) (lf 8560136001704948105224) (lf 15637749897) (lf 15637749897)) (node (lf 7583965263) (lf 1044949469739221040) (lf 7583965263) (lf 7583965263)) (lf 14020088509751603462204)) (node (node (lf 11745222791) (lf 1080956277062271016) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299827) (lf 9002839847275296391180) (lf 64325524299827) (lf 64325524299827)) (node (lf 136903762043093) (lf 8560172059089269456956) (lf 136903762043093) (lf 136903762043093)) (lf 3277107)) (node (node (lf 3691192343) (lf 1080969471201902644) (lf 3691192343) (lf 3691192343)) (node (lf 103366643761306) (lf 9002857866071852417044) (lf 103366643761306) (lf 103366643761306)) (lf 16443613413) (lf 3482023)) (node (node (lf 188431) (lf 127550328660016) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 9002893906963499352106) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177937) (lf 9150368766067990708240))) (node (node (node (lf 2751668233) (lf 1135039055815114776) (lf 2751668233) (lf 2751668233)) (node (lf 4093992973) (lf 8707800026287440527368) (lf 4093992973) (lf 4093992973)) (node (lf 133605092925651) (lf 1099005860212703280) (lf 133605092925651) (lf 133605092925651)) (lf 2072825)) (node (node (lf 114908697059469) (lf 9298113868637915480104) (lf 114908697059469) (lf 114908697059469)) (node (lf 100617327796375) (lf 8117459182130410602508) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 8707908141265799938108) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 1269787) (lf 7822284278442500816950) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 1044953870738718740) (lf 4362575901) (lf 4362575901)) (lf 8121098345) (lf 3391869)) (node (node (lf 270361) (lf 6789068426640514777096) (lf 270361) (lf 270361)) (node (lf 12175328519691862294538) (lf 945853783786012720) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 112434676557187077582389332) (lf 9150449830861283524624))) (node (node (node (lf 11476770955) (lf 7084369465202851627036) (lf 11476770955) (lf 11476770955)) (node (lf 3288719401) (lf 9002677717688710758412) (lf 3288719401) (lf 3288719401)) (node (lf 64327672045637) (lf 7305757431078695960632) (lf 64327672045637) (lf 64327672045637)) (lf 3326217)) (node (node (lf 10134659219) (lf 7822257252446690033710) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 8707908114877520871436) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053717661) (lf 1098997069488488516) (lf 139103053717661) (lf 139103053717661)) (lf 3359055)) (node (node (lf 33537050976269) (lf 7822347334334842257472) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 1062940778772693030) (lf 532543) (lf 532543)) (lf 7449976939) (lf 1080969471201927232)) (node (node (lf 1867908) (lf 7674611221371986198536) (lf 1867908) (lf 1867908)) (node (lf 15906463885) (lf 882808885621522480) (lf 15906463885) (lf 15906463885)) (lf 7986667575) (lf 1080949679992307736))))) (node (node (node (node (node (lf 155655) (lf 864783491727163416) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 846751500763267080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771213) (lf 118759872757808) (lf 14832771213) (lf 14832771213)) (lf 1693419988264583224)) (node (node (lf 13624369291) (lf 7084387479601361141788) (lf 13624369291) (lf 13624369291)) (node (lf 62126769446959) (lf 7231889365801174908940) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530437) (lf 7305793459875714990136) (lf 119311307530437) (lf 119311307530437)) (lf 3490065)) (node (node (lf 14161207443) (lf 8855301942174068244526) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 6789167512429386874900) (lf 66524279119913) (lf 66524279119913)) (node (lf 23623073824) (lf 972891882009526342) (lf 23623073824) (lf 23623073824)) (lf 3277139)) (node (node (lf 85837127537679366701088780) (lf 8043735284817523802176) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222010417) (lf 846770192460939306) (lf 35738222010417) (lf 35738222010417)) (lf 15906726059) (lf 819734300642705424))) (node (node (node (lf 4630618117) (lf 116553870114840) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 6936804508817045258248) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300615) (lf 118760543928368) (lf 114912858300615) (lf 114912858300615)) (lf 8255135803)) (node (node (lf 1140973579) (lf 9150566931048665137180) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 1098955282677366796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1540278906820018198) (lf 1062968271664152632) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3162407)) (node (node (lf 83418980840616371656237060) (lf 1116992771199516724) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 1098959680723877908) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016514) (lf 1099005866923688040) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3195235)) (node (node (lf 121508719730829) (lf 9150566961834990714964) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 7305757423382114566186) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129722695761) (lf 7600815242275805528080))) (node (node (node (lf 11208302727) (lf 1135012667535654936) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 972885280778911752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965201) (lf 1044950569250865200) (lf 7583965201) (lf 7583965201)) (lf 16980484285)) (node (node (lf 26939175837705) (lf 7822257249148155150376) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299797) (lf 8560136003903971360780) (lf 64325524299797) (lf 64325524299797)) (node (lf 16644776148) (lf 8707755018878469062716) (lf 16644776148) (lf 16644776148)) (lf 3359031)) (node (node (lf 12282159239) (lf 1135020364117164084) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 8117450179329202356244) (lf 35738222026781) (lf 35738222026781)) (lf 1876165) (lf 3309941)) (node (node (lf 1269911) (lf 6789032397843495747592) (lf 1269911) (lf 1269911)) (node (lf 7047094343) (lf 8707800044979138199594) (lf 7047094343) (lf 7047094343)) (lf 7852679219) (lf 1080943082922737680))) (node (node (node (lf 79174032212100) (lf 7084333436405832597532) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315267597) (lf 1062968268442927112) (lf 7315267597) (lf 7315267597)) (node (lf 133605092909203) (lf 9002839868166017318962) (lf 133605092909203) (lf 133605092909203)) (lf 1974465)) (node (node (lf 114909770817673) (lf 9298275998224501112872) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617260679318) (lf 8560226075896518934540) (lf 100617260679318) (lf 100617260679318)) (node (lf 6241820701) (lf 8707755023276515573828) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 10537361555) (lf 9150512902146787754038) (lf 10537361555) (lf 10537361555)) (node (lf 68723570810909) (lf 9003056024455457079316) (lf 68723570810909) (lf 68723570810909)) (lf 136904835915945) (lf 3539325)) (node (node (lf 12953329821) (lf 972858892499451912) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 846777889042399280) (lf 129207314800843) (lf 129207314800843)) (lf 136905641320661) (lf 9298113855443775946768)))) (node (node (node (node (lf 1138821) (lf 1134999473395925016) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 936823494652854280) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906414733) (lf 1098981670956531760) (lf 15906414733) (lf 15906414733)) (lf 16712114361)) (node (node (lf 1946263563) (lf 7600923335263932383260) (lf 1946263563) (lf 1946263563)) (node (lf 7583703081) (lf 8560054939110678544396) (lf 7583703081) (lf 7583703081)) (node (lf 121510599237829) (lf 8560172056890246201400) (lf 121510599237829) (lf 121510599237829)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 7896161322331974303790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 9002776801278559600660) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 9003002008747719229510) (lf 942183) (lf 942183)) (lf 3359067)) (node (node (lf 103914386186389) (lf 8855401031261475225664) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 990885382684278826) (lf 106115557171361) (lf 106115557171361)) (lf 8389533805) (lf 1116971880478343184))) (node (node (node (lf 1122437) (lf 138546787024920) (lf 1122437) (lf 1122437)) (node (lf 11342766217) (lf 8560117987306438590472) (lf 11342766217) (lf 11342766217)) (node (lf 114363102478534) (lf 1098987168514752560) (lf 114363102478534) (lf 114363102478534)) (lf 68727329366077)) (node (node (lf 5301985295) (lf 9298275991627431346204) (lf 5301985295) (lf 5301985295)) (node (lf 133053122240658) (lf 7231952416195958210572) (lf 133053122240658) (lf 133053122240658)) (node (lf 119311441748119) (lf 8707908139066776682552) (lf 119311441748119) (lf 119311441748119)) (lf 3424553)) (node (node (lf 116558702747794) (lf 1080966172666970164) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550600218) (lf 7231952420594004721684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852630117) (lf 3342691)) (node (node (lf 8117414157133615939724) (lf 9150666042126304673878) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5839118407) (lf 8560136020396645777450) (lf 5839118407) (lf 5839118407)) (lf 13577312605488510992464) (lf 783705503489703952))) (node (node (node (lf 11208417415) (lf 981901273039798296) (lf 11208417415) (lf 11208417415)) (node (lf 128655344124075) (lf 7674737322161552801800) (lf 128655344124075) (lf 128655344124075)) (node (lf 16174948497) (lf 127557845188656) (lf 16174948497) (lf 16174948497)) (lf 139104664395965)) (node (node (lf 82208726765350394861289480) (lf 8855301938875533361192) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 7748515293456293724172) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191309338) (lf 8707800054874742849596) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3178809)) (node (node (lf 31337759301653) (lf 1117010363385823284) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723570860085) (lf 7674737328758622568468) (lf 68723570860085) (lf 68723570860085)) (lf 6912794663) (lf 3424633)) (node (node (lf 1318945) (lf 7674476113383164837896) (lf 1318945) (lf 1318945)) (node (lf 5436383241) (lf 9003056036550084984874) (lf 5436383241) (lf 5436383241)) (lf 16309182643) (lf 8855256889685120040976))) (node (node (node (lf 1138699) (lf 837755296490618908) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 9003056017858387312648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 972892980178993202) (lf 1744981) (lf 1744981)) (lf 3219847)) (node (node (lf 936836693155233932) (lf 1080959575597154350) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772813337) (lf 9002956940865608237068) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766869) (lf 9002947964452679057476) (lf 139103053766869) (lf 139103053766869)) (lf 3227973)) (node (node (lf 12550627475) (lf 7600923351756606799930) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 846767993437683750) (lf 139100906021021) (lf 139100906021021)) (lf 1117024664621465828) (lf 116561319460888)) (node (node (lf 352291) (lf 9002677715489687502856) (lf 352291) (lf 352291)) (node (lf 14832771275) (lf 936849882931986480) (lf 14832771275) (lf 14832771275)) (lf 1135043461982863588) (lf 9298275985030361579536)))) (node (node (node (node (lf 1204359) (lf 864786790262095896) (lf 1204359) (lf 1204359)) (node (lf 1035927981128999046) (lf 1044909887320358920) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062963874826322060) (lf 945863679390810160) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16712016057)) (node (node (lf 9731940491) (lf 9150449837458353291292) (lf 9731940491) (lf 9731940491)) (node (lf 62126769446953) (lf 882782497342357516) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 972886383511781432) (lf 119311307415701) (lf 119311307415701)) (lf 3424537)) (node (node (lf 29139004497941) (lf 9298113871936450363438) (lf 29139004497941) (lf 29139004497941)) (node (lf 94300641436780481642561560) (lf 882786895388868628) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1925349) (lf 1044953874765250640) (lf 1925349) (lf 1925349)) (lf 3375457)) (node (node (lf 88521223348365) (lf 9150666030031676768320) (lf 88521223348365) (lf 88521223348365)) (node (lf 565315) (lf 6936804527508742930474) (lf 565315) (lf 565315)) (lf 16175177957) (lf 702640710196887568))) (node (node (node (lf 13221601413) (lf 1080963973643681816) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 7674692286165279014920) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 945870276460675120) (lf 1712209) (lf 1712209)) (lf 14020088513050675347516)) (node (node (lf 13892722831) (lf 9150368779262130241576) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 8117396131735627300876) (lf 31339638579221) (lf 31339638579221)) (node (lf 118761685926038) (lf 7674728343549600366652) (lf 118761685926038) (lf 118761685926038)) (lf 3359023)) (node (node (lf 1237015) (lf 954868679756480564) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 8707691946493453205524) (lf 846779546229620890) (lf 846779546229620890)) (lf 16443580645) (lf 3375473)) (node (node (lf 270351) (lf 9298276037806919712880) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 7674728333653995716650) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 13577312604388730732592) (lf 7822203192758487072784))) (node (node (node (lf 1122313) (lf 1080983764853276696) (lf 1122313) (lf 1122313)) (node (lf 4094042155) (lf 9002902895471056437256) (lf 4094042155) (lf 4094042155)) (node (lf 102158438002440724053245970) (lf 1062970465587003440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1007727)) (node (node (lf 82209907429036952849072136) (lf 9150512894450206359592) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 8707745985290935238668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120960977551514) (lf 1044953873423073340) (lf 120960977551514) (lf 120960977551514)) (lf 3440955)) (node (node (lf 10330428896601853558792) (lf 1135039055815114804) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362575925) (lf 8117513229723985657876) (lf 4362575925) (lf 4362575925)) (lf 127558852591782) (lf 3187075)) (node (node (lf 270365) (lf 8707493781512778776584) (lf 270365) (lf 270365)) (node (lf 1663051) (lf 882803388063301680) (lf 1663051) (lf 1663051)) (lf 68727597867061) (lf 7822284257551779889168))) (node (node (node (lf 5033517067) (lf 1080949679992504348) (lf 5033517067) (lf 5033517067)) (node (lf 11745444006) (lf 7748299120674179547148) (lf 11745444006) (lf 11745444006)) (node (lf 64327135158341) (lf 1044953872751984690) (lf 64327135158341) (lf 64327135158341)) (lf 3350935)) (node (node (lf 3422724115) (lf 7822239238048180518958) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 1098997065730392076) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 990910678431400004) (lf 139103053766813) (lf 139103053766813)) (lf 3457353)) (node (node (lf 14698373275) (lf 8855392020763685584954) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730652) (lf 945847186716229670) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1117024664621465768) (lf 136347495456820)) (node (node (lf 1867944) (lf 6936741458422261956616) (lf 1867944) (lf 1867944)) (node (lf 13624713357) (lf 1044936275599491120) (lf 13624713357) (lf 13624713357)) (lf 1135043461982748884) (lf 864776894657298456)))) (node (node (node (node (lf 872488965) (lf 1135002771930857496) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 7748434226463977652232) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1062957271447273520) (lf 1695823) (lf 1695823)) (lf 8389615731)) (node (node (lf 10537279629) (lf 8855392004271011168284) (lf 10537279629) (lf 10537279629)) (node (lf 32439284441139) (lf 118756651433996) (lf 32439284441139) (lf 32439284441139)) (node (lf 9002984002601856041108) (lf 8560226100085774745656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3440925)) (node (node (lf 83417800140907063963435012) (lf 9298276001523035996206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532897448) (lf 118757188304916) (lf 105565532897448) (lf 105565532897448)) (node (lf 1990887) (lf 9003002015344788996178) (lf 1990887) (lf 1990887)) (lf 3490145)) (node (node (lf 121508719763613) (lf 8855401038958056620110) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 8560118005998136262698) (lf 1630403) (lf 1630403)) (lf 7584211023) (lf 9297861653864642740240))) (node (node (node (lf 2617319431) (lf 927847081589604376) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160329) (lf 8707709954294892953608) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465169) (lf 1062963868517138480) (lf 5436465169) (lf 5436465169)) (lf 16980549869)) (node (node (lf 13892706439) (lf 1116985074618105896) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 7231970430594467725324) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564376788) (lf 8707746011679214305340) (lf 14564376788) (lf 14564376788)) (lf 3309875)) (node (node (lf 5838675991) (lf 1116998268757737524) (lf 5838675991) (lf 5838675991)) (node (lf 102816283967642) (lf 7305793440084505690132) (lf 102816283967642) (lf 102816283967642)) (lf 15906676933) (lf 3506545)) (node (node (lf 10551816850932691550222) (lf 5460866824533992112136) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8486466157489704943750) (lf 8560181056392919564330) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175145169) (lf 9297942718657935556624))) (node (node (node (lf 79790579942186610048679940) (lf 7822176177757792567324) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315365931) (lf 9002947931467330224136) (lf 7315365931) (lf 7315365931)) (node (lf 118211795902611) (lf 1099008059235991600) (lf 118211795902611) (lf 118211795902611)) (lf 2072817)) (node (node (lf 114908697059465) (lf 8855419032465845207080) (lf 114908697059465) (lf 114908697059465)) (node (lf 828762948696850582) (lf 8560181039900245147660) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389369947) (lf 9003074060844199149628) (lf 8389369947) (lf 8389369947)) (lf 3375425)) (node (node (lf 1946378259) (lf 8855301946572114755638) (lf 1946378259) (lf 1946378259)) (node (lf 8389140541) (lf 1062968269248233492) (lf 8389140541) (lf 8389140541)) (lf 7584161833) (lf 3416479)) (node (node (lf 4362346513) (lf 6936642379230459625480) (lf 4362346513) (lf 4362346513)) (node (lf 14698537163) (lf 118759201587248) (lf 14698537163) (lf 14698537163)) (lf 112434676557187077582258228) (lf 9298023783451228373008))) (node (node (node (lf 13624254603) (lf 7822239228152575868956) (lf 13624254603) (lf 13624254603)) (node (lf 4362477615) (lf 747674507178983436) (lf 4362477615) (lf 4362477615)) (node (lf 51132995510293) (lf 972880885953560632) (lf 51132995510293) (lf 51132995510293)) (lf 3178765)) (node (node (lf 10403094675) (lf 8855274920576303972398) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 9003056020057410568204) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 9003002007648207601732) (lf 16980353181) (lf 16980353181)) (lf 3457359)) (node (node (lf 51129237020685) (lf 8855365002464456196160) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 1098969576328527910) (lf 516155) (lf 516155)) (lf 7315742795) (lf 702640708586242064)) (node (node (lf 1368103) (lf 8560054936911655288840) (lf 1368103) (lf 1368103)) (node (lf 14832771269) (lf 891816085010481200) (lf 14832771269) (lf 14832771269)) (lf 2039929) (lf 1116978477548142616))))) (node (node (node (node (node (lf 155659) (lf 954855485616750616) (lf 155659) (lf 155659)) (node (lf 100617059377319) (lf 882780298319101960) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513037) (lf 990895278289027120) (lf 15906513037) (lf 15906513037)) (lf 1693419988264484920)) (node (node (lf 13624500363) (lf 7600896313666168111132) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688721) (lf 7305676342096147333132) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771155) (lf 7674728341350577111096) (lf 134704738771155) (lf 134704738771155)) (lf 3522833)) (node (node (lf 12013756563) (lf 9150449847353957941294) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 7231889370199221420052) (lf 66524279119897) (lf 66524279119897)) (node (lf 193520221159456) (lf 8560226107782356140102) (lf 193520221159456) (lf 193520221159456)) (lf 3342675)) (node (node (lf 85837127663781805736280084) (lf 8855392024062220468288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 882798990016774186) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15772246187) (lf 864770297587499024))) (node (node (node (lf 4630683653) (lf 119852807651352) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929608) (lf 7231952413996934955016) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 114912858300559) (lf 990900775847247920) (lf 114912858300559) (lf 114912858300559)) (lf 2072701)) (node (node (lf 1140973575) (lf 9298140883638609985564) (lf 1140973575) (lf 1140973575)) (node (lf 133603213598867) (lf 6789203536828359393292) (lf 133603213598867) (lf 133603213598867)) (node (lf 1540295949585891350) (lf 1098997068683182136) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3211559)) (node (node (lf 117108525670547) (lf 1135007169977434164) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 6789203541226405904404) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 9003074085033454960744) (lf 7315726437) (lf 7315726437)) (lf 3228003)) (node (node (lf 6936696433977169445004) (lf 9298140914424935563348) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14295801989) (lf 7453331375972059414570) (lf 14295801989) (lf 14295801989)) (lf 62129722695729) (lf 8855193839290336739344))) (node (node (node (lf 13355786375) (lf 954876376337989656) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 8560172030501967134728) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948559) (lf 1062964968028782640) (lf 16174948559) (lf 16174948559)) (lf 16980353213)) (node (node (lf 44531361882121) (lf 8855274917277769089064) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363464596172608782356) (lf 8707709956493916209164) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51133398278219) (lf 972891881338437692) (lf 51133398278219) (lf 51133398278219)) (lf 3424567)) (node (node (lf 14429642887) (lf 1080980466318344244) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 8560172037099036901396) (lf 68723839311931) (lf 68723839311931)) (lf 1892455) (lf 3342709)) (node (node (lf 1269903) (lf 6936606350433440595976) (lf 1269903) (lf 1269903)) (node (lf 5436399625) (lf 1062968270724628522) (lf 5436399625) (lf 5436399625)) (lf 7718199347) (lf 1116971880478572560))) (node (node (node (lf 92368171745412) (lf 7822203199355556839452) (lf 92368171745412) (lf 92368171745412)) (node (lf 7315365901) (lf 1098997065461956616) (lf 7315365901) (lf 7315365901)) (node (lf 8929188018558074372242) (lf 9002857882564526833714) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 138555110064320)) (node (node (lf 720655664502898824) (lf 819750793317351470) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 8707800028486463782924) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 9002902928456405270596) (lf 8389369885) (lf 8389369885)) (lf 3522881)) (node (node (lf 10537361547) (lf 8855401025763917086774) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 9003074038853966594068) (lf 8389107741) (lf 8389107741)) (lf 132506789388457) (lf 3383707)) (node (node (lf 12953329809) (lf 8117233999950018412552) (lf 12953329809) (lf 12953329809)) (node (lf 129206509461643) (lf 882806686598234160) (lf 129206509461643) (lf 129206509461643)) (lf 139104664576213) (lf 9150566924451595370512)))) (node (node (node (node (lf 1204357) (lf 95661001654296) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 945830694041813000) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611341) (lf 891820483057057840) (lf 15906611341) (lf 15906611341)) (lf 136905641238745)) (node (node (lf 1946296333) (lf 7822284264148849655836) (lf 1946296333) (lf 1946296333)) (node (lf 4362477585) (lf 8707628891700623392780) (lf 4362477585) (lf 4362477585)) (node (lf 134705007239381) (lf 8707746009480191049784) (lf 134705007239381) (lf 134705007239381)) (lf 3293461)) (node (node (lf 1220629) (lf 8043735274921919152174) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 801722100888240148) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 8707908146763358076998) (lf 942187) (lf 942187)) (lf 3490139)) (node (node (lf 121506572230805) (lf 9150548936441364922432) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559225) (lf 1044928579018031146) (lf 12953559225) (lf 12953559225)) (lf 13429788193594314408036) (lf 1134986279256260624))) (node (node (node (lf 13221568645) (lf 864791188308672536) (lf 13221568645) (lf 13221568645)) (node (lf 15637749927) (lf 8707691939896383438856) (lf 15637749927) (lf 15637749927)) (node (lf 114363102478478) (lf 936859778536783920) (lf 114363102478478) (lf 114363102478478)) (lf 68727329235005)) (node (node (lf 9731956875) (lf 7084333443002902364200) (lf 9731956875) (lf 9731956875)) (node (lf 133053390676114) (lf 7305739392490930634764) (lf 133053390676114) (lf 133053390676114)) (node (lf 119311441649815) (lf 9003056044246666379320) (lf 119311441649815) (lf 119311441649815)) (lf 3162411)) (node (node (lf 116558232961156) (lf 1116994970222805044) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 7748461254658811691028) (lf 103916399648939) (lf 103916399648939)) (lf 7315693637) (lf 3211625)) (node (node (lf 8117414155484147122316) (lf 9150666044325327929434) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 8707709972986590625834) (lf 127008023109831) (lf 127008023109831)) (lf 13577312605488510992432) (lf 6715398548333900709904))) (node (node (node (lf 13355901063) (lf 1080980466318344216) (lf 13355901063) (lf 13355901063)) (node (lf 128654538793098) (lf 972886380290555912) (lf 128654538793098) (lf 128654538793098)) (node (lf 131955422773392) (lf 129756868476976) (lf 131955422773392) (lf 131955422773392)) (lf 139104127525053)) (node (node (lf 82209907356971112272592904) (lf 9150449844055423057960) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 972885281047347212) (lf 31339772796967) (lf 31339772796967)) (node (lf 120960977617098) (lf 8560235109484052758588) (lf 120960977617098) (lf 120960977617098)) (lf 3309881)) (node (node (lf 31337759285257) (lf 1080983764853276724) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094124061) (lf 8560181044298291658772) (lf 4094124061) (lf 4094124061)) (lf 15638257863) (lf 3449251)) (node (node (lf 2214830105) (lf 972854494452875272) (lf 2214830105) (lf 2214830105)) (node (lf 7046995977) (lf 9003074050948594499626) (lf 7046995977) (lf 7046995977)) (lf 134156727763122) (lf 9150404794865009737744))) (node (node (node (lf 1006739467) (lf 864776894657495068) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 666609713886167052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995625029) (lf 8117513246216660074546) (lf 51132995625029) (lf 51132995625029)) (lf 3285391)) (node (node (lf 936836693155233928) (lf 1116988373152989230) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136309) (lf 990910674673303564) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733455517) (lf 972892981386952772) (lf 121510733455517) (lf 121510733455517)) (lf 3260741)) (node (node (lf 14698111123) (lf 7822284280641524072506) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 882796790993518630) (lf 139101174472861) (lf 139101174472861)) (lf 9150666052579048063144) (lf 105557411659811)) (node (node (lf 417827) (lf 747672308155727880) (lf 417827) (lf 417827)) (node (lf 15906513099) (lf 945857082320945200) (lf 15906513099) (lf 15906513099)) (lf 1135043461982863572) (lf 783712100156669976)))) (node (node (node (node (lf 1204363) (lf 954858784151683096) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 1062924286098276360) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472298791052) (lf 118760409694256) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16711884985)) (node (node (lf 10537246859) (lf 9298023790048298139676) (lf 10537246859) (lf 10537246859)) (node (lf 62125695639569) (lf 891789696731316236) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704738771093) (lf 8560181064089500958776) (lf 134704738771093) (lf 134704738771093)) (lf 3490073)) (node (node (lf 46731190542357) (lf 8855419035764380090414) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719529) (lf 891794094777827348) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 1062968273274765392) (lf 1990885) (lf 1990885)) (lf 3408225)) (node (node (lf 103914654638229) (lf 9298239982621621616704) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 7231952432688632627242) (lf 614467) (lf 614467)) (lf 16980517101) (lf 7084252365015470014480))) (node (node (node (lf 1220741) (lf 1116992771199516696) (lf 1220741) (lf 1220741)) (node (lf 12416524425) (lf 7748479262460251439112) (lf 12416524425) (lf 12416524425)) (node (lf 663631) (lf 118761215098928) (lf 663631) (lf 663631)) (lf 14020088513050675216444)) (node (node (lf 11745222795) (lf 819747494782468136) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 8560117989505461846028) (lf 64325255864371) (lf 64325255864371)) (node (lf 118761685827734) (lf 7748515319844572790844) (lf 118761685827734) (lf 118761685827734)) (lf 3522863)) (node (node (lf 1677910035) (lf 963875879145439284) (lf 1677910035) (lf 1677910035)) (node (lf 103366643826858) (lf 9002839851673342902292) (lf 103366643826858) (lf 103366643826858)) (lf 15638241477) (lf 3408241)) (node (node (lf 221207) (lf 74771018940424) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 8560172049193664806954) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175177961) (lf 8043564121643404345360))) (node (node (node (lf 1677860873) (lf 1135026961187029016) (lf 1677860873) (lf 1677860873)) (node (lf 3288686605) (lf 972891877848776712) (lf 3288686605) (lf 3288686605)) (node (lf 102158438020455122562727954) (lf 1098999263142838320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 974959)) (node (node (lf 82209907429036952849055752) (lf 8855392010868080934952) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93696104730988573316399126) (lf 9002893890470824935436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 120410617757850) (lf 1062968271932588092) (lf 120410617757850) (lf 120410617757850)) (lf 3506491)) (node (node (lf 10330428900450345598984) (lf 1135043453861691444) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221977629) (lf 9002956945263654748180) (lf 35738221977629) (lf 35738221977629)) (lf 1908841) (lf 3219847)) (node (node (lf 2214797329) (lf 9002641686692668473352) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 891810587452260400) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 66528305913909) (lf 8043645186436697161744))) (node (node (node (lf 9597722763) (lf 1116978477548339228) (lf 9597722763) (lf 9597722763)) (node (lf 11745443982) (lf 972858892767887372) (lf 11745443982) (lf 11745443982)) (node (lf 46734814781461) (lf 9003056040948131495986) (lf 46734814781461) (lf 46734814781461)) (lf 3178761)) (node (node (lf 5570207763) (lf 8855256906177794457646) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 8560280119092047478796) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353237) (lf 1044953873959944260) (lf 16980353237) (lf 16980353237)) (lf 3162443)) (node (node (lf 1286173) (lf 9150666026733141884986) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 118758396264486) (lf 138551150198940) (lf 138551150198940)) (lf 1117024664621449384) (lf 136352529055796)) (node (node (lf 15302197380) (lf 7231889363602151653384) (lf 15302197380) (lf 15302197380)) (node (lf 15906611403) (lf 1062950674377408560) (lf 15906611403) (lf 15906611403)) (lf 8121147479) (lf 954848888546885656)))) (node (node (node (node (lf 1409359877) (lf 100059182432280) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 972875385174114312) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920481182758551622) (lf 1098986069003108400) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8389615723)) (node (node (lf 10537246853) (lf 9150539909450900865052) (lf 10537246853) (lf 10537246853)) (node (lf 92487031301390908245950482) (lf 990868890009862156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002017000365523092) (lf 8707800052675719594040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 83418980840616371656237074) (lf 864791188308672564) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 136352328261814) (lf 990873288056373268) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892547) (lf 9003056058540317540434) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 103914386137229) (lf 9150666037728258162766) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 8707691958588081111082) (lf 1663171) (lf 1663171)) (lf 7584210991) (lf 6420223621556246741008))) (node (node (node (lf 4765048839) (lf 954868679756480536) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 7305793433487435923464) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 925777) (lf 1098992666072973360) (lf 925777) (lf 925777)) (lf 16980549853)) (node (node (lf 13892968591) (lf 1134999473396023336) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286613) (lf 7305757406889440149516) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354006221012) (lf 9002893916859104002108) (lf 136354006221012) (lf 136354006221012)) (lf 3326259)) (node (node (lf 5838921751) (lf 1135012667535654964) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 7674728321559367811092) (lf 1548349) (lf 1548349)) (lf 1941733) (lf 3539313)) (node (node (lf 1319067) (lf 6124949611188743929864) (lf 1319067) (lf 1319067)) (node (lf 5436399685) (lf 9002902914162754109482) (lf 5436399685) (lf 5436399685)) (lf 132506990739664) (lf 819734300642934800))) (node (node (node (lf 92918464454791) (lf 8855193845887406506012) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315218445) (lf 972892977360420872) (lf 7315218445) (lf 7315218445)) (node (lf 133605361361107) (lf 6936804531906789441586) (lf 133605361361107) (lf 133605361361107)) (lf 2072769)) (node (node (lf 88520417976457) (lf 9150566937645734903848) (lf 88520417976457) (lf 88520417976457)) (node (lf 101167352135846) (lf 8707754992490189996044) (lf 101167352135846) (lf 101167352135846)) (node (lf 6241869853) (lf 7674737355146901635140) (lf 6241869853) (lf 6241869853)) (lf 3408193)) (node (node (lf 3959660571) (lf 9150449851752004452406) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 1098997066267262996) (lf 68723839311901) (lf 68723839311901)) (lf 8121032745) (lf 3441021)) (node (node (lf 270353) (lf 7231790284410349322248) (lf 270353) (lf 270353)) (node (lf 15772278987) (lf 1044932977064558640) (lf 15772278987) (lf 15772278987)) (lf 112434528969722038816768052) (lf 8855364976076177129488))) (node (node (node (lf 11476787339) (lf 8855256896282189807644) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 7674593209172499939340) (lf 3288719377) (lf 3288719377)) (node (lf 64327672045589) (lf 8117414170323392626744) (lf 64327672045589) (lf 64327672045589)) (lf 3326221)) (node (node (lf 12013707411) (lf 7600923345159537033262) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 9003074034455920082956) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135028616763703452) (lf 8707908145663846449220) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3490127)) (node (node (lf 51131384569877) (lf 9150512907644345892928) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 8560118003799113007142) (lf 516151) (lf 516151)) (lf 7315742763) (lf 756683904919994384)) (node (node (lf 56628540137479) (lf 8707628889501600137224) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906513093) (lf 909830483788398640) (lf 15906513093) (lf 15906513093)) (lf 66528440295481) (lf 1134992876326060056))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080956277062172696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 891787497708060680) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611397) (lf 1044938474622779440) (lf 15906611397) (lf 15906611397)) (lf 16712114409)) (node (node (lf 7453250302387237781643) (lf 8855274910680699322396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477609) (lf 7674611223571009454092) (lf 4362477609) (lf 4362477609)) (node (lf 119311307530389) (lf 7748515317645549535288) (lf 119311307530389) (lf 119311307530389)) (lf 3178773)) (node (node (lf 14161240211) (lf 9298023799943902789678) (lf 14161240211) (lf 14161240211)) (node (lf 35737953443865) (lf 972870987932844052) (lf 35737953443865) (lf 35737953443865)) (node (lf 23622975520) (lf 9002947965552190685254) (lf 23622975520) (lf 23622975520)) (lf 3359063)) (node (node (lf 85837127663781805736280076) (lf 9150539929242110165056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779502624) (lf 891806189405732906) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 129758144315562) (lf 954842291477086224))) (node (node (node (lf 9463472261) (lf 131948911951896) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786848227336) (lf 7674674271766769500168) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 114912858267791) (lf 1044943972181000240) (lf 114912858267791) (lf 114912858267791)) (lf 68727732084845)) (node (node (lf 3154255887) (lf 9150666010240467468316) (lf 3154255887) (lf 3154255887)) (node (lf 102266796662930) (lf 972875385442549772) (lf 102266796662930) (lf 102266796662930)) (node (lf 1540295949585793046) (lf 8707854095871248138296) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3309863)) (node (node (lf 117108525670533) (lf 864793387331960884) (lf 117108525670533) (lf 117108525670533)) (node (lf 94902964506261946789871642) (lf 6936777493816350752788) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7852597349) (lf 3260771)) (node (node (lf 8117288054694580748428) (lf 9150666041026793046100) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 7674692304856976687146) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129722499121) (lf 9150341744470226436112))) (node (node (node (lf 11208351879) (lf 1080977167783411736) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 8707745983091911983112) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448465) (lf 1098993765584617520) (lf 14027448465) (lf 14027448465)) (lf 139104664527069)) (node (node (lf 44533509398541) (lf 9150422822457658785832) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716799950966136882) (lf 7305793435686459179020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626072694859) (lf 8117504244514963456060) (lf 67626072694859) (lf 67626072694859)) (lf 3506487)) (node (node (lf 14429905047) (lf 1117009263874179124) (lf 14429905047) (lf 14429905047)) (node (lf 4094124085) (lf 8707745989688981749780) (lf 4094124085) (lf 4094124085)) (lf 7047274567) (lf 3252619)) (node (node (lf 1237135) (lf 7231754255613330292744) (lf 1237135) (lf 1237135)) (node (lf 7047012361) (lf 1098997067743658026) (lf 7047012361) (lf 7047012361)) (lf 16443662547) (lf 1134986279256490000))) (node (node (node (lf 92368641532038) (lf 8855220867485170778140) (lf 92368641532038) (lf 92368641532038)) (node (lf 1351139265865973802) (lf 9003001974662858768392) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 8929206032956583854226) (lf 8117459203021131530290) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 864786790262145070) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558581) (lf 9002947933666353479692) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839492372788973043740) (lf 972891881875308612) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3547567)) (node (node (lf 12550643867) (lf 8855419040162426601526) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 801731996492890150) (lf 106115557187741) (lf 106115557187741)) (lf 136904835899561) (lf 3408255)) (node (node (lf 105563922071696) (lf 8559955857719852957704) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478159274122) (lf 891813885987192880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028053) (lf 9150666003643397701648)))) (node (node (node (node (lf 1597573) (lf 819750793317302296) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 118756382998536) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472298791108) (lf 909834881834975280) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 136905641107641)) (node (node (lf 9887580933094851559428) (lf 8043645193033766928412) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583834161) (lf 828739301008605196) (lf 7583834161) (lf 7583834161)) (node (lf 121510599237781) (lf 9002893914660080746552) (lf 121510599237781) (lf 121510599237781)) (lf 3326229)) (node (node (lf 15944596496403) (lf 8855392014166615818286) (lf 15944596496403) (lf 15944596496403)) (node (lf 94300641436780481776877608) (lf 828743699055116308) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 106994141370981130044981282) (lf 9003056051943247773766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244381)) (node (node (lf 103914386186381) (lf 8855419045659984740416) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559201) (lf 1062942977795948586) (lf 12953559201) (lf 12953559201)) (lf 16175177963) (lf 6198808649475800924176))) (node (node (node (lf 10000375941) (lf 927841584031383576) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335497) (lf 7231970428395444469768) (lf 101716168335497) (lf 101716168335497)) (node (lf 114363102445710) (lf 1044946171204288560) (lf 114363102445710) (lf 114363102445710)) (lf 68726792364093)) (node (node (lf 9731956871) (lf 7822203205952626606120) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 7674674273965792755724) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 118211661586583) (lf 9003074058645175894072) (lf 118211661586583) (lf 118211661586583)) (lf 3440941)) (node (node (lf 954848892909928580) (lf 1135009369000722484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 972878684514353172) (lf 103916399648923) (lf 103916399648923)) (lf 7852564549) (lf 3244397)) (node (node (lf 8117414157133615890572) (lf 9298239996915272777818) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 9002857878166480322602) (lf 118211393151111) (lf 118211393151111)) (lf 13577312605488510795824) (lf 6862972500923845558288))) (node (node (node (lf 13356032135) (lf 1117009263874179096) (lf 13356032135) (lf 13356032135)) (node (lf 128655344099466) (lf 8560181037701221892104) (lf 128655344099466) (lf 128655344099466)) (node (lf 1728595) (lf 134154915053616) (lf 1728595) (lf 1728595)) (lf 1139544861982818492)) (node (node (lf 82209907429028706310520840) (lf 9298023796645367906344) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 65424767508519) (lf 8117450174931155845132) (lf 65424767508519) (lf 65424767508519)) (node (lf 990912328639266970) (lf 9002956967253887303740) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035)) (node (node (lf 10330320810210796666888) (lf 1117012562409111604) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389107771) (lf 8560226080294565445652) (lf 8389107771) (lf 8389107771)) (lf 15638257831) (lf 3506553)) (node (node (lf 2214830097) (lf 8117197971152999383048) (lf 2214830097) (lf 2214830097)) (node (lf 7047094281) (lf 828760191729549360) (lf 7047094281) (lf 7047094281)) (lf 2007157) (lf 9297978747454954586128))) (node (node (node (lf 2885787659) (lf 954848888547082268) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 6789068428839538032652) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 8560235103986494619698) (lf 64327672045651) (lf 64327672045651)) (lf 3293443)) (node (node (lf 936836693155217544) (lf 1135002771930906670) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953558569) (lf 1044953870201847820) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353243) (lf 8117513256112264724548) (lf 16980353243) (lf 16980353243)) (lf 3293509)) (node (node (lf 12550627467) (lf 8855301948771138011194) (lf 12550627467) (lf 12550627467)) (node (lf 105565801365660) (lf 891803990382477350) (lf 105565801365660) (lf 105565801365660)) (lf 1080992019110461608) (lf 105557613084724)) (node (node (lf 15369314437) (lf 6789149491433807593480) (lf 15369314437) (lf 15369314437)) (node (lf 14027415693) (lf 118759604289584) (lf 14027415693) (lf 14027415693)) (lf 1117027414004498644) (lf 85765396856856)))) (node (node (node (node (lf 873778601320824964) (lf 1080959575597105176) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1384489) (lf 1098953083654111240) (lf 1384489) (lf 1384489)) (node (lf 1062970471896088716) (lf 990899676335603760) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 136904835801273)) (node (node (lf 86321394720901) (lf 8855364982673246896156) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446929) (lf 936825693676109836) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406084) (lf 8707755016679445807160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522841)) (node (node (lf 46732801155093) (lf 9150666020136072118318) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297257) (lf 936830091722620948) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876163) (lf 9003056057440805912656) (lf 1876163) (lf 1876163)) (lf 3440993)) (node (node (lf 121506840682645) (lf 9298276011418640646208) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 7305739408983605051434) (lf 680003) (lf 680003)) (lf 16980484325) (lf 7822122127965194256400))) (node (node (node (lf 13221666949) (lf 954865381221548056) (lf 13221666949) (lf 13221666949)) (node (lf 15637881001) (lf 972880882732335112) (lf 15637881001) (lf 15637881001)) (node (lf 7583965263) (lf 990906273405468720) (lf 7583965263) (lf 7583965263)) (lf 14020088513050138345532)) (node (node (lf 13892706443) (lf 864783491727261736) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834773) (lf 8707691942095406694412) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211594469526) (lf 972885284268572732) (lf 118211594469526) (lf 118211594469526)) (lf 3162419)) (node (node (lf 1677910023) (lf 981890277923356724) (lf 1677910023) (lf 1677910023)) (node (lf 103366643826842) (lf 972880883537641492) (lf 103366643826842) (lf 103366643826842)) (lf 1908965) (lf 3457393)) (node (node (lf 221199) (lf 107756703440944) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 8707746001783609655338) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507057856721) (lf 8855220860888101011472))) (node (node (node (lf 2751602697) (lf 1117024657037197336) (lf 2751602697) (lf 2751602697)) (node (lf 7315267627) (lf 8560226073697495678984) (lf 7315267627) (lf 7315267627)) (node (lf 120410953392339) (lf 1062977062656868400) (lf 120410953392339) (lf 120410953392339)) (lf 1720442135784570942)) (node (node (lf 79724190736521) (lf 9150539916047970631720) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 972886380558991372) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 1098997068951617596) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 10330428900450345582600) (lf 7600923349557583544374) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311925) (lf 990910675210174484) (lf 68723839311925) (lf 68723839311925)) (lf 7584161895) (lf 3375485)) (node (node (lf 4362346521) (lf 666607514862911496) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 936846584397054000) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727329169461) (lf 8855301925681393827856))) (node (node (node (lf 10403029131) (lf 1134992876326256668) (lf 10403029131) (lf 10403029131)) (node (lf 11745411214) (lf 8559955859918876213260) (lf 11745411214) (lf 11745411214)) (node (lf 64327135158293) (lf 7231970454783723536440) (lf 64327135158293) (lf 64327135158293)) (lf 3211529)) (node (node (lf 5570453523) (lf 9150404811357684154414) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 9003001976861882023948) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832803997) (lf 1062968272469459012) (lf 14832803997) (lf 14832803997)) (lf 3244363)) (node (node (lf 15944730714125) (lf 9298276008120105762874) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551351550108) (lf 1044926379994775590) (lf 138551351550108) (lf 138551351550108)) (lf 1925227) (lf 1080969471201902627)) (node (node (lf 15302197380) (lf 7305676339897124077576) (lf 15302197380) (lf 15302197380)) (node (lf 14832722061) (lf 1098979471933243440) (lf 14832722061) (lf 14832722061)) (lf 8121147447) (lf 981870486713761816)))) (node (node (node (node (lf 4630585349) (lf 105557411659800) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 8117369107938839773192) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920481182758551566) (lf 936857579513495600) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8389615707)) (node (node (lf 702640716170477700) (lf 9298113862040845713436) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 1044912086343614476) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834291348) (lf 9002956965054864048184) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3522845)) (node (node (lf 83418980840614172431630340) (lf 954863182198259764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1116998273120780456) (lf 1044916484390125588) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1990891) (lf 1098999269853921372) (lf 1990891) (lf 1990891)) (lf 3539297)) (node (node (lf 121506572181645) (lf 9298239990318203011150) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 9002839863767970807850) (lf 1728707) (lf 1728707)) (lf 7449731119) (lf 756683905725431824))) (node (node (node (lf 9597689991) (lf 1080969471201902616) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 7674728314962298044424) (lf 1400875) (lf 1400875)) (node (lf 663569) (lf 118761349333040) (lf 663569) (lf 663569)) (lf 16980549821)) (node (node (lf 7600842263877932630150) (lf 7084369471799921393704) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524332597) (lf 7674692288364302270476) (lf 64325524332597) (lf 64325524332597)) (node (lf 136354006221012) (lf 972886383780216892) (lf 136354006221012) (lf 136354006221012)) (lf 3375413)) (node (node (lf 12282159251) (lf 1080977167783411764) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 7748515297854340235284) (lf 35738222026805) (lf 35738222026805)) (lf 16443547845) (lf 3178869)) (node (node (lf 1319063) (lf 6272523563778688778248) (lf 1319063) (lf 1319063)) (node (lf 7047012421) (lf 972891880130478122) (lf 7047012421) (lf 7047012421)) (lf 1990771) (lf 864770297587728400))) (node (node (node (lf 92918464454789) (lf 9150341751067296202780) (lf 92918464454789) (lf 92918464454789)) (node (lf 4094042125) (lf 9002956938666584981512) (lf 4094042125) (lf 4094042125)) (node (lf 120410819158163) (lf 8117396152626348228658) (lf 120410819158163) (lf 120410819158163)) (lf 2040049)) (node (node (lf 114908697043081) (lf 9150666016837537234984) (lf 114908697043081) (lf 114908697043081)) (node (lf 101167352135830) (lf 9002902897670079692812) (lf 101167352135830) (lf 101167352135830)) (node (lf 68725718605853) (lf 972886384317087812) (lf 68725718605853) (lf 68725718605853)) (lf 3440961)) (node (node (lf 6107144219) (lf 9298023804341949300790) (lf 6107144219) (lf 6107144219)) (node (lf 4094074909) (lf 9003001981259928535060) (lf 4094074909) (lf 4094074909)) (lf 108807751488355205487820840) (lf 3473789)) (node (node (lf 532513) (lf 7305577260705321746440) (lf 532513) (lf 532513)) (node (lf 13893197963) (lf 1062947375842476080) (lf 13893197963) (lf 13893197963)) (lf 112434676543674628493180980) (lf 8855391997673941401616))) (node (node (node (lf 13624270987) (lf 9150404801462079504412) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 765688905688498188) (lf 7583703087) (lf 7583703087)) (node (lf 64327135043605) (lf 8707709980683172020280) (lf 64327135043605) (lf 64327135043605)) (lf 3375377)) (node (node (lf 14161191059) (lf 7822284274044454305838) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 747678905225494548) (lf 66524816023605) (lf 66524816023605)) (node (lf 23623073872) (lf 9003056050843736145988) (lf 23623073872) (lf 23623073872)) (lf 3162451)) (node (node (lf 51131384569869) (lf 9298086860234290741312) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 801734195516145706) (lf 516143) (lf 516143)) (lf 7181262891) (lf 783705503086870544)) (node (node (lf 88859811120685952419553314) (lf 801715503818473480) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027366541) (lf 936852081955274800) (lf 14027366541) (lf 14027366541)) (lf 66528306077753) (lf 92362466721816))))))
set_option maxRecDepth 524288 in
private def p24742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fe0f481fe840307a4100426d86fe09b216ac39507ad0a7e1be82d483db07b414f46e786f2349a1c2c37907090e8e1c983a288a70e5c2294451872e1142372c6e70dc91b5e37386d68d931b9c36446b58dce1ad234bc6e70d2d1a16373868483771c740dd469d8e3a1a7237ec71d0df91b6638e870c8d071c7434146958e3a1a52003c6d9000d19f636c867c8cf31b6433c46bd8db21af2337c7110cdd1cc639c87368df71ce437d46f38e721bca358c7390d611b063a686c08e131d34384472b8eb61d62368c75b0da11c2e3b2870a8e0f1d9438346f98eca1be2367c7650d9d1b0e3b286c28e531cc43a0470f8e8e1c3a37bc7470ded1c863a987208ccf1d4c33346ff8ea61bfa32bc7690cad1c9e3b386568a1f1c9c28747258e4a143a391c7230a1d1c86390850e8d431cac28746718e52143a0ddc6a10375001e33880068cdf19bc00346698cd2001a333c667000d37e61f3842308310c9e1bd832686530dec194432b86f60caa1eac39507a90f661ca83d888ab0e5c22a43a783be140a1ccc399074d373e04d8dce9baf0e7c6eb46b783ba1ada6fbc1e51b49366e2e58d9a9ad70e4c6b54d7d808a35f26fac5351aa137ce2798d489aab00d46aa43e7873a0f9a234c39f08d10ee61cd83b887770e6c1dd43b787360eda1d9c39b07650ed61cd83b488cf0e7c2334de38736378a6f8c5411b3d37be04d8da49bdb05446f5c7170d271d343494061816201826f4c51b0bd51aae3a686aa8d8b1d343624de78dde1d0a6f2c68d0e85378e02785510775378605c80b5002d377e58e8c0502f22a72676c28905161f5a5a8cb5108ee11cc5a04b5196a211fc67642f5873e0bd26eec0b104ed33be23b8cee9bb7138c45f8d1b83a61c7c0c2869f8dce1a7a0c1c18504ca060a4aec1df12b90e9e01683a699f7153c2b84ccf8e2e1d2e3a6874a917f074c2718502905b20b445f880305e6200245fc30b05f222fa416c30d05ee0c2441649e593ca05f40bf89ba93cb27940bc89ce8adb153c2b6446596be33ec23a8d1a85eb172c23242ef85ea0bba65ecb39199e11d465e4dd9983a2c8c23a8c4688cb0424232495d8a06360469f42f585ea0c1c17888c085eb233417a895c85df20d440482ef1081375e07f8466853b07b414e4dd5873e03fc2324dd3873e1192396c39b0a9a0eda359c72d0d653746053826c9b9f07841b584fb1b9b059c0d54dcb8b0a02141274dc98ba618d2562c1e307212a062a081f894ff29fc5468a8104ae2b12546cd2904a62a3253fca7f1522096c5504bad84be2eb26e3cdc719ea0f1c66f4dc7879a0f046844dc59562053453a4dc384520b7c10a40c7818e28040628a8e818f031c06489c29b8334ec6e08dc3123a0c2c4914dc385e20be449d4dc19a7620a440e82f3103d36fe01a81289b7b2db410f8c189b77008c6dcc52d07451bbe38886ee9b57150c6d54db78a8217aa346c7110d1936d601881f09b6700c40fc4db18c9636be24685ec9b5b0e4c0bd8d6b0eaa1bc4347c6d90d1d36ae01c81f49a8b15446a24da98b3a0dfc14280a704d5369e3ac875b0e69369605880ea870f0de40ef835b070d368e2ce8da18b1616ba35bc4430a0903be3a986b681d303bc0e080e89b3f00d40fb4d9d8166039a6cdc10908d10b461be82d09b3314dc0fa4d7f86f235fa6cbc39b009202f41dd4d95806207d26c9c145002e058c0e44d918db6363e3b286b29b1b1c5434cc75b0d31362e0f28d89816203b26c3c0bd0859117622e84d09b0b077c6bf8d838a0a3606371871b8e3a1c6a6bfc1df071135ce0178d57002d324e2e58109055506be05881e501c906b60d681bd035d1d5615d847f01e6048228ec0810a3a1464128816b002d19de3aa8676991335cc6498a290a863222348c7070eca1a42644c3cd191135f628b8511076d35ee314847d0bbd324e29e8ca319262ac41318bee9af300ac0314c93992600ac2a18c89079235b464c472f813e06240c981c88dd71bac3a3872e9aef066406e809e9927011464983bf0a8632226bac14705bd35ce29b8ca09ae3004400580629adf00440058d6d81be018a6b5c52f004a11fc1d14d6988ee03d40904d67828e12ca6b2c3970b8203d422a468b8e621a2a6b1c13b0bea05543a7c6050d2a1c743a74d61892a04aa6afc1c104ed35761be81390bee0b4c30286c30eca1d22098c53703e504ae098800d025501a603c809e80cf01a400480669ab718442b54d598252355e07d80f90391355611481f08d531adc3a9873e8ce719cc354472d8eca1cca37ac7530de91ab63a986ac8e07027c00a81288cdb19b4381466b8cd61cb235cc66d0d71354e2a181f88d4b1d543524d518926353a351c7530d45353e1cc83a69a9b1c64340c7390d0105160a08145002d352e0a1813f002d35260b484d09a8f029c14080d29a8b013c1094d43888a35061ed842c8eaf1b3c3b287569a7f0de41c34d3d81fa0aaa2f9c05d00be005a065c08d019517b62f985150bd934ee69d8d3d060a0bb44164d3d9a76257417588409a770bfc17382fd10692eb61318255175925b61a3896c9a7316a42d38caa9a6f149c2ff85d89a6b07040e281aa9a670efc1e68a4c9a63146c15182149a5f059c19b4d2d81fa005c29082ac9a5734ac2d385a3180d34ae60485a919b1011e023804b039134a6132826104b629fa693c1df0709) (q (ReplayFast.packedGroup 6 0x2a02735c3410ee539a612e85ae9ccf360c1328c530b2e388e01a81f88cff1f14717867f12760e1e30d83868cff25442c587c5011238bc33f8e3b021e078c5628dad0d6e1c5c38c844d0d8a1cc405e85af0b6609dc32a855b1176248e17281fb040a248c414813905a519fe33f88ec9b2337341a0892c8e670114031467f92a21f140538e3b1cce24ec39980d11cca388c33f8d8f04b636a2399ce67127616746c885af0e661cf46c786e51b52096469f4d9184ca097469f8d911b51399e32e89551cce02242c58e649ccf19744aa81e31b5a1adc38c87311b4536b608784d709b636b40d54e65814e16746bb4e638cb6255272cc4e50a0938ee43a87c51c7624ec72c89550cb60d643e28951052e073c3b94e59839e0d74272828d1b0538ee71d8e4b8cba255271dc31302b538de725815486270d941894e2582ba0db6310832a821f0db4219810f1c6e389239ac58304950db672c893b06da043c71281e10e6a1dd404d8da501d203ac476805d00be0714056801704f638ec0d38c37024a03fc4a38c3308de11b461e8c111cc314fc6a74e3b821e38940f0836d013636944768e59127620a40eb827b067a135c6c1436d86da112c712ce3b1c491bce37987189c4b1f147128e591cbf0a3449d4e5d840a0b8472dc1c704ed389672c893b03ba389272cc66306d9395e02a80d286db254421e810f1cae0db472d4e3982d238e272bc95512a2395c72c8e5b9276077c30d893b067a0a3c69f4e59821e162c72c8367125a188404d81e1067a396c13f88ed016206bc029882903b2141c38b87150d261cac31b84db129e05a40e481a7026604340a74e5b821e162c1b3892d067a38244768739088e2504414859b03b2383670685ae9cb3043c1b3892d0c420cf426b86370ec21c6c27f4e5792aa254419e87c503ba395c49d82970ee5395e087833d0eea0d9c0f1892d0b160a443108e0911da37f426b84e109b6251c4a781691c4e393a72ac82905ca0c5449181391ca7077402a8e518a0e37ac0aa4e4f89a613446e5845f1bc209d2713c09d024e069a6fecdfd0d6d043e0878e4d087a043c7138e4d8cb62542713c10f0cba24ec1478e269c9704e44914e499052391e02a80d51c8b35342834e27821e21d419e865d0c3a24ea712c33d0ee7186c69f4771870a382c0aa46b99a960b8230ec1d11c52186e371871b0a0d143e05584208627139470e410f92aa21d41bb8375021e056e3318950821f10f419e84e51c3a1f140f2858b0646074c28287170e2a1c6436286990e561cc431b86390ca2194c30e861f0c3616bc2d5894f04fe05cc47680b1039204cc293838103a61dcc3b885570e42143c36586b904ee1cd410b833d03f60814491829f05a607b4189810f02b6061270ec1d308860a4404686b71c3a1c640db868101a1388e14080a71a7e388c06847638c6e1a7e34f87628e6b1cd432d8e451c4e24ec0ef873511760cf41438d3f0dc61a0c72387c51c4a11144a080571a8d391e45d893b050e112c7124e459c8a38ec2198e3783c2026c07580b31c6d391671383769c87010c1084e3b887e1f1271bc435128138ce6fe85049c4f198c39a4e25927638dc45d494b8276055239ac8bb067a254471d87351276199414981df1a7e0dac37186db0dc224b434186cf0e62252c71387c492971cd471d866506d624b404d81e11c491cd671d895111760cf432e836712aa24b42c5828b0c4238cc2ad85b30e761cd437e872b0c6e135c27084db128e253c0b484d109a6115c1e983db129625041d5859b0839390629e81f29c7f05a42694e3b92a222ec19e887503a638ec49d82931c521b8c38d8e3d887a141a71dc87503a6254445d865d12aa139421e85050b1638ea265c61f099538ee19e87150e321cac39886370ca60a2c2d74e3987b6134a70ec1d31c39387e70f841e9c6f20a4190830717d538d61ef80869c1318846d1859d04821ccc6c786cf1c1209aa719c1e30866110c21c87c5128202cc718c09b01d538be0ea88289c5b0f6c715c17309a538a60e88d3e9c4f110c02b855b01aa034c2d885b304ba06dc329832a9c4b24ec19e81df11760a1c69f86e10e621b6c6c789511c4a03ac703c433088e381a712c0a1016223b42ce824104d5388e34186e29c4300ac0fb4e1f87a6105a70ec6b71c3736340c34e19816209d26c1cd831a7d385e2cb81f29c2b14cc2b84e1382ba061a708c6e50e79383e0158d989c1b380c2834e0b8d2a1b8a704c1b70655381e4a0855b0b3616c2702c5051c071c6c39d4d5d9aba034a700c54103e519b633686ec8993187c2644dff8a0637f631b8dfb8e561c526f7c6b71ba335340694dc38136069a6dcc0351b3136b60b4894e9b0b123c0954d7b807e01040e446718cde19c26bbc0d10b5e3576342873c9a8f02a40694d27805607c2676c4e50a052a362398b12905b270450a825d13e11da654f8c5704ba2e323b3c7310b5d1b5e36b871e8ecb04242e582ac8eb728542968a04825f0024009812e8eb30224074472f805e1cba3aacdc304211d4e5a88cf88e9b097c54647478a5635ea1bcc3791b091d0617c8d5c8197073c065473983c637ba39bc28719d90dfe1bf8dd085df20b4177471d872636e2388c0251b591c360138d7687af00943aa438986f20e22135c37f04d5090e0f5824286fb076c6a342d386fa0b4a101c1e90405) (ReplayFast.packedGroup 6 0x40c0e44e89805a0192728c1d91ca13a1e2b285bc9d0b075c1ab82fd070939a60b381c8874b13dc04e83a5083138ee02a8e689a6334c471d4e8389ee389c0b180169b2336441264e81813603a273fc435133938d605e842e8c47059405b8e34865706546ab416184820d0431181611a7e0cac36886dc9cfb160c1264e7b849a01f403c80ea9cf3077c69f45758b9217ba2b9c5730a2215d26a6c0a9039e10ec068ce591a9a0342107c0b9041e09da722c1dd01a739140694e778a7217aa73ac03b040539ae02a81549cc7044c0e681849c9b187c31b4dfd850a16ba6d6c02900c50b6e09f82da883f107c37dc6fb0e31058e0b18125034d350e27081d91a85360e0a384b49a87140c6fd8634998f28541e08c2892ab378413b439d873e0e742674951817a09da4a7c1550372034a4a0cd871b96102249dc3e102e2134a476c013025122ee2eb8b5c90eb0c5472e469f8d3e061a3b3c4e91c591d8e0ae86210ec6061a35bc58b0522110c35b8dfd0e32194c3b346718076152433847c5805e027a39cc20504e51b662a8804f0771102605e8274845f19f4378415b8ab6089a087c05303f6155411e40a18142331c39c89508143331c4a88e6302b61f14050887503c208bc04d8dac81433934272822f02b61f140e0810f198e2544331893b0db202844a080dd04f60a1c47688bb04ee081418e8dc1144631f420483cb18ed25060ad87c50382331c4a8866312761b64050843301d209ec14388ed117624b61158276845f056c3e2810f198e2544331893b0db20284219892d04f60a1c47688bb016209dc0768205046608bc6e085bd081a31f2496c15b0f8a331c4a8866312761b6405084331b051b6673586d90e73198c49d835b1cc51b667358e630e7239d44a080b3014210cc735842d07a624b44aa810f0cc624ec0ef8d3f0dc61b640f0809b1a8606ac6d6894f02b2132a73ac435014139ae66389509b3b026c6ce4955925a13ec4aa8e6b198e2544331835b127539c60148d7b002d397e6fd8502925b24b4726c955198e3932496c92d127639c443a810f1cbd39ce0e280ec9ce324b449d887506b239ae26b892d12ba24ea6e6c6930dbe0e226c8c5850859331e21e80a0925b0284331843d12a11ce63e2815b887e0286050815b198e078439c892d12760a1c45d827b11da02c413b822b01d9360e6d2827b11d924b639c815b198e0784050810f0cc60e444a8828b04fe22ec47680b11b22362a3bac1df1b051ce60ad8cc703c20284087877517fe1ce449d835b068225544968167066e0ce46e68091012e19fc12680b101da07246bd8101002d37360b3833703c203a46e681a509f200a46bbc0fd02591ce608780a117fe056c66381e10cba198c4aa8951069e162c4968c3b02ce0ce42c1809b0e72093405680ea998f331c6bb865d12760a3c7264e558a2609326bbccc71ce221d2663c95510ea02840878d7706ca13946634d7790ea02840878d770142056c08783651caa1034665858b12a216f4733c5371b6539560748abf04c6332c725c02b1c5f14f40fc4d7786ca2ffa14ac69d0dc5056e3e280a1021e056c49d828d17fe0d6c4aa865b02b624ec3e28951021e02841468bff06b221d41a0892d02ce0d6c4aa8339052a01e433f824d011238bc733809d1c9616241fc8d871282166c0548d769c972a04327467f8a2636ca14ac0a1021e0a345ff835910ea0d6c4aa8e2f152e099461d8e670b2e388c0d6415b8f8a0284087815b0cba198c4aa8951052219fc2c58bff11da30ec1a7892d02ce0ce4123853d0b31056e14a815a9c6f14dc11b8d9e852b21d408787c501420a445ff83651c95028614a844b0141381e10782a1002d248e0b181650be520a604b8d9286db05741b6461d82c6059400b40a18142076441440a192a2028449182950c3a21d404d810f158a0a2c13f88bb11da02c40d78d91845e09da30ec61d12470a3c49d461d852a19744aa84e51cb21c5c38a86c50e56043c0f2865d12aa0e44145827f06ca162c45d88ed0c6e02c4328892304ed0db61a8836c81430a54223894112a2364405080ab11da187443a8295013607840878e071276399c6e68e6b1259381e14a809b03c203940878ac50cba25546d682770a0a08bc38c88bb0e62381a30ec295088e25046c880ab11da02844a8861d052a043c0f2865d0722255472c82770e321cc47038229117536464a88e55052a026c0f0861b021e38dc49d8d3f1cce364271bc2950136078422389410b36043c562865d05ca25546d685050e2e1c4c38c86930df21cc421085b11c0e0f1c45d83151c6e20a2734c13902a939564a88e5510ea043c73489551ce3197430ec93b06b21872734c4e506ca301272fc4e506ba301272ac875052a111c4a0859b021e135c20183fb0a0a1c4c38c86f90e6210842d883bf17f2305454981791b0a2c4a71dc2d9055536a60b383388cff077428383878b3a029c38987191b1e1a043988da91cd2034214ac3870f8a0a543318e5e852b0e1c3e28e3b021e254414b8295127622ec72a8ac4870f1f1433f8663127638bc1c38e629ccf135c27d8d8306b62552724c59f083d09ae2cf826a928f078c6e6467f8cfe1f147178e488cff1f147178e3b021e022433f89550cba13ec49d81ad1cce39ac49681671cde0fb42cb84d3129e13644a3812703f139be3278e6d806a))) (q (ReplayFast.packedGroup 6 0xa1c13c89029f433e8439b87a49f83141c38b86930d8a1d2c16881510576180a68acd130b4a34527dfc1d90a0d3cbe0048f2e9f7b063c04f4703805e1c0a755ce971d560e12379c6f30a0d3eee03c82709f73068c24f4fb7867a3eba7dacded0a0d3ece1d584a69f37075c7cd4fb182a206d40c04faf83be3e6a6c0c1c701c9338e1e383cd19c50e9e1d38d810dcd3eb664683cd14591c0e0ce8702968f005404f49e993d20f345a34fab81360dda7d4cf370a0d3e9e10282e09f4b183c2614fa38bee18127d0c28d0512232a7cfc3cb19913e760f0809b01c93e6e30d83848b571c6439885aa9dcb3b9477ecefd05fe0bf442b4efd81420c2c4134ee5932624e4182883e979b2f3415f8ee482433bf40904f99837a07140724f9783c206927cac3bf15793e4e09d8e509f2301141db4f8f8b863e3607981ec9f170f344e94f89879a2aea7c3c03503e13e161e68ad29f0707840724f8181e63bd27bfcabf04c6332a7bec01104992f0e7be826104a62f0a7becccb04ae2e9a732c2851cc90e1e14883869c8f07547234ef78a4e3bda273c46d09cd3a3626d8e8c883f10ec20f46b38b3a1aca698c04b1a6138ee0ea8e3a9c130d3c7044e53887e394a745c4711d153dee01183a29c4f13dc7134da384fe368a522c143148938a61ac8e289b3b111c6ce4dd5890e375272cc1d31cb138e62788e389b770e4c6dd4f79837a07140754f7786e23dd61bb816706753dce2a18db29ee309dc1244f6f805204b268bc4ed1a2d0b462fb82d09edb14dc11e4f0780f201d413a44218a0a1bec2104d1788ae3522683c02d00c5338602683b4949b29341e583c519bd293652683bd148533760e181bf034d118e009814108c51f7621f843d086a1f72527c4f709e2119a525c0490391291610582e0947f078405781c8947b28f451f8ce1078e293a51fca3d149628fc1e18a44947b337451e4ce9846a019a66ecce119ba293a51eca4b1479337667083cf19b9293e5278ce899c30f2c6704d059a0a0efc1de8d169a0b343c1e48d0699c30f341e08d04949f0f3c1e28ce09497293c52b83bf1495293e1e483bd149d383e11c8e0e8e1f02cc0e447019d22051c24284b489cf131478384e70e1e1c0244ec7fb022e22727b5c4e316ad3da67b48f6b1266044c41e4f6b8232045440f4f698fe621b408b888c9ecf3b142de4e29851e38a27b2c079049d36760f08d9c9ec7074c0c24f6183a6061a77fc2291c813bd62e1829c9d1703d477f4d6d8b9217aa3a4c0271ad91c1e74587070e91115626284551de9019611a80649e0715047814d538072354a7afc22b1c413d761608ee49eb711dc2ee4f5984563aba7abc01305553d5611a8f2380563c8a7a9c07904993d462888e229dc3068409541eb83d614947704f4f85560cea705c151135f382c1c248a9935e22a27a6c5d5135126be26e89ae9e9716541bb4f4981fa04a27a3c583049d3d160ef83891b020e9a4d1c9a309ba22727a1c43b015239127a0c0370a76353a79fc5830b313c1e2628f069e7b03f41564f3b8a823ce601581f89e6f333c3024f358a26093a799c51b05553c3678686f09e6302142c283e69e5f004404f4f2d8a8236ca795c00b03f13ca619683709e4f00dc249812c9bcb00241da48559bca177a3fbc7f709ba139442a426b815609aa792c5051c07380c2d8499b886a266a791c04300c93c8607f84689e3f03f46df4d9b873e366a78ec53d1c453c6e02283b49133227c26d88989d1f05cc19c47f79d1e1fda78cc03d0401143630b857088ab143422a4f17865a372a78acea307cd3c4e196824e9e23197c26146a580e215ec16a46698d4a19a2787c7051e1b1a3c08f4f0b8c1e36c2784c5330b8e18342f74f0781ee171422a4f058a7217c2781c60f0bdd1a2e090868b0dda0e8a780c51f0bd13bfe26284548a17142c14e4efd8cce1a1a77dc2f30616203a77cc4730bb93bde2ff85dc9deb01c426283d882c309ec0b04ef384fa0a344814ef1850a0a5c4094eef8b8e374a776c60d0ad53b6e1258edb049137f606f8dac8d670a146fe86b306fd3bae14b828511fd3ba629c86470bd13b9e39485dc9dcb17fc0504ee38a3e17aa128c585010a0942770c57d0e4115fe2bf82d49dbf1e0c17987849dbb154402782149db7146400882149db301141dc4ed7895212ea76ac8f105f2204a769c5c70bd137d601b8df49da3264c17c895a9d9f00e42a18d4e9d9b047c6f285dc9d97112c0754ec98a6e07e2763c939050223aa762c53d1b653b0e1a1892e9d8300540964ebf8a6a353a75ec5330bdd0d16436886b068a21da6eac4a91ba93aee2548eb98a9a0ee275bc0ff02590e6629f849107313ad601b8d4e9d6714fc1cc4eb18b861772757c02b0a8207da6fec59d1bf93ab61ab83849d571b0c36d44638a360edc23184b68c6f188431b4ea98b3a110414285b09d4f07042164e498156392220fc1dd0152107c2834ea5813607840d54ea382e61342750c0ad015e005a74fc4db0a093a760ee843f0a0d38961b282411c493a6e61383c118311d8e1a887628d93141c74b86c90e3d35ce03c8d729cff10f473f4897887a10d444b4e1b83a6057c26e8e1b0a053a6617c81069d2f0be409c85f705a53a560be817f14e93a4e2c586389d23051c25b4e8f89b61ff2746c61f1c653a2e2fa8602820f04e47284103820e) (q (ReplayFast.packedGroup 6 0x3482673c1df03a607643f94a5599a632dc1e68a36949b293452a8ce70782340a689ca5519ce0f346895027802a0ab26c0c1bf1b01341600880090416352c0284c63856e318a62ecc8116520aec62e492b903e1fcc1b1884291df175480e885087370e6c8134889867e0d541ab8888910f06fc81b45218b9241120e8c0fd03a10a564a9835d10e507462908ea0830307441aa8d05052a0602290c52105552186430835d11dd0d0e4438873068624aa443c355067e221a826c5c91b6d2f1e03b807503912bce5798255178d412e02483b6a09302040e450479f460852739c1bd1ce54116815849aa06b0c1445b4e25879a27326a1c43512f12c2e5848b0b0bfe2c0a456c45909811ee60df90348eaf18841a78d428c6f139471286370daa098c34e8e128d7f22b413e828d102518de1b28e250eae18da22ec45d0f720a34482445d84fa09ec3ec42c78d7e0b1a0b9c17308b9410e0448f98a08313a4751503f85f22392808c25715153fde05c82769feb362c20281ae88bb13a422e4ddb806201a25c9cb9304c2094c5ce4b939726095c63f4bad975a29fa45fc8bf036a04546ed4ccf85f2333a0a8c4e302a13cde28385f51e6d2b8e7fa828b15c53fce7f990109fcb3f947fb5017a02e0a2c14887a88df710d41d585070df6143a682c1d106aa0e12675cd0519d50e9e27083a6a07b13ac22e503b9b2a07d401580e8a073044c2728150a06f071c0764163813613dc07480eb1ef2058c0d380291d4140d60e380ea9bdb112c0744ccf83b2141c6678deca0670edc748418583c202cc04d844701d505460e685030e2e1c543498699030a0542328c5d30ca2140a818c0531f3937ae6f5814e89630bf40eb84b0801f003c0fc502f85fa0282705c205062e3e12258c11306aa382a1cdc39f073612c2816cdb301d140ae1cf85cb0a4540a61028d5e9f4700240fc4ded8d923a640878fa2917f076408a8ded117d409e0a284b4a04b171c2f74421875210827b0c593204102fe05f81c89b9313bc26946518e2e1c543a5872b0c0619446e445019ec21402811c07d0499408622585bca03f344c67383bf1a0540762e885d31045406e2eb80a0a01f1d2c395900e9f370c2c7cd500f8ba6403a5e0c4c11782130a1d3c357074d324664d8c91077e321271fc483096d34166828cff078633925e0c4571d2122b63bf827b0f091ec60b484f109a513ce2798e3e8f3b0cb41254279915a1e7414382790f611e76456879d04f61e82456c289051a09f44564bb397820f345d94e5f828e0b8a252ce5f0c7104f609e84a4a0330d7c2e98dfaa023404442e501791c20a243f45015a02e40544395017822604544a25015822e226a68dcd1b0a09404e13f82910f55404614487989fcb0a2c7f2487b9f8221ea7b0cd8d1ec1403e31986510c053fde46f82890fcd2b8e7fb8ff495931e6413e88669397272c57183cd159140360898150a01709fc14887b8a01309fc14887ac9b8f10f46e3489d82262272718c1e11c6125a641f828d0f111a4618582f112d105563488154a00f13941ae83a699d734146754e1383a60d3470948538ff2386c42950058bea129a364c1d90d91371e2ac85aa9a67371c69947418ab21d02801c35f11214006800827f051e204a800c83f04f6205a7ffc3cb19753ff66ab81489ff702646a545ab8b56141a4d7c1d702260d544d78152995318bc3158ca89ff3130c22b84c09f9705cc0b584669f0b051c1704ee1891e3b8256ec3c115b93c664e98f8515f1387e57c8ff915a510761e9841c9a1b2be44e983c715b91d865348cfd0782343237ecbc913fa0f345db469f8a963c6227fc71b0dfa13fc28384d70366387a34dc1051f9518060af869f1c99055e2e9869b0d3a1d2c3b08dc90c721944300415382ae06c40a94ff9877e2b720c2c1b503093fd67fa88b893d327a45b04dfb89ca39646fd8e928c0316943004ff785121f0a7fac2910f3d3fce14582910f1d378e6f18d9704e13fc61e48aaa9fc71e0c1488b7c9f93130c2608481096d3bf67f88fc91dfa3f8a7f8c28f05223fb43e482ed0f7d3fbe14782910fa53fb614782910fb13fae0b585f29fd3068c1bb4fe7922e09f43f347839fce3fa43c082ed0f053fa617c83050f793f9e3e680a105d61e2a7f2c7a70522237a7f1c99305da256a7f0cab904c632ba7efcfad04c63bce4e18ab5079a2aaa69cc7910efe044c3d54b7d96fa028449082f9104d2df65be830505da20ca5bec96905d6215a3d1c7a508721e8a4f7cef3051e0a4413f87b0844334e464e85a51935086e4488e1b131d086610c8a2b043627ba10cc22104322df27d6cfad19551dc60eb87709fbb246413e87e89f7b01dc7de4fdb9eca0d9c0344fd1808212da7d0cfd1052209fc145879c8e6f3e8439b828f05221e827ecc2351a4d3f0e7e1828f04fe0a2c4564fd782e60cea7e1cfc3119609ec4584fd5809e084271dc43512f51d3e2fb874f1c753eee05a8fba9d57075c7554965827604e44b24fd394ca348c1e68cf89e9b174c7a64b6596ca098c53c4d3394c234cc5214a6b838a09da529ca5314d60efc5244fd19fa21e9413c87b69fa309f414488b09f9f1e2413e881691d71f0c13e88ea9f9b013425683b89f970cbc1564fc992723f1e14687c29f8b24e413d88ea9f8307647e04ef39de61f5c13d87b69f8317dc09c8fc09f87) (ReplayFast.packedGroup 6 0xd2c0b850498492380e03e904894830a142ce88550886380a1c3c85508860e1a4f5c9eb148137360a981d71b990a7607b829ca12f2be42ff8afca12b158c2b385229ffb3ff40e4422f845e023a83dc41120f61062692c52d0a5214bc692500f8a32144c2b546699b063f547c242018cd2080270ac015001604a25a5c60d1c291b0e6ab8f6e85a32d2c536817d15210b1e24e84ba85370bfc1c286df201e1b720b8c2ed053618842e982c70d861b3c168416d82e205b2849c60d098542460f28390a11f423c21743e38a460f8c26945e98a6617a20b6c16d002d1d3e17c874ea11f071c25b4733816610ba016c02d0e65353e018809e806700cc6a7406580560192846c2c11ded390e5e380dd1dbd388607f8016853b171414e4d078b36138c21c8f24976338842888e4295eb013c8464ad9808e08524facbb1176a0f1c4fa4ad7959a2b5c1df8aee959f2bd456c83c7077e273c6838acea11b15441db508b80b2015c3c0439f873e116c6f0508784ee421c13950898a32144c2b8501b8ba2406a843c0b5049d421611b8130a107073c1b2808d030d17c62a085f0a1030d6c69f507f8a6215aa802c13b200939ae0ea8e6aa0fb19542d8485583ba110c283464d83c23e5c32681a6895f12bc02683b887af14bc1eb85c310a926be17e89ae9d7f00cc75f504f941e312c1e68c149dd73bac827507b8b020f9a83cc3c118393b1e5f88bf50c522fda14bc2971d8d333636c8276996b156445c4b4f93560eac4ce41db83b634fa51accb5199a0f3451a4b3d967a2d3a83bc5330ad6146c75e4f018a723c042cc5075940e3fbe2a6856a92db187c31947d38fa60a347f747d3a0ea1f4a3f3c28d0fcd24a64b68353068224a24b6c96d126541d614787de9fdf3fbc4c250739fda264a832d06518293f1e7e3893905221efa7e3c28f1f8d343e6878c1718aa11fc58e507188f6304a837c5110a321662836c3b307720124216506b982e0f34508506991ae156446a5067982e310423a8b1c886f073c1b2808d0c010a4e149859b086e16c282ec4f50c9d186e21e905c824734ac5ff411d83be186a000c12300020472830c54d0add3c960e98f24969705ec0bf8b10967b2cf41df8b4a992b314461283bf182d32462ad85b28fe332443f88c8b077a3252698c1011a6105860ef81609c1309fc704450f8b3e143a7eac5511fa9393e1b58d2e873b0e747274fd197e62f941df8be69c0b01147e84deb9c06141a6ecc4b7098134760ec8dea959711dc5654b639a3a11d45b14a8da0c22a346ec41f58a7a07d2687cd0f164611e45894d0f88fa11ec60e4ca19b020b8264fc0b101c916be70285ae96d328045f9821f16d1326629b856e9453326451483cf194115fe2bf8d3e991f2fcc643cbe5079a28024e8c479074527264e483bf13a12cb61e683c11a1d2cae2ae855b134d15fe70885ae80e701cc2bf4a49963e2f743888c5094832cac59a8473165927ae4f5847f08ea327a4f5cc8f08ee321a4f0ca4113ba278423989ea9483290423f847514bd2906524847714814196627847f163541866ec847708fe304a503ca07182241945024a07a0c241941de8a06a0c341845055065878a0f2c6065063984630541e08a0ea0af418c61a4f9f9846283c1e38c4a96eb283c625821f16e914060e985009d373a442604c9b993632ce5058c39079a304264dcc9b07920f3c5024c9b94260f2c60c4c85910e39cc076870f20952ece5d98a13140e0efc5024bb39d360f1c1e68c0c944f321451383cd193527e65d989f513f60f244fc4bb397660f3c82b4a33996628e451783c9146532ce7cf83cf079a32ca7cfcf9f197120be179882ea0c7283c1e58c1488cf172c23350618782307a6bfcbe517ce0f045004cc7998e306a613d0611afe30641de8c26a0c3304460f83bf18712e0e5c1825d18112e3e12c8d29171d255e17c89569c7f130c641ce3f09811fc664883c90786320a36bc6d706161fc282fc24104d5417628385591c052d4e2ac85b096872d4c2398b42a0b7308c62583bf18293d8e0af84dd1ec538ee21e8e3a951b2a3458c4d7f87860f24606461b8c3635fa82ccbef189617fc6274adb87822b6a82bc3cb17692e9e5d089f307962e9a7b5c1151ed51dce0ef8772a0ab384469f4ffb81263fea073c1bf038e039a43fc4c308b6130236bc87f05e21fea194ce590dae0db2168c2d1036a0ca2829caaf0186289a101c7db06c61efa01ec03d040540e61829038a0a30d241a588949dd73bac4c28281121d413e3e987df05061eca822c93d05da257a447c4db111d40de0ef85068c631cac3184feb901a0a1441344678212119a3eccfeb206e1f641828784a06f0bf417f878a9fd702843df830b0f013ec602a892a9de3412c25b4edf804e018a3e6c7cd1dbe0c2c17c87c88f9b1f643c582f10f991f8e2e985d50fc51e6e3cd835706ba1e4a3cdc79b06aa1f1a763cef10f550a5e7638297050a239a778c7c305061efa768c1cd02263ec240bc8171de21e14141877e902f20fc3c48281102d332607f849694d3171c6db4a598356123c0d247f18fe60bcc3f84a5789ee33720b7c16f1fd51bce11a822b05c10f4637983d08b53332c2d28cc88b4f169c2d485a514b1169e52b85a714d10d0e1a1893912de0d244484d2190660bcc41f46918d223b4268ac45b0965340e68a85a90b4e)))) (q (q (ReplayFast.packedGroup 6 0x3cc159811e90e3139426d88709b3f14dc1168d9e9dcf35ac37480ef01e6170c7c0852f1ad63c3437682f91dcd430629b8e22853b0b3414e50bf813627ba85ec54f0add42ee37790b887af0aec1eb50b98a5200941d14f0d9ad6009478650b78c723af285ac51303f13ed628a81f88bf304ec7da457f83be15fa09ec5f9027942ce2c785930a4542c60cc8068a15f150c71150ad804e3b7c00b80dd178d0c96160814d0649114e07a847508a5034604680d0a107397c18e4dc38d32420a525c4f102d2370a26fc5310b3101360268a4a886f137c21b457f851e15fa855ce71034d42560f0809b09ee401630e81a68b0b02142c2824c9b8707846e14def8176005a6aec44303ba37ba5a9c1d500aa35745a9400f801e40127dcc00f1f712556007895481ab003c06a500b801e42521f1c00f07c505b6007816c9053003c414461d801e187235cc00f0d713fee0078ffa82df003c0b74923801e248a682c00f1a09058e00781629d43003c7504e83801e3a0a6b9c00f1ae5381e0078e069ce3003c7384d93801e364a6a5c00f1a95051600781448be7003c2f94017801e005a291c00f0a453f9e8058fe6a0a3134483d45218a2a14822d8c59d0b610d761c0835ca06711648194ddf82d6377a68ac4b91a29199e2978666976308ac5d84de1801e378243dc30510f5346e0e98d1a8a43146c29046d787021b5a819c51b206537ee1b28dfa9c8f10fc723433f867e4142755c2f11d55378e2048de29f830c147e0458d8a5a1632726c0b3085916b62d68e4c9bfb0cec1b74ddf85420cea6b7c4a90db13466413858b10552d466fe80df1ade010401f872e8ea72d4468c875285a30b446ef50a986a224f265cc1471f92360a51cc14d141d28be51c8a2f078e32e251cc3c1077e28e2732c1dd0886399252cc1e114b1429e5008bf3078e2f9a852c5b717652eee218844c8d7b0ad435e4603879a2eea179c5f705e6180a3a7c5590e9d32f623b8cbc9ec7044c7b14fb583b23ed227cc4f909393c962ce8f249df30efc589438783ba0e1a684c301061a028267bc1dd1ba11abe05886ae8df7167c37d48ef89ee1272318c6310e2916c614185b08e8b1c6c47746bd8a5e170c14e86bd0e8a3be2444c52f0a5633da199c16706650ef680f83bd079234221aec35d1111152e2e98c4e807b152c01e4d1996ba11d468c50a383ba110c2d750a1880a03b284fc4b70975427617581069f6713ec20b4af78b36383228bcaf714ce030c62a400f8a2e003a761c0bd0861128e76281ac883b0eac21a8fb30946141c32a844f0e26133c37c841c86bb0d741a24889868a2224761509b888a2bd284cca4f034d41f627a849ca0e7111c57a504383b2077c41f504185fe3eba81cc4a909390f462ac83d0a03b074c26e8d1a889302cc22480ea9c6713940e98e32a00f0114744478fa00e1e3a05fcbc7017d0d8e1b19038a03313dc20850058a46160c13a4feda02a1fe408c88269f7318740f081c901d602446a54ef58b063862771c5131dc510ee21d88d09d5f397c0848d669cf739ec75782f105d624e2766c14109650f9605b83e49d97070413a4eaf904e0b9c41f47e7a0e63fb43f34d2b86c625c22d4cd2b0b513a4e7968fb89cf7248441982fd12b5388619b82489b4f2a0430c4da5846a3aba5c8c4f5093d01f62c1807c907b055c41e407d9e8e092c03e827687cb0f942164b8f8eca35d20aac13b02aa4012477c1d309ba141241bc5831ec916b66d385ac8e9b0cf453f874d171d1dae62d8aa304ba2e423afc42319c11d762118af48d63146c28a856a8d5f081413b460189be18021a2c34511124144441466788f23dea0fec0ef03d2170c07987210cce07f477a46398a3614542b8463383c2026c765460588ae41021a5c1471aea0b8c1028320864b170407a8ecc8627355c09642c997022f3c1928be283671a4442b40d580523882067c0cf03660352133d07d0c09061e19082e082af055c3c38663109a0d2c3fa8313030d090657a8d8282af09040ab823f1c31090632e834b0fea208c1af88150482198c426827f0cc2213c2f688ef181509060ab8815048220dc330884f067a0da4428901d05920d2c3fa8663109a074c2c584a482af198432e884f0bda1974428901d1046055c40a81e506961fd4331884d2032162c13f843318b62e442c18e7a82af1974428815710ea208c3308805109e17b480e82672132198c42642679fb206c66da81ae82af055c0c3c65d10a1055e1648663109a20c40f2834b0fea1dac1b2858b04ce0a2c13f8805102a1984058884f104617dc17681710ba609dc41b81fb02ae18e43ae86c505a606c40da8633030e05bc82142c9869613943fa4267904620c4331884d0b160d2c3fa836504ce1abc35886c10ebe1984427858b06ca189417685d3059217b47498c5b02f63b1455146b7942e31641e68c1c8c6704cc0e4434b8696198442745fd8a2207ca1bdc3610d6d0d2e2fd865d10a2078c41185ed203a0d841a5883102e220dc0b383670cc621342c58cdb18160a4413f8787102a3a9404d84011b490d2e1a5865d10a2208c1b0901d0bf617b40f1839106ce198c41b884d06f618842c586330ebe1cac3989099100a21d440a859d04fe1c9c2d685fd17ed4266181828b17ed0d2e32e885110460d8480e85fb0bda0c54402838d0cc6302c145884c82e3) (q (ReplayFast.packedGroup 6 0x354c11a879904a6098437e45a79b6614dc2898ec50062354c78385a7013e246463b8e87088a100c64e822b15ea28ba64ec27712aa421c0e281c121e634ba63bc5a7193a169c6d98f070062027c6a98ec50a2214dc48c8c77158a3cb47b68799146628bc52a820504de012c2018d6f093a442c4f587d298ef08a411a895104ee412c51749199b66169c29b85111d8a354c1308c771d0e111448c8c9d1eda2bd43b04919845208d448c4c7784c2169c63b8c9d8456348263bc5a71b663c1c018809f18ee2b1429b8ec51aa63db4102910b1f5931de6d985370a223b146a98229046a254448cc27720961d822d3cdb31e0e14dc28985110062354c6ee8e19016208ac1038f65002e05ac2d38a33145e29540708fcd0391169e0188f071bba081c00b8229040a08ac1308db30a2638647b2816b212202c478385371e5a3b140188d530ec233340a281c901c2078448c83f70c9e169c30c8d151ade04ac44f910121fa2cfa2d3cdc118ee169a51dce0f138a3dfc51d83cb04c62aec7128ac091e323c413e87c89477383c6a98a3b1ffe332a63cc365108531de64683cb19392e9e13f88f08f6b1ed451b4abd9986098c55e4abb9976098c55d4abfa23a29445d383cb04aa2afa511ca2318ee0f0463c503b93862aac1e08aaca0733e546a989ef175a161420b8d79008201147f8c65f1f913e56560826319a93e266a98bad1f12098c66c8cbb0a3a40ea7c4c51d1c0d3dc66a98bad0b0a104a765c1c302de412228ec3b51f2212b428e81c89c4b3b3c245841499c717cc7508086996331ec66985ff19ad2eae13d8efb174723dc1788818974309ec4334ac3908210d44b14aaf9fe22aba545c9bf15060f345454a51957609545d04a47958609545d549f3957a09545d1479993e629f465883cd0f3127ee20184c12072130a4fbd0ff200127d60b783388ec31d846718a47077e2942301c9f513f6180c4fb49fb877e0f044fd4e079f2a2b0a6afc4a90769223e4478894997b32c41318f89158532c681f8cd895df21fc6ec4a31872244447654a2f945e28c46584acd893a1f4c65e8b3e92772bbc7128acc923310b470347ad9abe0e423ccc257175518de7cc8f968c033dc412683370a3e0aaa280d1050112027c03483390c022e4c4f98637019209f4148891910ce23ec0ae84e50a01180604491050b12103449d87990c02442231bc63704fe1dfc17c87ac8f6f2eac12b8cd88f33441431b827f0c02162c3dd46378f321f443f486370f6d442613e891910ce10dc48a5105a212441413e891906ca219a882c79906ca1fa2876c9690fce1f6418290ec93e728ec12b89f294fb2e8412b8cba938b28ec13189c4937b29f406489bc8f370a343cd407780ee027a5d4d1051751447e04f8015178e12b40a4511d93e609544e2511ba216446632f8dc0a22f444c13a911109f6445678e81aca22707140e08f1d0349444629e8f3ea20f1444109509784be098484b8afd057e02823cdc291200643b2101c79b0405425e130825f212d2ade883826104be2ada887c6590b31442e73d8969051e0a443e482eb0f7d25a6885828f12d144360a68b5aa2171e14148883e8f6b053459b4601852209fc3c887bb0c021ed2884c29104fe1e441b287baa20f2aa41318c7ea20b095456050ff83660a3c87f4793860a0bf43c950ff8f2609fc87f51038392352c56c5101995e329c23e8b32a1ff0be447845a78b7a169c0d98a2ca1fb0e0c7b450fb89721b620d4c1c5038206a2703caf51479227e87d835b06b2227a348c0b1012e059c7278e691c0e011c0a28690a1f726241b2888c809701e402587c48407080c3ca50f795ea09da6b9c5390c761662397c5310b0643da025c0790e5e064c0258d72a1f305240e44cc19d561f2a518ccc1079a28c27cacf95157543de2cc854f0cb215aa87ac49d0fa543ce07e81a8a07f0f3465d503b877e330a792c1e501d51e5e2238d7c8f27241413f89928ef703f400b462f889640ec29b8f60823318a43178c0a822b1e5c08a878102321dea08ac115022e1e4a3cbc7870f82044c3cb48e583c2059c0d3487189823e146e04825814240fc40645ad8b5a1fdc43882f9124916b62d682f911ca21a413f8f248b5b203468c882b104a09fc2ce85aca1e3020c0e450ef82da1342876c28d052224e24b0c43d12c1348613b803f1dbd1a46080814883671a4469081b292c725f4178896292c310d44b050eb847236aa874c0930be5439e0498016a1cb00544aa50e3989218a462743ab8756308a4cfc435087a267a49fc435087a24fa870c7651c56366a86fc16b002d437651b83c1197d436e2fd901b09c2347a81bc43d206d43661a087729eeb3dd419a4ca1862a3db46d98ca0a1af02dc056844ca1ab07847344151822e0bf41aa8150a1a7091413a50d1865a1d927c0c5b90f710a7615a829c88a717042294d69804205ec6b44b5589223b3a5a4c2bb1f012d0e0148d58967f2d0c5a48b5508f22cfa5a4c46d08de2d225a1cb4316bd433e222842d1b0e408a866c1e302ce0d9c0d250cb81c235ca864c1c90c3a35620b1c1e102c542360c48d58a03b01341db45c58b0a38aa0f6c5c503d9057e0af901c8d53170c1668f810d52423233fc67f1ea537966f281f89dd7122c7674817902e045c77548ed801223b2108c0090421431e155800d03f143162478f6ea187) (ReplayFast.packedGroup 6 0xdbc1228017066202c419e86e7044218646e08c8884430224030836f0662091419680b1067a0b1c08180e10f6e117c22d86591b820884429869d12ca028445384b113251ede1988245065a191405887b70cb212f2163c10b110e051420182c68dcf0224865812b01fe13d426886591b820884429869d114e386c4d6469d84361b9c75586e3124221f44b3869d1ec527ce058892d016201844f3cf9d06ed279630c8efd139d277e23a847f15d5277632c850093a729c453c847314e5272e27a84169387272c6e289c2939f2ac44e5c26319452716537826316651ede0a281c9021603842548461081e38d479843738662063c1b946fd8dfa0a3414787e88bd7018429e8e4b0f6e3fd43218db300c214f40fc800b138a003400488750b3209cc13a851f1dfe07140e082ab0cc23f8c19d85eb06ea3a0c1658918938b44441b48f46925724ac4dfcb0904aa29da4deca7104aa2c124ddcaab04aa2e52495cb0b0bfe095453c4919957209545cf488f9736095455a47e788fe11f467947e3960e095453a47e19732095455847d794de095458147b79c96018478e853d1b66354c3db84090fae08f413a8af5038a070451e879b0802069a3ebc7b70f9308a413947b780c2190c88847ad8f5a2d144f383c116991eb63d683cd077e277a3d6c9dd078e2cea3cdc64306ed1e660b684d28dfb1f6c14889948d8f34747df46958a263d92300c89b1c362682280c7e712d23bf428045d59d061f4a280c5010baa1d0474b81390fae1b1c34a8e6a829300540a445d58f920a444ad45b78b06443a280c061067a0a341478cc0897f072425f8ffd0292040c24e42cb859614043f08291134d140628082911e9a2512280c7e30f810b2e80d82cb0fd60a444d94383849e051412942cb8baa406c4a982910f8d098619880811e8d094e19881c883ff3edc030407d822a0a4480a8fed02ad018603e81ff00c2094c29b8d991b2a002c5d6824d0a32422432f856e84bf437465b425380fa349c03081ff00fa36ac129879905963d4c2898d9480c301f4098807d0706018412f81ff04c10e0e03e8f2304be07fc03e82619b5636d4165425f80fa097c13080618056255413b801300c1098612f895104c207fc03e8dab0b6e1d846ca8511209609da12fc07d1e46094e0ff807d1b5636d42db41ff9c8201f66a9850100fa07fc5d6858504a614dc707822d046e07e455b800900160034126851904be2aec4e283c114762af439683b9084e3e1430081bd1f320e4488d425f80fa14040ff8bad04a614dc0fc800b049a14647078d5304c2097c56989d307962b9457885bb1ab5094e37e802b00fa140411a81ff175a07e4289824d04a62adc2a0838320723e5400890231ee2038c2238f888707098412f8383212e2bf432f82bf1f8a1e5613f88e68dfb07fc2808d53059616de130825f1e31094e8488d7083ff01f42808d530a7a07e4005802b1cfa07fc1298a51223a0f0455f89f30b6e2ea2129c50100fa14f40fc800b1cfa07fc0158d5304a6097c4df8a8307960f045438a85151216de2db854d1ab507fe03e853d03f2002c73e802b0a02354c0ff8a51223a0f3452341ff80fa14f40fc800b1cfa00ac2808d5304a6097c545407d8a02354c03e81ff15761bf429b8e0f045a07e44e2895100121cb41e08abc8dfb01f42808d5303fe2aec37e802b045607e44a885111f222af41df8e0704c6336237ec1ff0a0201f46a982cb997a27120ffc1ff0b6a07fc29e81f9001208b44a8872d05961eb4015807d1aa637742d38a2283ff0b2c29e81f90056002403e8d53047a08240ff8a2f14661a9e22283b683ff0b2c29e81f9005608f410480091e3a01f46a981ff14aa28bc5198d6f076e28d42048583222219046b9844715990b2e29e81f9005601f46a98237059616e451942cb8452254411b853d03f200ac03e8d531bba1134519407d8a02354c130825f05962b4c03e85371c1e08b40fc89d312a200243968adc80fb097c130850105962be403e8d530d4e08f44a8802b03f214447c88e1e8d4f1404165826104be354c569822b1f150b2e16585b5059614f40fc8009045a2544396807d0f5a00ac12f85011aa6377481d85a784ee071c170910a859701f412f8501059614f40fc802b047a354c7798663040a4462165c07d0a7a07e4015823d04be14046a981ff0596445c3cd8ef307061e541af87be8597081429e81f90056354c0748ef5088e443c57a8dc1207507fe32e8a3080fb097c13085011aa608dc11a8f191aa6140412f8237045208d46ee853d1e3a07e4004800d0b4e09cc13b807d2226198c32d8203051a07fc20083ed1c563ec44f2888f139d07fe13b81c50cb6198c4a88269042e197c51e89bd076e146c2a283371cee0aac16581ff12561a9c02a86ef13aa271c6b589ba8b4f354c280825f046e08a411a8ddd12a211343ee89ca8a0336cc7628f2d0a2614dc2d38f530dfa2e4c48c8a7d176e1edc280845d0bfe336c12b8bae8a033b147968db30a6e144c2d38f530dfa2e4c48c8a7d176e14540188ac50cba0e44331809f00ee072c7f380151ae20ce46588501055a35d42604bb784a609845e68bc894fb197c4fec66113dd24666d985130b4e3d4c29b8ec51aa624643db8a7d0f320f2406f8bc29233094c1308bc9176e0f241e68bc301be27f237ecdb30a26169c7a985371d8a))) (q (q (ReplayFast.packedGroup 6 0xa8c7ba420f82e6349c107866300c2083c33086dd035e084c0b98fe5051a0a1c80b8ff304c20a24145834b0f1109867f9901704c20d2e7c38ae303e6174c089854116c90c7e288901c844308844e483cd15b50bbe02a87a4850f0d9c143428d86d20a1e0f881f300163cd2107c173041e18cc033420f86960bbc10781730426196c31982870dba16f40308445051a2bd41db83b504ee146472f80b51e250a36107865f02e61d2c6d58d0d1a663c4426087011972214c3148ace850f0a3414382890fb50bbe0b982130696197c36e831f05de36ac7ef46338696084c810434b8c6605cc39b80b1042601841a5836b013613ec6e58f83082e3a24021c0431fed0d2e030834b06dd1d2e1318dab0ec10d2e0b987370c6602c4030832d0e961b743c2844704ee196457a834b0982354c6938d328f0b05cc39b877d9a4e03a23a5c1730e6e02c413b81f103e6002488346dd82e636d2364c0371aa118ce0b98737016218cc04d8d271f0518ce1bb80608bd713046994213842605cc70b4213a222198c10942618efa0a44403421380c20dc4122837704c205cc10985018b2607ca109d06f0e6e02c40f0809b04ee03ac07280470392084c200813f21550a36467828d0f5108865638ad1078e271a0b9c2210cc6088403081730cb60dc21b9c47b167d0bce59f847f08c905ce110865b02e62594280822102e609cc1028275038a0cec649865f038e3864204911b063a354c57a8373096e0bca280c17312ca05cc139840915ea14046a98d328a0305cc204822104e62bd413a81c70382071403083771e3a3b147f881a682e724b40b944bf802635e2252c7db1d1a1f521c2c51f049d0a6e822899682e7088433182210cb6088432f822100c205cc1b8832d097e08f472e829a85e71304179429b9b8209bc03083771aa616f422283731e5a0a6c17943739b823f7a179cc891b650a6e78884c109ee345c7988417033a0dca0b9c22100c20cf42c4853d04c2354c1bb83711d8a07e41968245001212fc11e81fb04120814137800f0c6616e46e085eb0b9e17b474181730396289c0638501094a0e1436f86dd0e961cac14d87eb12da1f9214dc29b05e61f3a2f5c5cd145222b478844a58fb61f5426d84a48a031efc05087bd1d561e0225fc22910fa0c721cfc0a10d92247a1b9c1a306e6066424e84ab0391091e0ec8784844301842f5822112ca22ec6a98e19048e21d43e4866106ce197411e8209097e09d40e381c51aa601840188f2d1b6606746f0851505523f8c085838305960e7c6f1896687072e7c12b8cae848f08844b288bb1c3217ac1238739047a07ec10482751aa60e0c0e385011f8e354c204806100623cb40d1819d1bc225a488589ad0fa634542268de3147926b608b910104ae2c0a4b3c60304ae1d824b2c22b04e522ee11085eb117621d43e486611c32354c13a80b51a9e12fa45dcd53044217ac12387391c3209d405a8d4f0707442c7ef42478f920886030822107060d9c45d802b0456091a45dc2210706198403083671aa60b1c43a85eb035e12fc110806107060d9c16381af1aa6198432e81e30bd608a44a88a6b048e3fdc0058035049e069c28c8ee3076e1d8413184f70596214a1c1c8bb070608f4496c92d016202e46bc4383844221d445d822b040e0e0c6ed8d530bd63f7c3308fe2897f3f8c7ef438384de354c03086611b1606bc0f280311e5a36cc78382c70a26100c2238331070612fc57a8d32924300d41c78d58917708841c6806090a72b7c56a83c113a91ede4398e1b12991bf68868a628d3b37144e645e394ee098c5b045d5890a3c0a110cd530bd6018434e822106d6372c2ea8db31f651756030836b1b96144c7b28fb2848f07e428990e5049d088634e822100c20dc419682470baa002401a802b006208f443e831d0c1601841b88331048a1bf44b48fc710a622ec13b87d303823a0a2eac24700c20dc41988245065a088437e869d0bd607e44aa80130baa35e47b645d584ee071c37381f904ee07044aa80130a8225444b48fc71aa618542f187b70baa22ee08b88ba8f6f01840d080ff082e352479845e383f215044b48fc71aa601840d187031d261f4c08b85d709c22d7a123c06106e2091c19682210dfa1a744b48fc70bd607ec1148209040a081c137910b0f6e00d401881ef138a148c08b87d30a02178c2e689e51fc2120415d8c5f0c5231823dbc24500c20cb47e38d5303f2005c2a0832b0f6e1a5634a8fe08f6f018419590b10346040c4f590f48d3b01841b78377065a1edc015869d047a21f4453c659063921f672d82e290a7185418e469d84421a723dbc22100c20dbc196869d12aa004c03181f90d3a09dc0e3851100c20ddc6a9823d0f6e196418e834b1b2e34ca3dbc6150dcf0b8c18e469d80c20ddc0fd820513b91a564e282bb18c2098c552422180c202c449689f304420dac7c182c78d2a36ca110c9f3016224b46a985eb00c20dbc1238221006a00c40f780e90d3a08f410482050a4619646e089c51b8210cc030836f066207fc7b4903d058d1a76058822904ed0886030836f048a27cc058892d1aa617ac0fc85411bba07ec1148205040e005c110869d0c3237044e7469d80c20dbc1988d81065a03a434e810b0cb221fa34ec12b01fe1a7427a84968d3b04ac030836f0662361426882c7888e3cc44e5422180c2) (ReplayFast.packedGroup 6 0x1e46f6809b00f2408403c866300c23d2c03c47038cb60dda319c44b1ec240b2148c2910fa209f447d4291852209fc3d74601860a2712124c2490496002c85a438fa0121c0a05fcfdd052209fc3dd407d84aa098c5e2407980fa01e40b980bf1f420e3c33087371fce180418a8d530c661d4c1828fde8c8b388c28a8f3c8c673e8418a86611fce018439b865d06ce14f478e91110b3207e428f800d0ea60ab418287e11aea0b7c52b84bc8c0302fc0b98fa100f20e3c030865d06ce180411e86331aa6191218fce2303160c7a1c7c0790cba0e3a3a9cfcf052209fc3bf4737a02623aa326cb8f1acd191676e8edb12cd10a63228790871f01e433080bf02e63f9c03c8fa10ea6354c18a873700fa3f7c1c784330c9a1e54475438f80fa02fc03c81731f421d4c6a983150e6e01841ba87ab047a104c4b38af50db210a40a38d75065e0e3c0e447ab817e01e40b98fa10ea6354c18a806106ea08f41968d750db217aa3cac3051f9d03ee01a8e231e3e04a4289801501f6093419d479191d63f3c0898ac88ea705cc05f8fa100fa180411e8d531dba0cc4319d06f0c651936148827f0c9a1eec2e987aa8e6f01e40b98fa1062a01f429e8f1d2222166433081731fce3b8c39b86451fba23ac2e98fcf060a246239bc92b0fad1c0e3e5827d11e91936148827f0f2237ec3dd4645852209fc69c4633847a14f48234287811a21ca05fc07d00f207940748f99088e02fc03c81e502e601f46c08061050e0d9c82480e9088e18cc6508d5315ea0a22319c07903ca05cc03e8d8100c20a1c1b390491aa60a2476e838d04790a1e03e807903ca03a42238f99050e18cc05fc07d017d18ce03c807d1b02018418a8ca10cba354c57a82df06ea0cb4144428780fa03a4223807903ca3e6414380bf9b5602fc0f9428780f2197403e807903ca03940578f9902e601841ba8601047a085414385110a36431c19d460180c20e3403c449b80c20cf43db887312a6098c719434b8696404457c434b84aa098c5e440bf8a2214f480e833080fb0d2c0b9807900fa01847d080311f7a0c5411e820b041a126c0f18367012a3dcc76282c71a96440c05f8601084e259a300c07900fa05cc1a58fa1062a018424d83671e5a3b1433081a3033a3dcc0f1823d0416083401880951a961d543b2849d1f7a103c26186331499126e03c807d00c205cc1a58fa100623ef418a823d00d2353c24d84af8cba0dd224dc38f178e34c419d434b80f2079403e817300c2024c04d80991b6a3fec18a8ca1041a0d2c32e820b2206437c1ba434b8cba0b7c1ba82a11d4101f67b9807c85970b2c13f885910ae20e4413817110650b2e1a5880c84af219c70d891480fb01e432e80790cc205cc0308db30a263d4c2888ec50062095c7de807900fa078c04a81a312ce1804026901d028a364c3198427081d01f60b980611b66144c7a9851104ae1c0c7628fa11e5a00c403c8d4f0022085411e838b178e259c257911f09360b2c03e8b5c8c6701340e48429017d095e03c865d04ad180602683b884af180406c817300c236cc2898f530a2a144403c866101360dd476281e51e5a00c46ac896707de100c715844701360224030833d13f6407424f8fcb0ea6095a300cdb30a2201e40f283b3990a28f21a5c819101e206c0b8881084af180413f88651c36243203ccd5300f107fe34e814d04c6298a03cc34b02e627bc03c80e91f86095c19881ff076641cc11e43b393de3e640748061088e1f244f784471f860c5c030836b0e6e0cec78f8645082e1934004801103f21444289863307651936030836b06763c7c1db83b50a2214640fc800b0c670f9c26886051ff218cc3f141ff82e601e412b833113de03a403083771f06109c57a81fe84af05cc03c89ef00c2190c12b434b9aa605cc4f780791f3201841a5864d06621e547cc80e9088e1ef419d87c986de3e0c27d904b1ea2050a3dec7bd03f200240068f33076d1ef628885151eae0eda3cac06113de3e6432687378b0a191420b46dd8012004472a81f88c9b3c74326879a869705cc03c89ef00c2095c1988edd03ff01e40b989ef00c23f0c11e837704ae0cc47cc80e91f06109c0f0901d0a22388c0fc800d015a1464126851b1b0228fc14582e508663a0c84c85f103fe27841a5811720010d2e4de83cd137d0cc63b082630441095e7cc80e908023c741bb814383c2069a03ccf73069601840b989ef00f2070c739818f080a111c1b78331065e259c57a82e280f30d2c018817313de095c1468143028e352c03c840512ce0ee428881f884af00c40b989ef00c228f414581f91d8a14442898c851ea607844fc836f2002095c19d8f1f0e6e27a21a5cf7302e63f0c4f7834b0dba229c11e46dd82e6018476e8a3d01c210144b380791ea6092428c833115b10d2e0b9834b00c10a3e030833d051e09fc36e8e1b1201083e73d82eb05fa2e9a0ffc20f03fd074601a81d08f0b377c00b474b841e261413d890e8e6f044c380c6dd1742224236ec28f04fe218a0ffc1ff1309086e030833d043518ce8008f69051e40521a5d0bf06ed0a1e0e08286851b038406c81c885173f141478794850f408c28c8ad8841f0a3c13f88fe82e705cc143820f1c32019a144c60304aa0882143c20f051209cc107840902e62bd4143428982e63902143cdab12cd0986859821386e2)) (q (ReplayFast.packedGroup 6 0x19740308375004e0d2c13c8661201e079429b8e0f045a07e42b58f9901ca3284006851b20463d3a1a5c66301a90cc611b802685373db46d9428b912621b41768878841f009c0b9c5651b6503560138e0f004e0354298817300c2083c77a86430b31083e01380d502e6018410786110511083e0b980d5041e0a2c80080e908023e6478e81430e02100401383fd1ed61d2c303849e851705cc01380d500c20a2683f827f8c8641ba107c0d5004e14c46d940d5804e383c01380d5045a377206ac17304f2009c06a8d81210a08b41708611041d09ee0568e82841f009c842820f139d03560138e0f04f203540b980271b021304842822d139e0b846ee89f684a722a427284db1141035601382530c220352129c0271c1e0354013856704f203a46c08447096a3e8c39640d584f2035412984c301aa36040138173210a14dc116856b1f0a37742a689f71906042a129c173004e360412942799cce009a12ac5671b65094e12985370ad5094e2a684b482e705cc04d821b8e0601820b9c0d51bd9042e81d8263191a28b41e08c9681f721fc08540d59c1e009a03cc2532091009e03c8d2704f201e406a80270b7a10cc11a822b0056197c331817308ba01e4029817300c20cf46b886bf0d723e6c74c88f081ab0184013828b004e196c0139021004e018413f802704f603ec03c805f00ba05cc0f084490cc616e47c080eb015a39f412a84b509662bd47c880d51d42146c10d8eaf08b63ba45798289046a1f845d58ac3053617446a1425582e6078407580ad1cfa009c224827b01f601e402f8f1b051208d45408f1d0de61f84579821b1756101c56b8ac3077a09542ff8bb48517198c32d8faa84f7009c32d80272042009c030827b04ff198c1bb427b81f6009c2dc81630985095e336845281f7197c013c02702e627f4013807900be1a9c07d8da6841f4004107828a81f701e412b86a7004e19840b9900101f608ac79c8d530a22144c2a0865902e60a2c03c80db01c610cc029806106e20ddc73481331f9a394436382eb05fa0434160811711ca09ec3ce84f705ba256212bc0fb0f7209e43538173004e1984800807904560b8479c8d530516144410783308437248c0d340fb8d4e05cc01385390cc2400403c80d701be037402e80611e5a3ce46a9828b0a2203ec76c87330fe233ac17e82c11c762cf40ce8b4281f719641bb80911051009e0b980fb1fce1d4c03c80270d4e35e410d8079008a05cc6a986dd04ad086e182873681f71a9c03c805f00ba009c13c817300c212941158f390a2614542a0821b04fe273c5be82dd0de61e74080834b15e60ab42ff836701f6028416087e284ff05cc030827f1a0610cc24d82dd0f3a0d2c2d28af104aa2f1224dc07900a605cc26a8173139e209418282ed101d086e03c8f390a2208ac3538279004e017402f84a5098613047c2877f043601e479c854116fa036c21985131aa619740b9849b0f2e095a24dcb7d00c209243ce83671242181434a894d12a6187c24d421b80f2009c02f86a704f201742528f390a221dfc219822b09823e14029817304fe086c26ac0a11032427447b421b804e09e410d85590695086e03c802700be1a9c13c805d094a3ce4288877f01b610cc11584c11f0a1504289865d03ca05cc030833d0b0a0924765879d06ce072449084ab0ab213542f1821b0b5a0acc1608c748eff13040f28f790f723c943878ea11f2221fc25b44a580f2014c0b9806120020a2c3c98f391aa6144428a8541066210cc07180db1ca204cc0e490c90d361a52198c21b00f205cc55787f104aa098c7c88b9d0b0a393210dcab504c632aa0c2c87f1d41009e29c83310cba1a9c29c833100f2037c02e808902e6400414587931e72354c2888c890fe2009c7c881850435009e013816d0986130425284eb09a11a9e7ec80788a7301e401380611f7a35c476f870d1af50cc603c802704f2018402e80dd01be035c11a8f3906620dd40488fb9105213046448d0316f90cc603c833101ae037402e802702de0cec0e4810121cd129643f84ab21590cc60b9867e851f024c0a2421b82e6086a144cbbf04aa2b8213dc27b05120efc57d825517950a265dc825515a909ee56f82551779095e4dd888f077e2ab412a8b968437018419e828f04ae09ec10d42799c9601e2032c05d00c9098629c8ee30b3105ae0b581c902020cea03ec0930f0901e603c865b00f2197c03c82610b7a1dfc0b980610cc609e403e823d06e2354c144909b12cd0a266a9826102e60184196867f05120cc203ec07904c2198c2de806106ee0dc46a984a51eea259c82686a700fa354c222831f0f2101f6130807d12751e462608f11095223ba18fc195063d1a9e1bb837102ce36cc0cc8511009a1a9a252c0611aa601e4130866306e205cc3bf82790452161436e832d0cfe0cc418e8e5f07720ed428c90ce829300440a4426184c2140403c42899dba09f66ba86d884c301e433180790b2a3b140b980610a7a07e40058e7d1aa60a2403c827d047a15441308edc84fb05cc3bf806106ee01e42c78ec50a7a07e40058e7d06e2059c78e8589067a0b943c8843307da10040d38e2b03963ebc252827d120e3a34480479180c20ddc03c8d5305120dc40b381f9001627e412a8791062e084c291893b0986130427b84a9075a41423c8c65f063919460ec86508eff) (ReplayFast.packedGroup 6 0x157202bce011176015c475479f82e623d23c5c1730f161e7a480c02706a6257245dce01117523ee013858b0b651cce223873291eb422c507405791ea015a3c5c055141d0c0e2ce8e0c80af342418188f700ae1e2a2a5c0270a95042e182810a91ef29941608f8713c523d6684802702e615cc18188570ab6312a29cc65d0a7123c60138bee8a6b14d483048ef8162408a475cc8903e52306331844c820b041419c48bb8262186245ac101055922b61558c931d990ba6684830305d1229e22187a689b3138c27084d88f47147c3d148a589ea1062450ce3b06aa225a447c34f1bfd1f4621c8af6865f0b5c19781c88337070c3e84191833606440e4487f8332063c0e4487da0b2028217cc5111bd10bde05082f7014222d417c87fe90f32c4460582bb17a10dce24685ee861b313412d8b8885e70bcc59f847d06e50bde18682f690d72c4c2368b1890cf0c1c4114863963e316415d8bdc8abb15746254101820a04040e4455d8142157465a483594923162174c2e91069214e68482eb1181211e5878bf705762f3a41cc54f1bb920ce21e8435108d054e08981528fab1f54012802314d915163078dae86130c242a28833061640ba419d035119920761b2835912790e0e1c18c3485ef0bdc40e482d95da05e45ab47cf88fe1f3a414c4091b963b0a128cf310c0a0942412cb1708fa30f2408c4590a45203e7508f249017300c401c26515351f965fb8b0f08fe2f923f1cc0717f20efc5fd47e19d6217742e08bd88faf313c60a847918911e8e28a859888771e8c21d84430f451f56549802116251f4e2238e4c8fa306fc0d246a985821aa23e7c2bb1dcd0c9623b83248ed3009c3b4463386a618ca3e5c02721b10f5e23f83d68a43147c29047c9804e3682065c02701951eee0e98cec816b02d48694141828234523dbc32d0a2a144c813824e840307a410047af8022390a1e8c43d07a10a4e2ad82928f57121476942a5854a0cda3ceccf319f211f45a047979d1e366a0aec15d1cc51e566a582de8f2700d4696437388e20dcc6784791898240cc2614785898221fc748477f860a261a3b5c2ff05fa213a3b0cd0b0782299a10cc21916d11d4e5f983c917c9118e153846305511d368548926867f0cfc695474b828a12ca232c05f0be6051408184b685e711941798cef167d01460a284a900a118c631885048e6f383c816470381c6036c0e447019c9608f204bc091012e005a37ec4c10986121c74846dd86ee43541b846bf86ee2f8a353ccc5146e0f1465f40e781ce0b8234ecea305ea3f5a317c8e506e105ce0b9862e8d372e141e689f08c3b06ac0d680290c39178e1c7886d06b621da041c0150106178a34ac34d10d918ce1a0835910d509ee51f827a8c03212c26d88508bc735ec87c40e79ff6039a2e8cd750a460a8c1b845ad94220f1c61243bda03e0ef466f83c319e90c26684830905f60c0c420430981420c34184881e89b3136445245a7944e169c1e783cb1915169e51283c9145515a665c84c0842307cc0f8851104210c9600e83248acf1a6c17145658ee6233a2a3c2210c0609743b042418482397a2a2c7ff10060bfc4044539917a202c18288e289ab0f3450a44a5980e280c1e68bf88937301c501821f16d5120e5478bf504ca2f8a22ec74d004e2e0c53f444b804e2a7c12c8b8c88932a7c54983bf152910a60138a9f04ca315a1d2cbff180e0f245fc438f86a60d7c1b088948707312c1e48c1484672c7c77c8b1482e70e0c319817304650e0e11980df1c1e3d9a1a5c49d098508ce6f68e4b04650cc60b18376846708cc6f642cb970a2a4c12e8c1a852314a42928c1a84f3009c41642639d423e0a119ce0f204107fe2a285490a8e0edc5b74171804e1daa06ac027017f2e045fa825d151d018606e8232804f05c41318027045a09cc05f8061004e07fc06a89ef0cc20a22131c061017e009c29881ff0c863cfa10dc581085907fe01385b5017d05c60988026817f009c05f8130821701543d340bf804e08dc0b88661043602fc013822d12a205c42b38e0f03fe03540fc8d5300121cb42d3810a84ab120c767421b804e09540b8c027046e02fc0ff80d5004e383c116827712a202e40b888750536354c7f1872d021505c60138e0f017e08b413b80b912a207fc06a81710e5a43b46a9810a82e3009c707821a817f009c70781ff01aa27bc3308027046e07fc06a875304c63f9c4f7802700c214dc1168e2304f219741b380bf0e6e092414885d3060a05c41c1838f209a0b7213cc0d50ea61cdc214860084c7009c11b8027043708b414d420f88fe3c320ffc0271c1e198c013823703fe39740138569041e07fc2b0822d04ee25448258d531b82042a0ffc0271c1e086c10780270aca03548428e230cc61afc0ff80270cc615a42b284c304c610cc1d281f88437198c10d41ff83fe270a131c0d50d7e009c2b4845d045a0184842833d0982333c7cd8f8511e1035613c80b104c6035401382770a9e326213cc27904c603543308fc284f3098c06a827884c7112c13180271c1e03a213cc573004d098e01380d5049714dc6ca40d581aa4304013423381ae355c2f941ff8d3a098c37e40d586620184013834b01aa198413c8289201e08cc0f2865d08920d9c12585371c1e08b40fc8f991942389c16584c30fc207fc3f14233835e08cc6ee444981aa))))) (q (q (q (ReplayFast.packedGroup 6 0x169431488a884c7009c827879b04c607940d783150cc22aa401380e9088e13042d48abb093916a66c08f991f921ef42d4845c91432284589426395521e6c013905d04c6178c252479b81d23e6455c840102861e6a55ccaa91f322ae427b81429573354c55c4abd803600844eb4ab9871a2aa455c8b9106ed2ae655c8376957712a45d94ab995523604114836f09ea196424e831d05c60cb426084a90a8d2ade27a8aa8956b198426188009563175c7e94a55867e2952557c5e3155b009c2524aab8cc229d23cdc38d0f352aa65528ecf10012a9630a84c29517183483b4a89845236d2543c32d145516a619b9048824716a40914a5194a2217a35ec2cd0d79209658f882513ad2a165c6825b18ad2a0e595906894ff0a9c154800d1f6929f67878d6494f7013c00b451f87ce147c79e4a798c1a15ca301ca2f0c0609641104a6794ce2852293cd250a4e33fc2958cfc8a4f14942938d0091432c7c1e689d68bc70e3c2f145e78bce417234ac8a1127d0f8627483e1082d0d1e1a38694895f12bc1b748ab86b60d644554a779d46372c2664a758cb20dda082c79f20460412539c0271895091e0ef824694e32e1412d8c1a94df3014629825b171529ae10f8c5894cf27c412d8a028e971e8c782445b802a116c3a5481d840a25422f1c81d0bc5091e0ee824688db11e42368c46911f18844474a65843e2dca531c9c1043e29ea417c82f1075296e52d8ae7018630f2530c02f025928c651880a092c731042398c5492af255c4b140d1804e0342328c3050ca1188e04a8622928f0d9c4a3451d808a14720fec2bb03f9014600480508d2302443484a5780be338a529c1bd211922662208b5289b3136444c4a5189ba23724d8c7290a11228e4d888ab09b6228a440c35f06c2220445549578616255a526cba31209272675383909107070c0e389c88f43009c3d0417f948605fc0be8a6e8c6721bc1b28948868f0d7c3198347110525c61a9834706c225c2524c127024a005a4d8c4e509ba26c2523c58109bd041615581050551290e5948c7d02f62aa234ac6330d2a249a51bca370141063608e818d11cd28e60ee87be945b28e4516496792ce317215ccbe317ee0ae45e74a3b994a31ec1618b2e947328e459182bd181528e615f82c1162128de409830b101928c6436830b0fdd28b65f18bf705862c3a515c101054d05960b28086904b087c57f4707904a30da2facc2b078e285a253c5f502761c1c2534a2998822c7423b8c54944f30f461b846f186508ee11d8d26944b121c74d4a2398560efc62c489d832a062c6bd487b822621ec44e46c3887a10fc3e141a58d86069250ccc2b20f2285a4f9c61713e521c64388a9293fb0e3433249fb8e9a3b724a6c94d152527e61df8a1893d7125c4f58468817b333405c80bd076927de8358c5085ef064c17b49f3846e15ca4f5ccc9093d22063fe8fc1110127a632985ae84e3378413849e591c6139442f439f873e055a4f1c765093926ee4f080c31375277e24f849701fe36fa4eecc13183a11bc60b49dba0ce11c483842639f32098c7cb418d860624e2097c18d025d276636c8d671db91d362048af504e512f61e68a0a86bb420c25e4263824a049c1314345939a04b46a580fd05c50cfe3a6834506ba0cfa3a6c35d0e9a0d124eac43f087a1e924e9c0b71bdd273e25484c0832f0eb42a9418d832e06340e449cd80163b024e4c087028927166a582e293870fb45dd481391ce24141828812937f294c5968ce5078e33fa4dec4fb034d26ee4e989df15962b524d6c027151d03460ee80d092db15f42bd8ba492cf259c16082b5164d259e4b38b3892d3004c75c4967856631924b2c427203900f65b6803d1819253654a893b8782270200fc025003e276a496c00d168d01e6811807891ef24b447b87f2925b0d6463c492b8bfe149c192484f909e20f417f88229243176c5d9491988f218a42c645618cbe158248ac43f0f7d24366548caf0c5a329a47bc35b0ff923d67a98585082d1ea66058c090c5230122ddc0270f5115862dd8561047a23d2438ca9f079a27022b0c5bb0cc621c433188f70ac23db42dd802720c607e46e080091f0a0ee22c6c58d0e3923de2dd88f580ae13047c2810a8f532c84580825d14d91e865478b8104b22f8a2ddc5bb004e323a3c7c7a10f1e1ea22ddc5bb004e1b5a475c21702611b5e5f28a0107962faa145c08d0dae0a2a45ec43f0f990ba617488cf06a622f245dce6f03591bae15c82c316490bde0928189009a005a174c36106b622da085c10b05d20bda2c6c6eb0b19214e11e80568217042c17b4801804e413a3ffc08d1521176e57a85da8f3f04041554483804e120a3c5c3b9199a3df2334c2b5014117865f78a391635031e063905317d5176e7c28ce105c11576689855d14c20f24521455d879e0f2c67a454b804e306c5fc8265152514e600f802513b10abe08082ae8a13178428485da85db009c84041b189b63a7c6ae8713036e1c2c264410b82162024176880082170c144294057804e22ec02b810b0ffe1e2c2ae410b9176015c70088f1061223dc0d88173021620242a58538836322ec47880571c0215cc0d88809100e156469182c11f0e2d620d8c8bb0ae6380402b88f111ee0c24182810b10a636ac0f881f3036234cc00485110cd20ee202bc8bb004e015c3cf855d8ae6) (q (ReplayFast.packedGroup 6 0xc3408c8a611b6a08a401782710662048c7368ec5151e067c0ce864f2182354c0e3807505ee36a425b8a8509810ae64f78bb2823339b46a98ec51c461454547819f033a048c6da8f6d05723cf40c48193008e0c340ba85130a2200bc1988d4905b6292400b80f905be085420483e7004e11b453789291812046427342db812a2a3a15cc19d1b51048e54780951d8a36d4860830d16a216f40178331151e06240c98d7b045608d40ce819f1aa639b47388a490ef60b6c19982b91cf6048c139892913de11b215cc64f121a009c15c430d951e3b140ce8027061a300a547c92d1b7d2a1634e834f094924be5e88c0b056a2f8a164c19f0c9d0ae615c82c9125d29c653883cd15090ac615c82b1057e213a52ac3cd18dd0d1618e832104520d12529c6b11b6d28fe24984c2946f124c767490d921a320463e862918fd2776249812a92e305f423d868b804a1a2a493c53120de356a1a7c971069e24f41a0892e869f0d3c1ad8926939f2f4c58982bb18392736233833a9363040416c90f1002d15fe2cd84390afd05260a48e0292d717047ad496583f63e121dec3bd1f221572137cd5304dd258e1e28a0e92c335ac16089b10dd924267708416915708b485e48998a9a221e2998eec910b15cc67d856084c31924130460b8c160982427c02717c120661ff85bc902f08dc6cc450d8a6e08dc2a6850c902723b401f800914a6064c6bd477f846a0142310c19912ca21fa1a8c62106a238ca2f4c60d091a18f42f446eb8dd6318c59a476b946e204c17f82fd10310c2e427830b0ed61dfa185c0a1061624ca14bc817052d22066dc826f846e09ba416c17319f6019c2b0479b863a3414190446d93ba11b44b1422f845e3dea388c5db1d21139e5e88bfd17f230042738c048aeb183c2ba470f8b36167448446a79246349a34ec65f13dd18ce5f88b0f151e2f945e7871117ed180e72981b91c8916c66938056850b029c2ce8285113116960138c268acf05cc71d8833112e26bc49f438580ba349a0d7cd27035d0cc62438eb6855319842f68330854f0a9c15480150709154e14190550b61135614185b11c2239e2267c1731cf512f60b988331c760bc44b0438d9b9238ac1ba426f845a08e42b0404b84de012a1a1c2bb1f1d0cd625e8c1083a32544226412989f606b207fc4a90aa5038625684c080a30cd409480ff01c2078464f8331062e01447cc8f83015a0744710845c834313ec32740ff80a238dc07080e906620144095812920ba03843308f1f1f3203fc6c283fb066e295207fc4470662014409588ed1b7e05041da80ff01c23c7c094866103420fa430a89de83433e64095905d02e60ecc2678337067e33442d28f9e82530cc432c8051025206846ce80e1066219841b88035215e07e413d8eb7082e144c4e68f1482532aac19840e186621984028802f01360384094812b11da050453a905d0bc60d0c30b8eb90d4d0d0e8578a3286630cc471b805081c300bc04d80e080f30d0c3e88078866b3c74028427b9b023e640f0827b1f050cc60288f1d00a20cc419a81e501ca02cc1c684d5098642bc699438d866a0cc40f281af01ca02bc0568f9900a23a0c1c6845d1e3e388226acf5120950e361c6833088c7135460d43b3891e124c20b4331866a01446c08229006a0c741988d7705c50cc6028831d04520cd46c08f990662360478f82e2866b0144017809b066a07946ac80d9215e07e428883b2866b026c028802f066a221c7a4831d04520b8a19ac09b00a200bc070c0d901c23562198ca3f1f0602b452442d785ae3a5441642d7966e2b040bd8cd080a308dc028428d9a960c72131c6551f51041679f833881f722ac4cb8365112502460ec81df103d01461318ec500a101e603c88850682222a03cc34d06b225aa028c05104c600c4114809100f2079433083151bba354c0fc85130a2a3d4c0828335051a39cc44380ed0e1e03ec750428d85ae009c14642d78806127c24e89cf145d03ee2ae80fb08c61302146ca71150a0f345334109893e127425490e080f3014413181091aa601e2084c09100a24172048c05104c6024433083150212354c0c2c4c30ab904262198ecf0806026c32e80271a1e12944408632812302440288263006208a46ee8d5303f2144c7a98e730672026c1a38aac812301441318ecf0c06193c03cc09b155d014613180311ee60244084805100f2127c24e833103ca19840c280ec80f301444438e73021202441318db30a263dcc0188fab03ca362c07680790e1e3a8404d8bc706ea103c1f3869d08c23a8a028c1090122098c7b9803104520364070828d093e12740818fab0cc203640498050851b098c0488f73156a3eaa084c09104c60e347f4409184c636cc28a85131ee600c4114879b1bba3d4c146849f093a0244739838d0136024c6fe81090cb23a84028c01700a21302048c61501210a361318f73051a22a42ae428d84c636cc28982291bba3d4c28a80310cb202461c6831d0122070c2b34091851a0b5c6a580911bf922a632c84c28f3713d41318f730c062a942ae46038806098e074826307fa098c29e8aa90f3603a40b98ab71e7e111c200849f093a22a43014ab784c62aa455b849f093a14f40748229088e164445486590aa6204426048a989523792315c62d0232316a2d4cc530c563152131cd5304c5169666a8cd719a6) (ReplayFast.packedGroup 6 0xe7c08b8367058d0d2601384c31635089e0b98e0f00a215ca083c8ff020e089a180c5d31959089e4c3830b02e6261441e802703b206d2083c933020e22340958f6906be29d42db4107926605cc4c28027107a10f47df87170d56041c464855b00b20c04113410782e6261421e883d004e02c41a490311f26041c4c08e0b12b10d2641e82e505d62564705881d0bb6260425d83ab12f105761a4815c88e3009c2c585ae88df28a42388b1908de067a23ec27513dd0a2e14587cc88e328a4238847d188d19b60cf85ff163d17561ed84f102d2104420a8f41034d136626c84dd09c613944d241af813606ba2a4c47b0cd912c62488e608937071c778435583aa395a131c0611a4d06d630d8559087a098a0c0c11306aa12c44d78faf036a014c21987590301087e43088e684330fac21841eb842e349c01382170a9207ac6da8a9e83d7152410b81eb1c82315a0f5c49b011215240f582171b5636f410c8e4118ae36ec37480ef0ed2085c0f8800b03e6144c7c388251c0215243db824f043e1a4443183231f1915260f582171b560f346de42238b8e175210cc46b03d6088c10c87d3104a11fc23a87b916ea152439047d383d6085c01a8df10f7211cc5ba83310e41088e111821d16ed1c865328c428a93171c78141eb842e07ac7008a1683d7284c3f3803114c6152450a81eb0b8617044ff8a0d04ba27c4868849a8a93085c72041eb94261f4c41287e70062298c10b89ed1b56281423f8529072615240f48dbb0dd203bc0f5872113e215ec5048dcb03e60c8c1a189ff0f6e126e132849a8fcf085c0f847d3842e3e1a3dcca1714d62dea10fcb6713fe087c5ee46d58db2050453d466d88f2067a2b6c22d0ad916de0138b10895f023442e43bb8b6e19b474540d981ae3cb406c80511b69036679680311d4202bc06b80b3016203640e081c51cce3dcc6d986d50a222b642578d75077628f23d4ce6d016200c475080fd015e071c71186d50f0b14443aa42b1856224ba257c2a1013612ba3b8cc3917d630f47ae8b168e4f285462b8c5b188a24ac59046d581ae36d4369cdb30a6e1b463bf823c8ce301c42bd86708c4f3ad428a8dd48bef255c41788488bbf0fa4218457988fe1aa22bac0f302350db62548eee818b2a840628c3a85a713dc767429796b60a5c6264177858605da0ddc48d0ae905de316887682430e5c07a81208193030c0648ae4827305cc403406d88fe00941c985c301e6177c6dd820f0d16189c37486ed039a05dc077872916920d0c758813906da17dc36986d50da21b140dd872705a601b42bc81fc8e83296c06280c915451cd60138a028e67009c603472f81ea29f234ec0210d391b9e20c8417088a3cc234ec01d004a271a34ac79d0fce11ec68f469198b2170c5ee45df8a56177c6f38dba81f336fc78f80f905bd18ae0f086908b6f11ec85c445b801a116a0bfc4e102fd01e60b980788b5335b437344a7845a04c208bc11710f506c622181b085ef00bc17b439b8382389c4e9431b8136111c6ce8733200e1062186c3db0fa506fe2ed8d8282ff076428141639c06093203cce4b0b0623bc03c8163061a06fc32186dc82c707941864079a222197488885670b0623bc1cd807902c60c6c18681e10cb237046ee81fb1d8a38bc01a80e9080228ec0bf431b80a20c6a1cdd1110cba165c2c184a700f209dc10285b70642015a186d0a101c909164ca84e5112101e60138e4b00f209141fe872f088e0a9657a8bb2848b37742b340799d8a159c1cd85891bee03a467382a5048a250400a807906de2ffa152c5672222165c3be80e90be63d1c3dc8f7901620a9487b865915dd0a961868643054a003a0bfc0a11b8205fc3f788690e8221ca0bfc17f14862acc0bc8b308acf160c253c24d0787002c717439ba2220e6c6e78734873744440f0839b1c96327a1cdc1e1106e1a446ee428f8fa224c20b1c63b2221055621e81b2802b3f646a984331c1e00540aa8661097a1fc4693805d094d05566938155028e1bca00ac1550866014c00a85db1b061e142618d2702c6017c1e18566802b354c7078015097a009c3a9401588660554693805f051e01741e184a7002a2bbc1cd44a7876e144479c428f851e1ee21e1d0e9101d05560aa81730c5624fa0aac05302e620cc2d481551c761a541e184a68d2b04ec3b844a782e6055434a43c3894e24fa0aac173127e129c0b98833112e07340b9883300a619842d48e7f02aa0f0c6b1462b82e620cc17e83051c76198473f44a782e6349c02e85a90c561984253462b82e620cc09d809b03c2014c71d81d712961a4c36f8ead133e13ec30e833d0ee1129e0b988331cfe0c142608e0f0cba267c2e984a70b5310f44cd44a78866129c1e18d2302c617b2273c33d035a227a1aecd7904790cce2c2902308590c364a885511c690b6e29b88aa84e3102c40c419f804e2c8a0c9c22b1a4d06260e281c1034d048e24a8fa482331ea431585a8809704646ed8e230a263d4c025819d03123d94017895501fa0cda08ccdb5151e067408c8123046a2b12091ca8f033a3b148608d53004e299c53884a482330c347368ec5151e067c0ce864f218236d46a98123023208a40c980fd024a0ccc1a784a504e61a741ae4193861a048c7368ec5151e067c0ce81930312388c28890c11aa609c40e4864f1b523f341a78a2e84e3))) (q (ReplayFast.packedGroup 6 0x9ea017c12b03c200ba14bc4ab09750a36025849c849709bc125424f8b9217c204ec09d012a093a139c26f1b55093e1d8845b002d08ee01f8430817709bc0b980bb06b9082631f8d6c8193423c26040c5819203120f7c6631b8106860f381c8833b12dc213849a828b08e41cc823b0a661834416413f8c1a1ac42f4413191022a2a075c52f13a102fe1ee842a816b1fec3f982ff0fdd02b60bd8b16809b013405686470c9239b425140ad89f60134796863f1175013627d80eb016a0134056865d0c4a05d405f81310c9e19646a9836b0cb629fc4f78dc117ca2fdc58783d7179d04c632180eb094502fe07580bf1d8a190c0d640bf81d602d402680ad0cba18940ba864f0cb2354c1b5865b049227bc68780bf1b66399c28a813117ca2e045f88bf7161e2fd45f9857d004a0f5c48c8bcf0b461d945f58bed07de17041dd8be8826300c40988d7505be1e54185813f00f61274279846882631d9427c830a817f343c66e80bf0616278c16f40eb816a02b432e865b1e3a193c0758d531c4614dc4f7844d063e309a075cf1d0c9e06540c5836b033a02d402680eb1aa6388c0f782490832105c2888623084a0cac8818e711ed902ee022823c816b02ec32d80b48177013472e80ea816b013427d80eb015a197405a836b0cb2370405d8131128210244148dcb1aa6254436c84170412063c783809d028904c622687dd004e2faa05dc6430169003e29e800e816b13ec327804d015a197432c8dc1016a101488a40b5804e2fac3618f1d1459013632d8d5301d608a411b82350cba02d427d81a106d6013420784191b9609cc85f8c9a809b02d40d0836b09f603ac1148659009a197405d8cdd0262354c18e82e30eca13e42614131815a197405a84fb01d608a40d0836b1aa6105c6e5827313de01345c882971712097454d40bb816a06841b580eb046e354c11482350cb202b432e8031058e36cc7de82730a2242fc05d8095051902d60268ec5016902ee3108bb2809b19640268f1d03420dac27d819d0cba42bc18e80351c4635541a28515092e3cf472f89c507c23c82026c659147e3c7427d865d0cb20c740d0818b032a0dac0ce80ad082e04c4127800900220134023879b0662271405d8df30a3d093e0568f1d09f6067420c84170cba196432d8035068a29241ef844c8287108c5d94131913a36b2075cf8702621974075836b0cb2190c0138db503e207cc0058513049e1da42dd81711eba0c8405f412d879a27fa075ce41034102b604d80ac8163276c4359066815b354c27d8027028603ac7c180b1015e02b469a836b1b0200d47c390c11502388c3c987850da103ae693805d03c2187402f814301d6036c195812d03160dac707865d1ce23f642238301082e0c7c6e58659017e3704512905a828713ec0a186a71f3103ae0f0809b1ef226f427d81e1013603ac056877d01d2017c7bc8d7b1aa602cc5248eb71be641ea0cec19d05910a4e07480eb0166005213ec79d0d2a15245ab418f831e1882118c48506d9089e13e89fa842314cc7f7415b8c0e41fa094c4851e11014601388150252014447f82fd11d101463308050825300cc3d9843f00661ecc40a81179f7e01540ea87170e321a4c340894e81cb0134396405180a2243c48880330f66077440a84c300aa0f441d480e50e9e242c6c188f281cb00cc3d9855903ba10fc79b830511d1014633180330f66244421f88ff00a24104474405191fe196c108403380660394028811711b204a41ac834110b6373c461412982e6235440281d7004e041c69f4117900a075c0b988d5020e0bb2028c17301ca00cc0138051109a0c1c02c811d1e8a373421a84d7021a266418689a109b613744d4889b01360c6c05ac6430251014607281df022e0394019802707121b8c370873100a202d421e83791922135c2c4830d0636212c3a287f480a3039401380510711045e17d8866816b0a4c42240518dbe1aac02c815a8067039408b8051004e089c05a81730066377410482311d9e323a118c5330ad618345f740339bba08c47d28f9f209e2bd429f8447006603a2113c22701623d5413b4227816a3acc70780b10ea63f445f5844721ed02d679d8f2d193e40a41544051822e03941ab8051004e02d435782a8816b03a405a8951002a1dfc5f540b5845603a2028c0e5022e089c01380b506ae1b4c102805105ce2bd41a48beb14020f145f34349870212f41a442e78552361c1f986d6844f089c08b42a9855220c4173882286af02d42198349804e1dca180c07907da05920d2c1e11246037c0d240b59bba0e044948301016a0d241a9835b12910d260f080b10c56393c7c181010be50c061ac835310dd0aa617e82f1123d045e0138116842323a41ab8912822f05cc48780e5087a1dcc3e5835b06b223e44898dcf10c9041e371871b206d039608b8173055208442b9811702e60aa410885370ada383c072891111d2041c41e823719420a6c47980e908663f02154c0e5022e24440b98559121d0846083865d04220394474883d022e244418285ed12261dfc180421181ca22bc10881ea822f198408340e5820e0794058802f0cc2045a017c313005200bc0724117820e20f41a4865d022e349c113c22b1bb9045e2f68173022e0aa41138a83098629ca08bc1e51b1210cc05880e51c3242446ee81fb022e21d42618056822f) (q (ReplayFast.packedGroup 6 0x1e845c08bf10a7a388c037831f004205ec15b83fd17ca23c41888bf70c66199c37486f103e607e472586ad0cfa003404783210c861e8c83785991ab60fb415685770e0238ac191824303f61994359894704a50c860138611191d0c463048260856f16e406a429d8802035208bc43f022d08ee0dd90908447005c4e983af086107de6da8f2d0efd06ee0f28fd9210a354c0dd83190efe3cb40748d811f32111c32e82f91b6e40742e384b70bd506ee6a990851fb2079401381f31b6a14440748f99088e05e680e8bb2828b2f04699406580ca349a098c2530ab2228a097c0270051048e4918ea4815b051453c40978c1218f43d54049808a08ea01bc9d30bbd00a60148c34805f006c29286708053025c0bc8df5037600bc04b8037090200a43138c9b0902375428d8fcd1d7601240974097805e09540564037812e00dc056cb17015a00a419a8c39045a08dc5b88beb07ba0c4201bc037005202b41378df5182200bc2438c371c6e0b6c0988beb16e230f423c812307a20f745eb82cd123d06ee0148a0682f300bc0148255193500de0fb8037066200ba056c02f04aa00bc01483351872281c29b8d6f0a1a1584830409784aa00be014802f012e30f42488541066a30e430680ad110a00a40178097187a125458b80ad17d6124419a8c39045a0f741cc40ad805e00a404b8c3d09220cd461c82370159025e2e78029012e0cd461c832521822c5a091c029066a30e471b8beb056a367c1ee8bd6812f30cc2e0802f08d600a450584930072122c58b8c37003a03d404b881717d60b040a6872f023e13143468c2d0e860fc43a38c3a812f00a401784930916173c1c48f73044500be04b8c3d186600a40918b17006a3b3c6088473066a30e40bc802f152e36ec37480ef037635dc5eb41bb9c6e2fac14e8d9f16e100be02587a9005d05e661d81231e3a2c5a091c09702f23b3c19240ad82462c5c2a08d95015a06ea0fbc029196505e60148c391d9e0cd204bc179074200a46598321140d00a67ec809717d600a458b90eb077630e204bcbeb00522c5c6088e0f1872025c5eb81f7187a15e40c98b7083ef2fac0148b17012e150401581f71eb20ada04bc02906e62c5a014ce0f187239b461e8029090e124c6198c111fb22fac2ff819316e21af41f040299c1e39b461e8c391d9e349c11a8beb0bfe30440c98b710052025c75b8bd70d7a30ca1f0c09717ad01863d7806087bb383c50383d10a6e15341808c93064a388c58b43d1a0ae281c17080fd8a9a3f3204bc373162e03f404b846b1edd025e6088373162e03f40158beb1b7e0f7419890c5186630dc2e083d11a6e1d0c3778667152e012c409809687bb15541c1437386e6349a15bc31116e1088e6a984191c8208d411b8cb2837706ec6a984191b4a390411b8c9a8377088c61985410c1e12340dd8f0b1b5e2f5c5ff804d056e21bc23a81799d9e3042056ca97021a02b40bc8c371e162ffa192cc111866383c5058c3d0a5e0c9450383d78a6e15341ab43258bf6185c1928bea87330c445b8822d193630e450582e5021a3b3c1e38c1f186a12446b7838886232f5c15982e501e6085c0fd82cd073208f45058f6d04de00740a683450d0e1b2c08f831108d617ec7679074873308e461c855505ca07ec11e8bd7073230f47ae85790c320eec6084399986a155417281fb047a0e641eb8bd7059a0acc24682dd123d0e6611c846b186a0e64608847518663b5c61343d7846a2fac11c8c3904562dc45eb8f3b021a30f438386a886e708d45f583d7046a2fac1b98c3487af08e411a802b186e0f7454083d687bb04343b8904d009a18fc32e8bff057a05f45184373821a08e411a83dd0ee215042e4837287bb18241ebc239187230d41dd8c110a5208ac5b885fb046a00ac61e82c10af211fc5eb83d7186e0f74619896b21761d0a1eec48105cd0f5e23f896107a318a47178c3a877700ac12a8eeb0962289c6198c37187a17041608ef70e7e1d0c37f868d1d1635a461683f3152d0ec605e90230f150eae4e1842e839314c41ab41a58bc61afa0cfc92301b6037c52c81a4832b0afc15e819e8317062c0ca81c8815b02b454b43a98a32144c1ab429589e217147eb4281a02a04ac2db41db8502076a10fc83906ad080e1d487730406087c520829487531efc49c8a4111cd0e7e31781ac87132c5c5f58c39141630f44958c3281db036407643798cb20c22197c32f11690db630a89fc86d7004c6e9435d83c240121abc57104de15aa1a4c02714010d1635180ef0a1639d21a0c6b50cad0c862a68300863f009c587431b8c1a0c0431f82f88603221c1378b4a84e713d426141ef9b5622120cdc273009a198c32f819b03de0c02186c47f18310c061728371069e009c6058c071eba17fc2db80a10c8a0ac20f7c1ef06020b941398a45061a05cc172835c861b0b940f78273004e0c0472e830d1aa62ec418d418f9f9a063a18dc2e5088a2482186c1ef06020b9413985bd0e02083472e81670b2642cc151833b1e5639f2183c931060a25f20f7c65f03dd066e32f830105ca198c0268dc11dc63cb48268e6d0a8207e416f8e5d0016066c1268f768603197c331830884e709cc1378d2705ca129c2b042ff949a3bec76a41cd839a0c1480642fb84de16f2173c2f51f0a324a171c0791c310b266938a12858f0f0458a427b8136) (ReplayFast.packedGroup 6 0x137c30983a880030604347800108fe00942ba8005109e000c23a846b012e31ac50d83cd18de183485b4097804a1a3c2ba815d000211ac23a811b01e2001423f884f0186171c04b8a1d079a31cc3038ebc812f150404b40c398e2287c63682310782319a002c0050d1e0004235817e800b1a3c000810d0742081c0c08003004a1a3c08d80050002057433e8db5021a0e84013824b004e11fc012808f045a316c0b890d1018508b60138517142e10043a041818006349a061cc0b04ca2a8a001c0250d1e000423f8575021a0e840018181109e030c103c0271519030e23580c283033cec00140c3846a08ac173400380060094347800108fe11ac2ba83a101863f4c2a08207079a060450e42078a8231cc0c0c24f0b9219642f740c38d1e000401285750236000c06180f108ea11ac0bf818104620ab41e083cd18d1060652a8a1a82ff093c02687ee818711d423f846b021a213c0618b63079a297a061c3a105ea12a44df40038472009433c868f0aea0574000846b08fe11d408d800301e2085c137810d0742030c116823702fe016c1e58a8b109e0b9c0c08a8d1a22100c4dd418188d60e843b082f30b960daa0bfc46b1516213c17389e0818711ac23a826f045a08dc0618a1d05ce2972061c47502fe085c012805b018600c47f58fbb040d05fe2358bdb05ce30fa061c46b01862ba41738aa682bb11ec000415184de18ec3038a528273324c3b28f850f2d034e21783ef0861034640380d31172034446a817f0e3e1b9474288cb09c20d843288661020d034e47080d1009a201c46a885d01a6232c0a888b881a72384069804d10ba034446a84e3100e0da4462815d1171034e470804d10ba034440388b906be0a02068c0d1036e034a068c0d101a70ebc01381390f4a0774069813905dd03460c081390f4a23841d780d110ba02a446882f709b60eea17bc1390f4a02a4468818111c20ebc068885d074e0d8c17b83bb9c72236a17bc18111c204e43d281dd0a0a1c5439587130e1602a446880a71162034442e84f70c3e132c264863507a6113c2e78d871d860bdc6d5841685ef13dc04a83ff05ee1272068c4e501a10ebe09c89d486c7060447081390f4a07742c4836311b60e9c4ea8e8c874f23841b088b886c716241b1802702721e940ee8e3911a210ec1d3868105de351a1d3c1390f4a077438c850686c7009c0c088e102721e940ee885d095e139421b8d4d0ec6236c46887671189060640381390f4a009c723804d095d04e60c088cb075e21741d388e102721984083836311710ebe1d388e10302232c09c83af06ce22e44628d27077609ec46a43bb8bae1d5a1d7c181119642440c081bb11950e9e0c0865d119506061d388d5030222e21d3c139075e04e445c8151074e217402688e0875f0bf445c418182720bf4693818104f621721cec59b083d0e667ec8a3c86d712a41b58eba87130ff40144385887e10f43c4402d805a38fa024c58500910c5e18b84c086fb1ed463d434582e620fc448811312710cfe0c588ec851b0a3420843398a9a0722186c4c111e105760ec85031b1a0572166c1b91ba106560ca8966852f1bcc6934271852e1c0a125ca6d154611fc54941a998b20c3458f41799e3a0c740dd8e15210a1f14476831d037636b40138d8513ba105c0a188c080ef03cc1668344803f092c018817304e2009c00f8069013e01dc32d866306ee0ce419f8d710949007e76286631e5a0134013817306fa0fbc138804b0b42100c68783851fb22a240bc81a9023209dc33f8da9069e30245fc801f12da16320bcc3851fb205cc013827106fa092c018844503f214447de819902f10e16762803102e60df41f78403004e09c402585a103362f945f48bf5063e2fc4012857b12322a045fb4207802e081c4aa437d84963d9a1bdcc19162630745b686a917a509c61258270865f0cbc15541ef8a6e42140f74373889a254447a429388660a4a0cac1950dd5020e248909280ff01fc041434d88fe25820e9cc2116de30ac35e8bd482cf11dc397410782ce041c4f288e310be074c46f81730f4e0dcc068c0d11cb206dc6e1871483a7041c471816710be10f41b24107820e196c46f816710be074c1bd84d714a238b446984390a0e0d3438f437b8cb6237c0b3885f03a60d3438f8502869b1b94714865d1199041e0b3885f118e0d34013865b11be197446681071cf1059e1be88df02e61e9c21f8167119a009c1bd437d82ce2334013837d114e0dea1bec167119a009c1c2837b809a238c0d7c35b0ee5059e1b981670cc6237a0b3c37d02ce22cc0d787a7004e20241bd80891c8d0dee0b388b3035e1e9c0f1837b09ae138426d894711ae23740b48e2707390dee1bd80a082cf162c0138e091b46231c39d816706ce1c6c1c487a71d4a202426b81d90a090e262ce8e652146022426b894686e70dcc1c2c173087a237a1bfc43f0c050df602688e286e710fc3d342ef85de201a1b2c36503a613942c584710ca638ca087c4410dc21cc436d8d8f0dc61a0c2ce837f1d52043c1be433586e201341b74331804e417a192c7fb05fa224a15bc44d056d0c861e68bdc856f1f7401442ad93f2288214ec04d025506c63df8939126e06c449e42538822104c32084fc848704ac0f08312806f00dc22640118022002438683851f7a35ea037c29d135a03542c48433004e)))) (q (q (ReplayFast.packedGroup 6 0xb3c2ce826b098e0d02019c0271c1e00cc6258033088e0efc6118d7d1e7100ce79d8e0f01c6036c693805f088e023c0198a22811f43dc28e40339c1e038c06d80df1a4e017c02e8f3b010a00cc240848f09ee055c01180790a4e05741d186ed0e52023c2b48e91062e17ec33080f10b82177453a8a2c81e303c4621408f9c1e038c06d80df1a4e017c02e8f3b010a00cc240848f00f2055c011852702ba0e8c37486ff011e17ec26084a10efe03ec229866d063d03ee62185ff17d9023e70780e301b6037c693805f00ba3cec04280330902123c27b807907d6272c0ab80230a4e05741d186ed0e52023c07d81bb07220284543819310c6211c1df81d281f703ec0a481610bba16fc2e082af065a30020b0cd3b063a06920a4c7e106ee21e2047c6610972052400b81010fc20e3c53a88788067055c0118f3b00f2383c293815d07461bb439486f10cfa038c06d80df1a4e017c02e808509ae111c2198173018200cc01284c309760204134859d0bf6198428e84651d2201ac047817519ce288c23885d90b7e17042e1879f17b1057606d8d2700be3cec235815d0102090c54640819a4e036c071810304e202042f9415d88d6036c693805f1e76090c8324157888e349c02f80df01b6038c7078027089243dc28e8a9a810b01e42238417010a3cc400b810321dd051e16e8dc0827f197c3a541299dbe0a6a05aca31016a0c1419240c986ee178c095837c815b339c47b812709aa0324056412790860d943f940c986ca1fb2056c8590aa6206a041c78308862df203dc07b1a9d002e01380c901120c6c056815104de002c09f808308321834180854f07520dcc22e40c9824e04a4056826f11321834005843301921f72093c127025202b413788990c1a002c09f808302a2103c2268431038e3762093c0ad04de2264041802907de2a4c54a8239127502b60418127015a183429986391e062212093c0ad0c1a14cc24890851109002e30681730ae6002c0b98a8a80170544707860d0a66123424884851e5a07e47cc80e9082e002c26883a9088e0f9a092c54f0a6e0d5a082ce0f03dd0096082889b004a1f7c04680271c8e2132082c84d128a009408289850fbe01344d48e850dc61c6c74e4105804e041433089a6820b00943ef884d00aa0dfc182894481ff077421f8fbf059a1b1a012c94501fe21340dd8105134e130c01241058cc203fe082804d020a078404d80ff02d213c40d5884d130a075c4d482ed06e21b7c36081e1013605a427881ab067a292c086803304d2213414a894505320bf41624105909a26140eb889b020a26a417686e30e361eea082c98511360d6407f8027109a1dcc0828435133104162778e2d06de0a0207fc027130a268407f889b06b213744ae40ff9342261407f89731b9e26a44a284db120103fe0b08032813b07646f540739aa6049c0bf87b1013a01cc0ab801f02090276092817f02f201cc720826f02ae049c2c9858f063a03fc04e815d076a0e6204ec241028e12d46b3902b08ce027480c40ff824a05e418e817f02ae01cc0938593009a390413781730982130c27b8185216639dc10680ff0519061618e84c1028e130c3c88459041616a4146417f804e0fe40ab83f1020a0fd40bf83c320f505fe039812702ae0fc4720817907ea09bc0b484d11ff20e0a0bcc65f00e5046e1f884090b06433a082c0730cbe39043318105103a0c72082c11b00e6197c331831d00e605e429e8d531e3a07e40068e4104de198c093804d02fe10b41fa81ad042642cc08283170ab905fe72080730cbe09bc09381c5073606120bcc583066505760048e2e824f01cc2ca812702af16e403941279c8201cc1378d53024a0ddc2f1802707490496331807380e6390401390851aa608d464d40739c8208d4842815d02ae0fb41fe84011c8201cc0bf800306320c54013844d0986130455d849d02f2188c0938125044505fe0bf911080e7009c0bf815d089a055c20d83ed07fa1014200818b141227040cb86e90dea01cc88889f0831705740bf844d03164444204418b87fa1014438818b0dea05740bf906f089a106c1f683fd080206345d9904f13ee0f34617807100e60b541ea8b8d0aee13141d884a9188506360ae817f20de113420d83ed07fa10046078c1700e201cc16a83d51766413c5c28577098a0ec42548c12831705740bf906f089a055c1f683fd080a100421982e50b1219ec37481bd03822ecc213904f1f9a062c5fc91150bc5062e6078071182e006c1bb8335031605d47158e691a1e023c0e58055031a180408489ce83830f3462c866718a106f654f83cd152505fe0ae844d07da0ff432e817f1d860ae20cbca171422199c502417f82ba113432e83fd080a109c0bf847d0c86060625288710896096434d417f9dfe057422689510acd0576720877f02af18ec30541238136017402f86a701b6048c1ae832b14ad046e11a8e40820b08340cb40f1877e3082002c5b90051000e32e80051aa6000c7ec88008187354c8274097804e2e2c54e8259180900167258004804b0c1447840059aa6198c32e86610a7a41bc0e48005004a10042ae4025812e0092002c6611aa61974331906f0392214c29e85990b023cfc11d8391000a06f40e08105138627ec32686d8812f0984711849e804b388c780827d02ae009c2f04005839227241de40038b6a) (q (ReplayFast.packedGroup 6 0x8fc2a340ad8122021c1728d53006610cc0b980ad05e20bf40eb80af12a62494223809b0bb6250c2cd87d10ee602741328555044102be05681d705da1b8c38d84331f7d02b60b98447015a20ac68c882710420d6c2bf40ad86a610cc3b94091812210cc03c85e30ee5024603c85e306ee339c04382e51aa600cc2198173012202b473d883f132a09141408345088e3efc07b8d1b02be25ec2ed871712de05644c7825f0e12181407d40ad812201e42f18377010e0b942198365024e24f4175811312be03e42db409180f205cc44880f11129021e0198091010e354c0b98447015a42145d9904f15ea03241b680ae819307ac03c8033067a0e3c17486371cda1b42056c03301223e6403c8d53015a0692057d085094902460fb8090810f02bc0fb80af02e6021c22380791aa600cc2199085176621c48278af504ca07ac25280d10da20ddc13d8fa4815f024422380791aa600cc0d28f99015b35fc64781e101c9024603c809b0349021e2238079012210cc0b9811d051e24e203cc447004e06ec33080791aa600cc6478bb315ea176c06f40798cc205cc2b9853703ca354c019817304761ac41d483570cba087c2a6854f1b6632846c08f9902c643040fc800d05560cec1ba81a71f92009c831406d82e601cc043806d0cc20a24848406d810e39040a8806d1aa605cc0568079124e02ba03cc0871d8a02b40b984a700e614c40198d8105c24304720815100da01e46a9864113be12746ad8c930ac609fc0a387a0815f10044ef40ad81b601b2043c03300e6390429e8e23047a01b403c8d5302e6021a04bcc511eba3152047d04f21f62eca043c0271d8a01cc8278bb303020fb4113840106220422036c06d097603fc3308079006605cc32c840520de0fb42008d811f32134c04386dd06e227340ce408780663e64043406d80e603fc03686190cb204fa043cea509b2025a036c17300e600cc07f853d221e160403c84051f32021c32c84010aaa0b8c330843300da3a9409580c905ae02b43fc406d8066360403c86dd011e3ddc057806c81ff01cc26188f101fe000c18440ff80e6130c47880790006370439c80ff00e6130c47885891aa600cc21981731dca0c2c3b58101024607640ef88431082100486d41238b3a0c0c6e385ab050602842aa8ab1132d040607f84c31aa60134320812b04f903fe31d85ec81f705cc4c584bb027613a420e40f18b1603c207bc3511cb21c5434c84e51c26097419440f18866339c22380f106ca1f444bf40f18fa2222a043d0d7010d038e0b985f712f606d44be40d181a2162c2b240df847a042a06dc03304f5030618187d111f9023e1cf837681030ecc261407f80aa03fa037c0f703d901b601a877a80d70aec0364065887a00a202ec43d099d00f642382c1056a2c32019cd271e761dfc0198d2700ba017c06f80db01c601941898b43149205941f6803d1e76383c30c8d2700be036c0718065062612e402e90c901be2d0c0198a4902ca1d7c035817508d6355c79380c10a4e009c1658449004608ba032c06f007a349c02e805f01be038c03f83fb200a19641f4806480ff349c02e805f0102425401e808100de196479d8e0f0c3212e469386610066017402f80db01c6023c08085f300ca01fc4d883eb093a0ddc09c406581c6036c6938661011e040401980df00ca295c51581c30de5020601e806f1e76383c30c8d270cc200cc02e805f01be036c0718659010203c427e83eb011e05b40808a5681e312ec0198d2700ba017c06f80db01c6248c6c983eb010d020601e806f1e761964693866100ba017c06f80e3200a0202047cf3b06ee0652040c02706ee28b2037c17300de209c01e8661103e036c0198275101a0a0c06f843301221dcc694830280df00f479d8e0f0c32349c330805f01b6038c03780811456009c19a819f1ab20d1c2db8be31816354c5e887cf17f1021649282f11279020606d80331a4e038c0b7833b0f3e145479c406f8066383c01e8d270cc2037c21980530cb2009c22385db00de05bc4fa80650e060ddc1f5813311ca0434363406f866a0d3c6a987e2807b009c01e40658066349c06f80db01c605bc0b58a56807b349c03284470066017c06f843302e600f470c808100de215c48b899d1f7e076438986fb1b1e1be44d583311c9225d41e9816f11061c0a037c03d1a4e197470784470066017402f817300de0ff420083ed20de021409187991f2204c464a406f81be00cc0328447007a02040378f3b1c1e1da40b88d531e7202847ae85151afa0ad42dd844920b61bf469e8b7f04ba2f7a040c65d0066037c70780810ab21da4042ce0f1a4e00cc02e805f0866162420083ed0b66314409187990e761fdc38d8fbe81033cec70790590066037c0b9806f01022df201ec1731c1e037c019806500de111c79d803d0366176c04090591846360c5a740818102130201ece0f01be00cc01e85591c961da201ec03d03b2077c420408183263e1201ec43301be349c019844700ca01bc6e087390e1e38346948773032624144be8f850df62632019cd53088e01e411f8f3b1a4e017402f821701be036c0718e0f0a4e02141f581570066009c60e8c1b1832303c11a819317ca07fc60a808f007a304c2408080807b30342ff8b6d03d201c42bd8395136e170435087250e4619cc37b866b007a1a7c1ec86a50abe) (ReplayFast.packedGroup 6 0x1c226407b8a7e12442f7407580da00c46a98db30a2a00440138fd90a22399c7de809f125a376c03a807b1bfa079c197407b87162ecc82780171f9a2f1c04f40179766326c0c7904e8023009c00b8d531cce323c00b8d5317ca399c5f98011079201ea00bc06d002e00446da822b025101ee3a48028808f06cc3e6838705fd005e6da8d531cce01b40188fbd00963cb414d809d004e005c03d80470806326a023c3771a1e0e34023866109b2025c03e4047893e12746b78bb2802f02547968d5300da00c400f804b1b6a36cc28880270346343c14d8fbd0332011c2898017011e0e043308fdb06ce02cc10a80830812113401440b39a1e1e543b2849d107a130c2f0408f80da00c47338d531b6a009c14d8fbd066a023c10282a10cfe0cea047cdc1011e017a04ecdb30a2236d403680311f7a013404f8ddb009a01d4797829b1e0e085432e8dfd05b2068203ec66d13462c72036c173000e005406a806d00fa03a40fb865d01a2354c2d3843d1cf501f6036865d000e005407481f7006236cc6da829b066a144c102820b1ea601f204dc02717c901b600a800701d20364036801513cd01b600a800703ca03b40194061800e0054740405f855220f44ac82eb126500ce01980159fb2009c0038029002a001c72680610cb200541ef8007016638c404d80611a4e198402f806d1c5e36441bb845c813701846938661004e001c06e80d70126026c01482630be600540818d531a8239341fb80b11e5a127432c889f09b20272030cd2700c2001c6a98e0f0b4901860038e0f00c2354c013838301c20a5a030ce0f00be035400a8d53004e001c1c187530982130c25480e101be036c0308e4d07ee2a0424e40df82e60552032c007004e05cc0328ee481b7079414940d5800e04ba068c0070a6e1cda000c0010de1032622280aa818f009c16540bb8322105a016c65f003e198c0b9806704de35c401581930176018c02086b9018e066c1458027153600b422440c782e6019c002802b032602ec0318041061a23c4702802d1f923fe437380d4818300c440b40af87b63a9c2ea40ad92a20ada055c0050b79024617d8005812210cc002805904de140204ec37718090246725802707120014852802880af09bc11e40059c8209bc002807315ea1c02002c0050326001404e8d26800b01cc002826f047a11146a9800500e60244331826f0b2a28cc02b85e28123001429e86d90aa209bc2ca80730b1e111433185d11dba046c1bb80578336169a002c5b50b2a015c0b9807301223f542b081eb0a76102c20386c907e21114013865f0cc610b400281c70312061c45e80c70f1d024602b8073017a254425683ad1a8a0b7c2228941054642ca02bc057012201cc29e8f5f0175024605585b500e614f411e855d15ea3b3c08d858f012102ae02b909b0139015e693807300ad027603985b50e0102462a889d910221b62009c01302820ee2045c2870f85021e15588ad12d101e621e802480db001c074819312a2005202ccd530b4900ce00380e8803727a431840078866009c003801b05ca047200dc087009a111c003802700f201b401984330036135c27a84ef08061dd46c08f99067a0d1c19b846700b2200c62640598976427c38887bc8037021c00d807906f2021c2238007004e01b46a98033086601643b9833d0c9e002c152823c80b3021c003802700da354c019843302e61dcc19e864f209e418c32c82108037001c01384330239001e013808700f2354c019843302e6001c40f883f088e20ec2cd801b00b220f40268ce70fe63da46f5835f09c6346c2aa809080b301e40b98007107e111c41d859b004e021c036804d00b1006e03c8173000e20fc223883b0b36009c043806d0116006c02ccce70c360164420408b853a021a003c02700f210cc0ec8007003621b4045893302563da47df87150d32138c0b980791272354c0198433088e24c42cd8d070fa215540c180918f5a06dc210408b803605cc03c800712720764013808700da111c498859b0c36028402cca750bcd001e0488006803701340434007813a021c03c8d53006610cc0b980591dca1de43bb89931f7e1c5c38a86930d3202ac4c7804d200622441a288bf039a054c76885f9004a04d409b801b0116262c00384570e0a111c302871108a20dbc8428a3481570164043804d00f210cc0b9900311220d140af4059813a076404380790866141c38b87150d261a6402c80ab05ca013418280b5088e0d7c0898f630bb6053c4c8813b178206fc4c640ab80b2076421985070e2e1a4c013808700f206d40a9804d1125016622381d90866141c38a8699013a009c04380791aa600cc02c82e5009a0c1418385db016a166c1af8deb1ec615540a2899080b301640ec84330a0e1c4c37c802700f206d44be81070b3637ac1e3850f0d5e241204ec1d9004e01e46a98033086605cc048831d1a76027422380e30b36321c6f5409d93263f044ad40918cb2021e0138087012202b4223809d03c20b9403c8033086605cc04d80af1cf620fc821897b1f7e327c38989031b1e02ac2cf86fb04da25944c540af80f201b46a984330b1602bc41d859b0f9213fc39d40af83b201e40198433193e030204ec1e105ca01e40368d53006610cc0b9893d132a210c223809b05d625fc64f895f1f7e166c48385db0e2602746c7855504d6))) (q (q (ReplayFast.packedGroup 6 0x140228413088a105c172826f004e315c4dc8c2f085215ec0158733209e2ecc7708f0b163e31640d480470b1a2f7431287bd062a3ca202cc26f004e2a7a022c26f019209bc05583eb004e00847988585005608a453b8277209e2ecc05c8d5e804309bc002876880370cb415382490f6e07cc43a83348027207c03c80850026026c0428939013a155c2ad88b7008a207c02a80851272196449e85fb0eda009c74e807f1c8e001c08b8717021a01ac0448021014a029c05182e50e1205d4473801b1266048402c8d1709da24d466e813d1f4e247200dc045010a009c02a8939000e029c74e87170d8a028c052807f1c8e008408b814b03aa1db43b784e10222080433786bb0d9a0c3c2c58471111e006c32a8343053d027604289390cb224f404e873111f5027602287191d39026e04a8930812f156404b873d0ea2099a04bc6850d2e0d540dc8e6a812b021449c80a10ab2011440f82850e9e0154473891d103a009c2b982c8810b025c04a8085025d025640f8079808a015403c4085888a24c203cc079010a21b203cc175008a02a403c4085812e021404b809d0a0e011438c868101520334044841b000624e403e839d07a610541698412810b04bc02284451262009c7a14079903e011474e8055008a21b438c8681019501ae436881f127201ac02284431f7d01ae38c8681004e24e40228443011a033a034c0c70b7611fc0b8406790fe02ea02cc09d01a500be0f4802e809f0a0c08740478a5601aa01ac17d02ed004e02284411271003e4eb82c71625001e2218cf710a9000e002800720de003c49384df0a62291c0ad804701aa354c02c80030866013c83683e5038e12cc06b8013006a1f5c03c4035800a001c837800f124e291c3d1815b09be011c06a8059000610cc298804f07ca071c83684b300e6035c009840d006a02bc5278dd70136178201ac005000e41bc0078927148e056c26f804701aa016400184330a62013c1f281c720da12cc06b80131aa6094c23089d300f200d48324013838a354c0e4807300260e6c03384891c1e1782033c41100ce127a001c007000a003c26f8583008e03542048d53124e000c837815b005210043eb8069013e00142c4802506060142034c0470052001c6a9800520de003c0ad892708023c7424f4059800e001400784df0b06011c06a84091aa6249c00187a320de056c29885550b1202fc06c84330802071c3eb8095096a27ac01280510b3a027c2d54047800e001400784df0b06249c0018085081201a2007c0270056003c02386090185011e78e802b000e011c014840507da0014200906f00b201cc00786191aa602dc6b784a901b60ee400481f4816f343c24e84cd0cc2139c3b989831312136c4fb4047805610cc06f400f80b2003c002800720de412c2138027008d003e0038005001e000c332400f80b201cc05b80db15ea001c29e804f07fa003a027c00504361662007c0050802016403980b701b6001c8378fcd1ade013c3d1853d001e1d548268e23069502de00380050f4641bc00780730b62001c00280591faa354c83780731a4e3f3401382e10216323a04ac00501b207141f14059804e02542198058812b00a41fe80dc800f0134002802701aa1964070833901b202dc04a81c90a9e01cc0e382e1015a164481182890cba001c3d040e1804e00ac0708d53176503860398e1701b618ec2c885970cb21544291864301c217341588d6f10f903862c8859700e6385c06d804d0c8218ec32185512056011c20283fd08da388c1688a2d20fa21ba06fcd531935011e6a9804681bb00ac5d9406980d201f409740db805608f2023c02b1935001e00380468117001c04540ad800e02b206cc0070755035e003838481ab001c15b40d3800e06c2068c007040502ce00381d08097001c025409f800e091a04ec0071471026e00384be8133001c3614097800e245204ac0071a9d024e0038dda811f001c08a4085800e27ba036c0070fb101a600387dc80cf001c3e24065800e01a2031c00703cd0186003878680bf001c3c4405d800e1f02024c0070f8d011600387be8087001c3c04041800e1e3201fc0070f8500de00387ea8067001c3f440158fb6001e00381f70065001e0368061000e424401f865900c9001e848803f000e017406a4007802a010439a80d5000e0f3c3994007807e424403280150e6a03541e583c5004e001c01b80e917f62fe404c80930daa3afa020d0910bc500fe6a9809b01aa009c00a83cb140100de00a800701cd00ae79d802b002a018c022802700ce08e4020809519d200b401f84bf006e010c15b80d31386112462b825d00922e32020c027005600540318045008233a404a802d007e019c11c84bf00860adc01b80d313861124614825d00922e1a020c0410cc2025a020c095004e0054674802d0056018c0228067097e35c40c980970d72027401b8239077e00fc022804117ca307464a805f17f2196415f862d010a20aa02fc011067e023c6878c93093a017a04ec095002a33a4016802b00c600fc02282190899025e1df8027002a33a40158063007e011402080670472025c5f28c1d0bfe02847ae82bf04660cfc5fc4097812a0054674802d0056018c02284bf006d025600a802b00c60114033823900b1023e687837b089220d41df8b6f162a30ac3548bd4810717fc314834c80fb) (ReplayFast.packedGroup 6 0x2140d780068003009c01980011cda2a6c0108b1a800300cc86080331c1e421401385e1153623c46278b1b157a000c6a9888905823054832802f00020e8a019c02b004e030a014c02b10e1008e01380291536312460a825d004639b48608b89189e438c3eb8c4b1e2e03ac5ed86ed0b861ca469b88f11fb20f345074029a182009c01e85890832009c711802b0a2614445d980451c2a37e200ec027003a1cd2012c14d00e10086700810d002a009c84281511c1e00242f08029011a354c038803300720104012824f17de0acc010404189ee126201cc7fd0b16019a019c60714d100be00a8027011a0204014c0410b16017a012c8510b16009200ac0150052010c02687ef039e01ac01c85070e3e1b9471480508053013c0268027005204ac0178b1b1c8e023a017c8a90053013402b8659005e17946b0800b00f612147968015009e00a4013800300122a745368a9f15262a6429280f512e218fc548402f9aa6013c01480270066000c4528417005e108c015894c8067013401480030065015e0278029009a009c54d8f2d00ad01660bd868a80a31974009404f802a009c001800904ca196403c802f0ee6197404a402989ea014401484030c96013a028c02909ae009c0018009002a0134028805904ca022c27a83fb025641944378e1d00b9016602880290806009c54d40518cb209ca027c0270006002432c84c3101500a60138029002a01e201cc043088601aa019c0750c9d00566a98033002a009c086801e806718fc0018f3b1aa63cb4013800900664214013803790e2099425240339e5a196400a804d004e120c32e82bd00da1ffc05a4015809a00540018037006618fc2db4037804e013a019c027001209947968a6c802b39b4028812a800f01340198007006e0054330804d0071001e02680330006002400380590cc201840488e46800f01540ea804d006600bc0018009000e38f408b807f1c8e06dc053871305ca043404486cf012202644cb891b03c60e448668409067a02844bb823f05660c9a04cc66100060024017804d0066015408b8e47000e02440ea8e3d0e2e1aac0538907010e07ec04c88cf0ab6089204cc04d103a257c1758012812309943b94033887e00ca00ac04d022e047433080148103000c0044039802a0bf4024400581be00e4002803920ae00a40488237010102464b18c22806710f401940398072354c82b40398072430401480991aa6024204cc00b142e43044eb8349058201e40144039807200a2048c3cb162605345f24005800a27ca045c0050115021e00280ac804b00140124085800a0342040c0050a6901f600280b280f3001404c4073800a27f2038c0051a31017e002805e807f001401f406b800a209a033c0050ff100ce002803280c700144a94061800a265202cc0051365015e6a989de80a3354c32e805720fa013427a84970006012c20c83b300a2388c2898e151b7e018c1f384251aad015e02b8027003d015e27a8487009a277a028c4eb00a2000c3274051804e014422f804d1b7e013a028c4eb1d46197419a404f9aa6007a01ec3db005d007e02c80671c1e013c00f803c809f019c7078059003e013c02b800f058235fa027c00500ce383c00f8a2d00360cf429b800320ca415c2f090630a9a0f5c3a6856f00d614840128051107a018402781da80d7402c04385870846176a00fc0050a6e08dc4f9801f0add019e02c802b11420b041618c8f094a01cc00b80670036031c1608c8f00e61da41e6827880cf016445082bb10c604b44e74045800a3f34022800500fa109c0334017805601d46d98511002d01666a9805900561ada02cce0f1aa6313c50c80578c220f5a022c42301a900e600280d6805f001406a402d8056275a010cbd317b211d4586401f8a9a418a00ec26513810026004802b14290026004801d183628dc626401d80120f348608c568013002400e908518ad00766a9802b08c500266268005164200ac50a8bf5029a0074004825516aa3bac622846f18b61c9c62980f505820b6c08f816716f21a24262803b043a19dc618805b07e60fa40624009800a2c845fa802b08c6315c0058c5b0582331c07e8c1b142a053416d820f0f9e0b8407a8bdf19263112002c65f000a04140028dab0056011400f80090156111400285fd076d007e0f88005803e009c0158d53007209bc04884451766413c3a680bd09522bd413b81c5005a02446a9802b04de11145d98af501b600e432d865f04ee412c17c86b7017a128482784a9000a00842318871010222843ea8a8d005e0f3438e8257141900e66a98027005609bc01080050072015c438904f08c6197c26184c104ba094434d4057812209bc0a14039804e00ac137904f000a105c32d8027000a0084015846304de21c414880390a8a1adc788846b0902123c45087d504ca12940178393079a36ec50486e9045201c42bd89ed03fa09e44ff832d049100be5028c13181e0e5c2e080f5005e08a45b640398056015c013809104de00e484d8f9e807300ac02b809121360164015802704de02440108bb3214e00e432f84b107f609540cd865b0b5a133445185ff0be901660158057004e0244137875d07d22eca016cf3107d61342010c26f0192008413780db00422bd4016826f1aa601160138bb28043354c00f826f0042009c60c402180420164011823f0b42)) (q (ReplayFast.packedGroup 5 0x1c6a9804b0006009c01b8008800f4304002c0030056002c0068027000a003c1ff801f000e03046bf87e507ae17ec5f28bf7000a0024296853907461bb420187291d8e1422003c015004e0024005802b000a003c1ff801f0866003445086b7080601c400b89f7094a046401a800700c6025c024400f804e0024015800b001a004c00883a1001e006443886b704ca0974252801d079a1a6c4da801b008e27fa00ec027001209744dc8769008e00e200cc0270056003484283d71afd004600980270012003400890851aa62f92008c0150056002c0138d531832007c5028071014201542ac803e8017000c79680010016354c79d800d004e323c00a8f2d0026000401380090016354c79d887104ca01cc252400d80060b940068011003200ac013801d1cce003200cc00d00623b240068027001200ac0188d530032275c5098a05000a100c50880831502285a00cc00d004e002412d8d53005600c40118b8d00320192011c00d004e002412d8d530056006404983cd17090066013804d11420af4012400d801a006401180271aa600a2011c027001200ac132801d9aa6129200cc00d0026009c0048e0f07ae354c2a5801d0782009c54a826517f500366a9800d0002002c0158023004e1f5400f802d11d60062016c02704f2006c0174019804e004c0928009005a031c00d8018805b00041eb802700160f040168a95003609745c3402d87820f5c5ea87cf143100660a6802715262f4c5b68077007619d4343805b011a15d2006c02b005a008c000802705ca00346a9801903522a3403490d1005e07cc11e83cd078e35bc606402f805e2812016c02b004614dc2a085430026009c00c81a91eba1ada00cc019004e00b413c801b005d00b601680271aa61a7400c8009002600cc6dd86f10d1e430c1e687690073006c5ee4033953e3d74551402f93fe1f3c50b4019804e354c0098c19018e307400d85ff0cd22f4a006c0130002009c2a08a811b62354c104800d003200cc0178a051832031c5498b13182e2f4c0a682b301e6430c34380ef0dea1bfc1e38c0d0462304c22a806f181e0c8c6e5403388d64094058402f8046009c00980091502006438e86f10d1e1504104802f005b0534016402fa1860c844ff402d8026009c00080151aa600ac3ad8a05138209e400d89ff056603cc3e78a170bda36bc23580591421008e013802d1aa6004c029800f804e22841eb800e8043000477080228027000430480150cc200ac00080270012354c002801300522ecc12e8265094a0ddc02285110a32154403e8f2b049a1a6c3b44013804e00142198d530bf6155425390c1003e01c40098027010e) (ReplayFast.packedGroup 0 0x560014001804b000e354c0138009000200844844007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24742 : (runProg 6 (evenMask 217) (s24742,get4 s24742 0) p24742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24742 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4924 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z6794 u88 88),Z940,Z940⟩,⟨(R u102 Z1964 102),(R Z7516 u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R Z3093 u64 64)⟩,⟨⟨(R u65 Z237 65),Z5126,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1190,Z6935,Z1190,Z1190⟩,⟨Z2163,Z7642,Z2163,Z2163⟩,Z3395⟩,⟨⟨(R u65 Z446 65),Z5459,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z7068 u88 88),Z1408,Z1408⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z7768,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,Z3701⟩,⟨⟨Z692,Z5732,Z692,Z692⟩,⟨Z1606,(R Z7399 u88 88),Z1606,Z1606⟩,(R u113 Z2732 113),(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4971 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z6815,Z989,Z989⟩,⟨(R Z2002 u47 47),(R Z7533 u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u63 Z3128 63)⟩,⟨⟨Z300,Z5184,Z300,Z300⟩,⟨Z1273,(R Z6957 u88 88),Z1273,Z1273⟩,⟨Z2189,(R Z7679 u44 44),Z2189,Z2189⟩,Z3465⟩,⟨⟨Z484,(R Z5518 u90 90),Z484,Z484⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z7093 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2537 113),(R Z7846 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3765⟩,⟨⟨Z716,Z5844,Z716,Z716⟩,⟨Z1712,Z7434,Z1712,Z1712⟩,Z2859,Z4773⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5010 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1025 22),Z6842,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u36 Z2049 36),(R Z7553 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u128 Z3217 128)⟩,⟨⟨Z353,Z5245,Z353,Z353⟩,⟨Z1304,(R Z6987 u44 44),Z1304,Z1304⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7702,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3566⟩,⟨⟨(R u79 Z551 79),(R Z5564 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1502 22),(R Z7132 u44 44),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 (R u82 Z2576 82) 113),Z3847⟩,⟨⟨(R u79 Z744 79),(R Z6717 u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1822 36),Z7471,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u49 Z2920 49),(R Z4819 u90 90)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5088 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1091 22),(R Z6875 u44 44),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2122,Z7576,Z2122,Z2122⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z394,Z5311,Z394,Z394⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z7017 u44 44),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u48 Z2360 48),Z7738,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3617⟩,⟨⟨(R u15 Z634 15),Z5629,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1518 22),Z7170,(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2680,Z3878⟩,⟨⟨(R u79 Z786 79),Z6742,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),(R Z7500 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2991,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4935 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R Z6798 u88 88),Z950,Z950⟩,⟨(R u102 Z1968 102),(R Z7520 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u128 Z3109 128)⟩,⟨⟨Z247,Z5137,Z247,Z247⟩,⟨(R u22 Z1194 22),(R Z6941 u44 44),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2169,(R Z7647 u44 44),Z2169,Z2169⟩,Z3413⟩,⟨⟨(R u65 Z452 65),Z5486,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1412,Z7079,Z1412,Z1412⟩,⟨(R u49 Z2511 49),(R Z7788 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3719⟩,⟨⟨Z702,Z5737,Z702,Z702⟩,⟨(R Z1631 u64 64),(R (R Z7406 u44 44) u88 88),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2753,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4977 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z998 82),(R Z6824 u44 44),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2016,(R Z7537 u88 88),Z2016,Z2016⟩,Z3194⟩,⟨⟨(R u15 Z309 15),Z5191,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6971,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2217,Z7684,Z2217,Z2217⟩,Z3506⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5525 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1470,Z7107,Z1470,Z1470⟩,(R u49 Z2544 49),Z3773⟩,⟨⟨Z720,Z5851,Z720,Z720⟩,⟨Z1765,(R Z7439 u44 44),Z1765,Z1765⟩,Z2878,Z4783⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5034 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6847,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2066,(R (R Z7557 u44 44) u88 88),Z2066,Z2066⟩,Z3221⟩,⟨⟨Z372,Z5261,Z372,Z372⟩,⟨(R Z1314 u18 18),Z6994,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2318 u47 47),Z7715,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3579⟩,⟨⟨(R Z562 u76 76),(R Z5571 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1506,Z7136,Z1506,Z1506⟩,(R u49 Z2598 49),Z3858⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z6722,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u36 Z1830 36),Z7486,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u113 Z2947 113),Z4827⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5102 u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,Z6881,Z1129,Z1129⟩,⟨Z2135,Z7602,Z2135,Z2135⟩,Z3319⟩,⟨⟨(R Z402 u88 88),(R Z5424 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1396,(R Z7022 u44 44),Z1396,Z1396⟩,⟨(R u102 Z2379 102),Z7751,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3632⟩,⟨⟨(R u79 Z648 79),Z5650,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,(R Z7308 u88 88),Z1530,Z1530⟩,Z2691,Z3886⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6746,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1951 102),(R Z7504 u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3012,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4954 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u81 81),(R Z6802 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1972 102),(R Z7524 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u128 Z3114 128)⟩,⟨⟨Z275,Z5145,Z275,Z275⟩,⟨(R u22 Z1198 22),(R Z6948 u88 88),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2176,Z7653,Z2176,Z2176⟩,Z3432⟩,⟨⟨Z463,Z5492,Z463,Z463⟩,⟨Z1418,(R Z7084 u88 88),Z1418,Z1418⟩,⟨(R u113 Z2525 113),Z7822,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3756⟩,⟨⟨Z707,Z5745,Z707,Z707⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z7410 u88 88),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R u102 Z2787 102),Z4753⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4984 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1005,Z6830,Z1005,Z1005⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7544 u88 88),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,(R Z3198 u64 64)⟩,⟨⟨(R u79 Z334 79),Z5219,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1289,(R Z6977 u44 44),Z1289,Z1289⟩,⟨(R (R Z2236 u111 111) u123 123),Z7688,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3531⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5534 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1481,Z7114,Z1481,Z1481⟩,(R u113 Z2568 113),Z3823⟩,⟨⟨(R u15 Z727 15),Z5868,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1811,Z7444,Z1811,Z1811⟩,(R Z2884 u64 64),Z4802⟩⟩,⟨⟨⟨Z139,(R Z5041 u76 76),Z139,Z139⟩,⟨(R Z1075 u81 81),Z6854,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2105,(R Z7561 u88 88),Z2105,Z2105⟩,(R u63 Z3237 63)⟩,⟨⟨Z377,Z5289,Z377,Z377⟩,⟨Z1364,Z6998,Z1364,Z1364⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7723 u44 44),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3591⟩,⟨⟨(R Z588 u44 44),(R Z5584 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,(R Z7158 u44 44),Z1510,Z1510⟩,(R u113 Z2636 113),Z3864⟩,⟨⟨(R u15 Z761 15),Z6728,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7490 u88 88),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,Z2977,Z4846⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5110 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z6891,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2143,(R Z7623 u44 44),Z2143,Z2143⟩,Z3327⟩,⟨⟨Z406,Z5432,Z406,Z406⟩,⟨Z1400,(R Z7029 u44 44),Z1400,Z1400⟩,⟨(R u102 Z2383 102),Z7758,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3641⟩,⟨⟨(R u79 Z659 79),Z5662,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7313 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R Z2697 u100 100),(R Z4413 u90 90)⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z6779 u88 88),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1956 102),(R Z7508 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z3016 u90 90),(R Z4908 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4964 u76 76),Z35,Z35⟩,⟨Z976,Z6809,Z976,Z976⟩,⟨(R u102 Z1976 102),(R Z7528 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z3121 u123 123)⟩,⟨⟨(R u102 Z286 102),Z5173,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1235,(R Z6953 u88 88),Z1235,Z1235⟩,⟨Z2184,(R Z7668 u44 44),Z2184,Z2184⟩,Z3452⟩,⟨⟨Z478,Z5507,Z478,Z478⟩,⟨Z1438,(R Z7089 u88 88),Z1438,Z1438⟩,⟨(R u113 Z2530 113),(R Z7836 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3761⟩,⟨⟨Z711,Z5820,Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7429 u44 44),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2801 u86 86),Z4765⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4999 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1012 82),Z6836,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u48 Z2038 48),(R Z7549 u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3203 u64 64)⟩,⟨⟨(R u79 Z343 79),(R Z5232 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1295,Z6981,Z1295,Z1295⟩,⟨Z2271,Z7694,Z2271,Z2271⟩,Z3559⟩,⟨⟨(R u15 Z518 15),(R Z5539 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1497 u95 95) u125 125),Z7127,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u113 Z2572 113),Z3830⟩,⟨⟨(R u15 Z735 15),(R Z6389 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),Z7452,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u128 Z2899 128),Z4811⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5055 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u22 Z1084 22),Z6867,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2112,(R Z7565 u88 88),Z2112,Z2112⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z383,Z5297,Z383,Z383⟩,⟨Z1381,Z7005,Z1381,Z1381⟩,⟨(R u48 Z2349 48),Z7730,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3613⟩,⟨⟨Z618,Z5601,Z618,Z618⟩,⟨(R u22 Z1514 22),(R Z7164 u44 44),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u36 Z2664 36),Z3874⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z6736,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1896 u38 38),(R Z7495 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2986,Z4857⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5116,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1183 22),Z6900,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2153,Z7634,Z2153,Z2153⟩,Z3359⟩,⟨⟨(R u65 Z434 65),Z5447,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z7034,Z1404,Z1404⟩,⟨Z2393,(R Z7762 u44 44),Z2393,Z2393⟩,Z3680⟩,⟨⟨Z688,Z5725,Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7318 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2701 49),Z4543⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z6786,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1960 102),(R Z7512 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3037 63),(R Z4918 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4926 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R Z6795 u88 88),Z941,Z941⟩,⟨(R u102 Z1965 102),(R (R Z7517 u44 44) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R (R Z3094 u44 44) u64 64)⟩,⟨⟨(R u65 Z238 65),Z5127,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1191,Z6936,Z1191,Z1191⟩,⟨Z2164,Z7643,Z2164,Z2164⟩,Z3397⟩,⟨⟨(R u65 Z447 65),Z5461,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z7070,Z1409,Z1409⟩,⟨(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R Z7777 u44 44),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64)⟩,Z3703⟩,⟨⟨Z693,Z5733,Z693,Z693⟩,⟨Z1617,(R Z7400 u88 88),Z1617,Z1617⟩,(R u113 Z2733 113),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4972 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z6818,Z990,Z990⟩,⟨Z2004,(R (R Z7534 u44 44) u88 88),Z2004,Z2004⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z302 15),Z5185,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,(R Z6958 u88 88),Z1274,Z1274⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z7680 u44 44),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3498⟩,⟨⟨Z485,(R Z5519 u90 90),Z485,Z485⟩,⟨Z1447,(R Z7094 u88 88),Z1447,Z1447⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7847 u44 44),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3767⟩,⟨⟨Z717,Z5845,Z717,Z717⟩,⟨(R Z1737 u38 38),Z7435,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2871,Z4776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5011 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1049,(R Z6843 u44 44),Z1049,Z1049⟩,⟨(R u48 Z2050 48),(R Z7554 u88 88),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u128 Z3218 128)⟩,⟨⟨Z365,Z5251,Z365,Z365⟩,⟨Z1307,Z6989,Z1307,Z1307⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7703,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3572⟩,⟨⟨(R u79 Z555 79),(R Z5565 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z7133,Z1503,Z1503⟩,(R u113 (R u82 Z2577 82) 113),Z3848⟩,⟨⟨(R u79 Z747 79),Z6719,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),Z7472,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u49 Z2921 49),(R Z4823 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5091,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1092 22),(R Z6876 u44 44),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2125,Z7577,Z2125,Z2125⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z397,Z5312,Z397,Z397⟩,⟨(R (R Z1393 u95 95) u123 123),Z7019,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u48 Z2361 48),Z7739,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3618⟩,⟨⟨(R u79 Z645 79),Z5630,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1519,Z7171,Z1519,Z1519⟩,Z2682,Z3879⟩,⟨⟨(R u79 Z787 79),(R Z6743 u44 44),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R Z7501 u88 88),Z1911,Z1911⟩,Z2994,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4936 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,(R Z6799 u88 88),Z951,Z951⟩,⟨(R u102 Z1969 102),(R Z7521 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u128 Z3110 128)⟩,⟨⟨(R u22 Z255 22),Z5140,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1195 22),Z6943,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2173,Z7649,Z2173,Z2173⟩,Z3417⟩,⟨⟨Z455,Z5488,Z455,Z455⟩,⟨Z1413,Z7081,Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z7793,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3733⟩,⟨⟨Z703,Z5740,Z703,Z703⟩,⟨Z1644,(R Z7407 u88 88),Z1644,Z1644⟩,(R u22 Z2768 22),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4978 u76 76) u90 90),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z999 82),Z6826,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7538 u88 88),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,Z3195⟩,⟨⟨(R u15 Z320 15),Z5192,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6972,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2219,Z7685,Z2219,Z2219⟩,Z3510⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5529 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1471,Z7108,Z1471,Z1471⟩,(R u49 Z2546 49),Z3774⟩,⟨⟨Z721,Z5860,Z721,Z721⟩,⟨(R u36 Z1770 36),Z7441,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R Z2880 u64 64),(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5037 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6849,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u102 Z2072 102),(R (R Z7558 u44 44) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3222⟩,⟨⟨Z374,Z5265,Z374,Z374⟩,⟨Z1341,Z6995,Z1341,Z1341⟩,⟨(R Z2319 u47 47),Z7716,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3581⟩,⟨⟨Z568,(R Z5575 u90 90),Z568,Z568⟩,⟨Z1507,Z7138,Z1507,Z1507⟩,(R u49 Z2610 49),Z3860⟩,⟨⟨Z758,Z6724,Z758,Z758⟩,⟨(R u36 Z1831 36),Z7487,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u113 Z2958 113),Z4835⟩⟩,⟨⟨⟨Z194,(R Z5103 u90 90),Z194,Z194⟩,⟨Z1153,Z6882,Z1153,Z1153⟩,⟨Z2136,(R Z7618 u44 44),Z2136,Z2136⟩,Z3320⟩,⟨⟨(R Z403 u88 88),(R Z5428 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1397,Z7026,Z1397,Z1397⟩,⟨Z2380,Z7753,Z2380,Z2380⟩,Z3635⟩,⟨⟨(R u79 Z656 79),Z5655,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R Z7309 u88 88),Z1536,Z1536⟩,(R Z2694 u100 100),(R Z4096 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6747,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1952 102),(R Z7505 u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R Z3013 u90 90),Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4955 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u81 81),(R Z6803 u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1973 102),(R Z7525 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u128 Z3115 128)⟩,⟨⟨(R u102 Z277 102),Z5146,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1200,(R Z6949 u88 88),Z1200,Z1200⟩,⟨Z2177,(R Z7655 u44 44),Z2177,Z2177⟩,Z3434⟩,⟨⟨Z471,Z5493,Z471,Z471⟩,⟨Z1420,(R Z7085 u88 88),Z1420,Z1420⟩,⟨(R u113 Z2526 113),(R Z7824 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3758⟩,⟨⟨Z708,Z5750,Z708,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7423,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u102 Z2791 102),(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4988 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,Z6832,Z1006,Z1006⟩,⟨Z2030,(R Z7546 u88 88),Z2030,Z2030⟩,(R Z3199 u64 64)⟩,⟨⟨(R u79 Z335 79),Z5220,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,Z6978,Z1291,Z1291⟩,⟨(R (R Z2238 u111 111) u123 123),Z7690,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3536⟩,⟨⟨Z512,(R Z5535 u90 90),Z512,Z512⟩,⟨(R Z1494 u95 95),Z7116,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2569 113),Z3826⟩,⟨⟨(R u15 Z728 15),Z5872,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),Z7446,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2885 u64 64),Z4806⟩⟩,⟨⟨⟨Z141,(R Z5048 u76 76),Z141,Z141⟩,⟨(R u22 Z1078 22),Z6855,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2107,(R Z7562 u88 88),Z2107,Z2107⟩,(R u63 Z3238 63)⟩,⟨⟨Z378,Z5290,Z378,Z378⟩,⟨Z1366,Z6999,Z1366,Z1366⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7724 u44 44),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3593⟩,⟨⟨(R Z589 u44 44),(R Z5585 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u22 Z1511 22),Z7159,(R u22 Z1511 22),(R u22 Z1511 22)⟩,(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z6729,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1871,(R Z7491 u88 88),Z1871,Z1871⟩,Z2978,Z4852⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5112 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6895,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2144,(R Z7624 u44 44),Z2144,Z2144⟩,Z3328⟩,⟨⟨(R u1 Z414 1),Z5436,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z7030 u44 44),Z1401,Z1401⟩,⟨Z2384,(R Z7759 u44 44),Z2384,Z2384⟩,Z3656⟩,⟨⟨(R u79 Z660 79),Z5690,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1550 u86 86),(R Z7314 u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2698 u100 100),(R Z4415 u90 90)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z6782,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1957 102),(R Z7509 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z3017 u90 90),(R Z4910 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4965 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,Z6812,Z977,Z977⟩,⟨Z1977,(R Z7529 u88 88),Z1977,Z1977⟩,(R u63 Z3125 63)⟩,⟨⟨(R u102 Z288 102),Z5175,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1236,(R (R Z6954 u44 44) u88 88),Z1236,Z1236⟩,⟨Z2186,Z7670,Z2186,Z2186⟩,Z3454⟩,⟨⟨Z480,Z5508,Z480,Z480⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z7090 u44 44) u88 88),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),Z7839,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3762⟩,⟨⟨Z713,Z5825,Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7431,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2814 63),Z4767⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5004 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z6837,Z1016,Z1016⟩,⟨(R u48 Z2039 48),(R Z7550 u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u128 Z3214 128)⟩,⟨⟨(R u79 Z344 79),(R Z5233 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,Z6982,Z1298,Z1298⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7695,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3560⟩,⟨⟨(R u15 Z519 15),(R Z5540 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1499 u95 95) u125 125),Z7128,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u113 Z2573 113),Z3831⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z6713,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1817,Z7458,Z1817,Z1817⟩,(R u128 Z2902 128),Z4812⟩⟩,⟨⟨⟨Z162,Z5066,Z162,Z162⟩,⟨(R u22 Z1085 22),Z6868,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2113,(R Z7566 u88 88),Z2113,Z2113⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z386,Z5304,Z386,Z386⟩,⟨(R Z1388 u95 95),Z7006,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2351 48),Z7732,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3614⟩,⟨⟨(R u15 Z619 15),Z5605,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u22 Z1515 22),(R Z7165 u44 44),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u36 Z2666 36),Z3875⟩,⟨⟨(R u15 Z766 15),Z6737,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1899 102),(R (R Z7496 u44 44) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2988,Z4858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5120,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1184 22),(R Z6918 u88 88),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2154,(R Z7638 u44 44),Z2154,Z2154⟩,Z3372⟩,⟨⟨(R u65 Z437 65),Z5451,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1405,Z7035,Z1405,Z1405⟩,⟨(R u102 Z2394 102),Z7765,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3684⟩,⟨⟨Z689,Z5729,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7319 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2706 49),(R Z4733 u76 76)⟩,⟨⟨Z917,Z6790,Z917,Z917⟩,⟨(R u102 Z1961 102),(R Z7513 u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z3071,(R Z4919 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4930 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z948,(R Z6796 u88 88),Z948,Z948⟩,⟨(R u102 Z1966 102),(R Z7518 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R Z3096 u44 44) u64 64)⟩,⟨⟨(R u65 Z239 65),Z5130,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,Z6937,Z1192,Z1192⟩,⟨Z2165,Z7645,Z2165,Z2165⟩,Z3399⟩,⟨⟨(R u65 Z449 65),Z5462,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1410,Z7072,Z1410,Z1410⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z7779,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3706⟩,⟨⟨Z694,Z5735,Z694,Z694⟩,⟨(R Z1629 u64 64),(R Z7401 u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u113 Z2745 113),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4974 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z993 u18 18),Z6819,(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z2007,(R Z7535 u88 88),Z2007,Z2007⟩,Z3177⟩,⟨⟨(R u15 Z305 15),Z5186,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1280,Z6959,Z1280,Z1280⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7681 u44 44),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3500⟩,⟨⟨Z492,(R Z5520 u90 90),Z492,Z492⟩,⟨Z1452,Z7095,Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z7852,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3769⟩,⟨⟨Z718,Z5846,Z718,Z718⟩,⟨(R u102 Z1756 102),Z7436,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2872,Z4781⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5029 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,Z6845,Z1063,Z1063⟩,⟨(R u102 Z2059 102),(R Z7555 u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u128 Z3219 128)⟩,⟨⟨Z366,Z5255,Z366,Z366⟩,⟨(R Z1309 u18 18),Z6990,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2300,(R Z7713 u44 44),Z2300,Z2300⟩,Z3575⟩,⟨⟨(R u79 Z556 79),(R Z5569 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,Z7134,Z1504,Z1504⟩,Z2594,Z3849⟩,⟨⟨(R u79 Z748 79),Z6720,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1825 36),(R Z7481 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u49 Z2932 49),(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5095,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u22 Z1096 22),(R Z6877 u44 44),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2133,Z7587,Z2133,Z2133⟩,(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨(R Z400 u88 88),(R Z5418 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,Z7020,Z1394,Z1394⟩,⟨(R u48 Z2364 48),Z7740,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3619⟩,⟨⟨(R u79 Z646 79),Z5640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1520 22),Z7172,(R u22 Z1520 22),(R u22 Z1520 22)⟩,Z2686,Z3881⟩,⟨⟨(R u79 Z792 79),Z6744,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1913,(R Z7502 u88 88),Z1913,Z1913⟩,Z2997,Z4896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4952 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R Z6800 u88 88),Z952,Z952⟩,⟨(R u102 Z1970 102),(R Z7522 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z3111⟩,⟨⟨(R u22 Z261 22),Z5141,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1196 22),Z6944,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2174,Z7650,Z2174,Z2174⟩,Z3418⟩,⟨⟨Z459,Z5489,Z459,Z459⟩,⟨Z1414,(R Z7082 u88 88),Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z7794,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3739⟩,⟨⟨Z704,Z5741,Z704,Z704⟩,⟨(R u128 Z1645 128),(R Z7408 u88 88),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R Z2774 u38 38),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4980 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1000 82),Z6827,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z7539 u88 88),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3196⟩,⟨⟨(R u79 Z328 79),Z5211,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6973,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2224,Z7686,Z2224,Z2224⟩,Z3517⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5530 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,Z7112,Z1478,Z1478⟩,(R u49 Z2547 49),Z3794⟩,⟨⟨Z722,Z5866,Z722,Z722⟩,⟨Z1808,Z7442,Z1808,Z1808⟩,(R Z2881 u64 64),Z4800⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5039 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z6851 u44 44),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z7559 u44 44) u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3223⟩,⟨⟨Z375,Z5266,Z375,Z375⟩,⟨Z1343,(R Z6996 u44 44),Z1343,Z1343⟩,⟨(R (R Z2342 u111 111) u125 125),Z7720,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3586⟩,⟨⟨Z579,(R Z5578 u90 90),Z579,Z579⟩,⟨(R u22 Z1508 22),Z7142,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2623 113),Z3861⟩,⟨⟨(R u15 Z759 15),(R Z6726 u44 44),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1834 36),Z7488,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2961 u123 123) u125 125),Z4836⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5104 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R Z6887 u88 88),Z1154,Z1154⟩,⟨Z2141,Z7619,Z2141,Z2141⟩,Z3324⟩,⟨⟨(R Z404 u88 88),(R Z5429 u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1398,(R Z7027 u44 44),Z1398,Z1398⟩,⟨Z2381,(R Z7754 u44 44),Z2381,Z2381⟩,Z3637⟩,⟨⟨(R u79 Z657 79),Z5656,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,(R Z7310 u88 88),Z1542,Z1542⟩,Z2695,(R Z4377 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6765 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1953 102),(R Z7506 u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R Z3014 u90 90),(R Z4906 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4959 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u81 81),(R Z6804 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1974 102),(R (R Z7526 u44 44) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u128 Z3116 128)⟩,⟨⟨(R u102 Z282 102),Z5147,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1201,(R Z6950 u88 88),Z1201,Z1201⟩,⟨Z2178,Z7657,Z2178,Z2178⟩,Z3437⟩,⟨⟨Z472,Z5500,Z472,Z472⟩,⟨Z1425,(R Z7086 u88 88),Z1425,Z1425⟩,⟨(R u113 Z2527 113),(R Z7825 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3759⟩,⟨⟨Z709,Z5751,Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7424,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u102 Z2793 102),Z4757⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4989 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1010 82),Z6833,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R (R Z7547 u44 44) u88 88),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,(R Z3200 u64 64)⟩,⟨⟨(R u79 Z340 79),(R Z5222 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,Z6979,Z1292,Z1292⟩,⟨(R (R Z2240 u111 111) u123 123),Z7691,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3543⟩,⟨⟨(R u15 Z513 15),(R Z5536 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1495 u95 95) u125 125),Z7117,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u113 Z2570 113),Z3827⟩,⟨⟨(R u15 Z731 15),(R Z5973 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),Z7450,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u128 Z2896 128),Z4808⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5050 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u22 Z1079 22),(R Z6864 u44 44),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2108,(R Z7563 u88 88),Z2108,Z2108⟩,(R u63 Z3241 63)⟩,⟨⟨Z379,Z5295,Z379,Z379⟩,⟨Z1367,Z7000,Z1367,Z1367⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7725 u44 44),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3595⟩,⟨⟨(R Z590 u44 44),(R Z5586 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1512,Z7162,Z1512,Z1512⟩,Z2647,Z3868⟩,⟨⟨(R u15 Z763 15),Z6730,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),(R Z7492 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2981,Z4854⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5113 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z6896 u44 44),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2145,Z7631,Z2145,Z2145⟩,Z3351⟩,⟨⟨(R u1 Z415 1),Z5440,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,Z7031,Z1402,Z1402⟩,⟨(R u102 Z2391 102),(R Z7760 u44 44),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3661⟩,⟨⟨Z671,Z5705,Z671,Z671⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z7315 u44 44) u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R Z2699 u100 100),(R Z4416 u90 90)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z6783,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1958 102),(R Z7510 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3024 63),(R Z4914 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4966 u76 76) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R Z6813 u44 44),Z978,Z978⟩,⟨(R Z1998 u47 47),(R Z7530 u88 88),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u102 Z291 102),Z5176,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1259,(R Z6955 u88 88),Z1259,Z1259⟩,⟨Z2187,Z7671,Z2187,Z2187⟩,Z3456⟩,⟨⟨Z482,(R Z5510 u90 90),Z482,Z482⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7091 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2532 113),Z7841,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3763⟩,⟨⟨Z714,Z5835,Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7432,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2815 63),Z4769⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5005 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),Z6839,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z7551 u88 88),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,(R u128 Z3215 128)⟩,⟨⟨(R u79 Z346 79),(R Z5234 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1300,Z6983,Z1300,Z1300⟩,⟨(R (R Z2291 u76 76) u112 112),Z7696,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3561⟩,⟨⟨(R u15 Z531 15),(R Z5541 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,Z7130,Z1500,Z1500⟩,(R u113 (R u82 Z2574 82) 113),Z3832⟩,⟨⟨(R u79 Z742 79),Z6715,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1819 36),Z7460,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z2908 u88 88) u119 119),(R Z4813 u90 90)⟩⟩,⟨⟨⟨Z173,Z5070,Z173,Z173⟩,⟨(R u22 Z1086 22),(R Z6869 u44 44),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2115,Z7567,Z2115,Z2115⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z390,Z5305,Z390,Z390⟩,⟨(R (R Z1389 u95 95) u123 123),Z7007,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u48 Z2352 48),Z7734,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3615⟩,⟨⟨(R u15 Z621 15),Z5606,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R Z7166 u44 44),Z1516,Z1516⟩,(R u36 Z2667 36),Z3876⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6738,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1900 102),(R Z7498 u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2989,Z4880⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5124,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1185 22),Z6925,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2155,Z7639,Z2155,Z2155⟩,Z3380⟩,⟨⟨(R u65 Z440 65),Z5456,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z7036,Z1406,Z1406⟩,⟨(R Z2397 u112 112),Z7766,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3686⟩,⟨⟨Z690,Z5730,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7340,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2707 49),(R Z4734 u76 76)⟩,⟨⟨Z937,Z6791,Z937,Z937⟩,⟨(R u102 Z1962 102),(R Z7514 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z3080,(R Z4920 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4934 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z949,(R Z6797 u88 88),Z949,Z949⟩,⟨(R u102 Z1967 102),(R Z7519 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u128 Z3108 128)⟩,⟨⟨Z244,Z5135,Z244,Z244⟩,⟨(R u22 Z1193 22),Z6939,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2166,Z7646,Z2166,Z2166⟩,Z3412⟩,⟨⟨(R u65 Z450 65),Z5463,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1411,(R Z7077 u44 44),Z1411,Z1411⟩,⟨(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),Z7781,(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64)⟩,Z3716⟩,⟨⟨Z695,Z5736,Z695,Z695⟩,⟨(R Z1630 u64 64),(R Z7402 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R Z2750 u119 119) u125 125),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4976 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z996 u18 18),Z6822,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2010,(R Z7536 u88 88),Z2010,Z2010⟩,Z3182⟩,⟨⟨(R u15 Z308 15),Z5190,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6966 u44 44),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2214 u44 44) u47 47),Z7683,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3505⟩,⟨⟨Z503,(R Z5521 u90 90),Z503,Z503⟩,⟨Z1468,Z7096,Z1468,Z1468⟩,(R u49 Z2543 49),Z3771⟩,⟨⟨Z719,Z5850,Z719,Z719⟩,⟨(R Z1762 u100 100),Z7437,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2875,Z4782⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5033 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,Z6846,Z1064,Z1064⟩,⟨(R u102 Z2060 102),(R Z7556 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3220⟩,⟨⟨Z369,Z5256,Z369,Z369⟩,⟨(R Z1310 u18 18),Z6992,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2312,Z7714,Z2312,Z2312⟩,Z3578⟩,⟨⟨(R u79 Z557 79),(R Z5570 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1505 22),Z7135,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u49 Z2597 49),Z3854⟩,⟨⟨(R u79 Z751 79),Z6721,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1828 36),(R Z7482 u44 44),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u113 Z2946 113),(R Z4825 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5099,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u22 (R Z1098 u18 18) 22),Z6880,(R u22 (R Z1098 u18 18) 22),(R u22 (R Z1098 u18 18) 22)⟩,⟨Z2134,Z7601,Z2134,Z2134⟩,Z3317⟩,⟨⟨Z401,(R Z5420 u90 90),Z401,Z401⟩,⟨Z1395,Z7021,Z1395,Z1395⟩,⟨(R Z2373 u38 38),(R Z7749 u44 44),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3620⟩,⟨⟨(R u79 Z647 79),Z5644,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,(R Z7307 u88 88),Z1529,Z1529⟩,Z2688,Z3882⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6745,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1923,(R Z7503 u88 88),Z1923,Z1923⟩,Z3003,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4953 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R (R Z6801 u44 44) u88 88),Z960,Z960⟩,⟨(R u102 Z1971 102),(R Z7523 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z3113⟩,⟨⟨(R Z269 u38 38),Z5143,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u22 Z1197 22),(R Z6947 u88 88),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2175,Z7651,Z2175,Z2175⟩,Z3420⟩,⟨⟨Z460,Z5491,Z460,Z460⟩,⟨Z1416,(R Z7083 u88 88),Z1416,Z1416⟩,⟨(R u49 Z2524 49),Z7795,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3745⟩,⟨⟨Z705,Z5744,Z705,Z705⟩,⟨(R u128 Z1648 128),(R Z7409 u88 88),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u102 Z2782 102),Z4751⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4983 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z6829,Z1004,Z1004⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7543 u88 88),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3197⟩,⟨⟨(R u79 Z331 79),Z5215,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),Z6975,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2230,Z7687,Z2230,Z2230⟩,Z3530⟩,⟨⟨(R Z510 u90 90),(R Z5531 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R Z7113 u44 44),Z1479,Z1479⟩,(R u49 Z2549 49),Z3813⟩,⟨⟨Z723,Z5867,Z723,Z723⟩,⟨Z1809,Z7443,Z1809,Z1809⟩,(R Z2883 u64 64),Z4801⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5040 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6853,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2083,(R (R Z7560 u44 44) u88 88),Z2083,Z2083⟩,(R Z3228 u125 125)⟩,⟨⟨Z376,Z5267,Z376,Z376⟩,⟨Z1350,Z6997,Z1350,Z1350⟩,⟨(R Z2343 u111 111),Z7722,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3589⟩,⟨⟨(R Z587 u44 44),(R Z5579 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u22 Z1509 22),Z7155,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2624 113),Z3863⟩,⟨⟨(R u15 Z760 15),Z6727,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1837 36),(R Z7489 u88 88),(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2965,Z4837⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5108 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z6889,Z1167,Z1167⟩,⟨Z2142,Z7620,Z2142,Z2142⟩,Z3325⟩,⟨⟨(R Z405 u88 88),(R Z5430 u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1399,(R Z7028 u44 44),Z1399,Z1399⟩,⟨(R u102 Z2382 102),Z7755,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3639⟩,⟨⟨(R u79 Z658 79),Z5660,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z7311 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R Z2696 u100 100),(R Z4379 u90 90)⟩,⟨⟨(R u82 Z906 82),Z6767,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1954 102),(R (R Z7507 u44 44) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z3015 u90 90),(R (R Z4907 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4963 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z970,(R Z6805 u88 88),Z970,Z970⟩,⟨(R u102 Z1975 102),(R Z7527 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3117⟩,⟨⟨Z284,Z5169,Z284,Z284⟩,⟨Z1202,(R Z6952 u88 88),Z1202,Z1202⟩,⟨Z2183,Z7658,Z2183,Z2183⟩,Z3439⟩,⟨⟨Z475,Z5506,Z475,Z475⟩,⟨Z1429,(R Z7088 u88 88),Z1429,Z1429⟩,⟨(R u113 Z2528 113),Z7831,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3760⟩,⟨⟨Z710,Z5752,Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7425,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u102 Z2796 102),Z4761⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4995 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1011 82),(R Z6834 u44 44),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u36 Z2036 36),(R Z7548 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3201 u64 64)⟩,⟨⟨(R u79 Z341 79),(R Z5224 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1294,Z6980,Z1294,Z1294⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7692 u44 44),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3553⟩,⟨⟨(R u15 Z517 15),(R Z5537 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z7123 u44 44),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u113 (R u82 Z2571 82) 113),Z3829⟩,⟨⟨(R u15 Z732 15),(R Z6361 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),Z7451,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2897,Z4810⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5054 u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1080 22),Z6866,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2110,(R Z7564 u88 88),Z2110,Z2110⟩,(R (R u63 (R Z3247 u47 47) 63) u64 64)⟩,⟨⟨Z380,Z5296,Z380,Z380⟩,⟨Z1370,(R Z7004 u44 44),Z1370,Z1370⟩,⟨Z2348,(R Z7726 u44 44),Z2348,Z2348⟩,Z3596⟩,⟨⟨(R Z591 u44 44),Z5600,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1513,(R Z7163 u44 44),Z1513,Z1513⟩,(R u36 Z2653 36),Z3873⟩,⟨⟨(R u15 Z764 15),(R Z6734 u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z7494 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2984,Z4856⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5114 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z6898,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2146,Z7633,Z2146,Z2146⟩,Z3352⟩,⟨⟨(R u1 Z426 1),Z5441,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,Z7033,Z1403,Z1403⟩,⟨(R u102 Z2392 102),(R Z7761 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3665⟩,⟨⟨Z676,Z5707,Z676,Z676⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7317 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,Z2700,Z4541⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z6784,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1959 102),(R Z7511 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u63 Z3025 63),(R Z4916 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4968 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z6814,Z980,Z980⟩,⟨(R Z2001 u47 47),(R Z7532 u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z294 u86 86),Z5177,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1260,(R Z6956 u88 88),Z1260,Z1260⟩,⟨Z2188,Z7677,Z2188,Z2188⟩,Z3458⟩,⟨⟨Z483,(R Z5514 u90 90),Z483,Z483⟩,⟨(R Z1445 u76 76),(R Z7092 u88 88),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2534 113),(R Z7845 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3764⟩,⟨⟨Z715,Z5836,Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7433,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z2826 63),(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5009 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z6841,Z1023,Z1023⟩,⟨(R u48 (R u36 Z2048 36) 48),(R (R Z7552 u44 44) u88 88),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,(R u128 Z3216 128)⟩,⟨⟨Z349,Z5236,Z349,Z349⟩,⟨Z1301,Z6985,Z1301,Z1301⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7700 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3563⟩,⟨⟨(R u79 Z550 79),(R Z5563 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,Z7131,Z1501,Z1501⟩,(R u113 Z2575 113),Z3842⟩,⟨⟨(R u79 Z743 79),Z6716,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1821 36),(R Z7469 u44 44),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2912,(R Z4815 u90 90)⟩⟩,⟨⟨⟨Z179,Z5071,Z179,Z179⟩,⟨(R u22 Z1090 22),Z6873,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2116,Z7574,Z2116,Z2116⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z392,Z5310,Z392,Z392⟩,⟨(R (R Z1390 u95 95) u123 123),Z7008,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2358,(R Z7736 u44 44),Z2358,Z2358⟩,Z3616⟩,⟨⟨(R u15 Z622 15),Z5607,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1517 22),Z7169,(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2669,Z3877⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z6739,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1901 102),(R Z7499 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2990,Z4886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5125,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1186 22),(R Z6932 u88 88),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2156,Z7641,Z2156,Z2156⟩,Z3392⟩,⟨⟨(R u65 Z441 65),Z5457,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z7054 u88 88),Z1407,Z1407⟩,⟨(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),Z7767,(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64)⟩,Z3697⟩,⟨⟨Z691,Z5731,Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7398 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2719 49),(R Z4736 u76 76)⟩,⟨⟨Z939,(R Z6793 u88 88),Z939,Z939⟩,⟨(R u102 Z1963 102),(R Z7515 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3086,(R (R Z4923 u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24742 ok24742)
