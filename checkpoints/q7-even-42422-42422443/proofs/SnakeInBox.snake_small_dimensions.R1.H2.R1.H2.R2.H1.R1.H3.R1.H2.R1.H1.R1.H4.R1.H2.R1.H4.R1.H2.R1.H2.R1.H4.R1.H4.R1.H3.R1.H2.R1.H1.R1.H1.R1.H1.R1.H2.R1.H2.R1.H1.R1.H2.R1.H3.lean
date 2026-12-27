import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s15509 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 76972793659404) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 9002947960054632546364) (lf 57727649128457) (lf 57727649128457)) (lf 120960574963860) (lf 981894683016511560)) (node (node (lf 5033385995) (lf 114359142055956) (lf 5033385995) (lf 5033385995)) (lf 1089973376418857106) (lf 7047258149) (lf 85769960259608)) (node (node (lf 83418980840616371454885892) (lf 6789203551122010554406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4094124077) (lf 3227907) (lf 95665833492524)) (node (node (lf 1269903) (lf 557104) (lf 1269903) (lf 1269903)) (lf 5436432397) (lf 3408225) (lf 738665112659066888))) (node (node (node (lf 1089541) (lf 846753702739410956) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422562) (lf 1062960569982206020) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120960977551514) (lf 8053260304)) (node (node (lf 80999653353768227677749252) (lf 93469494558756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 64325524299813) (lf 7315742763) (lf 900815587817930776)) (node (node (lf 963870385950048390) (lf 936842186350526506) (lf 963870385950048390) (lf 963870385950048390)) (lf 175925887369248) (lf 3244315) (lf 113256140750892)) (node (node (lf 352291) (lf 14093533232) (lf 352291) (lf 352291)) (lf 7315628045) (lf 3375481) (lf 1098953083654111240))) (node (node (node (lf 1105927) (lf 120955675049996) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 1062958370959196230) (lf 33538393350157) (lf 33538393350157)) (lf 14832795804) (lf 92367030124560)) (node (node (lf 13892706439) (lf 828752498369429540) (lf 13892706439) (lf 13892706439)) (lf 101167352037526) (lf 16309182643) (lf 85765396987932)) (node (node (lf 1286173) (lf 936842186350690346) (lf 1286173) (lf 1286173)) (lf 113812943986823) (lf 3359023) (lf 963880277192015924)) (node (node (lf 30239724216359) (lf 846777891995222072) (lf 30239724216359) (lf 30239724216359)) (lf 53331750412305) (lf 109964249595920) (lf 9127657480))) (node (node (node (lf 22541666230281) (lf 828743699055116308) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719405) (lf 14764802140) (lf 3288719405) (lf 3288719405)) (lf 1925349) (lf 109955995041808)) (node (node (lf 3422724115) (lf 936838889426518052) (lf 3422724115) (lf 3422724115)) (lf 66524279021593) (lf 8121147447) (lf 819747494782402600)) (node (node (lf 103914386137229) (lf 101159633616944) (lf 103914386137229) (lf 103914386137229)) (lf 57729796874249) (lf 3260741) (lf 113257751511118)) (node (node (lf 22542605918217) (lf 12348883000) (lf 22542605918217) (lf 22542605918217)) (lf 8929206032956583854226) (lf 10939170860) (lf 765688905688498188)))) (node (node (node (node (lf 1204357) (lf 6936804511016068513804) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 129754989428796) (lf 101716168319113) (lf 101716168319113)) (lf 12618104422856248672278) (lf 113260637192270)) (node (node (lf 11476770955) (lf 120956211920916) (lf 11476770955) (lf 11476770955)) (lf 33538661834789) (lf 6778560549) (lf 954855485616750616)) (node (node (lf 954848892909928580) (lf 9002839861568947552294) (lf 954848892909928580) (lf 954848892909928580)) (lf 4094074909) (lf 3211529) (lf 117653515960364)) (node (node (lf 270365) (lf 134148203774000) (lf 270365) (lf 270365)) (lf 7315628107) (lf 3514795) (lf 765686708007419912))) (node (node (node (lf 4630585349) (lf 9395798028) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 1098992666072973380) (lf 33538393350187) (lf 33538393350187)) (lf 68725987057755) (lf 954848888546885648)) (node (node (lf 10470137994) (lf 846766893926055972) (lf 10470137994) (lf 10470137994)) (lf 93091568025198314593337364) (lf 15772246187) (lf 113254932578328)) (node (node (lf 10330428900450345582600) (lf 1098971775351783466) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 614467) (lf 3490079) (lf 116556554731564)) (node (node (lf 1400995) (lf 16375513136) (lf 1400995) (lf 1400995)) (lf 114912858300615) (lf 3539321) (lf 846751501300236296))) (node (node (node (lf 9597689991) (lf 990868890815528972) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 120959835799626) (lf 59927477723173) (lf 59927477723173)) (lf 778319) (lf 102258474057744)) (node (node (lf 26939175837705) (lf 7674692301558441803812) (lf 26939175837705) (lf 26939175837705)) (lf 31339772813337) (lf 68727597867061) (lf 85769960390684)) (node (node (lf 86322065875085) (lf 11409358890) (lf 86322065875085) (lf 86322065875085)) (lf 8486430125394151096454) (lf 3359031) (lf 116554675683380)) (node (node (lf 100617059377319) (lf 936849882932084792) (lf 100617059377319) (lf 100617059377319)) (lf 53331750363153) (lf 10939170840) (lf 81373255860236))) (node (node (node (lf 79791760605864921497911300) (lf 990873288056373268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719377) (lf 16375513192) (lf 3288719377) (lf 3288719377)) (lf 1925351) (lf 927851479636181008)) (node (node (lf 10403094675) (lf 134151425392676) (lf 10403094675) (lf 10403094675)) (lf 1515688) (lf 8389615707) (lf 92367030157352)) (node (node (lf 6936696433977169445004) (lf 1062950674377408560) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 13490503816) (lf 3359055) (lf 6789032397843495747592)) (node (node (lf 57727649128487) (lf 909830483788464188) (lf 57727649128487) (lf 57727649128487)) (lf 64327672045651) (lf 10939760684) (lf 7674611223571009454092)))) (node (node (node (node (lf 1204359) (lf 101164465455116) (lf 1204359) (lf 1204359)) (node (lf 101166412497032) (lf 1062952873401057340) (lf 101166412497032) (lf 101166412497032)) (lf 14430027926) (lf 92361661284368)) (node (node (lf 13624369291) (lf 6789149506826970382372) (lf 13624369291) (lf 13624369291)) (lf 64324987412501) (lf 7449944167) (lf 100059182366744)) (node (node (lf 1237015) (lf 91266444984358) (lf 1237015) (lf 1237015)) (lf 8389107741) (lf 3457297) (lf 100062001020972)) (node (node (lf 6509830169) (lf 13556596784) (lf 6509830169) (lf 6509830169)) (lf 7315529797) (lf 3178857) (lf 801715503818473480))) (node (node (node (lf 4630683653) (lf 7674755338759085572108) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 15838576708) (lf 24741897609229) (lf 24741897609229)) (lf 6510321693) (lf 92362466721808)) (node (node (lf 1140973579) (lf 90166933192740) (lf 1140973579) (lf 1140973579)) (lf 11437512781245968597014) (lf 7449731119) (lf 100062001020952)) (node (node (lf 10537361547) (lf 101166478721066) (lf 10537361547) (lf 10537361547)) (lf 1728707) (lf 3309861) (lf 8322482220)) (node (node (lf 88255274378863047984037892) (lf 134148204068912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114363102478478) (lf 3416479) (lf 846751503716155400))) (node (node (node (lf 11208351879) (lf 738671705970737172) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 1062960569982451786) (lf 1433647) (lf 1433647)) (lf 12986944728738600452128) (lf 119852807585808)) (node (node (lf 82208726765350394861289480) (lf 846766896878944292) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 66524279136281) (lf 134706416615636) (lf 837755300919853084)) (node (node (lf 121506572230797) (lf 1062942977796407338) (lf 121506572230797) (lf 121506572230797)) (lf 44535120453701) (lf 3408193) (lf 8322482228)) (node (node (lf 127005875314855) (lf 108863999754296) (lf 127005875314855) (lf 127005875314855)) (lf 50033618231379) (lf 10939760664) (lf 6789140486433576091660))) (node (node (node (lf 92368171745412) (lf 101165002326036) (lf 92368171745412) (lf 92368171745412)) (lf 11215841098488869093392) (lf 1925283) (lf 109957605818384)) (node (node (lf 14161207443) (lf 8707628905994274553894) (lf 14161207443) (lf 14161207443)) (lf 102816351084699) (lf 14020088513050675216444) (lf 954855488033030184)) (node (node (lf 270351) (lf 936852081955274800) (lf 270351) (lf 270351)) (lf 7181295691) (lf 3162451) (lf 76974940848136)) (node (node (lf 31339370061861) (lf 103361072889916) (lf 31339370061861) (lf 31339370061861)) (lf 64327672045637) (lf 102265520603188) (lf 801717702841729036)))) (node (node (node (node (lf 1597579) (lf 7453331359479384997900) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 108858631045188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 104576584825608357357895706) (lf 100059182202896)) (node (node (lf 24740957921293) (lf 765702099828031524) (lf 24740957921293) (lf 24740957921293)) (lf 31339638464533) (lf 15503777959) (lf 6442811416)) (node (node (lf 14429642899) (lf 801734195516145706) (lf 14429642899) (lf 14429642899)) (lf 1548444) (lf 3326229) (lf 927851479636181036)) (node (node (lf 1319068) (lf 990906273405468720) (lf 1319068) (lf 1319068)) (lf 7315529741) (lf 3285391) (lf 936823494652854280))) (node (node (node (lf 11074084997) (lf 114358605185036) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 129749620686916) (lf 59926403964941) (lf 59926403964941)) (lf 8389369885) (lf 927833887449874448)) (node (node (lf 5301985295) (lf 97867541135396) (lf 5301985295) (lf 5301985295)) (lf 100617327796375) (lf 7852679219) (lf 113257751363608)) (node (node (lf 14698111123) (lf 103365502009386) (lf 14698111123) (lf 14698111123)) (lf 98531217821735768226848834) (lf 3309863) (lf 900815591307804718)) (node (node (lf 125355601207458) (lf 9002947954557074407474) (lf 125355601207458) (lf 125355601207458)) (lf 6510223439) (lf 92369915805712) (lf 1062924286098440200))) (node (node (node (lf 13356032135) (lf 90169885884436) (lf 13356032135) (lf 13356032135)) (node (lf 96218677297294) (lf 9003002014245277368400) (lf 96218677297294) (lf 96218677297294)) (lf 942147) (lf 900815587817930768)) (node (node (lf 82209907429036952849072136) (lf 11006410788) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 66524279119897) (lf 134706416615636) (lf 954848891231698972)) (node (node (lf 121506840682645) (lf 97861098684464) (lf 121506840682645) (lf 121506840682645)) (lf 57729259986953) (lf 3522881) (lf 927851480844189768)) (node (node (lf 8486322024707295297670) (lf 114361557975096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 133605092925651) (lf 900827139132686376) (lf 8707601870102859120652))) (node (node (node (lf 109962438189190) (lf 8707709960891962720276) (lf 109962438189190) (lf 109962438189190)) (lf 102816619585683) (lf 1876069) (lf 113257751363600)) (node (node (lf 1220629) (lf 11140464678) (lf 1220629) (lf 1220629)) (lf 103366643761306) (lf 1720442135784570974) (lf 954858784151683116)) (node (node (lf 1319067) (lf 1062952873400696880) (lf 1319067) (lf 1319067)) (lf 1053955576127045770) (lf 3359067) (lf 6936714436824497684488)) (node (node (lf 57728185999397) (lf 8117477222917199183932) (lf 57728185999397) (lf 57728185999397)) (lf 134705007206611) (lf 100066497658934) (lf 909804095509233676))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1062926485121531916) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 945859282820808764) (lf 101716168335525) (lf 101716168335525)) (lf 134154714497172) (lf 109957605818403)) (node (node (lf 5033517067) (lf 8117504222524730900500) (lf 5033517067) (lf 5033517067)) (lf 33538930286643) (lf 7315693605) (lf 92361929850904)) (node (node (lf 117108525670547) (lf 6936777503711955402790) (lf 117108525670547) (lf 117108525670547)) (lf 4094124061) (lf 3285391) (lf 102258474123308)) (node (node (lf 1237135) (lf 120952453627952) (lf 1237135) (lf 1237135)) (lf 6241738821) (lf 3440993) (lf 747672308155727880))) (node (node (node (lf 872488965) (lf 8707709956493916209164) (lf 872488965) (lf 872488965)) (node (lf 1053937981793255562) (lf 13959299140) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 120410617757850) (lf 85764859985936)) (node (node (lf 85771370446980) (lf 8707628904894762926116) (lf 85771370446980) (lf 85771370446980)) (lf 64325524299797) (lf 7181262891) (lf 95665565057048)) (node (node (lf 31337759285257) (lf 11408900138) (lf 31337759285257) (lf 31337759285257)) (lf 175925618933792) (lf 3391773) (lf 113257751363628)) (node (node (lf 417827) (lf 14764703792) (lf 417827) (lf 417827)) (lf 1695823) (lf 3424633) (lf 101164197019656))) (node (node (node (lf 2617319431) (lf 9396092940) (lf 2617319431) (lf 2617319431)) (node (lf 59927477755949) (lf 114362765934666) (lf 59927477755949) (lf 59927477755949)) (lf 794719) (lf 92367298560016)) (node (node (lf 13892968591) (lf 9002839860469435924516) (lf 13892968591) (lf 13892968591)) (lf 100617260679318) (lf 2007157) (lf 900805692213264412)) (node (node (lf 33537051025429) (lf 93465468239914) (lf 33537051025429) (lf 33537051025429)) (lf 118210990497927) (lf 3211569) (lf 981894675969933364)) (node (node (lf 56628003282983) (lf 8707709980683172020280) (lf 56628003282983) (lf 56628003282983)) (lf 6510223433) (lf 113260637044752) (lf 129751499767816))) (node (node (node (lf 40133852274697) (lf 846758097833033748) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189365777) (lf 129757136912476) (lf 26941189365777) (lf 26941189365777)) (lf 1990885) (lf 8053489680)) (node (node (lf 5570207763) (lf 9002947946860493013028) (lf 5570207763) (lf 5570207763)) (lf 1515702) (lf 66528306077753) (lf 900812289283031080)) (node (node (lf 121506572181645) (lf 936849882931986480) (lf 121506572181645) (lf 121506572181645)) (lf 114912455614601) (lf 3293509) (lf 116556554829908)) (node (node (lf 57727112241189) (lf 129754720993336) (lf 57727112241189) (lf 57727112241189)) (lf 8929206034056095482002) (lf 102265520603180) (lf 6789167508031340363788)))) (node (node (node (node (lf 1335429) (lf 828739301813977100) (lf 1335429) (lf 1335429)) (node (lf 101166412513444) (lf 134153036005436) (lf 101166412513444) (lf 101166412513444)) (lf 12618104422856248573974) (lf 117658683703382)) (node (node (lf 13624254603) (lf 129752305074196) (lf 13624254603) (lf 13624254603)) (lf 64325524299827) (lf 16443613413) (lf 92367030124568)) (node (node (lf 116558702747794) (lf 8707709970787567370278) (lf 116558702747794) (lf 116558702747794)) (lf 8389107765) (lf 3293449) (lf 6442876972)) (node (node (lf 6509830173) (lf 13288128560) (lf 6509830173) (lf 6509830173)) (lf 6241738765) (lf 3539297) (lf 7674611221371986198536))) (node (node (node (lf 2483134469) (lf 990868890010025996) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 14093533252) (lf 26941055131661) (lf 26941055131661)) (lf 6510321749) (lf 85770228695056)) (node (node (lf 85771370446980) (lf 90164517273636) (lf 85771370446980) (lf 85771370446980)) (lf 93091568025198314593222676) (lf 1941613) (lf 116553870114840)) (node (node (lf 6107389979) (lf 6789203553321033809962) (lf 6107389979) (lf 6107389979)) (lf 680003) (lf 3178789) (lf 117654187327532)) (node (node (lf 1466531) (lf 1062970465587003440) (lf 1466531) (lf 1466531)) (lf 114912858300559) (lf 3187075) (lf 7674692286165279014920))) (node (node (node (lf 10134560903) (lf 8707854071681992327180) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 13556842570) (lf 59926403915789) (lf 59926403915789)) (lf 1585320401457348688) (lf 109955994976272)) (node (node (lf 44531361882121) (lf 7748479277853414228004) (lf 44531361882121) (lf 44531361882121)) (lf 3825655849) (lf 66528305913909) (lf 85770228826140)) (node (node (lf 103914386186389) (lf 129753781469226) (lf 103914386186389) (lf 103914386186389)) (lf 8486466154191170060422) (lf 3424567) (lf 116556554731572)) (node (node (lf 96218610196615) (lf 12348588088) (lf 96218610196615) (lf 96218610196615)) (lf 14027448521) (lf 109964249595928) (lf 8707529812508821061644))) (node (node (node (lf 79791760605869319544422404) (lf 1098959680723877908) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 134156257230956) (lf 3288703017) (lf 3288703017)) (lf 1990887) (lf 954873077803057168)) (node (node (lf 12013707411) (lf 8707854084876131860516) (lf 12013707411) (lf 12013707411)) (lf 1531963) (lf 8389615675) (lf 819747499211669544)) (node (node (lf 8117288054694580748428) (lf 1098979471933243440) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 13960290440) (lf 3408207) (lf 6936606350433440595976)) (node (node (lf 31338833174537) (lf 936852081955340348) (lf 31338833174537) (lf 31338833174537)) (lf 64327135158341) (lf 95668450787374) (lf 93467883945996)))) (node (node (node (node (lf 1335431) (lf 828739304229896204) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1098981670956892220) (lf 1400875) (lf 1400875)) (lf 118211594469526) (lf 2952986640)) (node (node (lf 13624500363) (lf 6936723459416915230756) (lf 13624500363) (lf 13624500363)) (lf 33538930286629) (lf 7047274567) (lf 102258474057752)) (node (node (lf 3691192343) (lf 114360350015526) (lf 3691192343) (lf 3691192343)) (lf 1548474) (lf 3490065) (lf 100063611633708)) (node (node (lf 270353) (lf 990902974870536240) (lf 270353) (lf 270353)) (lf 5436383245) (lf 3211625) (lf 828737101985349640))) (node (node (node (lf 4630814725) (lf 111060070252556) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 16375513156) (lf 59926403964965) (lf 59926403964965)) (lf 68725987057693) (lf 819747494782369808)) (node (node (lf 1140973575) (lf 1062939679261065252) (lf 1140973575) (lf 1140973575)) (lf 101717107957927) (lf 1941713) (lf 100063611633688)) (node (node (lf 12550643867) (lf 8707691958588081111082) (lf 12550643867) (lf 12550643867)) (lf 97926681115941660810297348) (lf 3326245) (lf 7600959373956556062766)) (node (node (lf 88255274414891845003001860) (lf 101167015591986) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 114363102445710) (lf 3359103) (lf 8707709954294892953608))) (node (node (node (lf 13355835527) (lf 6789140490831622602772) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 120960238452816) (lf 26941189349415) (lf 26941189349415)) (lf 1585320401457250336) (lf 6442811408)) (node (node (lf 82209907356971112272592904) (lf 8707709969688055742500) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3825639465) (lf 16443654372) (lf 900805693824106524)) (node (node (lf 121508719730843) (lf 9003074050948594499626) (lf 121508719730843) (lf 121508719730843)) (lf 57729259987013) (lf 3440961) (lf 900819987475267638)) (node (node (lf 6715398561535624495238) (lf 7674755362948341383224) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 102158438002440724053245970) (lf 89620667007004) (lf 6936714439023520940044))) (node (node (node (lf 109960357789828) (lf 9002839851673342902292) (lf 109960357789828) (lf 109960357789828)) (lf 1466419) (lf 1990851) (lf 109959216431120)) (node (node (lf 12013756563) (lf 801731996492890150) (lf 12013756563) (lf 12013756563)) (lf 846779546229620890) (lf 14020088513050138345532) (lf 95661001654316)) (node (node (lf 221199) (lf 12616958000) (lf 221199) (lf 221199)) (lf 120410416439435) (lf 3277139) (lf 8707493781512778776584)) (node (node (lf 26940786647049) (lf 1062952873400762428) (lf 26940786647049) (lf 26940786647049)) (lf 51132995510293) (lf 109964249595956) (lf 828739301008605196)))) (node (node (node (node (lf 1335443) (lf 7674692288364302270476) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 936859778536783940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 121510733439179) (lf 102258473893904)) (node (node (lf 1946296333) (lf 6789167521225479897124) (lf 1946296333) (lf 1946296333)) (lf 64325255864357) (lf 15503769766) (lf 8053424152)) (node (node (lf 12282159239) (lf 828755793683021866) (lf 12282159239) (lf 12282159239)) (lf 4094107697) (lf 3375385) (lf 109957605818412)) (node (node (lf 1335331) (lf 114356189265968) (lf 1335331) (lf 1335331)) (lf 7315628101) (lf 3482023) (lf 945830694041813000))) (node (node (node (lf 10000375941) (lf 8117504218126684389388) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 114362497499206) (lf 33538393350181) (lf 33538393350181)) (lf 121510733455517) (lf 954855485616750608)) (node (node (lf 11745222795) (lf 6936804524210208047140) (lf 11745222795) (lf 11745222795)) (lf 828762948696850582) (lf 7718199347) (lf 116556286296088)) (node (node (lf 12550627467) (lf 846770195413827626) (lf 12550627467) (lf 12550627467)) (lf 98531217785703672605851654) (lf 3162411) (lf 100063611633716)) (node (node (lf 1026913085091496068) (lf 134152364916786) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 5436465169) (lf 10939105296) (lf 108860778528776))) (node (node (node (lf 1122313) (lf 9002749779680795328532) (lf 1122313) (lf 1122313)) (node (lf 11745444006) (lf 1062963868517335120) (lf 11745444006) (lf 11745444006)) (lf 942115) (lf 95663954444304)) (node (node (lf 82209907429036952849055752) (lf 90166933356580) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3825541145) (lf 16443539668) (lf 85770229252124)) (node (node (lf 103914654638221) (lf 11945787440) (lf 103914654638221) (lf 103914654638221)) (lf 57729796874309) (lf 3547567) (lf 109959216627784)) (node (node (lf 1384489) (lf 9002947957855609290808) (lf 1384489) (lf 1384489)) (lf 118211795902611) (lf 92369916264488) (lf 6272640659568023879692))) (node (node (node (lf 109962438189188) (lf 9002857866071852417044) (lf 109962438189188) (lf 109962438189188)) (lf 133603213631667) (lf 7315726437) (lf 8053850128)) (node (node (lf 29139004497941) (lf 91266444820518) (lf 29139004497941) (lf 29139004497941)) (lf 102816283967642) (lf 3187075) (lf 981880382318559276)) (node (node (lf 1319063) (lf 1098981670956531760) (lf 1319063) (lf 1319063)) (lf 1053962173196812426) (lf 3391835) (lf 738665110243147784)) (node (node (lf 57727112224777) (lf 909830485801779260) (lf 57727112224777) (lf 57727112224777)) (lf 121510330785941) (lf 900827140340645946) (lf 936825693676109836))))) (node (node (node (node (node (lf 1106053) (lf 1098955282677366796) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 120958896275516) (lf 92919941079177) (lf 92919941079177)) (lf 134155184283796) (lf 109957605818435)) (node (node (lf 9597722763) (lf 9002947938064399990804) (lf 9597722763) (lf 9597722763)) (lf 31339638579237) (lf 7852564549) (lf 92362466721816)) (node (node (lf 117108525670533) (lf 101166210285606) (lf 117108525670533) (lf 117108525670533)) (lf 8389107771) (lf 3318163) (lf 109955995041836)) (node (node (lf 87971266216078) (lf 6979878960) (lf 87971266216078) (lf 87971266216078)) (lf 7315480645) (lf 3473761) (lf 765686706665242632))) (node (node (node (lf 1409359877) (lf 909804095509397516) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578863022218) (lf 990906273405468740) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1810525) (lf 783712100156669968)) (node (node (lf 85771370446980) (lf 801730896981262372) (lf 85771370446980) (lf 85771370446980)) (lf 64324987297813) (lf 15906726091) (lf 100059182432280)) (node (node (lf 10330428900450345598996) (lf 93465468076074) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 565315) (lf 3490077) (lf 113258019799084)) (node (node (lf 1351843) (lf 852016) (lf 1351843) (lf 1351843)) (lf 100949364644900102929465358) (lf 3449251) (lf 828737105206640648))) (node (node (node (lf 4764803079) (lf 129751768203276) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 8117504252211544850506) (lf 59926672416781) (lf 59926672416781)) (lf 778331) (lf 95660598984720)) (node (node (lf 927837190347636870) (lf 846766894463025188) (lf 927837190347636870) (lf 927837190347636870)) (lf 1515577) (lf 68727597867123) (lf 954848888547016732)) (node (node (lf 85837127663781805736280076) (lf 1062942977796112426) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 127008023109831) (lf 3326259) (lf 109957605818420)) (node (node (lf 88859811084653856798556166) (lf 9002857885863061717048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5436416017) (lf 10939531280) (lf 666609713886167052))) (node (node (node (lf 40134926016521) (lf 81368424251412) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 134155183489116) (lf 3288719401) (lf 3288719401)) (lf 1876163) (lf 900819985864507408)) (node (node (lf 5570453523) (lf 11006705700) (lf 5570453523) (lf 5570453523)) (lf 12416630952) (lf 1693419988264583224) (lf 963862685005742120)) (node (node (lf 121508719730837) (lf 12348489776) (lf 121508719730837) (lf 121508719730837)) (lf 13960290502) (lf 3342661) (lf 6272523563778688778248)) (node (node (lf 31339370061863) (lf 134152767569976) (lf 31339370061863) (lf 31339370061863)) (lf 1744981) (lf 109962102112300) (lf 6936741460621285212172)))) (node (node (node (node (lf 1597573) (lf 7453313345080875483148) (lf 1597573) (lf 1597573)) (node (lf 92919873962120) (lf 990895279094595644) (lf 92919873962120) (lf 92919873962120)) (lf 118211661586583) (lf 10939727968)) (node (node (lf 11476787339) (lf 134150351650836) (lf 11476787339) (lf 11476787339)) (lf 29140480991253) (lf 15906676901) (lf 95660598984728)) (node (node (lf 116558232961156) (lf 9002857875967457067046) (lf 116558232961156) (lf 116558232961156)) (lf 4094009373) (lf 3293453) (lf 8053489708)) (node (node (lf 2214797329) (lf 1098987168514752560) (lf 2214797329) (lf 2214797329)) (lf 7315480589) (lf 3162467) (lf 765686710423339016))) (node (node (node (lf 4630618117) (lf 76972793823244) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 14764703812) (lf 59926672416811) (lf 59926672416811)) (lf 68725987057749) (lf 92361929850896)) (node (node (lf 10470137988) (lf 936838887815643172) (lf 10470137988) (lf 10470137988)) (lf 1499191) (lf 8389500973) (lf 6442876952)) (node (node (lf 85232590957988797898440714) (lf 6936777505910978658346) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1630403) (lf 3195173) (lf 8053850156)) (node (node (lf 1351717) (lf 1098999263142838320) (lf 1351717) (lf 1351717)) (lf 114912858267791) (lf 3219847) (lf 103363220307976))) (node (node (node (lf 11208302727) (lf 1062926485121990668) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 129755928952906) (lf 59927477723149) (lf 59927477723149)) (lf 12986944728738600452128) (lf 113254932512784)) (node (node (lf 44533509398541) (lf 103365099356196) (lf 44533509398541) (lf 44533509398541)) (lf 3825655833) (lf 68727329169461) (lf 837755296490618908)) (node (node (lf 121506572230805) (lf 134151828045866) (lf 121506572230805) (lf 121506572230805)) (lf 8486466157489704943750) (lf 3350935) (lf 8053850164)) (node (node (lf 127005338443943) (lf 101162049634360) (lf 127005338443943) (lf 127005338443943)) (lf 14027440328) (lf 10939531288) (lf 6272631652368769122316))) (node (node (node (lf 110512261111943) (lf 97866467393556) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288702993) (lf 1062970465587101788) (lf 3288702993) (lf 3288702993)) (lf 1990891) (lf 963880277192015888)) (node (node (lf 14161191059) (lf 765703199339659302) (lf 14161191059) (lf 14161191059)) (lf 103916399648939) (lf 8255135803) (lf 900812292504485928)) (node (node (lf 8117414157133615939732) (lf 103358656905264) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1663051) (lf 3457359) (lf 630578719186059272)) (node (node (lf 57728185999399) (lf 12617023548) (lf 57728185999399) (lf 57728185999399)) (lf 46734814781461) (lf 95668451147822) (lf 765688909446594572)))) (node (node (node (node (lf 1597575) (lf 8707691942095406694412) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 9003074060844199149628) (lf 32438747504683) (lf 32438747504683)) (lf 1794139) (lf 95660598820880)) (node (node (lf 7453250302387237781643) (lf 91270471270436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 33538930286613) (lf 7047274535) (lf 109955994976280)) (node (node (lf 5838675991) (lf 11140923430) (lf 5838675991) (lf 5838675991)) (lf 12685099164) (lf 3277077) (lf 927843783054671916)) (node (node (lf 6509830161) (lf 1062960569982206000) (lf 6509830161) (lf 6509830161)) (lf 7315628113) (lf 3309929) (lf 846751500763267080))) (node (node (node (lf 9463472261) (lf 8117477196528920117260) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898317) (lf 120953259130948) (lf 33538124898317) (lf 33538124898317)) (lf 8389369941) (lf 837761893560287248)) (node (node (lf 3154255887) (lf 1098968476816900132) (lf 3154255887) (lf 3154255887)) (lf 101717107957911) (lf 1933520) (lf 109959216431128)) (node (node (lf 14698127515) (lf 9002839863767970807850) (lf 14698127515) (lf 14698127515)) (lf 1630279) (lf 3162407) (lf 900815589428756526)) (node (node (lf 88255274414894044026257412) (lf 7674692309255023198258) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1712209) (lf 3383707) (lf 9127362568))) (node (node (node (lf 11208417415) (lf 6936714443421567451156) (lf 11208417415) (lf 11208417415)) (node (lf 11142049619144025096206) (lf 13959495760) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 942183) (lf 8053424144)) (node (node (lf 82209907429028706310520840) (lf 9002857874867945439268) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3825639449) (lf 16443654356) (lf 900805695703154716)) (node (node (lf 88521223348365) (lf 828760191729549360) (lf 88521223348365) (lf 88521223348365)) (lf 40136939708425) (lf 3473729) (lf 100063611977782)) (node (node (lf 8486285992611741450374) (lf 111063023042616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 102158438020455122562727954) (lf 92369915838504) (lf 7674584201973245181964))) (node (node (node (lf 900812293645844612) (lf 7674692292762348781588) (lf 900812293645844612) (lf 900812293645844612)) (lf 32439284441139) (lf 1990819) (lf 109959484866576)) (node (node (lf 14161240211) (lf 828753594659766310) (lf 14161240211) (lf 14161240211)) (lf 103366643826858) (lf 14020088509751603462204) (lf 837765192095219756)) (node (node (lf 188431) (lf 990895278289027120) (lf 188431) (lf 188431)) (lf 1053962173398212802) (lf 3359063) (lf 738665108900970504)) (node (node (lf 57727649128485) (lf 1098981670956597308) (lf 57727649128485) (lf 57727649128485)) (lf 64327672045589) (lf 10939531316) (lf 846753699786522636)))) (node (node (node (node (lf 1597587) (lf 103363488743436) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 13556596804) (lf 129205167055019) (lf 129205167055019)) (lf 990912328639266970) (lf 109955994812432)) (node (node (lf 3020038157) (lf 6936741473815424745508) (lf 3020038157) (lf 3020038157)) (lf 64325255864341) (lf 13282128667113555558440) (lf 8321859608)) (node (node (lf 14429642887) (lf 846770192460939306) (lf 14429642887) (lf 14429642887)) (lf 175925887434800) (lf 3424537) (lf 109959216431148)) (node (node (lf 303139) (lf 1062963868517138480) (lf 303139) (lf 303139)) (lf 6241689613) (lf 3309941) (lf 9127198728))) (node (node (node (lf 11074117765) (lf 936825695286984716) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 120959567364166) (lf 26941055082509) (lf 26941055082509)) (lf 14832845012) (lf 963862685005709328)) (node (node (lf 13892706443) (lf 7674674287159932289060) (lf 13892706443) (lf 13892706443)) (lf 101167352135846) (lf 16443662547) (lf 8053850136)) (node (node (lf 14698111115) (lf 8707709972986590625834) (lf 14698111115) (lf 14698111115)) (lf 98531217821732469624815622) (lf 3195179) (lf 900822184887795764)) (node (node (lf 125355399856260) (lf 7674692312553558081592) (lf 125355399856260) (lf 125355399856260)) (lf 53331750412361) (lf 95668450738192) (lf 114358336749576))) (node (node (node (lf 13745036271623) (lf 6936741465019331723284) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745443982) (lf 120960372670546) (lf 11745443982) (lf 11745443982)) (lf 106994141370981130044981282) (lf 95665565057040)) (node (node (lf 1204243) (lf 114360215797796) (lf 1204243) (lf 1204243)) (lf 8120639529) (lf 8121147495) (lf 783718697226567720)) (node (node (lf 121506840682637) (lf 1098976173398310960) (lf 121506840682637) (lf 121506840682637)) (lf 44535120437257) (lf 3178821) (lf 109959485063240)) (node (node (lf 26940786663461) (lf 115461069619256) (lf 26940786663461) (lf 26940786663461)) (lf 120410819158163) (lf 92369916461096) (lf 6936723446222775697420))) (node (node (node (lf 1138699) (lf 936830091722784788) (lf 1138699) (lf 1138699)) (lf 837769598262853778) (lf 7852597349) (lf 85764859985944)) (node (node (lf 29138736029701) (lf 1062940778772693030) (lf 29138736029701) (lf 29138736029701)) (lf 1548349) (lf 3195139) (lf 95663954444332)) (node (node (lf 1319055) (lf 111055641018416) (lf 1319055) (lf 1319055)) (lf 5436432453) (lf 3318163) (lf 7674584199774221926408)) (node (node (lf 31339370061833) (lf 8707773033276978577468) (lf 31339370061833) (lf 31339370061833)) (lf 134705007206549) (lf 954873085252239432) (lf 9395634188))))) (node (node (node (node (node (lf 1138821) (lf 6936777489418304241676) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 12617318460) (lf 101716168335497) (lf 101716168335497)) (lf 1761367) (lf 109964249989192)) (node (node (lf 10403029131) (lf 115458653700116) (lf 10403029131) (lf 10403029131)) (lf 64325255864371) (lf 7852564517) (lf 819747494782369816)) (node (node (lf 85771907383428) (lf 828753597881057318) (lf 85771907383428) (lf 85771907383428)) (lf 4094074925) (lf 3178761) (lf 116553870114860)) (node (node (lf 2214830097) (lf 129749620391984) (lf 2214830097) (lf 2214830097)) (lf 5033730061) (lf 3490145) (lf 6936741458422261956616))) (node (node (node (lf 2483101701) (lf 936825693676273676) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 114356189265988) (lf 26941055131685) (lf 26941055131685)) (lf 6510321755) (lf 900805692213133328)) (node (node (lf 9463480452) (lf 828752495148138532) (lf 9463480452) (lf 9463480452)) (lf 93091568025198314593337380) (lf 15906726059) (lf 109955995041816)) (node (node (lf 10330428900450345598984) (lf 1062942977795948586) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 581699) (lf 3359007) (lf 116556286296108)) (node (node (lf 1368227) (lf 15838576688) (lf 1368227) (lf 1368227)) (lf 100949364644900102929432590) (lf 3506553) (lf 8707691939896383438856))) (node (node (node (lf 4765048839) (lf 134149814779916) (lf 4765048839) (lf 4765048839)) (node (lf 33538124849165) (lf 9002947967751213940810) (lf 33538124849165) (lf 33538124849165)) (lf 778327) (lf 3490021392)) (node (node (lf 26939175854089) (lf 7305757420083579682852) (lf 26939175854089) (lf 26939175854089)) (lf 3825655861) (lf 68727597867093) (lf 85768349777948)) (node (node (lf 85837127663781805736230924) (lf 936842187961401386) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 7896134315035445444742) (lf 3424565) (lf 109959484866612)) (node (node (lf 88859811120682653817520134) (lf 909828284765208632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 6510223377) (lf 92369915805720) (lf 6936642381429482881036))) (node (node (node (lf 40134926082057) (lf 9932505108) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189333009) (lf 15838576744) (lf 26941189333009) (lf 26941189333009)) (lf 1876131) (lf 100063611633680)) (node (node (lf 10134659219) (lf 129753378816036) (lf 10134659219) (lf 10134659219)) (lf 12416630952) (lf 1693419988264484920) (lf 92365419544616)) (node (node (lf 121508719730829) (lf 101162049536048) (lf 121508719730829) (lf 121508719730829)) (lf 114362699792520) (lf 3162439) (lf 630578717843881992)) (node (node (lf 26940786663433) (lf 1062950674377801784) (lf 26940786663433) (lf 26940786663433)) (lf 51132995625029) (lf 109964249595948) (lf 765688907030675468)))) (node (node (node (node (lf 1138823) (lf 7674674273965792755724) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 8707854098070271393852) (lf 101166412513416) (lf 101166412513416)) (lf 14430126230) (lf 10939760736)) (node (node (lf 13624270987) (lf 747687701318516772) (lf 13624270987) (lf 13624270987)) (lf 64324987412517) (lf 16443547813) (lf 3490021400)) (node (node (lf 116558702747780) (lf 936839987327434790) (lf 116558702747780) (lf 116558702747780)) (lf 8389107757) (lf 3375377) (lf 8321925164)) (node (node (lf 270361) (lf 936859778536783920) (lf 270361) (lf 270361)) (lf 6241787973) (lf 3342691) (lf 8707628889501600137224))) (node (node (node (lf 2483200005) (lf 1062926485121695756) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898341) (lf 852036) (lf 33538124898341) (lf 33538124898341)) (lf 8389402717) (lf 783718697226534928)) (node (node (lf 1171471) (lf 11006246948) (lf 1171471) (lf 1171471)) (lf 11437512781245968695318) (lf 15906717924) (lf 8053489688)) (node (node (lf 10537361555) (lf 6936804527508742930474) (lf 10537361555) (lf 10537361555)) (lf 1663171) (lf 3260709) (lf 8322285612)) (node (node (lf 55528357437477) (lf 129749620686896) (lf 55528357437477) (lf 55528357437477)) (lf 113813078204559) (lf 3391869) (lf 8117414143935113560072))) (node (node (node (lf 13355786375) (lf 9003074034455920082956) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 8707854105766852788298) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1585320401457348640) (lf 116553870049296)) (node (node (lf 44533509398537) (lf 8117414159328276348964) (lf 44533509398537) (lf 44533509398537)) (lf 8120639543) (lf 112434676543674628493180980) (lf 85770228891676)) (node (node (lf 103914386186381) (lf 8707854088174666743850) (lf 103914386186381) (lf 103914386186381)) (lf 1646665) (lf 3375425) (lf 8322285620)) (node (node (lf 100616656707719) (lf 1062950674377506872) (lf 100616656707719) (lf 100616656707719)) (lf 1728595) (lf 10939727896) (lf 738667307924226060))) (node (node (node (lf 110512261111941) (lf 6936804515414115024916) (lf 110512261111941) (lf 110512261111941)) (lf 3288670225) (lf 1925315) (lf 981894675969933328)) (node (node (lf 12013723795) (lf 6936741474914936373286) (lf 12013723795) (lf 12013723795)) (lf 103916399648923) (lf 14020088513050675347516) (lf 900812292772921384)) (node (node (lf 8117414157133615939724) (lf 909830483788398640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 6107553867) (lf 3490127) (lf 7674476113383164837896)) (node (node (lf 57727112241161) (lf 990895278289092668) (lf 57727112241161) (lf 57727112241161)) (lf 64327135158293) (lf 100066497314868) (lf 8707628891700623392780)))) (node (node (node (node (lf 1204363) (lf 846753700323491852) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 13288128580) (lf 58827026571307) (lf 58827026571307)) (lf 51133398278219) (lf 3489857552)) (node (node (lf 1155085) (lf 747687705076613156) (lf 1155085) (lf 1155085)) (lf 64325524332597) (lf 6912794663) (lf 113254932512792)) (node (node (lf 12282159251) (lf 1062940778773151782) (lf 12282159251) (lf 12282159251)) (lf 12685099164) (lf 3293461) (lf 102262903357484)) (node (node (lf 794657) (lf 13959299120) (lf 794657) (lf 794657)) (lf 6241787917) (lf 3342697) (lf 74771354484744))) (node (node (node (lf 10000343173) (lf 8707773006888699510796) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723179) (lf 1062970465587003460) (lf 59927477723179) (lf 59927477723179)) (lf 6241820701) (lf 900812289282998288)) (node (node (lf 5301739535) (lf 7674647265562168016932) (lf 5301739535) (lf 5301739535)) (lf 101717107859607) (lf 7852679251) (lf 109959484866584)) (node (node (lf 12550627475) (lf 846770192997908522) (lf 12550627475) (lf 12550627475)) (lf 47834058006599) (lf 3211559) (lf 900815591039369262)) (node (node (lf 92370051022980) (lf 103366038880306) (lf 92370051022980) (lf 92370051022980)) (lf 5436465225) (lf 10939531331) (lf 74773770567688))) (node (node (node (lf 13355901063) (lf 7674584206371291693076) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842871013425166) (lf 134154378182736) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 942187) (lf 8321859600)) (node (node (lf 82209907429036952849072140) (lf 936838887815807012) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8120639541) (lf 134706416615636) (lf 954848889352650780)) (node (node (lf 103914654638229) (lf 846774590507466800) (lf 103914654638229) (lf 103914654638229)) (lf 57729796874311) (lf 3506497) (lf 900822188377571386)) (node (node (lf 8486322021408760414342) (lf 8707773031077955321912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 120410953392339) (lf 92369915904040) (lf 90169349013516))) (node (node (node (lf 900812293645844612) (lf 103364025614356) (lf 900812293645844612) (lf 900812293645844612)) (lf 92487031319405306755432466) (lf 8929278100447367282850) (lf 113256140750864)) (node (node (lf 14161436819) (lf 891803990382477350) (lf 14161436819) (lf 14161436819)) (lf 103366643826842) (lf 1007735) (lf 900815587817930796)) (node (node (lf 10551960966120767406094) (lf 103361072824368) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 981897982089117834) (lf 3424599) (lf 6789140484234552836104)) (node (node (lf 31338833158153) (lf 111063291478076) (lf 31338833158153) (lf 31338833158153)) (lf 64327135043605) (lf 900827140072210486) (lf 76970377740300)))) (node (node (node (node (lf 7158066364012550996100) (lf 8117414146134136815628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 990902974870536260) (lf 837765199679471754) (lf 837765199679471754)) (lf 120960977617050) (lf 6442647568)) (node (node (lf 3020136461) (lf 7674611236765148987428) (lf 3020136461) (lf 3020136461)) (lf 33538661720085) (lf 108807751456828358694338600) (lf 95661001654296)) (node (node (lf 14429905047) (lf 93463052156970) (lf 14429905047) (lf 14429905047)) (lf 175925887434784) (lf 3490073) (lf 109959484866604)) (node (node (lf 319523) (lf 1098992666072973360) (lf 319523) (lf 319523)) (lf 7315431437) (lf 3252619) (lf 74773770403848))) (node (node (node (lf 11074183301) (lf 9002947933666353479692) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 13288407110) (lf 59926672416805) (lf 59926672416805)) (lf 14832844956) (lf 92365419511824)) (node (node (lf 11745222791) (lf 101166076067876) (lf 11745222791) (lf 11745222791)) (lf 101167352135830) (lf 16443662515) (lf 756690507627036700)) (node (node (lf 14698373275) (lf 9002857878166480322602) (lf 14698373275) (lf 14698373275)) (lf 118211393167559) (lf 3391789) (lf 102262903357492)) (node (node (lf 1368103) (lf 103366441533496) (lf 1368103) (lf 1368103)) (lf 44535523123217) (lf 10939170832) (lf 120955406614536))) (node (node (node (lf 13745036271621) (lf 801722100888240148) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745411214) (lf 134154512400466) (lf 11745411214) (lf 11745411214)) (lf 1892581) (lf 100059182432272)) (node (node (lf 1812111379) (lf 8117504231320823922724) (lf 1812111379) (lf 1812111379)) (lf 8120639513) (lf 8121147479) (lf 92362466754600)) (node (node (lf 121508719763613) (lf 846777889042399280) (lf 121508719763613) (lf 121508719763613)) (lf 57729259970569) (lf 3195205) (lf 109959485259848)) (node (node (lf 31338833174565) (lf 120958627840056) (lf 31338833174565) (lf 31338833174565)) (lf 8929188018558074372242) (lf 95668450738220) (lf 8707610877302113878028))) (node (node (node (lf 2885787659) (lf 9932668948) (lf 2885787659) (lf 2885787659)) (lf 1089971177395601554) (lf 7047258181) (lf 85765396856856)) (node (node (lf 46732801155093) (lf 1098969576328527910) (lf 46732801155093) (lf 46732801155093)) (lf 4094124085) (lf 3219847) (lf 95665565057068)) (node (node (lf 1269911) (lf 114354578554928) (lf 1269911) (lf 1269911)) (lf 6241787979) (lf 3375457) (lf 90169080578056)) (node (node (lf 57728186064937) (lf 936852083566051388) (lf 57728186064937) (lf 57728186064937)) (lf 134155184283858) (lf 963880284506996808) (lf 990868890009862156))))))
set_option maxRecDepth 524288 in
private def p15509 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa94147887109b626ca19cc35f0a5a13fc2c9833881bb00b43d1821b117e07ec0ce81b5157a279423c846708c6272c06e81b3054a0a841478871137e26cc075828105da24c45588811021300ec0b0810681bb00b43d189cb06be2af40da807d13aa0ca44f284790a6214142b18333070e0e0c1f283f7067620444ef887100b200ec0b180dd02110cee01687a313960d7c10d88bf03f606d403e89d506522af44f2847913a2124c1b884fb06750dc60ce852b0aba16440d983330996127a19dc02d0f462744022849306d2272c1af821b157a22fc0fd819d036a01f44ea832913ca11e42b3858d1542084437786ed06e2131422e4339892a07bc24e421b891a278c01687a3139606d403e8abe836b00a44e5407d80fa0c944e5407d80fa272a0d8c5750b6a146a03ec1b513be2af44f2807d005a1e8c1af81b10aba13ec2b3846508c20de419d838f13b106d655e89e5036a01f401687a306be06c42ae84fb0ae2159c2328461043614bc4388379067627641c98ac4843701f4232846106f506d61fb83f107d621c44ef89dd01da2ad20d8c47908ca118419983f107d62aec1bd407d805a1e8c55e89e508f2005c04588110046272c192835f00fa0ccc5638ab513bd01f601687a301162044011809312622adc23c85630a0a14c456489e3091a22fc020c1fb14fd00b64e58041005a2b1c4ef402d957a279455984b713ba010400b846508c601f44ea808b156a106c40883e3005a101c0d8839313b106c655e89e5096e277420d845908aa11e4232846106ea0e8c1d489d106a60ccc19c8aa70ab901f655e89e5156612e44d9845b08ae010403e8017000e11e42338463070e20440448931070a278c24681b1117e2b2c56889bf036a14ac27d853b04352b460b380ac959708bc0568167137d086e10d82eb05012ace02089cb158e277c55989310112024c5694ac7873a0e0c5634ab388f22b2c4f181b1091a22fc4b28ad10a6214142b189cb064a010400b800f157a2794232845f15aa27540458ab510220ccc1c9834f06a62acc4ec4ad588f22b2c4f181b1091a22fc4b28ad10a5613ec2c689cb064a0674020800f000e0df425189d908ba124c4e8836300e52ad6232846307ca0fac55a4ad183ea089c53f4acb80822b2656489ca80832af44f2804115a222fc56a8acb13952b562338465054a0a3c43889b3006e03ac00f4acb957a27942328461159614ac27d857115aa00d401b881110e20e1c1ce83f713aa277c297837a95ab2b2c29885050ac62b4445f8033064a010455e89e508f2119c232801f01ba21c41fb8333069e01ca569c81107a70e1c4ea40dd81ba14c428285630a5613ec2b88325157a279423c80eb01da26cc4ee84b907d60f4c199840715a52b2e56888bf0066067423c8acb036506d60ce82a1045e06d2568c48d13c6272c5688ace95a7119422f834f06a60d2c4e84ad18072029a0d8c48d117e00cc4e540418082012c0248005139600b4018881110e2028c0a481550309010602089cb036222fc24689e3000a0e7c0538810959f0e7c408433d82b6028a0d8c04d120a067c0088abd13ca11e4233846303c606c40d982a1051e26fc4d9828105da24c411389648083013c4e880410022272c29885050ac614ac27d856709260c9c55e89e508f211942318353067a0ccc20383e507d60f7c4ee4acd8926127255ec48b13c62b3c55e848f117e272c0198479159a123c45f848b13c608fc4b24acf9396122c56489e2959b29fc565c1f512c92b261c2839f158f27540458810957b272c55e887107360e7c4ef8ac59022058c01d80a486770e8c1d489d10926011419d4ac3809e2b0601b8072957b14c4282856313962af455fc38513a92af64e5846508c22afc55e837a957f123c45f89cb00660c944f0847908ca117c1998391069e0d4c1af89d913a21e8c1d4804f06912af61f683f31577277c20d89dc9573047c15f4ab7847208c44f1848d117d2ad64ee841b07c12ace4e883a906912ac601681a1046212240d84aaf801e001c0394aad87de038c0804599823e103a297c4150836277419584b701c60f5228ac1010a5e166428a410f8a3e16242d3410b821e0024085407b8112028a03cc07b000a01e2074c32f01d12aae073810681d312a4049837881cf03a407381848ae7009c0638573115e00a401081a5130e12340de4aa3954614d22b9c0c70ae600a401288650052008405680a702c6022c554c983071225f2553c4fb0acd06ee0d281ba954b159c551c5ab0b212a761c489828ae7031c54e45038a0615ca550c49306752a7e27f8592953b008c3fe45378a6e16b429e4a9b8b5614d254cc1a503792a5e06d8a958b0a14462cd85108233046408e801e9527046c08b801e952302d413480d8951f01640eb44db81d609fa26ac4db08c61352546c2d7058e0b543594a8b95121f841258926951308fc11e82270fdd2a1e47388af048a1f5a542c245045624f20b7c17b02fe05ba4ebca8513ae0e7c4e34a85871a0e1c4e74a8382fa06040b747bb86a60d7c3dd4a8185660b8a53fc19d036129f60d3846b04f6076233bc677052e0a4c45a4a7b82660bda53cc8a9051e255a33bc8a7054225aa1dbc3c3078a0edc33b4a7780a201540c24a75849a090c11b87e094e708dc1218249113129c65388845073a298a538c39f07362102537c197063d) (q (ReplayFast.packedGroup 6 0x104e08f841295fb06440934afb89be1392527c1130ac9287e2b18445143e0e7c52740f581ea03c40c244f389d613ca57cc1150ac92bde5268845070e28c2538ca7114592bd6217843108561b622b2c1910ac92bce0028761801e02aa33dc18f06160b5418f46798ec219ec1dc86788ec30f1c1dd876095e304cc0c2434181820d0253ec13305f115ae53e856a95af2b5c1114aef811219a625382228a4b0ee41e383c30cd1135e25f84d688af061c289852508ad2bb61eb840e95d7010c0cf4ae980c6049a573c28f0f4115b62b6858495cb10b40c8859a84fb03ac13e4ae3823e10422cdc8870b3613c2570c0bf04bd2b7e22a85930cc52b7600881068e9b0f5c2cc4663818609722c4c6630b120f1c3a64adb806e15ec00f4ad9941621dc1fb89ec95af12a41d845ad832e16b256ac0eb02192b4e01c8ad1891a2a621a0c341076505161908145156b14942ab49b389da0c922a1c5430afe114a097c12f0262007a2b5c2b904fd15a62b4856a8ea304bc081816c8253114c4d981288b13162455a86628e1b030c12f45898b121d343868ad10ea210bc187897495a3198c3868193084a16b4187875095970e1c4c3436f86de2b2625883a4958f00fc54c4ac5953e14b255ec0b504d2035a55dc43308991fa611e87e89543065c22945898e9a16245504ab78ae21542550c6630e9a2a8455ac26d0e192ace2a08ab183920b04553c18304bd2a863a8819505fa10bc2d6456588a626cc09344ed8a66159220cc4ed06de106254bc31f0b3e049a548ca9305810e9e05c83a6951f1f543f482270ff52a3613480b5150b0c842d780d6857709e415d44f3885e12b4279844c88af115c0a24961891a06e2377c13508411a1e24c834a8b6b04fc21045b3864216c62ab833b08a516be2898556837700e40dd45ad864216ae1b8844c8b4b00d404580aa815b0514056844c8b3f147c2ab45618962095a281c5030ac113ce279859b8ae216022c7c9610fe60e7c4b4458d8aae0cec51b4589878e198a2bec195078e027454b844c8af7012402581848af3003c0384577867e10420dbc039036d15be45584851169156e40089af0472249203dc07b014602ec12c453581ee130414044f58ae213d2251c2410b1911161c68534867b092437742cb8d0e0b2a041c4a301050c9e1938aa0843700d419e42198062086a0e3c1a1043107160c98a90833f067c0e341b3833e07120cec19d036509de0d182768833111420c43a588920e922acc55b0ab105de2c481768a4b1624292454d8b1215ba289c5890a25147e2c4851e8a67153429945458a9a1512286c57d0a1915b62cd856c8a8f16942a345758b4a15da2b8c5b10b5d15a62d8857a8a7f16c429f44f98b6a13e227ec5b509f915262da85788a8716d42ba45298b6a15a2293c5b50a9104b62cf812c8a4316b42a145018b5615c227cc5b309f111762c7845c82ef14a40bb44fd8a4e05da096c5210259000e2808002888f13f40014409888e1022205c44708150e9e22483a687ab0cac1ea444b8886112a226c443089928de0cb88868dd70814375473b834e1cea41bc331106d148e0d2852289f7130427d4451865e114222dc32f08b506de0d281b6837306940dc421f8352087a111c1a9044508860d4822086ef0cbc1bb4375865e0dd20ebc1a703ad07660d381d8844b06a4112427d835609f213fc1ab04fd0f8e19883e283a7069c0e9434b865a0d2a140c1ab05010d36196834c86930cb41a44347865a0d1a1bcc32f06f10dee197837a87c30cc41f04333865a0cca4f2c48d0971164e0d48592865306ac19449df806a01c24eec1251367160c28ec5a50a39167623584d28a9716942a545178a2e1672199c05909320d3205fc0bf0176007a192c3250665241600684650375221e221844e90e321c41f783eb10fd21c644383f714550f7e19883de88a7110c229484b8b06168e2d285a28d0f0b7416f82cf0d0d1ace026803700e10f7e26083de85971acc16543df81ee0f7a375c039009a01c2359c2db059a1baa165c6b305961a2a41bc0ed07c11cee02681d68ddf090c12687ce8ddb0cc41ef46af8b2a142e2be850a8d4b02d412b45938952024c1124591899213c20dec1a5091e06f22c3c5870b1a1f9411688228b1b29d411487ee8b0f1f843fa82371005159e1208a8486ab0d545178359142d0d561af8355147d158e2b1856710560e1442545678ac6159c1c1882e8acf0e242b1c837106a0e6c412455f872e0e4c1c08a1e8a832a342a082cd05be1cea2a0ca8d0d5e0b3c352453b807e041a29ac38b070e28da28dc1a50a3514be2be85628a57123c26945178afa145a291c03d036d146e01e81bc8a33122c26945098aca14162a6851889ff0e6c1ce877288b3126422c40838106086227dc0f707c5136e06e855e898b0cb402980c3069912e601e81ba893f16d42a040ad8b0216c429140a98152001c05641d5834e075222dc08b06f111660d38a8e88af05cc06b445581860ec2228c08b06f5101e196825f076201641a643a38886065c19c845106e3155c19dc5890b0d0ce60cb83228653130407b827e84370a441fb80e1020106d629680dd8b5a1422016c02d13c101f601d8106805b11e42338463157a279401687a3036a01f44ea8329043622fc0ce81fb01ba241424a804313960d7c1b884fb0a6a071c15683390366) (ReplayFast.packedGroup 6 0xdba27ccb8b09f113362668588971b0c3c5be44ef8b4615c42774b7b85be2dea277c4c909dd2e2e113823f129513d633d830b099213d25c4c4e314a92cfe16f82d70d1d2cee59d844a8b3710bc0c8859b09ee2cfa44bc1f511d1079e10081e703e6225a544c4cf025b2a240964ae58322113c26384f715c9196e130865a8c2b098430a4b878b16156433d4b8584d21c02346c2690d19251e13486fc8dbb19341dc86528d870bb4110462f81361b0a132c6dd0c5e09ac13286448c5f1b7431682610c5d1b76137826d0db925064a3835f12812dfe08f82c291c3072410544ef89de13dc27247d191c21f4411387e291c308f4115889a8edf1dbc41e835f104d235e11d82410fad06c60d88126888f10cc1888a3681bb037422345ab8b5629ba1aac20d03920b8c108405d86aa01723bec77d11ae0d7c470412181ce0482178c2f10309275e217872889eb13d42a8410f821e049a3d3c9d7102a202c1c2880c8a6f0b7c346408384a61e9c29b8082855b0ab41714b39824e043c2724aa3823e0b020cec03303392a5e0088072952b25443c7835f1289273e54a80d28f4f125c59c475994a221341c38a388ccf299c421839f145d096619984c504b116862a0802c83ff00d42d0803515d609620f2c1ff03ca225a164c2c90eb20b4416c865e8593199c2c482c90c4113ae4f387a706be273a096c12d09d51eee0c78a968147021c05145a78116029a2d0c0bb014d149e10481b68a3f04fc17d41d580b2075227cc8e7045a2282275c8a304561f62274c0a7089302ec5bf43a5892a2d540bbcaa3093904b6122822d0f9903f60c7852681bf132c07f888c8103132459d845280bb1f043dd87b48007132405b8449031a13942d385a10a3e15340bb84eb09f2049409383a501be020427480fb01fa01740968002855f14742a585a3055e049414884e4970713242724b81819a1f5a44ac8e503d22252581c19108a51a461dc8b7a8147053c05140a5807602920d9c5370365149e5818527063d0b3e167869089b7033c26d4b7b831e2dea5bfc08904b127764ee845296fb065c5bd4a37946e0dc45374b7b8b6229ba357c6af00d129ae2718a6a96f31c1c39484c90e4d02960b080a5020d2dde204870896eb059c0544b0783920b02425c84b08a5254e4a98297160d1c0e381871786160bfc38b4b6d8b120b5434d481990320e1440b4b25870e208a575c089014d2af626684cb0e612a1617c8a7d027602aa381c70f060a1c0a267c035014d101e203824304821f62203c7d3048a234a195c4c5080d039619580e487df0fbc2674129832204a22b5c193150907de14c81f680ab01542b54a8d83262a3220cc02b16490dbe05c836e825704ac20c4abb83262af252cc23916d9046e08d8a588083009c02041ef83de2baa0d0c18b1575020e0d0808286830f2c1a045d584c209942ea4b7386262dc618c813305f52dbe3bb81f103fe1e025b6c07f0942071a5b5c41b06f5107e21d841e855f13841574b698112021412e441f87ae04d420f434780ae0d1a5b3c17f02f605aa5b2c053030929660e782c093f3082403c451581c214524f4c9e907360e144fc49e993de0e244f448df962212d2441c88311be0a9452c4b63811208922a1c2cf059a1af2204c1910a86102228ac02f0a2a06725b0c48109392d7e14e8b068e77081c39d4b5d88da118c25749b3806626ca25dc089044509de593853a81cb039425d827696b7005c0834b5982ca2d5e075810696ab125402181ef03650106240804096a7120453f458d832e16341914077809a01da556c0eb0501133e25b84cf15592d4642584e6969f04540c889dd110d06d60da8b1a9643117c5904b4d891e146a5a5c2ed0625145e16182e2899f145c2674ab7807e06f2278c19709d210a41858b0b156e13c25a4c46d095d2d1e075853a89f70cc427d41bb891a06ea5a2c48d158d2d0e2528374968304fc17c4b3f885e13944258886967b069c0d2820a8d0f0164343444f888610b4263844f1677212c2724b39808e06ca59bc4a7095d2cd62528378966712a41bd4b31887a110409a8422965f0acc0eb4aeb892a2baa596c2b304fd0246048809305f12cae20d883688bb117427245a9802e029a0a2c1890289151625284ae88bb15642d4427784ee151422e4b29801e029a3b0c0350ec1136e1ae84da964f0024052c01701492c961258a7e9647124c1ab849c89b700a419284db00d11bce32382690de52c8623484ae8dbb09a436e4b1f822a2bec0878124963b122c2684b1b808a01aa583c4e30b1107de017812303ee2c1a58cc46d09a526ce4d9819c8eb30b3c30c452594fe14b454f849c876f14941db8759077619c258bc49900b20762228c4a508a11d863b08072962b106c2284b13809e0d2a389c2cd0e252c46246851a86070c0c39f4b0f802e0432366c6cd060a1b3a10fc089043d2c36076810c96170c2c18f44eb89d613e239ec30b060a1cf2293c5270a9d13b62768a7e961306a40d3825a959302e4564440b89be04542054b0780d606d60da819c8b5f16bc19147a5832a0f242294409822a137c204479389120c923bbc7770f2623040f989668f2708040fd88a68eef1e4c3d281f50eed2c1601e8210949f0b445274b0385a2044c158c4e105612c061fc8422950f2a1c580824b047e1ff2580c9a7047a211257fc1f91349))) (q (q (ReplayFast.packedGroup 6 0x1b8c32580610d2925764ae828d10d518be20d892688b31164199453d800e01c2290c62f0c950f861fc83e084e314f4290827080ef00e403b4501875223ea25ec08f07560dda1eac50107a90f8625e841b07c1212e0e4825e8d9b1b4436646218c4209b434d480f891a08420b8c40516d6100a06dc11f15720b0c0e482e881ab03540b880da901b0ba4160480b870a2a72056c3c701590a4614888b48fdf26244028393133d0e661cc8393073e296a1ccca390732289a3ecc84d09c6213a090c1210309187e4b687f5072625c230dc47108ce12ba30cc6191016203c1be880c8c3318644e48381138d18661c9884a89df1f6411787ee88b3166422c44e795c6075455142a985ae0c2c26482a88677125424e4339831e064c30f43278aae0cec3d285530b4615d428e82df081604542738afb06722bf423e8045064d0c7e16b831f0aa613bc2a841c78c32186c13a8616836712dc1ea413d8366071a09cc13d0271252e01a894a951704fc17b414785aa051a527c32f0916293a09cc139003d29d60038b5a884704fc2114a4f894a11da4b3c3fb1655252e045801e927b021404583b08b57065c2d5492581262cca47dc05911f516a600485a8920f29dc0ec462f813a18ba47dc49906911be644a894a8d4b1c7c38284c90e39133626384cc8ac3040c08280be817302e42b045af8962070435243278aa6155c2ba833b08161be45668aa5064d167e19181750aa6147447a433985b60ce2282c1930a0915de19f857703060eca282c5af01b104062828100867301841378afd0b3e0ce247ac18d15d10d2e16f833883f3103402b834a83db1e744d2835f1301078e26584c70e8d077e0f181df03f207b444742ff8e7a0bfa0eec1dd03e2241a3abc19306410bfe17f875681af16bc06b47978f2e2602443c5e70e0a0c2c38f45e7860e0c3c3a345e58bca179c00f4869927a260c4d683f710d1078e4b381e3114d1f964438ab88b63065c2d84483900208c4492405581de01521d3c4b1074d1066241841883ab12640ea41df91f6077c45847cd95fe22ba0f1c1e311e91ac611b86b084730e3c1bf897c846f08e4126823704921f3211cc2390fa608cc3f24239849608e2511ca2313370e7441c494b915e26940f188f890630e0c418493d927a21ac1f88864927b0fd41f989888f3f24f43cf49418d060b7c37446e18dc21b9c3418a4f0dd108e611c824d113924f649e88a104721f5a3cfc94b108a08c4473479993b21e8c1b089e08ed31da41af880a8adf207446682311271121e2b78487091226223cbc9a907ee219a0f0c8f903c222ba1acc98b0f3a0d644d2478d8f1a1e644cd835f12fd1e363c6835b06c21e5a3c6c79f06ba26123c5c8af03f626923c4c9410f121e341ad878a928325041b08bae94e729cc3d887a906b61eaa539ca7306c20d7c4f54a7393e20d744ff493d84662a2a493c4c117510d4e4c5898106a62692389c713123b29cc493822f1165234e48e823912f11d5611a8a75124d1c4e48e8979046622a22b6c56d15910b3e38982cf0d351ac6411893d0462234a2e6c197031e17322a1c5430eaa0b7c3584bb38ffa26041c389908b6316c419c4bb192ca269427189a8975f0d744a14bad832e16ca576ca0b09c6281a510c32d06d1287e07b840293a72bb421f47558a861d523a1c1390e85212e1c389d28ac7212c57d40ad832a02b2222c563143e11141d0839d144102b604d80ac80e701cc106400385b2137c08a8002833f011c0cf410f822a043c57d45058a0a165a0a3c0fb028d2e0e10882b7041913de27b8b82910b0a7c4424b8993b22e2452b469185be1a425d5c38513952c9e0168476889b15b422649cf939e113203ecb2700f92ea607b83e0974f2e9c16a82d70c412e9e2c482df0c2d2e9601a8072974703b41ff49e7944620e41c38a4293a327444f08353139527364f38813073e27325d0c209040a0b025cfc2bf040e0b0a28bc2070a2d2e762cc82e2937326e414488e2936b23244da828f14012c7e159820c8e87108c21083dd088110a63a3874508521d0a55ac2e316791ef63de8a2306be295251ec18f163d1efe51e8a6106b21efa368c2ff06120c2c368418985be0b5c35341478612062455a8146897f12fc2954087810e02140c24a6f878e0ee431c494d908e08ac4a6405380a60d223b8c35f0ee124ce2178a368c2b09b430a465d84c209b432e40ad886202b22b3c567048608a44994567925e08b44e142d18ace161a157c2d103220abc183855314dd0abe08984e1055d2d4622984df16a12e161e483bc83130624184831e8df306541e084528d1b1be4134864e89fb2e1432b445d89921172221c68d0c25050e0c8844308a62df44ee857f028613f21ecc2fd16f5068e1ec840e81cb068c0724b9b834e06ac15e48878a6a16622c0c4c90b02221a592c9fd164a27ca567c9e3159e272a389c2df0e252e6615188e894d30a4445c4915869a015c1614895912a07d40ee8914912f225c53444e789be139a5b7c3d90b3107f65b781fd0eed2e5e32a82690dfd2e5637b82690c95251e4a38652972703244234b91818a06122c8c4c90b212cee265842b1675112e217844a8b23160422543bd8c9a0ef432545818b0616042d1857109ca13de27b8590971f0b542c44b8b874220a251dc08d044515a652a8a2306a628ea1b7c12b0ad2) (ReplayFast.packedGroup 6 0x226c1478934833706ac0d281a703350cde4d48063051e0a9448c885f020e04340b083e50fe208c40d18958833f06ac0d2819e83c306ac0d2896b114e0a3c4aa41c588ea119c269419f8eea2b9c3c8419b91e6223c14788fe8007066c00183bb078e18220cdc5c300060ee42e240b990d6217c14788508007108c17982fd00062eb42e24003800612a43074003882e000c17982fd085e16b2001c2f305fa0ff40d281a70c122a343ab85570a9e144c2a6849f038a0e9c05c802303c2069c0d585f916fe182c19b83fd096216dc0cd819f0a7218342858b1b000617d220bc2f305fa0ff425486090eae155c2a78513093e071420b805b0bb606940d3820c89530bcc17e8bac88470ff421184a880e7004c0d281a7001601ca254c2690b750f761ee81030801015e02b8b6488af026c22b4099813209b42b54093812612a411140c18182007a26cc26d0c6d011602280cf0d5e2c8a138c22b04e2296222ec2d708ba2c2a006c00d15c1130e006894a8273003409c4489801a1582097c00d025d12160068a9088ef003456d4473801a2a4a08cc00d0231007e006801e88df003423b446588ca089c3f44465913e08ac3ea42918522229220bc2670b5d0ce609b8416832b065c19c40bf801a09441fe80be831f06544e74147831e051a166c34f1709079e16f87ba83c3079c0f040fd859a03f212cc66304b111661fe85f1042a1782213c7e1045e1f3a211c26107f90bce17983fd034a06a4130861b0e250bce0d581a90bd2109c211831105e604cc2e9442788ea119c2f084d3084e0ff40d381a908b1109e21383fd035606940d381a914f20a3c44e8253112511664bd890d04a624fa213c3fd0356069c0d4892d12ae094c4814423860a178a1fecb0907fa108c21385bd032616cc2f644278bbe09b42de44238bda0f1c2de43c9879216c21fec5df060e17aa09fc13f07f9105e13c82fa8827122423f88b08473104c11c899306fa260a209c98f13320e0c4bf43fd835606a417d43ef831610c41e3809b139d0f463fc897d073e26521b7c48506490d664d5880b132503764f489fd13e60e0c507406b81ba01aa1a8c3b906dd0cc60c889dc824b0b6428e85a3024a0a8c272432f8fa2246c45382310fe50096012847d07dd0516136809902890cb617588ae850b27dc14289ec860713e438942eb85d61fac11e892285d7089c11887fc833b12240ce42c782660bca00cc56906a20d6c51f400d801a0064267832f003a119423784ae84eb1d544f38a1d070220a20fbc2a1053e22320dac4590605007657b8275143a0e344144015887e108c18a400d83ee06d4510801d002a006400685e504da17020f9c1f30f590a161c28a0884eb0e141cf883283ef0cb402e41b588ca00340da8a99115d06d6510879d065a0d6421381db130200a44c5804506622684244827512ca07dc43381b5082617fc14289a905360fac2514285865e264419889a108e600742f9828512b60a04175853d082e0f444d183fd0bf906d62fb82cd058e06d213ac1ad14421e741968359084e0cbc4c88331134211cc23285f30bb2130c300895b051a219c2e585f704ea14f420b89a307fa13622e5c2c5065a0cc420985ff0c0e28f42e5460188e6007458f827e8bb317cc19889a1130200344d483eb051e0a8415285fd12b625cc4338b5907fd109e2ec89050f150fb64c083851321067e24b819e83bf21c4519888d07da297a0eec1dd03bd0dbe213836e8bf70594201453d865e0cc42fd84230c01149652e8a2d07d6299227ac2a1117113b646b88cc893309b431f445986221b32181c6cd0da20c0a0f4c9db11c60a4c50041e593a6110207fc0ff00f107760ee81e503d10cae4cd8a23072e20a207fc9df01fe1be41b1834f107a00dc01c826506561c3422c863f0c5a184431c88d70d21116622c8881078e1b8c2408839013a149222cc26d0dcd0cae320826d0dd109be0438b908347122427640ff809e01c401a86b310fa14f424c81d5034e0d8c19680ff04de1f2422a832b08b210340d1826d05d22e9c4598b2684df0ba4137862d128218ea137c89703aa126425587c908aa0cac22c840d03461464202842504de0bc430984f50cad225e323826f0dbd03fe1b1804f00e200d4359887d037603fa436c88d10b20a3c436462b861a18aa440cb8111b914f6027853c8f9312940b884c7891612ba07fc2e909aa03fc263863b04da2cfa31dc811019a276207fc6210b120bc43e4826d01fe1c9a263c63b0c5a193c32b84c7112d18ee46b826b0c7618fc308864305be2b92178c64104d6195215cc2b905e11f2644080cd0f91243e466823d103921f61b184b48a4b2954489890f10fa12540178524922700cc53f852d153e244a535c4611631277e02789de94b703dc2cc4a4381161bba276c03309da0c92513ca6b14cd271e38680e8907b013c0384399873221341cc89c710791b8e3718a54938f0e641c8882c8df31be40ed81b69367106c20148c196d2029a0f4c1dd112207a4460499f895e12d2459c4a50c3107760fa81dc8eab22cc3aa499b871e266a489ca550676244a459c37d070e20e23aaca43072620ca371c0cd1085128e24489b2836304540d8840a880f129c5b1433d85fa161c251875480cf0bf4033823b080d019e19e88b3048e200a032c6e300ca18b4033861280cb019403186828dc7)) (q (ReplayFast.packedGroup 6 0x860ed80ab069e008402180a908aa0b42021c021000202ac1a7870d00860b44074831a80f71ecc122876a808700f403d4021800202ac1a7848d16222a64003802108e219a423c816d0366010c04e80699042098c40b4043808601a42838a9b04c218945aa809f104111e611482410fb61fb43b282630fcd11c6055825b08d30004232c48d166d1146228881a88ab024c18dc1ff0573090c1208773109a1f7c131882e84430ad4043420191de08b448541f58fba091448541c7840224e20d9c8ef04561f720b6c78704561daa091c0e9003902ae055816d02460b4425a83cb01d20ba410e8ba70636027422a412380022584055c0ab02da0004101820503660b4410e8465012611141108615038e07d40914221958e05340ac845f08c229dc0ec822114760ae417b446582da000410181b3043a07ae0e48540824721e409187b2838f090c12087cb02461dca0d9c1c700021234101820502da07ac5a28a9904560904003866903e206cc30a4451819a03243d54415830205f45a28168815710540b6845105a212d41e580ab01d207fa22ac1f5104511460008961082b05b420a82d108a208fe049823f03fd11460b684150392000410185410439101e1208243080e213c14b8588882b071c20a81eb82da00045a2848d1532001c334820303e20c6c0df81eb0f8e048c30a41c78002123454c8009168a08140e4845108aa119411584af08da129c13f81b30f0e0bd449680c9038d11960e48001168a12340b681bf03d61f1c09184af0002123454c800908da129c13f82f5100e09b40e344558002080c4df44518002080c18d8001091a05b459b81f0882b027404f82610c4908fe136823e880f090c12087d8843b08741218241102907c60f8822904821f8a0b6c0010a460004101816d06de146c23083c18976159c1d2c65d05be18521b7c001007a230211dc12311150876404824513850806115881c83ff2c940fac245103107c6404822b125d06ce3c3812310b905b65888000805306142398906800308ec0fa83c1074a00a438681ff079a00a40fa8001041a101c0134045830205f40b6402989660f041d281f103ea0f0400083a516d2101c2328779118a2324468802908fe080402288c711f62b7c22a8663043a11441c784af014e1054467848b00762c5446a885511960fdc1b780e30a0606ca232c00103ea179c203c77d080e1dec1b088da880f0d6c1ae878087d705740a8818483eb07d411d40ab84d602aa0fac4b303e90f56187830d0db108fe187862a83eb07d41b5423b8002119446641f587820e940f8cb69099d02ae186830f0d7d000611f823b00022822013c26b09b1000625984710782101c1d284a70002097c0c0818305ee12bc5758463006a08342d4880d04fd000623883c10112101c253823b08d212bc23c848b015607c453981f50f6227c44ff8a13004e12c42288415071e283458a8a0307d612dc19284db0aba00041ea44b193fe27c41be89fa83eb129c25781f114e6122c0fa89eb0f5227d4067836b0ce619c433a84e3126507d625384af080e11a40f88a73011202ac2458aeb00762b6443b8a0b054a128a0f9c9c5054a21ba0f8c03515d502ae0ed81f103ea07cc4e08035009a2cbc53d80aa8897112c50043a589ca090c1d284b111cd13e60ec890702662bca234c45f08d2267a276caaf0cd1098e0218495040200a423f8262874b139411484b1074a2bbc45044e5896223321d2c4b109d9098e1d2849d04c61aba258c3c108e22bbc11f823b141111c611d847089530acc58b429d853a235223ac26d04c21962238c2271271119e04380a688cb090c47343c191ae243a1dfc0eb003d0a462328290877b0a6414e88b4859b0ef416683c10e310b3616683bf0e410ef61de865288cb0a944ae43c187821c6a22cca8f012e119445682311241112e152887488470a94505428d915e219c146895a882f14d42da84fa874f0a7c150886a827721b4152828d137504de09d8137003d0e063fb897f070225f20d0c56d03410dc65b882f4866f2c0c1b8834a86630bb429a427187520cca07bc0f709822cb2133c595006614bc3c941178586045c1f1421987ee0864284836e84670d8c208421782922aaa10ac057069107ae3ee82050ed507860b180a8838b28dc38541c384a609c20e0c00515b906be01b8b56820f00dc08341a9802e0f8a0d2c19709be11720cfc1150661066e0028b28828f1cd42178738827f10bc1d1412b82560ee42a4857f089503960038578802710e404d8146800706a40d3847108ce06941fe80030336067c13385e1002617bc0e088ed111e08cc25788fc802706ac0d38b7f000617840cd83fd033e099c0ed84750356006c00981a5034e06a400580710b9201843c887750f0a1e0c0d78459042a085c0e180e5027e0f8c3cd419b8846000c2df819b07fa02d40d281a7041a2cf402d82c50a0a000c1e385f4833f000c2df419b8bae000e00181c505e606ac00d8013034a06a40058071074e067c0cd85b90b8e177419b82d905d2229a0cdc19b03d60ba40f043a7800617541fe41e187fa06ac0d281a703c20e9c129889112120a3c48040738742261a001cab5082e000c17982fd035606940d38073079612d410684ab00b62e7c2e6811109521eec2e744a985e60bf43dd831f0ba1105e1628b3c874f06ac0d281a91256) (ReplayFast.packedGroup 6 0x2abc0f38ba48043010c0138021150e082401c81bd038e01a432e402180aa010c013807b09da008203dc043007212340de8209004e197459b894d025a01ea0ffc37d106901a6513824500d1079e10d857a825b138c4a4822b1085015602a812d0969015602a812d876a009c32e81ff0259015602180270002099432e806f0c2a079c569820b074a015410280930c310156189831915de029c0ad805506e1081616f832e83cf009c32e804304ca1854036806f00060004293831906260b8c09782050042016c17e84a70d86145c08881e6840b2bbc0ad80a704420bea021c027008604b432e84b5076a07fe30a83d90001010e013804304c907f60a7808704de0014053407580ae0d32021c02700ea123454c80070cd2010c0eb8475096604b43c483c304561dba03ac02703ae11d4021807483af12cc1b5404396220834108802715de000418c831302b6053c02181d708ea017425482fa83af2c44106821103ae0f2c59084f9170609ba0ebcaef06e212a41b3412d84da196a05dcac708c62ab2034c84309c6211a02ac055010d010e00280a314ed009e034822d04ba02ec0138043099e06dc0964069808608b401381bb00d20ba422a832e80d308b412e80bb099e009e0348043004e08b4331806904b623ec02e4069808608b411d81fd00d212d421784ad076a09740eb8001040a0ce41748319043a02fc113812d0a5600fc0ff42278002148c0b3894f044e23aa0fec043047608a417484b312c208b4331804308b207f4537423b84d61262114c36b0086279403483b505d207f41148498840b09ac102421d862609ec1b841d780860b2c173822d04b6097402881d708be08740dc832e80d309ac034421d80860b9c29181fd043a126207ec1bf01f908b6135800106260bb402180690086126410e80db04da18c431e81a505e108a61368ba71719087613686310c220bc41578632840b01a400082fd093209b40ca84f30c69073605b83ee80d309b4321404380860c4c00040438086097405d820500d208745444069840a010c12d81c904ba060417d8329037e15041718211039a08f403441cd8086096c0e6825d0306103c12c8368840b010c12d81c9039a081439d821d04ba01441148ba50a820cba114c043040a087412e80bb00de029c0104205840a0844021825b03920b8a102c04304b6072412e8181091a0bec54c8009169209fa0f8c17307dd010e0f8825107fa00040218039040a0824006825f03060c4c15d8039153208242d0413b90da04ec53488e88087000418982ed03e2010c12f82290415010e11681f1039a07240e5873b174a1504021422d83e201bc1168aeb150d08b6116820b0392129c2d084ae845b07c4000831305da081c12f82298306145a0f8c23b06aa0004116831305da07c41078ab1037e07d4034c54100d208a211ec02d0a3508a600082fd04da19c430e82290ce60abc332423b80020c4c176835503e2083c0e48541045a12d41e580e903ea1e9a116c46506a908a62c4865f01fa185a0f8c20303e20b8a112c36906d60f2c199412b885e04aa10ec20504b507fe0e381ff048a08b43f541ff944e188411d87c280d301a412284ea83eb00f457541f1954e0b0a0e3c811048a278a055c3f707ea28b203dc9310456204203bc139084101d6055823d0efe23941af88d8808722fc11e881080430bac3eb822b11410006000804304c900060e380010086008417981f100ee1c3403a825f004e0174029845f097208a203bc1f1038e0004021802100ee0dbc03d83c1004d01d601c800d002201d20f8c043000206dc0f880430042009a0f8c1c70002010c2918224838f00044b0804383e2010c0e382d1012600040fa803904122a6410e848f080e07fa0fac1f5038e010c1128229878201ea112c243048220bc3b9835f109907d60f88043038e0b44049823f03fd071e0f880430002123454c80070cd2071c02181f10002123454c80070cd208a412087ea83e3010c0f881f5156608720fac1f1096a000401082030e1a0f320f8c0430002123454c8039044a083c0e4846903ea07c211fc0210bcd089600082018406123459b825a8087000428d8b11169a11841b784bb0086159c100831b0cba138c50a822d127d0806114824312a62542021c0010a3611841b784bb1622080c104826106360894100804304c608fa130c22904862a541304043847e089415c835f00850f0615c824510420d7c40b42b994220d7c4f941f584da0b220d9c09f013a189a055c8430ee220a2034c7691025008600080210a4606e40db848d03e9010e116893a804300841e080690156000410780391532123c246821d080e0ae2010c3c1004201a4055800105e6083c0d9803905a2087454c8461008615021e0c0690002146c5888461082a0f0222ac26d174d10560558001007a13a215cc65d02db2bb44df4069804202ac1a78001041205b40fa848d1532001c0d9866900d106ce20a825e82db0004104803d16222bac22a406988f206cc0b68069045624ec131893683eb02ac1a782b900f607d403482451422098c4f9445581560d3c1308201047e0894131831b927608b450842618452090c47889510f1e098c4a2423f8f6608b43c34225926e08b44f940218156000417980210072082454c8461091a02a4168821d0a8208fc021c25f001a060c04682bb0449)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc07582c2817b02f4060405180a20eca0ffc1ff155a08b2207c7d30346205a1a2c345093508b611689b4880f05640a6818487fb2dfc1f4859887eb001c587427d87ea281211fca7d04f907ee0fd88cf034627ba11bc525047e0fc411b423f847e28ca1faca0b07e227b217acb41124e0bd209ac13508390fa64938b410a6908b611689b885130fa4144828b09e90a264dd828911d10fa650589b7051e233211bc3e9145507fe0ff823711c60a8c42b43058e4a0c1438a415182ba054453b83e687df162416f86a887db055423343e782ba054413743df89fe1ee41d0876c87bb194c04d86c6842b0eb410a408d80ae0614046801e819b114406680cf0ed50f660008b9481971fd44b880cb0f290f561e183c50ca50f4e35d82d70d5506ce0d9852085bb0f143fd418983120b742c443d190020d7c3b343ab8002192a0e1c0c903850e2e1078040870716c4329436187060b541b043838b120b7c356436185ae1af21aec03d0b4d06e6201840d037103161d580c486b70fb44d343478a3e10fa04fc09f013a18a2188c383132906f60de895e84a323ec128420580020812160c67706220e2c4bd425195460d1c16041e58f7a07943e0835b0f6907961b0835d145d074e1c28a4883730794202407780ee20da032c001176101060e98251037206b43bb81d304a206e43d18065069e1ba436f86e70c5a278402084810a5a2a7c24e84dd07a20ed44e58b3b03450f461e389d8846b0a844de41d58002258a0dcc02d037222fa032c1d304a201920e9c21b0469047627381d303aa047420841f383e622ea1c5c29b115103be0778280843b000410e43118cee257a17fc41701262d02032c0650f4508ee39e82ff0e8d08de150888483ff112c464417f83fe08ec0bf838a844f08dc11342ef856a0bbc0c241b187aa1ca418886c482ff0e74418417b82fe05ea0afc1950361054e0af815303090cbe0ad814f0309028e1cb80a28597117c2ce40f385962142077c0ef01e500c6431896d12f600c44ab4039865e00e2073c0e702190f062d88744877b219c4d482a5115d0e5e1cb88a710c20a944b54073877a1fdc0398982877b0ef41cd839d10050ef64d5839f0ffd0b6e16d83d0877326cc20243a58ffa0e4c4c04387948e0e1c41f438b904e0e2c50d4397877a214414d886a85970a8c45a422d85160a8445b421b845a0b2c10d41c7838e22a21c0c0ed020d0dfe0758a1e8523055c57840b9852202e21bec4310da90bae545892485b70b6c565880285b70e1416d42e58dda077a16dc38d0fed091e049879e847f0f9c52f41dd935226041f889a2836f00c445240e5800222bc3fe824712e501c61f2823e807301c407280790796048c01c40e5896601c201cc1b700720b6c03883b500b603940ee80690dc10396172803985b601e403883cb06c60ed4072805b15c60dfc1be803905d50df61be806904a10dfe03c807106c62b8c1e583b501ca016c16281b706fb0df45d989810ffa2cd41cf89a686fb000444a86830dce2be437242db8dd601e403883cb01ca0b6c59a879f04a20ba4567436f8d1e1c2457c870a85b71bac174836f0002094416d436f80d209444b2417b82f605a204cc30d01310d9e000855a84c300042be41ff876a07fa10cc30704c100c6018821886af10ec1ee400d9612003218bc0011239093e000824e837701bc03681718006007a0a2c4a502e1050e16f814281ff0c340a2407181ca133c17484b50376039403c800306ca03fc0278071006e0d5c5908b5d094a293c3e484af0f2e00b43e6831686af186403d800104a10d0e4e589d506fa2762169c2d3086a1b6a19ecaf505a61b5a14fc29f054221ca197c035165201c2128c25112810cb65168a3307ea21fa195c403080a10ec1f1431f934e26041cf87fc86370e6c4cc423b83fe291441d8387144907fe11d81fe862f1bc416f868885e322f40d189c885d72e6c24242e785ae0b5435d42dd85aa1ad2079c0f303090b6e40883d313950b4e21b84390ec50926195884114a60e4c51641198232103a0ffc2490abe07fa168cb3f16d90b2e16f8b8e8577082c569820e84b3098412c427b84f61c3a148c0f905210ae634c869d088e19f2132c30b063d098e34c826304c9096612c870a855f1c2c2c48b770d1d09ae1888b7c84cb099413585aa84f70c44360426d8b621cb2135c3b90d2d0996217869c84c71a74182869284c30c2c18486ca84b31c3c22386c084a30b7416d869a826f04bc09b424d96fa1c6a125c42b13ad0926512855f1055091648f835f0f0901de1a1807683f7233c3d781fb1419090e183830f0d9d090649e834c847f0f7c0ef423d84fe2dca11dc39706fe0e3c41242358002259200cc5690032285c1ab8a2e845b0b4c16e8588845710fc2fd843c8453201445a8231125101ee03d87fb12fe0e1c4c741ef80021fdc4558231123d05de24a817703dd089e35884ef046a091c4514137826e0c5a110c343003d08764af88a7049225a210dc68505ae1a2a102c7f312d209344af41e7867a00044698586838f218c152897a837b0004453822f123504b6000856f025a091c11a8898825b000421340a397621622033c00100ce22a43fa824b12f101ee1c0839306fa1fe2034c00106590156018885080870e0c526402194b62ae2000c04300aa01e4000804300420154013c0350146) (ReplayFast.packedGroup 6 0xe741cd8844805700ac53f4051962e01440ec410783661ff204ac00106a20254182410593121e841af89b081ef1a9c3a28429169e1d02072c797115e219c4d482a508f1037e1c48a1c81bb022456b404784a6011c09e40cd8406148a046c4cd157a1c3a03ac21900e9010e1cd804280eb090c13d4057887e033200ac015105a21341cd8848802b005451c839d14d900561d0839f1469003603882e9096a037c00a837f001a0b8c15a8319029605940ab818507fe015c0dd8233011e105a02bc00d00e2037c00a837f0632055c17182b502960614001810906d2015c00f808f0039005603884b501be00341e5801508960ffc038800305c6029403a8319020a052c0ab808d06c62b8c1f1846d06ea1112046c369022e10340468b7280eb0ba406f800d079600541ff83d700ea1bbc0748b7280eb0ffc1c08437086500561fd816503e203a400a400d801a019e03884b4801b019c03a83ff06520ad407b82e908960374106806f0466003409d40dd80e201d41ff80670a6a0f2c21b821714fa07d400e406785c60ba403a83cb01be01c4001810700ce01f401d8149014e0bdc575808b06061c0c06e406780e20ba400180df079601d4171810703b60ffc1e783b507ca0d3c03380e507ae2b8c20680db0466053453d83510e0607ec207897301920f7a0a6ca7506ee1112083c3ff041210dc101803f16fe0b0c08b816f148611ca072c289033901d606f80e506fe0ba417182b507f6166454081e1079601c403a8107087607dc203407586d208345638b4708be05340ac807481cb0ba40ed80df03c20fec1e583b507ca01c4162834f00060b8c0ee815301ca0824563820306d2117c19e41dd887e29d400e8a8b0b260de40da81e708c20c54563828882a7122442540df80e2037c25a413b89f60bfc29a40df880610141f281dd087e037c0cd83cb05c60ba409d811f04660f9c0ae803d0765037e20281dd087e01c420183cb07ca0b8c174813b023e037c06d81c91096096c198822c81bf10fc21283b501be054c0fbc4bd0039037e162801d01d2085c0f380de8277076c1e583b5058a0d3c27d811700b6082409d836e83bb01c420283b9087602a400e419d950e0aba098c22501d504ae1c78986822f0da427d8225022e245206fc35102560c7c04ac0df012904ae39083050b55037e13487010dfa04ac37a409584d21bea038c07105d2075c104806f040e076c1a78003012a04c41fa80df033a122c26b828c81bf1e5c06f419d915e26042158ac5033906be20988ab0902261206fc34f01bd057e24188b08233005c1ed811881bf22bc4c0826708550256098809502620ba40eb84b3040e01c4000820900de000c17183f50b32047c5bf853504f2003423a84710122092c265815f01be0d1a0afc88314520574317838682630ba40eb84b300e201bc1b2857705c6047c5b7874d0a322d0c09883ed04e904c62028403081a0f5c0ae8b4304e902460008b9680e3075c098809109660ba4104806f040e016c1a78071012b122c5ae84d080e30cd40ed84ab058a000c17180c100e2000424c815e80e3025409d819500e209920afc99708f207743cb81e1074904de1478478826312cc1b2409188ca0ba40eb806d09660d94037820705c602441898319000604dc5908b5d069a111c18682fb06720ad419580bd0521024617481d709660d941048207012102562c4868f02be1c22048c3e500de01b40ed834f00062c845ae834d088e1214186828903ee0dfc0d38aad048206bc05e813101220252186c30d012609d20aec0a902ba119a24cc8af13520a3c1528ad510cd0dbe23c800106dd0396072828908ea109a242c47508f111fe0e4870c836f02e40db437b8b6a20da186c0a90b522bac082832a84870c341214241800602a40cd8241003d06a60d4837a88b316a422c42658e521c9c132870686a31924322864d0ca20d44329428f9352256c14788ae88f3260425188ae8497092c21a872e88eb0004379447180021a321f6c0a900760fb20dbc1b71156219428a8958836f128c0db88b488cb122c5ae84d2868f1a641e38612862b2df438541b7894606dc42841f1868e0c52056c1f10159116601d810c88670894106442b934a23e424a8b60867b166448a42d3867a2bd416941e9971207a42c44423884616221fac3f5161a04621dfc3bf0e9210d43a743bf885610bc3a542a3845a116210bc0e914f906ae1838716834f06ac1df4029834e00a20bcc179042d096638786c108661c2a081c2590546090a00fc1050206007a151c30d04b10a7e04d864e853b16c434c429b89461f3a14cc9c701250a56174804085170a2c452429388ca16220f9c1f305260a5414e8854852b0a5c14a885a83e707cc14f88c30546214a11ac361078e2e9a0f4c23503d20a5c14d88c8846b07a411a88bc85270a64149829b10f511ae212817e88d3257c4b5828b12a9119616f869e88470b7c33f41f7884607dc5cc885888b304c404a442390ee108c466400980122a5a22ac985034622c2089c4e102262ce2228c04f17490f461e887f6882b105458b40cd87fe112c1f140cb819a032a225cba30809111e262825e886f10141ff80ed0a75045e23584fb022d109e4c081a3115d107653b82b71721105633188fb04b50ece0e4820c845b06040be816881d7083417440bf817e0972060c3f5021a)) (q (ReplayFast.packedGroup 6 0x434a8013000e1a9438e80010e361c7c443859a8017002c000872d058a16245be830b0e61002e05d800105c60724425825b0306002c397870b0d3219ec2a98547058609cc5a582a9004a03ec00d40258002002c385869901760b8c397867b0aa215c42ab85130aa6168c1858653109602bc0e4825b032a0b1406981e71505002e00082c5025209ac00d80bb05c6072412d884b03060b0c5a5800b004a01143238425061616aa012c0bb05c6072412d8001058a212c0c1812905862d2c0be8181015e002c0128097008a07d4212818f041900960b4816b05fa0c4c176842501b61644012400b8176212c0e48b090912002c01b803f041904a605d82e3109602bc0e4825b032a0b14000869d0cae2dec58182fd00ea1614288812901a7025c069805b03ea0832094c0010cae1a740be8181161205a407c8489025213540468b92819f1504030408d811a2de2030c0cf0966278c4e58acf00c21e8c01a85a7157d05ee10580ba819f272c4ec80610f460d0c1c981d3102101860bd89d5019e278c02d806113960e7c1ae881082f7033c5d589e2819f033c4b24159927a05e2067c05b09661e644ec80cf06d60eaa0abc04106d105460ea82f082970564343413d8296055c0c2413392de25b41c28978826314dc37f40ef85de03ba08ec3c507b104060f981010b1104660008442817700e414a401380021c7c00d86950e0a004c32540a385420a2a02fc72305be1a5a003c0070146017a052cab90365017e16282d106260644000897b12ee2d7c27188770b12017c05d82c081471504003821b058a028c558813d05a200045d380b5076a0b145d8809d0b120004183856a814704cc2a0800704360b1425a811b15620b4400080cd05f20ce4051848d0a8a0472051cba705a2027425a8001058a084408c80a3014a2eca08ccba70006046426182dd0311047603d8b7504710336577809300f5001e10d82c50a8229ac0668b4d097e2adc2478a99057e2ac4003817b04462dca066c2c50a82086c105821111c206fc09e8465174e02d402d82d1000212d41da819501b2143c288849f0aaa0954109831706410246554898681172bcc02581bc808302a402083cb06c60ed404580710262066c16282e906aa0b8c0b9820d023e0544048813314f6056c1374091843e0c4c0c8830303f6098c0488b7b128d022e020819b079607d401e8b4d019a2a64053800d08be02141a682e3023e0cbc1fe404181160f2c1b1838b066601040038085011202a412e819d162e103455c815d065e018425f840507d101061b180a7160a0102045c3cb06c600ec045838b014e0ccc0b7808501120974108811c811701c403e816303be022c02141df8076029a02ac73500aa19c20dec049065d06a614c82da82e72a0407541658d020b5c33f4055816a035a017c02f00aa22aa017c033005e21920a7c05d06d20f62095c14f133a04ac4d5414f829e25fc1ca8982829f0e4418d408f811e031653b820c811f0d545c18185011e03120a6c0b905660e5a09dc00103790326000822881570cb405580c9111104661b5811903a6092208cc4a5095e04ec0a6843d0836059425284c703be01c408c414d888204ee25284c716ba0d9418c84a5087608ac5a1833f035103fe24988f6813319c4369871b013205cc07f4043808604ea06fc14f029902861b184508047000401180a08087010c06f8a30827704ec51640d78326035a08cc119005907ee4ba896d073625e2064c3f30191067658b8599066503261f8888c813f027c14f801a80bf017c0ce40a1819202820fcc2eb0b2507de1d483cc81570cb405583f314c9054e5258385145d03060a98ac08017002c06041f188fe0b8a0f3c42509ed063e02d818e83c3107c33741dd87ca0b920e9c0350b4d071e0e38439085e1b4a0e3c37d0eb905160f280191586071c55781c1028a09d20e3c2cb07f22e7458941c1974a1d84024804b07d506ce19982bc833f0e6c188416f83ea09dc0aa8149158e148c588816f041215ec01680030b52130c0d9416f956e09dc0b1816102aa2b1c22f852300760fb405381c1040605bc22482c708b20ffc0cf800d03f10706563802d0076029c0458b1103670b44000835a833f01741b4823b07b225ca0cec95712f60a1c4af405f88d20a0c14b89ba809b2e94026805e832306ac0c8870f06021cfa0c8c30f0e0505e636e83bb078e1c82012c5890e160094384416f810e022415a823e82db0edc4cb4159823e10520a9c1c1009200140bc81550af505360ad8215065d03ce0e383a701e5050e1b483a906d504f614982d705aa1a8a09dc1d314c504661e982e705be162208ac1190441031e43481b680bf082c01c402585a2017c32380250d1d017e1e38646804b04ec08a8af9018e050c02f802482770c9c1a54125863201d44b94103887210c4397410180ea05b2071c19b17490026004827e8103027433040618422010200dc67d00361b2202fc11500c2064422985830aea102c2d1851d0812137c09d8af916a2067c57d844f0102017c23e8acd01c60402030c06105c2159200dc01b05be1b1c0818b7a804b2a842c18b7d0322045426f84090ac62d4457c819f024a009209dc11511e9045e0c6806305be167c282401b8d8e0f1c311400b8016006c0864109821229c2023c497008d04260848b8b146101e603c80408213) (ReplayFast.packedGroup 6 0x1361da8018800f01340168006809b0134003c009000e0422028c009043a00b4102400780ae001c03a805080af00240e080190f4e163c0fb89d10025014602d8007001e0d840568ba6809f0f3400cc0090969004633986610ce219d4335830b032e10b42c04009803200441da800906c9006600883b50012001400c801300a602a41a98106807f06bc22a849d0b2a165c2978533064a2d4c4554011896600241b28010806f014c05440338002020a014c0b5016e1cca008c00900a2265a004c063002200145908009066600cc1a6400980122d74590801100b2000c00283cb068200fc027848d091605ec080803700720664085805700520ec43a180bc8053000c09c83af06e604844258028809f002401f83cb00b202a425784a50762060c05d805b000a01840348ba108ca08d40f4403f80120f2c1b54033809e0e2a008c009067e001402c8b5d00222c7403180a908820b4c019810116ba019c0d881b5007e08dc07482f480cf09f404f881e807f06c40da837b046d00ce00482d3088202a45ae80590006123425784a500ce02ac11b803f0065019e04f81b1103d018e00280528023002419f800500b200445a28465096607a403186788023002419f8011168601c41b18077087e019a03bc00900e20d8c19f800500b201dc246848b03e607a4031858880ef01c401c8009166e01c41b183e5069e016400281db00de01dc01684cf000e04ec0ac815080ef00240018059067e00445a182a3022901c60eb800880230f5c23284028013001403c801109660022008c68700e10026002800904a211fc0088059000602fc2cc8ab90042130403b846f094a0ec40c082f9050101de002811b08fe0044246848b101e2b040808a7d0fc9002602c807111f62c5c20a80c309660ec4253800516ba12bc0fc8009101d01c600282ba80d30184235806585920b3c130854280b3001402c4063800a01940bc40598632014e003806080970d3c0fb805c809303f43a9403d82a61d6201dc15314cd00ce07680770dd900c616b86b8801f108c0b282d901a50016024800500a612cc06640058966012c002803116ba14640298071132e00f400783b6800b03045ae8b210a3201c40028053009202ec01d8033007a003c1a480190d4a1fba01ec0c1003e02e2019c1af03b600f4352871f131226c445a803314fe068c2968435153e26b419d8acd11fe26340ec82b7069205341d68406807b0ef4560820d00ba04140ec82b7069212a405183ad027900ee0388053007500160cd800480770b1404340318b1203045ae85190096014c03880bb03b600c400f800503de0324560806303c600ea018c07100962d7405d8031007a16a40cd8b2d174a083201ec04b00d100ee040829a80630304590804b00a601c405d803100d200ec071820d00ba1e340a580de80770b1c01e40318b1203045ae8519009602ec02981af00e205040ed80c7036e02040f1803b125222d45ba822f0061014e0388049004b00041ec84750232009427e404b896601c401680051642003c0b6834900a1012605d820116420124038804b04be014c259816d00a30064009404b8176081c1aa404983e202ea007c0bb03e211940078005158202ec1048011009201a40468a5713520f5408e83aa8093119405d81db080a051400980e4801f003c24684af094a0794025400f802202ec002820d08ca2c845ae81d90566003a008c4a7012628ec1d8400f96e60dc409681910196192c32383d503fd0016008800f000a02ec568820d00b2012459a84b30032012e009807a809302ec008800515a208340e581cf164212cc0284011809e02ec025800f0022081c024846516ba097c3348209000a076c5718085096601a400c8013084d012e05d804f00960044104800503b62d7413f8519096600642088013010a04da060c0c100ea0ed416281250016057a060c07101520c6403a861f00ea0c6416280010026006400d8a7315860ae443b80fb04b2071205fc1d1068902e607980b9072e16a4054815b16ba09fc15a8467006a05ca039c09108b601ca04cc1c707460262053c15706d502461ac819f0121018e08983d100c608c4122408f8eba0b7c2c680db066d021e323870b07921c12042c3e5021a0772033c0a902fd00ee3e2880507ee1fda00fc1550292021453b816105e6021c01d801f161a039c0d382e9040e05bc033816301f20b14171835509aa023c2cc841d051204d41e583ad077e1efc07b408785d202140aa820702de021c5c182e2810b021401d80c10b4e058c021408582de03aa033c2e902de11640b082f302920554033808500ce0b8c0b781551706021a033c16102aa058c22c875105e605240334085818a007a033c47700ce2aba01ec19112e500b605480bf007a169c54c8b1108c616a457580a7010a04a40ad8b73047a03bc003802c82532a1409440bf807a02a457585a9017e000446f83b508ea0b44099815f96fa043a099c2fd14fa06aa094c1910265028e0518a78818f121c063411f82b607f2089c00102bd043e0008946808f000402340c180e2030206dc3c7085e0f0c33a40d385aa1a02031c8ab0eea0d7c4584045962e053a012c02509920b64022830b0b35011601282d909920d3c0008653031a018c089810f0e221cac08f894701760004583847f059a002a012c0010caa1cb45c387a48027))) (q (q (ReplayFast.packedGroup 5 0x2b2201bc019006e0084008804b02a500de0108009145e199c1cd81c114c1005600a801100ba083c010815300b214040f240218012299a00ac0370026002401e80e9002a0e644e6805d0041018e004836680430e2c004836900420d9c167405d8012014c33385a5007501661b4805d002100ce0a989af148225445288033122d00ae0108009014e0422010c3a904e2166405280210c5e00ac1f080530371013e5758a84803f007c03e403980120072013c18b030e194a009c3cb00310016000824705b5000e174800301520064002802d009e0b8c0138b8307660cbc1d6814e800b001401682e900320f2c05482e306aa2e0c08f4005800a02a40b381d30085000e009834f0152007c05385270072076c00184d501c9000e00180138026009c0f640038152007c0b384050802056c002809102560164001814314d601ca02cc357097a03d2001c08b0006130a02bc003025d015616a83ee80a32c04210404993f2001a015c4c112cd00960058024805309b41c181170539004e05d801180320ed40c480130b620624009867103260c8c2a885710aa6168c3ad875d002210943a2830b09ed00463ae80290312004c33881930646154c2a3875b002206b43a2830b09920aac15380f904e60384015809716ce01241618203057d01263ae80510eb500ae0c480130ce2064c19185570a261d6c302860303b6015406a856b0ae602bc05880b304be212c024806a80531b4c0e38189002619c40c983230aae1d141848456802306240048013096a0ed404c8059001212d41da81890026004409f875a8023002401484b5076a0624009801103260c8c2a9854b005602bc0ba825f109606fc158813f0ea5014600985b10782117427087528057002401481890026064c19185570a2612d41da80d900b60d52014c04d0051004633886610992069400884f103c219b2014c02905fa00ac339867116f61872015c02905fa00ac39b873516f61a82015c189005200ac17e80690aae144c04e8aba80570bf41264029910e00240318303031201a42a8853f00c6281c015809704260144127847b00ae084c0c480690a9e127c2ab8513140e025c0ed8013032600a405a80d100ce0952014c0970312004c03880af0052037439a83b5028e0e8a038c1890026013406b405183120144031406980260c72031c02b012e192c37b804d151900ae443800900d2089c32581930312004c191854f093e1bdc05a81db140e23342408063005614b454f849d0676124412b4069910e024c009806300d20e344b740698012004c4bc4067855a05da031c0130fe90166009875f011e1ada02ac01300a9015e32584ad0ce9) (ReplayFast.packedGroup 4 0x41aa8007800e014c0048001040e1c34091825a800f008c0038019076a016c00080090036081c00581a904b5006e000801b02062ac40328060803b00045588028800b125407f4001804a00140188475021e007400c83b500720db4162800116fa2a84185857f0a52009a00ec005041e00640048059008a00c447d802b003900c602c801900120ea400e402985c6033a002c009000a0c7a003c009150d00160028019076a004c00480010232043c0ca801d16060db42bf858b0a521564013800700a6018400d81310342017a003c2c5161611d2002c0070042001c1628049002200641da8009000a00a2011c05b00920824009800f80a601845d3802306c2073400740278e022b24392402580120c7a011c05500620fba010c019076a009200ac021002a00dc0ed8009014e081c03781d300322bac02080328043210c01b801300120084074803a8043009c01b801503b600841cf8019007a0d8c3db89430046106402388da804701fc01b83630f6e0504298850d0046261201ec021073e00f450c4047840626140e18910807b00841cf8037002a076c4a18369094201fc1038911008e2612013c04d004e002401d4027806e004c074802704ba060418c82f9036a281a013c037002603a4031836d1086006c013809b07ba19143268431089a)) (q (ReplayFast.packedGroup 3 0x401a85a70012010a002c001000a007c000800500a601f2002c00700160f9400680050002006405083530021001600e8001003200540ed8009069e01040dd802f0112003c1038003000a0c0c01f400d802e001c2678000801700640008007006a0ed40048025002601b4007800d0152000c02b85a700a2002c02780950509003e00380250026016c0074025800e008e0718000803b00b4000401b81520002003c0070046029c00040078002029c0108001005a0842000c001003a001c00c83b50015001e00d80010012001c0098bb301d2096c101858f0002001c0098bb301d207ac12d4007800e008e0f680108037) (ReplayFast.packedGroup 2 0x2ec00d8053000200b40028011000600840f640058002029c001c00100060b140028019076a002402d8035040e008c009806d0b4e06540038b31001604440c180f104be05c4044804f0606098c093835b0a3a043c2c184528017000401a815d000f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15509 : (runProg 6 (evenMask 217) (s15509,get4 s15509 0) p15509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h32 h38 h44 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h120 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s15509 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6956 u88 88) u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z7717,Z989,Z989⟩,(R (R Z2184 u98 98) u108 108),Z4572⟩,⟨⟨(R u1 Z212 1),(R (R Z7153 u44 44) u108 108),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1286 u90 90),(R u49 Z2545 49),(R (R Z4919 u76 76) u124 124)⟩,⟨⟨Z484,Z7320,Z484,Z484⟩,(R u32 Z1502 32),Z3321,(R (R Z5326 u86 86) u126 126)⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z7526 u44 44) u88 88) u98 98) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u38 Z1928 38),Z3759,(R Z6761 u116 116)⟩⟩,⟨⟨⟨Z35,(R Z6989 u116 116),Z35,Z35⟩,⟨(R Z1071 u86 86),(R Z7746 u98 98),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R (R Z2345 u111 111) u125 125),(R (R (R Z4749 u72 72) u76 76) u124 124)⟩,⟨⟨Z268,(R (R Z7197 u44 44) u108 108),Z268,Z268⟩,Z1306,(R u49 Z2707 49),(R Z4956 u76 76)⟩,⟨⟨(R Z562 u76 76),(R Z7404 u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3445,(R (R Z5393 u86 86) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u38 Z1944 38),Z3858,(R Z6805 u88 88)⟩⟩,⟨⟨⟨Z88,(R (R Z7027 u44 44) u108 108),Z88,Z88⟩,⟨Z1090,(R Z7794 u116 116),Z1090,Z1090⟩,(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R Z4782 u72 72) u124 124)⟩,⟨⟨(R u79 Z344 79),(R Z7235 u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1392 u95 95) u123 123),(R u113 Z2958 113),(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z671,(R Z7446 u98 98),Z671,Z671⟩,Z1798,Z3536,(R Z5545 u90 90)⟩,⟨⟨Z922,(R Z7640 u116 116),Z922,Z922⟩,Z2039,(R Z4012 u72 72),(R (R (R Z6875 u44 44) u108 108) u116 116)⟩⟩,⟨⟨⟨Z158,(R Z7083 u88 88),Z158,Z158⟩,⟨(R u32 Z1184 32),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u113 Z2526 113),(R (R Z4816 u72 72) u90 90)⟩,⟨⟨(R u1 Z414 1),(R Z7275 u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1414,(R u63 Z3025 63),(R Z5195 u86 86)⟩,⟨⟨Z714,(R (R Z7502 u88 88) u98 98),Z714,Z714⟩,Z1837,Z3637,(R (R Z5833 u112 112) u124 124)⟩,⟨⟨Z973,(R (R (R Z7679 u44 44) u108 108) u116 116),Z973,Z973⟩,Z2134,(R (R Z4258 u86 86) u90 90),(R Z6932 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6971,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1010,(R (R Z7725 u44 44) u108 108),Z1010,Z1010⟩,(R Z2212 u44 44),(R Z4634 u112 112)⟩,⟨⟨(R u65 Z226 65),(R (R Z7163 u44 44) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1293,(R u49 Z2551 49),(R Z4930 u76 76)⟩,⟨⟨(R Z507 u76 76),Z7342,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u32 Z1512 32),Z3352,(R (R Z5334 u86 86) u90 90)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z7530 u88 88) u98 98),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,(R u38 Z1932 38),Z3763,(R Z6783 u98 98)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6996 u44 44) u98 98) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R Z7753 u98 98),Z1078,Z1078⟩,Z2351,(R Z4761 u72 72)⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z7204 u88 88),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,Z1311,(R u113 Z2745 113),(R (R Z4971 u76 76) u90 90)⟩,⟨⟨(R Z591 u44 44),(R Z7410 u88 88),(R Z591 u44 44),(R Z591 u44 44)⟩,(R u49 (R u1 Z1678 1) 49),Z3465,(R (R Z5402 u86 86) u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2004,Z3864,(R Z6829 u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7031 u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1094,(R (R Z7808 u44 44) u108 108),Z1094,Z1094⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4787 u72 72) u86 86)⟩,⟨⟨Z365,Z7241,Z365,Z365⟩,Z1397,Z2978,(R (R Z5086 u86 86) u124 124)⟩,⟨⟨Z702,(R (R (R Z7480 u44 44) u108 108) u116 116),Z702,Z702⟩,Z1814,Z3572,(R (R Z5568 u90 90) u112 112)⟩,⟨⟨Z948,(R Z7645 u98 98),Z948,Z948⟩,Z2048,(R (R Z4066 u76 76) u90 90),(R (R Z6896 u44 44) u108 108)⟩⟩,⟨⟨⟨Z164,(R Z7091 u88 88),Z164,Z164⟩,⟨(R u32 Z1190 32),(R (R (R Z7847 u44 44) u108 108) u116 116),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u113 Z2530 113),(R Z4860 u72 72)⟩,⟨⟨(R u65 Z437 65),(R (R Z7286 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),(R u63 Z3127 63),(R (R Z5206 u86 86) u124 124)⟩,⟨⟨Z718,(R Z7510 u88 88),Z718,Z718⟩,(R (R (R Z1868 u98 98) u108 108) u116 116),Z3680,Z6719⟩,⟨⟨Z977,(R Z7689 u98 98),Z977,Z977⟩,Z2142,(R (R Z4310 u86 86) u126 126),Z6939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6977 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z7730 u116 116),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z4734 u72 72) u76 76)⟩,⟨⟨(R u65 Z238 65),Z7176,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1298,(R u49 Z2595 49),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z512,(R (R Z7359 u98 98) u116 116),Z512,Z512⟩,(R u32 Z1516 32),Z3395,(R (R Z5348 u86 86) u112 112)⟩,⟨⟨(R u15 Z765 15),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u38 Z1936 38),Z3793,(R Z6793 u88 88)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7009,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R (R (R Z7761 u44 44) u98 98) u108 108),Z1082,Z1082⟩,(R u38 Z2363 38),(R (R Z4770 u72 72) u90 90)⟩,⟨⟨(R u15 Z302 15),(R (R Z7212 u88 88) u116 116),(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1366 u31 31),(R u63 Z2826 63),(R (R Z4987 u76 76) u112 112)⟩,⟨⟨(R u79 Z646 79),(R (R Z7429 u44 44) u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u113 (R u65 Z1705 65) 113),Z3495,(R (R (R Z5417 u86 86) u124 124) u126 126)⟩,⟨⟨Z887,(R (R Z7565 u88 88) u116 116),Z887,Z887⟩,(R (R Z2027 u111 111) u119 119),Z3875,(R Z6836 u116 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7039 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R Z7815 u116 116),Z1129,Z1129⟩,(R Z2478 u64 64),(R (R Z4794 u72 72) u86 86)⟩,⟨⟨Z374,(R Z7245 u116 116),Z374,Z374⟩,Z1404,(R (R Z3012 u124 124) u126 126),(R Z5137 u126 126)⟩,⟨⟨Z706,(R Z7486 u116 116),Z706,Z706⟩,Z1819,Z3615,(R (R (R Z5586 u90 90) u124 124) u126 126)⟩,⟨⟨Z952,(R (R Z7655 u44 44) u108 108),Z952,Z952⟩,Z2084,(R (R Z4118 u76 76) u126 126),Z6905⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z7113 u44 44) u108 108),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R Z1205 u56 56),(R u113 Z2536 113),(R (R Z4864 u72 72) u112 112)⟩,⟨⟨(R u65 Z447 65),Z7305,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1490,(R Z3200 u64 64),(R Z5296 u124 124)⟩,⟨⟨(R u15 Z728 15),(R Z7515 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u38 Z1874 38),Z3697,(R (R Z6726 u44 44) u108 108)⟩,⟨⟨Z981,(R (R Z7694 u98 98) u116 116),Z981,Z981⟩,Z2153,(R Z4374 u90 90),(R Z6946 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6984,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R (R Z7738 u98 98) u116 116),Z1046,Z1046⟩,Z2319,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨Z261,(R Z7188 u88 88),Z261,Z261⟩,Z1302,(R u113 Z2636 113),(R (R (R Z4948 u76 76) u86 86) u112 112)⟩,⟨⟨(R u79 Z551 79),(R Z7398 u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),Z3420,(R Z5374 u86 86)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R Z7548 u88 88),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,(R u38 Z1940 38),Z3823,(R Z6799 u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7017 u44 44) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1086,(R (R Z7766 u98 98) u116 116),Z1086,Z1086⟩,(R u38 Z2368 38),(R Z4776 u72 72)⟩,⟨⟨(R u15 Z320 15),(R (R Z7222 u44 44) u108 108),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1381,(R u49 Z2921 49),(R (R Z5034 u76 76) u124 124)⟩,⟨⟨(R u79 Z657 79),(R (R Z7439 u44 44) u108 108),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1786,Z3505,(R Z5472 u126 126)⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z7617,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,(R u38 Z2032 38),(R Z3982 u72 72),(R Z6846 u98 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7048 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z7829,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u49 Z2521 49),(R Z4803 u72 72)⟩,⟨⟨Z378,(R (R (R Z7252 u44 44) u98 98) u108 108),Z378,Z378⟩,Z1410,(R (R Z3016 u90 90) u126 126),(R Z5177 u126 126)⟩,⟨⟨Z710,(R (R Z7491 u88 88) u98 98),Z710,Z710⟩,Z1828,Z3619,(R Z5764 u112 112)⟩,⟨⟨Z969,(R (R Z7668 u44 44) u108 108),Z969,Z969⟩,Z2112,Z4216,Z6915⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z7126,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1273,Z2541,(R (R Z4881 u72 72) u124 124)⟩,⟨⟨Z459,(R (R (R Z7315 u44 44) u88 88) u108 108),Z459,Z459⟩,(R (R Z1497 u95 95) u125 125),(R (R u63 (R Z3247 u31 31) 63) u64 64),(R Z5320 u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z7520 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z1920 u102 102),Z3733,Z6753⟩,⟨⟨Z985,Z7708,Z985,Z985⟩,Z2168,(R Z4454 u112 112),(R Z6951 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6957 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,(R Z7720 u116 116),Z998,Z998⟩,(R (R Z2186 u98 98) u108 108),(R Z4573 u112 112)⟩,⟨⟨(R u1 Z213 1),Z7154,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1289,(R u49 Z2548 49),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨Z492,Z7321,Z492,Z492⟩,(R u32 Z1503 32),Z3324,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z7527 u88 88) u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u38 Z1929 38),Z3760,(R Z6765 u88 88)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6990,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z7749 u44 44) u98 98) u108 108),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R (R Z2347 u111 111) u125 125),(R (R Z4752 u72 72) u86 86)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z7200,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,Z1307,(R u49 Z2719 49),(R (R Z4964 u76 76) u124 124)⟩,⟨⟨Z579,(R (R (R Z7406 u44 44) u88 88) u108 108),Z579,Z579⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3452,(R (R Z5395 u86 86) u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z1977,Z3860,(R (R Z6824 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7028 u44 44) u108 108) u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z7798 u44 44) u108 108),Z1091,Z1091⟩,(R u63 (R u15 Z2411 15) 63),(R (R Z4783 u72 72) u126 126)⟩,⟨⟨(R u79 Z346 79),Z7237,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1393 u95 95) u123 123),Z2965,(R Z5078 u86 86)⟩,⟨⟨Z677,(R (R Z7450 u98 98) u116 116),Z677,Z677⟩,Z1800,Z3546,(R Z5546 u90 90)⟩,⟨⟨Z924,Z7641,Z924,Z924⟩,(R u38 Z2041 38),(R Z4018 u72 72),(R (R Z6876 u44 44) u108 108)⟩⟩,⟨⟨⟨Z159,(R Z7084 u88 88),Z159,Z159⟩,⟨Z1185,(R (R Z7844 u44 44) u108 108),Z1185,Z1185⟩,(R u113 Z2527 113),(R (R (R Z4824 u72 72) u90 90) u124 124)⟩,⟨⟨(R u1 Z415 1),Z7277,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z3086,(R Z5198 u86 86)⟩,⟨⟨Z715,(R Z7505 u88 88),Z715,Z715⟩,Z1851,Z3639,(R (R Z5849 u112 112) u126 126)⟩,⟨⟨Z974,(R (R Z7680 u44 44) u108 108),Z974,Z974⟩,Z2135,(R Z4266 u86 86),Z6934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6972 u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z7726 u44 44) u108 108),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,(R Z2214 u44 44),(R Z4678 u112 112)⟩,⟨⟨(R u65 Z227 65),(R (R Z7165 u44 44) u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1295,(R u113 Z2572 113),(R (R Z4935 u76 76) u124 124)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z7351,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u32 Z1513 32),Z3357,(R (R (R Z5336 u86 86) u90 90) u112 112)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u38 Z1933 38),Z3764,Z6786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6997 u98 98),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R (R Z7754 u44 44) u98 98) u108 108),Z1079,Z1079⟩,(R u38 Z2359 38),(R (R Z4767 u72 72) u126 126)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z7205 u88 88) u98 98),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,Z1314,Z2753,(R (R Z4972 u76 76) u90 90)⟩,⟨⟨(R u15 Z634 15),Z7411,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u49 (R u1 Z1679 1) 49),Z3488,(R (R Z5404 u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7562 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2007,Z3866,Z6832⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R (R Z7809 u44 44) u108 108) u116 116),Z1095,Z1095⟩,(R (R Z2475 u44 44) u64 64),(R (R Z4789 u72 72) u86 86)⟩,⟨⟨Z366,Z7242,Z366,Z366⟩,(R u32 Z1399 32),Z2981,(R (R Z5087 u86 86) u126 126)⟩,⟨⟨Z703,(R (R Z7481 u44 44) u108 108),Z703,Z703⟩,Z1815,Z3575,(R (R Z5571 u90 90) u126 126)⟩,⟨⟨Z949,(R (R (R Z7647 u44 44) u98 98) u108 108),Z949,Z949⟩,(R u120 Z2062 120),(R Z4084 u76 76),Z6899⟩⟩,⟨⟨⟨Z165,(R Z7094 u88 88),Z165,Z165⟩,⟨(R u32 Z1193 32),(R (R Z7848 u44 44) u108 108),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u113 Z2531 113),(R Z4861 u72 72)⟩,⟨⟨(R u65 Z440 65),Z7288,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1447,(R u63 Z3128 63),(R Z5245 u124 124)⟩,⟨⟨Z719,(R Z7511 u88 88),Z719,Z719⟩,(R (R (R Z1870 u98 98) u108 108) u116 116),Z3682,Z6720⟩,⟨⟨Z978,(R Z7690 u98 98),Z978,Z978⟩,Z2144,(R Z4314 u90 90),(R (R Z6941 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6979 u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z7731 u116 116),Z1023,Z1023⟩,(R (R Z2241 u111 111) u123 123),(R (R (R Z4735 u72 72) u76 76) u86 86)⟩,⟨⟨(R u65 Z239 65),Z7177,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1299,(R u49 Z2597 49),(R (R Z4940 u76 76) u86 86)⟩,⟨⟨(R u15 Z518 15),(R (R Z7378 u44 44) u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R (R (R Z1548 u86 86) u90 90) u96 96) u126 126),Z3397,(R (R Z5350 u86 86) u124 124)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z7542 u88 88),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,(R u38 Z1937 38),Z3794,(R Z6794 u88 88)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7011 u44 44) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1083,(R (R (R Z7762 u44 44) u98 98) u108 108),Z1083,Z1083⟩,Z2364,(R Z4771 u72 72)⟩,⟨⟨(R u15 Z305 15),(R Z7213 u88 88),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1369,(R u128 (R u120 Z2899 120) 128),(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R u79 Z647 79),Z7432,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1736,Z3496,Z5465⟩,⟨⟨Z888,(R (R Z7573 u44 44) u108 108),Z888,Z888⟩,(R (R Z2028 u111 111) u119 119),Z3880,Z6837⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7041,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1130,(R (R Z7823 u44 44) u108 108),Z1130,Z1130⟩,(R (R Z2479 u44 44) u64 64),(R (R (R Z4795 u72 72) u86 86) u112 112)⟩,⟨⟨Z375,Z7246,Z375,Z375⟩,(R u32 Z1405 32),(R (R (R Z3013 u90 90) u124 124) u126 126),(R Z5153 u112 112)⟩,⟨⟨Z707,Z7488,Z707,Z707⟩,Z1821,Z3616,(R Z5613 u112 112)⟩,⟨⟨Z964,Z7660,Z964,Z964⟩,Z2107,(R Z4126 u86 86),Z6906⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z7117,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1235,(R u113 Z2537 113),(R (R Z4866 u72 72) u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z7307 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1494 u95 95),(R Z3201 u64 64),(R (R Z5313 u86 86) u90 90)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,Z1912,Z3703,Z6729⟩,⟨⟨Z982,(R Z7695 u98 98),Z982,Z982⟩,Z2154,(R Z4384 u90 90),(R Z6947 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6985,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,(R Z7741 u98 98),Z1048,Z1048⟩,Z2326,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u38 Z262 38),Z7190,(R u38 Z262 38),(R u38 Z262 38)⟩,Z1303,(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z4950 u76 76) u86 86) u124 124)⟩,⟨⟨(R u79 Z555 79),(R Z7399 u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1617 32),Z3432,(R (R Z5378 u86 86) u112 112)⟩,⟨⟨Z811,(R (R Z7549 u88 88) u116 116),Z811,Z811⟩,(R u38 Z1941 38),Z3830,(R Z6800 u88 88)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7018,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1087,(R (R Z7777 u44 44) u108 108),Z1087,Z1087⟩,Z2381,(R Z4777 u72 72)⟩,⟨⟨(R u79 Z340 79),Z7227,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1388 u95 95),(R u49 Z2932 49),(R (R Z5040 u76 76) u124 124)⟩,⟨⟨(R u79 Z658 79),(R Z7441 u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1788,Z3517,(R (R Z5519 u90 90) u124 124)⟩,⟨⟨(R Z914 u90 90),(R (R Z7626 u44 44) u108 108),(R Z914 u90 90),(R Z914 u90 90)⟩,(R u38 Z2034 38),(R (R Z3986 u72 72) u86 86),(R (R Z6851 u44 44) u108 108)⟩⟩,⟨⟨⟨Z141,Z7052,Z141,Z141⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z7830 u116 116),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,(R u49 Z2522 49),(R (R Z4809 u72 72) u112 112)⟩,⟨⟨Z379,(R (R Z7254 u98 98) u116 116),Z379,Z379⟩,(R u32 Z1411 32),(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R Z5189 u112 112) u126 126)⟩,⟨⟨Z711,(R (R (R Z7496 u44 44) u88 88) u108 108),Z711,Z711⟩,Z1830,Z3620,(R (R Z5784 u112 112) u124 124)⟩,⟨⟨Z970,Z7672,Z970,Z970⟩,Z2113,(R Z4238 u112 112),Z6917⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z7127,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1274,(R u49 Z2542 49),(R (R (R Z4899 u72 72) u112 112) u124 124)⟩,⟨⟨Z471,(R (R Z7317 u88 88) u116 116),Z471,Z471⟩,(R (R Z1499 u95 95) u125 125),Z3318,(R Z5322 u86 86)⟩,⟨⟨(R u79 Z743 79),(R Z7521 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z1922 u102 102),Z3735,(R Z6754 u98 98)⟩,⟨⟨Z986,(R Z7709 u116 116),Z986,Z986⟩,Z2169,Z4476,(R Z6952 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6958 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R (R Z7723 u44 44) u108 108),Z999,Z999⟩,(R (R Z2188 u98 98) u108 108),(R Z4575 u112 112)⟩,⟨⟨(R u65 Z221 65),Z7157,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1290,(R u49 Z2549 49),(R (R Z4923 u76 76) u90 90)⟩,⟨⟨Z503,(R (R Z7338 u44 44) u108 108),Z503,Z503⟩,(R u32 Z1504 32),Z3326,(R (R Z5330 u86 86) u90 90)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z7528 u88 88) u98 98) u116 116),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R u38 Z1930 38),Z3761,(R Z6779 u88 88)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6993 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R Z7750 u98 98),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2348,(R Z4753 u72 72)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z7202 u88 88),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1308,(R u113 Z2732 113),(R (R Z4966 u76 76) u90 90)⟩,⟨⟨(R Z588 u44 44),(R (R Z7408 u88 88) u116 116),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u49 (R u1 Z1669 1) 49),Z3456,(R (R Z5396 u86 86) u126 126)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2001,Z3861,(R Z6826 u116 116)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7029 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1092,Z7799,Z1092,Z1092⟩,(R u63 (R u15 Z2417 15) 63),(R (R Z4784 u72 72) u86 86)⟩,⟨⟨(R Z349 u72 72),(R Z7238 u98 98),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1394,Z2966,(R Z5081 u86 86)⟩,⟨⟨Z695,(R Z7451 u98 98),Z695,Z695⟩,Z1808,Z3561,(R (R Z5547 u90 90) u112 112)⟩,⟨⟨Z940,Z7642,Z940,Z940⟩,(R u38 Z2043 38),(R (R Z4034 u72 72) u112 112),(R Z6887 u88 88)⟩⟩,⟨⟨⟨Z160,(R (R Z7085 u88 88) u98 98),Z160,Z160⟩,⟨(R u32 Z1187 32),(R (R Z7845 u44 44) u108 108),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u113 Z2528 113),(R Z4828 u72 72)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z3094 u44 44) u64 64),(R Z5202 u86 86)⟩,⟨⟨Z716,(R (R (R Z7507 u44 44) u88 88) u108 108),Z716,Z716⟩,(R (R (R Z1865 u98 98) u108 108) u116 116),Z3641,Z6716⟩,⟨⟨Z975,(R (R Z7681 u44 44) u108 108),Z975,Z975⟩,Z2136,(R Z4274 u86 86),Z6935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6974,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z7727 u116 116),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,Z2230,(R (R Z4714 u112 112) u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z7166 u44 44) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1296,(R u113 Z2574 113),(R (R Z4937 u76 76) u86 86)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z7352,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u32 Z1514 32),Z3378,(R (R (R Z5338 u86 86) u90 90) u124 124)⟩,⟨⟨(R u15 Z763 15),(R Z7538 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u38 Z1934 38),Z3765,(R Z6790 u116 116)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6998 u98 98) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1080,(R (R (R Z7759 u44 44) u98 98) u108 108),Z1080,Z1080⟩,Z2360,(R (R Z4768 u72 72) u86 86)⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z7208 u88 88),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,Z1341,(R u38 Z2773 38),(R (R (R Z4975 u76 76) u90 90) u112 112)⟩,⟨⟨Z643,Z7412,Z643,Z643⟩,(R u113 (R u65 Z1701 65) 113),Z3489,(R (R (R Z5413 u86 86) u112 112) u124 124)⟩,⟨⟨Z864,(R Z7563 u88 88),Z864,Z864⟩,Z2010,Z3868,(R (R Z6834 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7034 u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,(R (R Z7810 u44 44) u108 108),Z1096,Z1096⟩,(R Z2476 u44 44),(R (R Z4791 u72 72) u86 86)⟩,⟨⟨Z369,(R (R Z7243 u44 44) u108 108),Z369,Z369⟩,(R u32 Z1400 32),Z2984,(R Z5103 u90 90)⟩,⟨⟨Z704,(R (R Z7482 u44 44) u108 108),Z704,Z704⟩,Z1817,Z3613,(R (R (R Z5582 u90 90) u112 112) u124 124)⟩,⟨⟨Z950,(R (R Z7649 u98 98) u116 116),Z950,Z950⟩,(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R Z4106 u76 76) u112 112),Z6902⟩⟩,⟨⟨⟨Z177,(R (R Z7102 u44 44) u108 108),Z177,Z177⟩,⟨(R u32 Z1196 32),(R Z7849 u116 116),(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u113 Z2534 113),(R Z4862 u72 72)⟩,⟨⟨(R u65 Z441 65),(R Z7293 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1478,(R u63 Z3140 63),(R Z5275 u124 124)⟩,⟨⟨Z720,(R (R Z7512 u88 88) u98 98),Z720,Z720⟩,Z1871,Z3684,(R Z6721 u98 98)⟩,⟨⟨Z979,(R (R (R Z7692 u44 44) u98 98) u108 108),Z979,Z979⟩,Z2145,(R Z4354 u112 112),(R Z6943 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6980,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z7732,Z1025,Z1025⟩,Z2295,(R (R Z4736 u72 72) u76 76)⟩,⟨⟨Z244,(R (R Z7183 u44 44) u108 108),Z244,Z244⟩,Z1300,(R u49 Z2598 49),(R (R Z4942 u76 76) u86 86)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R (R Z1549 u90 90) u96 96) u126 126),Z3417,(R Z5355 u86 86)⟩,⟨⟨(R u15 Z767 15),(R Z7544 u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u38 Z1938 38),Z3799,(R Z6795 u88 88)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1084,(R (R Z7763 u98 98) u116 116),Z1084,Z1084⟩,(R u38 Z2365 38),(R Z4772 u72 72)⟩,⟨⟨(R u15 Z308 15),(R Z7214 u88 88),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1370,(R u120 (R (R (R Z2908 u88 88) u116 116) u119 119) 120),(R (R Z5019 u76 76) u124 124)⟩,⟨⟨(R u79 Z648 79),Z7433,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1765,Z3498,(R Z5469 u112 112)⟩,⟨⟨Z889,Z7581,Z889,Z889⟩,Z2030,Z3881,(R (R (R Z6843 u44 44) u98 98) u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7042,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u31 31),(R (R (R Z7824 u44 44) u108 108) u116 116),(R Z1150 u31 31),(R Z1150 u31 31)⟩,(R u49 Z2515 49),(R (R (R Z4797 u72 72) u86 86) u124 124)⟩,⟨⟨Z376,Z7247,Z376,Z376⟩,(R u32 Z1406 32),(R (R (R Z3014 u90 90) u124 124) u126 126),(R Z5156 u126 126)⟩,⟨⟨Z708,(R Z7489 u88 88),Z708,Z708⟩,Z1822,Z3617,(R (R Z5648 u112 112) u124 124)⟩,⟨⟨Z966,(R (R Z7662 u44 44) u108 108),Z966,Z966⟩,Z2108,(R Z4190 u86 86),Z6910⟩⟩,⟨⟨⟨(R Z190 u72 72),Z7121,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1236,(R u113 Z2538 113),(R (R Z4867 u72 72) u126 126)⟩,⟨⟨(R u65 Z450 65),(R Z7308 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1495 u95 95) u125 125),(R Z3203 u64 64),(R Z5315 u86 86)⟩,⟨⟨(R u15 Z735 15),(R Z7518 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z1918 u102 102),Z3716,(R Z6750 u88 88)⟩,⟨⟨Z983,(R Z7696 u98 98),Z983,Z983⟩,Z2155,(R (R Z4406 u90 90) u112 112),(R Z6948 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6987 u44 44) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R (R (R Z7743 u44 44) u98 98) u108 108),Z1064,Z1064⟩,(R Z2343 u111 111),(R (R Z4741 u72 72) u76 76)⟩,⟨⟨(R u38 Z263 38),Z7191,(R u38 Z263 38),(R u38 Z263 38)⟩,Z1304,(R Z2670 u56 56),(R (R (R Z4951 u76 76) u86 86) u126 126)⟩,⟨⟨(R u79 Z556 79),(R Z7400 u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3434,(R (R Z5380 u86 86) u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7550 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u38 Z1942 38),Z3848,(R (R (R Z6801 u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7019 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z7787 u44 44) u108 108),Z1088,Z1088⟩,(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z4778 u72 72)⟩,⟨⟨(R u79 Z341 79),Z7231,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1389 u95 95) u123 123),(R u113 Z2946 113),(R (R (R Z5052 u76 76) u112 112) u124 124)⟩,⟨⟨(R u79 Z659 79),Z7442,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1789,Z3519,(R Z5522 u90 90)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z7636,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2035,(R Z3990 u72 72),(R (R Z6864 u44 44) u108 108)⟩⟩,⟨⟨⟨Z146,Z7071,Z146,Z146⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z7833 u44 44) u108 108),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,(R u49 Z2524 49),(R (R Z4811 u72 72) u124 124)⟩,⟨⟨Z406,(R (R Z7273 u44 44) u108 108),Z406,Z406⟩,(R u32 Z1412 32),(R u63 Z3023 63),(R Z5193 u86 86)⟩,⟨⟨Z712,(R Z7500 u88 88),Z712,Z712⟩,Z1831,Z3632,(R (R Z5785 u112 112) u126 126)⟩,⟨⟨Z971,(R (R Z7673 u44 44) u108 108),Z971,Z971⟩,Z2116,(R Z4246 u124 124),Z6921⟩⟩,⟨⟨⟨Z194,(R Z7130 u98 98),Z194,Z194⟩,(R Z1282 u90 90),(R u49 Z2543 49),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨Z473,(R Z7318 u88 88),Z473,Z473⟩,Z1500,Z3319,(R (R Z5323 u86 86) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z7523 u88 88) u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u38 Z1925 38),Z3756,Z6757⟩,⟨⟨Z987,Z7710,Z987,Z987⟩,Z2181,Z4564,(R (R (R Z6954 u44 44) u88 88) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6960,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R (R (R Z7724 u44 44) u108 108) u116 116),Z1004,Z1004⟩,Z2189,(R Z4584 u124 124)⟩,⟨⟨(R u65 Z225 65),(R (R Z7158 u44 44) u108 108),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1292,(R u49 Z2550 49),(R Z4924 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7340 u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R u32 Z1511 32),Z3351,(R (R Z5333 u86 86) u90 90)⟩,⟨⟨(R u15 Z760 15),(R (R Z7529 u88 88) u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u38 Z1931 38),Z3762,Z6782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6994 u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z7751 u98 98) u116 116),Z1077,Z1077⟩,(R u38 Z2350 38),(R Z4758 u72 72)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z7203 u88 88),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,Z1310,(R u113 Z2733 113),(R (R Z4969 u76 76) u90 90)⟩,⟨⟨(R Z590 u44 44),(R Z7409 u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u49 (R u1 Z1675 1) 49),Z3460,(R (R Z5401 u86 86) u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2002,Z3863,Z6827⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7030 u44 44) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1093,Z7802,Z1093,Z1093⟩,(R u63 (R u15 Z2420 15) 63),(R (R (R Z4785 u72 72) u86 86) u90 90)⟩,⟨⟨Z359,Z7239,Z359,Z359⟩,(R u32 Z1395 32),Z2977,(R (R Z5084 u86 86) u112 112)⟩,⟨⟨Z697,(R Z7471 u116 116),Z697,Z697⟩,Z1813,Z3566,(R (R Z5550 u90 90) u126 126)⟩,⟨⟨Z941,(R Z7644 u98 98),Z941,Z941⟩,(R u38 Z2045 38),(R Z4054 u76 76),Z6890⟩⟩,⟨⟨⟨Z161,(R (R (R Z7090 u44 44) u88 88) u108 108),Z161,Z161⟩,⟨Z1188,(R (R (R Z7846 u44 44) u108 108) u116 116),Z1188,Z1188⟩,(R u113 Z2529 113),(R (R Z4836 u72 72) u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z7285 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z3096 u44 44) u64 64),(R (R Z5204 u86 86) u112 112)⟩,⟨⟨Z717,(R (R Z7509 u88 88) u116 116),Z717,Z717⟩,(R (R Z1867 u98 98) u116 116),Z3642,(R Z6717 u88 88)⟩,⟨⟨Z976,(R Z7685 u116 116),Z976,Z976⟩,Z2141,(R Z4276 u86 86),(R Z6936 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6975,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z7728,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z4718 u112 112) u126 126)⟩,⟨⟨(R u65 Z233 65),(R Z7174 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1297,(R u113 Z2576 113),(R (R (R Z4938 u76 76) u86 86) u90 90)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z7355 u98 98),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u32 Z1515 32),Z3392,(R (R (R Z5339 u86 86) u90 90) u126 126)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z7539 u88 88),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,(R u38 Z1935 38),Z3774,Z6791⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6999 u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1081,(R (R (R (R Z7760 u44 44) u98 98) u108 108) u116 116),Z1081,Z1081⟩,(R u38 Z2362 38),(R Z4769 u72 72)⟩,⟨⟨Z300,(R (R (R Z7210 u44 44) u88 88) u108 108),Z300,Z300⟩,(R Z1364 u31 31),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z4977 u76 76) u90 90) u124 124)⟩,⟨⟨(R u79 Z645 79),Z7423,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u113 (R u65 Z1704 65) 113),Z3493,(R (R (R Z5414 u86 86) u112 112) u126 126)⟩,⟨⟨Z877,(R (R Z7564 u88 88) u116 116),Z877,Z877⟩,Z2016,Z3874,Z6835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7036,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1100,Z7813,Z1100,Z1100⟩,(R (R Z2477 u44 44) u64 64),(R (R Z4792 u72 72) u86 86)⟩,⟨⟨Z372,Z7244,Z372,Z372⟩,(R u32 Z1401 32),Z2990,(R (R Z5114 u90 90) u126 126)⟩,⟨⟨Z705,Z7484,Z705,Z705⟩,Z1818,Z3614,(R (R (R Z5583 u90 90) u112 112) u126 126)⟩,⟨⟨Z951,(R Z7650 u98 98),Z951,Z951⟩,Z2083,(R (R Z4114 u76 76) u124 124),(R Z6903 u88 88)⟩⟩,⟨⟨⟨Z183,Z7107,Z183,Z183⟩,(R u32 Z1199 32),(R u113 Z2535 113),(R Z4863 u72 72)⟩,⟨⟨(R u65 Z446 65),Z7296,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1479,(R Z3199 u64 64),(R Z5276 u126 126)⟩,⟨⟨Z721,(R Z7514 u88 88),Z721,Z721⟩,(R u38 Z1873 38),Z3686,Z6724⟩,⟨⟨Z980,(R Z7693 u98 98),Z980,Z980⟩,Z2146,(R Z4370 u90 90),Z6944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6982 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R (R (R Z7736 u44 44) u98 98) u108 108),Z1027,Z1027⟩,Z2300,(R (R (R Z4737 u72 72) u76 76) u90 90)⟩,⟨⟨Z247,(R Z7185 u116 116),Z247,Z247⟩,Z1301,(R u49 Z2610 49),(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R u79 Z550 79),(R Z7395 u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R (R Z1550 u86 86) u96 96) u126 126),Z3418,(R (R Z5362 u86 86) u126 126)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z7547 u44 44) u88 88) u108 108),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,(R u38 Z1939 38),Z3800,(R (R Z6796 u88 88) u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1085,(R Z7764 u98 98),Z1085,Z1085⟩,(R u38 Z2366 38),(R Z4774 u72 72)⟩,⟨⟨(R u15 Z309 15),Z7220,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1375,(R u49 Z2920 49),(R (R Z5020 u76 76) u126 126)⟩,⟨⟨(R u79 Z656 79),(R Z7434 u98 98),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1770,Z3500,(R Z5471 u124 124)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z7583 u44 44) u108 108),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,(R u38 Z2031 38),(R Z3959 u112 112),(R (R Z6845 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7046,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1154 u31 31),(R (R Z7826 u44 44) u108 108),(R Z1154 u31 31),(R Z1154 u31 31)⟩,(R u49 Z2518 49),(R (R (R Z4798 u72 72) u86 86) u126 126)⟩,⟨⟨Z377,(R Z7250 u98 98),Z377,Z377⟩,(R u32 Z1407 32),(R (R Z3015 u90 90) u124 124),(R Z5174 u112 112)⟩,⟨⟨Z709,(R Z7490 u88 88),Z709,Z709⟩,Z1824,Z3618,(R Z5671 u126 126)⟩,⟨⟨Z967,Z7665,Z967,Z967⟩,Z2110,(R Z4198 u90 90),(R (R Z6912 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z7123 u44 44) u108 108),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1260,(R u113 Z2540 113),(R (R Z4879 u72 72) u112 112)⟩,⟨⟨(R u65 Z452 65),(R Z7311 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1496 u95 95) u125 125),(R u63 Z3237 63),(R Z5317 u86 86)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z7519 u88 88) u116 116),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R Z1919 u102 102),Z3719,Z6752⟩,⟨⟨Z984,(R (R Z7707 u44 44) u108 108),Z984,Z984⟩,Z2156,Z4432,(R (R Z6949 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6988,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z7744 u98 98),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R (R Z2344 u111 111) u125 125),(R (R (R Z4747 u72 72) u76 76) u112 112)⟩,⟨⟨(R u38 Z267 38),Z7195,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1305,Z2671,(R (R Z4952 u76 76) u90 90)⟩,⟨⟨(R u79 Z557 79),(R (R Z7401 u88 88) u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3437,(R (R Z5381 u86 86) u126 126)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7551 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u38 Z1943 38),Z3854,(R (R Z6803 u88 88) u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7021,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,(R (R (R Z7788 u44 44) u108 108) u116 116),Z1089,Z1089⟩,(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R Z4780 u72 72) u112 112)⟩,⟨⟨(R u79 Z343 79),(R (R Z7233 u44 44) u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1390 u95 95) u123 123),(R u113 Z2947 113),(R Z5072 u126 126)⟩,⟨⟨(R u79 Z660 79),Z7443,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1796,Z3528,(R (R Z5531 u90 90) u126 126)⟩,⟨⟨Z917,(R (R Z7638 u44 44) u108 108),Z917,Z917⟩,Z2037,(R (R Z3994 u72 72) u90 90),(R (R Z6874 u44 44) u108 108)⟩⟩,⟨⟨⟨Z152,(R Z7082 u88 88),Z152,Z152⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z7836 u44 44) u108 108),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,(R u113 Z2525 113),(R (R Z4813 u72 72) u90 90)⟩,⟨⟨(R u1 Z411 1),Z7274,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1413 32),(R u63 Z3024 63),(R (R Z5194 u86 86) u90 90)⟩,⟨⟨Z713,(R Z7501 u88 88),Z713,Z713⟩,Z1834,Z3633,(R (R Z5788 u124 124) u126 126)⟩,⟨⟨Z972,(R (R Z7678 u44 44) u108 108),Z972,Z972⟩,Z2133,(R Z4254 u86 86),Z6930⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7132 u44 44) u98 98) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1285 u90 90),(R u49 Z2544 49),(R (R Z4907 u76 76) u90 90)⟩,⟨⟨Z475,(R Z7319 u88 88),Z475,Z475⟩,(R u32 Z1501 32),Z3320,(R (R Z5325 u86 86) u124 124)⟩,⟨⟨(R u79 Z747 79),(R (R Z7524 u88 88) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u38 Z1926 38),Z3758,(R (R Z6759 u44 44) u108 108)⟩,⟨⟨Z988,(R Z7715 u116 116),Z988,Z988⟩,(R (R Z2183 u98 98) u108 108),Z4568,(R Z6955 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15509 ok15509)
