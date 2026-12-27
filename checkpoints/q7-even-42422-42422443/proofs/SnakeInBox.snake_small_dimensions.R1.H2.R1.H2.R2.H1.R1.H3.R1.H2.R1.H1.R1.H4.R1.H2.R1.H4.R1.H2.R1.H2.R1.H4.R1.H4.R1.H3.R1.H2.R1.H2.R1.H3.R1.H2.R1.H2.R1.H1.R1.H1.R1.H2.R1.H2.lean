import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 846777890384609336) (lf 57349)) (node (lf 25841275035655) (lf 100066497888310) (lf 25841275035655) (lf 25841275035655)) (node (lf 11953940565910645915652) (lf 864785692092792876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 1062924286098538504) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3490145) (lf 127550328864848) (lf 1138699)) (node (lf 33538124898341) (lf 6346382602065745772560) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998050958) (lf 9150566947541339553850) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 13288128548) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662170764) (lf 927831143100301328) (lf 87970662170764) (lf 87970662170764)) (node (lf 1387172460931514404) (lf 981863889644453904) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 12765696388745191309338) (lf 122604942458892) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615723) (lf 134151559610406) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164998020038606860) (lf 1116985074618228776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738222026797) (lf 7084324435803647606824) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 1062972119552196658) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 111063291478076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1044936275599687736) (lf 1335435)) (node (lf 8486322021408760414342) (lf 102265521143866) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15637995657) (lf 9150666019036560490540) (lf 15637995657) (lf 15637995657)) (node (lf 1080994218402152620) (lf 6936741460621285212172) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 129754989961386) (lf 756683907872915472) (lf 129754989961386) (lf 129754989961386)) (node (lf 102158438020455122562727954) (lf 963883575726997582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16645005540) (lf 846777889042399268) (lf 16645005540) (lf 16645005540))) (node (node (lf 1286291) (lf 756690503801831452) (lf 1286291) (lf 1286291)) (node (lf 9076653869361651925158) (lf 7895963154052764991516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 129757338239012) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 9003001991155533185062) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 221207) (lf 927848737165393964) (lf 221207) (lf 221207)) (node (lf 8389107757) (lf 819747496795750440) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 1099000917913403462) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 120959567364166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3342667) (lf 7748515319844572790844) (lf 1613957)) (node (lf 101716168335497) (lf 113262784577614) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893197963) (lf 927837186387722286) (lf 13893197963) (lf 13893197963)) (node (lf 8855513644349823500462) (lf 828739303156154380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11610988677) (lf 3539321) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664260774) (lf 6862972500923845558288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 1117024657037197396) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 1062957271447273508) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237129) (lf 107212853379100) (lf 1237129) (lf 1237129)) (node (lf 12953526455) (lf 7084333436405832597532) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 12819185706) (lf 843877) (lf 843877)) (node (lf 974959) (lf 828755795830571050) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 837765199141748782) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 864783495753891880) (lf 516143) (lf 516143)) (node (lf 13282196226605860044840) (lf 134155384815704) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490079) (lf 129756465823826) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3359063) (lf 9003056046445689634876) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 981902379597906006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129755929673868) (lf 9150449851752004452406) (lf 129755929673868) (lf 129755929673868)) (node (lf 140753663525096) (lf 990883183660941348) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222791) (lf 102265520676922) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177395601554) (lf 837748701165731856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 999917328870719638) (lf 860288693024784392) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955257345633878072) (lf 1098999263142838308) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361555) (lf 878301994170105896) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 8855364982673246896156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 14966931530) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 127555295051826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1335331) (lf 95668451377198) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151776) (lf 1116985074887098408) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145129) (lf 101164197019656) (lf 16175145129) (lf 16175145129)) (node (lf 3309867) (lf 828760193877082162) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 9002857885863061717048) (lf 155659)) (node (lf 88859811120685952419553314) (lf 927843788759089210) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736550504854511682) (lf 927836086876094508) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 747674506507878412) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885902347) (lf 3195235) (lf 990907372917162066) (lf 2885902347)) (node (lf 59927477723179) (lf 7084252365015470014480) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436465169) (lf 8855365002464456196160) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 720932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570224147) (lf 963859940119330832) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258023) (lf 8855401004873196158992) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 1564708) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 6936804525309719674918) (lf 8255332411) (lf 8255332411))) (node (node (lf 14832345243) (lf 107213659013160) (lf 14832345243) (lf 14832345243)) (node (lf 4094124061) (lf 8043555127638289121320) (lf 4094124061) (lf 4094124061)) (node (lf 15906676933) (lf 1062972119954849848) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 120958896275516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 8707809059874974351416) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 107215269298240) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556637982856) (lf 8855256906177794457646) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584210991) (lf 97865930522636) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 3408241) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129754989961356) (lf 9150341744470226436112) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605092909203) (lf 113258019848270) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147447) (lf 1044936275599491108) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 774704902311346204) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 756690507627036700) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 14966636582) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 103365502009386) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 981879287706239020) (lf 1319067) (lf 1319067)) (node (lf 106115557187741) (lf 819747499480105000) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781959) (lf 1062972121162809418) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 13556711498) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 909830484191166524) (lf 4764803079)) (node (lf 101166412513416) (lf 1080977171206242382) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832722117) (lf 1080959575597416494) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132323242088) (lf 8117414146134136815628) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3391869) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 7895990169053459496976) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 1080981566635507798) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393817) (lf 1098989367538040868) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1515681) (lf 1080953531236483100) (lf 1515681) (lf 1515681)) (node (lf 16711622839) (lf 783712105391308828) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 1099000916034355242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 9002857878166480322602) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 864786790463569966) (lf 2214830097) (lf 2214830097)) (node (lf 1564847) (lf 963862685006069800) (lf 1564847) (lf 1564847)) (node (lf 132506789404841) (lf 9127100424) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 15838576728) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972292932182022) (lf 3211609) (lf 990899676335767620) (lf 1188972292932182022)) (node (lf 129204361732267) (lf 117660831416406) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1116992771199762486) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 11408850980) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 878294295977984016) (lf 1187857) (lf 1187857)) (node (lf 3825623077) (lf 837748703850086416) (lf 3825623077) (lf 3825623077)) (node (lf 5973401685) (lf 1004418174752014344) (lf 5973401685) (lf 5973401685)) (node (lf 141303956283625) (lf 93469628776486) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 878307491728326696) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 1116978477548601372) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 14966997074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056893) (lf 107764488110136) (lf 1056893) (lf 1056893))) (node (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 581699) (lf 783720901484331052) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 111059801817096) (lf 7449976939) (lf 7449976939)) (node (lf 3408175) (lf 9002839868166017318962) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 9002893914660080746552) (lf 1204357)) (node (lf 96218610196615) (lf 963872585778118714) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430101703) (lf 1080958476085788716) (lf 14430101703) (lf 14430101703)) (node (lf 13429788193594314407980) (lf 846753699786424332) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476770955) (lf 3342691) (lf 1062970465587003480) (lf 11476770955)) (node (lf 59926403915789) (lf 9150287701274697891856) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1116998268757901376) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 16375513124) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269907) (lf 1080953530431176720) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407855638) (lf 1080943083728535568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 105015708942372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 9002839861568947552294) (lf 16846250203) (lf 16846250203))) (node (node (lf 12684861581) (lf 878301994438541356) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860061) (lf 6862972514117985091624) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 122608163618876) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 13153992772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 1062950674377670712) (lf 2483134469)) (node (lf 57727112241161) (lf 981891934036115520) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9150422825756193669166) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 108861046964236) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940491) (lf 3506545) (lf 9731940491) (lf 9731940491)) (node (lf 11142328850567594852390) (lf 6862963493724590800912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089988771729391762) (lf 981897976786665550) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 103359999082532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 878301993364799516) (lf 1237127) (lf 1237127)) (node (lf 35737953558569) (lf 7084324429206577840156) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1004411579695415334) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 11409162282) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826977) (lf 1116987276527599660) (lf 1826977) (lf 1826977)) (node (lf 105565801365676) (lf 8855274917277769089064) (lf 105565801365676) (lf 105565801365676)) (node (lf 1908841) (lf 122610311200848) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 14093533264) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 8117513251714218213436) (lf 11208302727)) (node (lf 1044936279962468488) (lf 113262784905294) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832722061) (lf 8855419035764380090414) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132188991568) (lf 1062926485121859596) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301723147) (lf 3539325) (lf 5301723147) (lf 5301723147)) (node (lf 63225878437907) (lf 6863008529720864587792) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106587207) (lf 1004379691844468744) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077753) (lf 134148203872292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 89620667662364) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 9150422815860589019164) (lf 16711622825) (lf 16711622825)) (node (lf 1876163) (lf 14966784056) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 103366038880306) (lf 2056431) (lf 2056431))) (node (node (lf 270353) (lf 107214061338670) (lf 270353) (lf 270353)) (node (lf 96718788228421268288241696) (lf 92367298920488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803301) (lf 1044909887320260616) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 134155183489116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3490139) (lf 9003074065242245660740) (lf 1122439)) (node (lf 102816082649227) (lf 119857707188314) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322785372643846045710) (lf 864793388674187322) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577896691) (lf 93463857414180) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728588) (lf 819744752043212816) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852154917) (lf 8855301925681393827856) (lf 7852154917) (lf 7852154917)) (node (lf 1549304248486510676) (lf 1099000913752653832) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153058410315284712) (lf 103365233573926) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 963862690173468712) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 8855419025868775440412) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 15571083368) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 115461069619256) (lf 8658034753) (lf 8658034753))) (node (node (lf 3020234789) (lf 963870386754863158) (lf 3020234789) (lf 3020234789)) (node (lf 1630403) (lf 9150404810258172526636) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 120955406614536) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 9002857882564526833714) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 909828285704781880) (lf 1204359)) (node (lf 127005875364007) (lf 1080966176089964602) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 9150548925446248644652) (lf 14430036103) (lf 14430036103)) (node (lf 15906726061) (lf 1098955282677268492) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476885643) (lf 3342697) (lf 9003056064037875679324) (lf 11476885643)) (node (lf 130304812884139) (lf 6715371526736136437776) (lf 130304812884139) (lf 130304812884139)) (node (lf 50033618214931) (lf 981890280205271104) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498596) (lf 945853783786012708) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161207443) (lf 89619862355984) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 6715371533333206204444) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 122609103093796) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084845) (lf 91265371340838) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615939724) (lf 878304193461829676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 783718702461075496) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986798631) (lf 122608834773062) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 129755526299716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122437) (lf 3195211) (lf 8707908139066776682552) (lf 1122437)) (node (lf 57728185999369) (lf 1116999922857476160) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175328513094792527882) (lf 8043645202929371578414) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 3252619) (lf 9731940485) (lf 9731940485)) (node (lf 131403384971431) (lf 7895981161854204739600) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369477) (lf 1080981565829988436) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 1098981670956531748) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 8043555121041219354652) (lf 8120705081) (lf 8120705081)) (node (lf 1585337443753328720) (lf 122606687289382) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 1056879) (lf 129753781469226) (lf 1056879) (lf 1056879))) (node (node (lf 1826971) (lf 94566322036780) (lf 1826971) (lf 1826971)) (node (lf 105565801250972) (lf 864783493069537320) (lf 105565801250972) (lf 105565801250972)) (node (lf 66528037642281) (lf 1062972121699680338) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 15838576720) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 1098981670956761148) (lf 11208417415)) (node (lf 58827026571307) (lf 131952334995540) (lf 58827026571307) (lf 58827026571307)) (node (lf 15906414733) (lf 8855274924974350483510) (lf 15906414733) (lf 15906414733)) (node (lf 1153054011731837160) (lf 11140382756) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11745239183) (lf 3506559) (lf 11745239183) (lf 11745239183)) (node (lf 133602945163411) (lf 8855256889685120040976) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104419557713788998) (lf 1004396184519131144) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643749955258445950943288) (lf 127550328864804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107144219) (lf 774711499381112872) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 8043645193033766928412) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 14966882372) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 11946033202) (lf 2023647) (lf 2023647))) (node (node (lf 12953329821) (lf 1080959579020197934) (lf 12953329821) (lf 12953329821)) (node (lf 141300197728441) (lf 8855419032465845207080) (lf 141300197728441) (lf 141300197728441)) (node (lf 136904835899561) (lf 8117315064743311228936) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424553) (lf 6936804531906789441586) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11342585993) (lf 3375457) (lf 1098989367538090058) (lf 11342585993)) (node (lf 8633859947400709554314) (lf 131954482577520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113813078204559) (lf 1080966172667183162) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 11945787428) (lf 16577880275) (lf 16577880275))) (node (node (lf 88520417976457) (lf 864770297587589136) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236837) (lf 7896134284241535614992) (lf 7852236837) (lf 7852236837)) (node (lf 51133398212635) (lf 1004406080392364044) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186360) (lf 11140792358) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10478020867438799962124) (lf 1080956280485314600) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9224227824150619963546) (lf 1116978477817331740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 1004403883919212594) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 129754720993336) (lf 17249018097) (lf 17249018097))) (node (node (lf 6778363941) (lf 1080963977066709046) (lf 6778363941) (lf 6778363941)) (node (lf 1459221260487139394) (lf 8855274919476792344620) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906726059) (lf 828737104132898824) (lf 15906726059) (lf 15906726059)) (node (lf 3391797) (lf 9002956961756329164850) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 846777890921480248) (lf 90117)) (node (lf 56628003282983) (lf 107214598537270) (lf 56628003282983) (lf 56628003282983)) (node (lf 1876165) (lf 8855301941074556616748) (lf 1876165) (lf 1876165)) (node (lf 15772246187) (lf 9002956938666584981512) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3514795) (lf 134148203937872) (lf 1812045835)) (node (lf 24741897609229) (lf 6420169578360718196752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 9150666026733141884986) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 13556596772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87970662170760) (lf 927848735286345744) (lf 87970662170760) (lf 87970662170760)) (node (lf 1499191) (lf 1080943082922999824) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1099000914021089292) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 6789203551122010554406) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020239958028) (lf 92367298560035) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 35738222026781) (lf 7600833269868454576168) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 1099000916571226162) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 12617121852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1098979471933440056) (lf 1597579)) (node (lf 8486322024707295297670) (lf 107214866972730) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637979273) (lf 1080958476891324460) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 7231889365801174908940) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3342701) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983303820) (lf 7895963147455695224848) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020456222074355730) (lf 981897974504915022) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 101160438923300) (lf 2023543) (lf 2023543))) (node (node (lf 1286277) (lf 878294296783290396) (lf 1286277) (lf 1286277)) (node (lf 9076653869361651925142) (lf 8043537106642709839900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 134155384815652) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 8707908129171172032550) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 107213927120940) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 7896026211044618059816) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 122609103142986) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 129755660517446) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8117450201319434911804) (lf 1105927)) (node (lf 128105521160359) (lf 963883583041880142) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772377291) (lf 8855364992568851546158) (lf 15772377291) (lf 15772377291)) (node (lf 1974385) (lf 8560117989505461846028) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 3187075) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664260750) (lf 7084333429808762830864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076869) (lf 131949717749844) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577650871) (lf 1098986069003108388) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515671) (lf 963877533110681628) (lf 1515671) (lf 1515671)) (node (lf 136902151184567) (lf 783712102706954268) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 14966669354) (lf 876645) (lf 876645)) (node (lf 14093889000144529899582) (lf 9002839863767970807850) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1826959) (lf 878304193596047406) (lf 1826959) (lf 1826959)) (node (lf 1581247) (lf 927833887852838952) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860028456) (lf 1062972122370768988) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522847) (lf 134154512400466) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188959098322862084) (lf 3408215) (lf 891820484265033796) (lf 1188959098322862084)) (node (lf 90068884532266470469812234) (lf 1080981569252753494) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129757137682572) (lf 9150512902146787754038) (lf 129757137682572) (lf 129757137682572)) (node (lf 1990771) (lf 1044926379994693668) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 734172510832263184) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 7896044212248988041232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1108007568553951382) (lf 1004406080123928584) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 1062977062656868388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361547) (lf 837761900606865448) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 963856087936303132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 655423) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 129754318340146) (lf 2105473) (lf 2105473))) (node (node (lf 303139) (lf 837769597188259894) (lf 303139) (lf 303139)) (node (lf 1153027620231119008) (lf 7084333445201925619756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16712016041) (lf 103363220307976) (lf 16712016041) (lf 16712016041)) (node (lf 3326251) (lf 8117396152626348228658) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 7748515317645549535288) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 927848738104918074) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 8855364991469339918380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930661) (lf 9395535884) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3228003) (lf 1098993765584666706) (lf 5033517067)) (node (lf 59926403964941) (lf 7600761199080276983824) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 9150512907644345892928) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 14764703780) (lf 8389599349) (lf 8389599349))) (node (node (lf 5570256915) (lf 963877532305375248) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258007) (lf 9150548910053085855760) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675210) (lf 1826852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 8117396146029278461990) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813389) (lf 783720904101576748) (lf 10805813389) (lf 10805813389)) (node (lf 8389107771) (lf 8855211866882985787432) (lf 8389107771) (lf 8389107771)) (node (lf 16443547845) (lf 1098983324787834936) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 127555966140476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3162439) (lf 9002956965054864048184) (lf 872488965)) (node (lf 57727112241189) (lf 963875884313002048) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556637982856) (lf 819750798014988334) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449927759) (lf 101164465455116) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 756683910557270032) (lf 1433647) (lf 1433647)) (node (lf 133605361344659) (lf 8855401038958056620110) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896983) (lf 1062950674377408548) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838659603) (lf 878296495806578716) (lf 5838659603) (lf 5838659603)) (node (lf 4362543159) (lf 6420241642551826022428) (lf 4362543159) (lf 4362543159)) (node (lf 12839492372788973043740) (lf 1004400584578973734) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419804) (lf 107763548586026) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319063) (lf 981891932693938220) (lf 1319063) (lf 1319063)) (node (lf 103916399599773) (lf 7084387486198430908456) (lf 103916399599773) (lf 103916399599773)) (node (lf 16577781927) (lf 1099000918181838922) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 120959835799626) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 909830484728037436) (lf 4765048839)) (node (lf 127555698237606) (lf 1080977173353726030) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906463941) (lf 1116988373153251374) (lf 15906463941) (lf 15906463941)) (node (lf 13577312605488510992464) (lf 8707709956493916209164) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973575) (lf 3416479) (lf 1140973575) (lf 1140973575)) (node (lf 3959873587) (lf 8855220860888101011472) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262711230546) (lf 1080983765658763354) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440295513) (lf 5906235428) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1515657) (lf 1080971123422527516) (lf 1515657) (lf 1515657)) (node (lf 12953526441) (lf 8855256896282189807644) (lf 12953526441) (lf 12953526441)) (node (lf 1892581) (lf 12819251250) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 1098971775352111146) (lf 2105567) (lf 2105567))) (node (node (lf 4362346525) (lf 878307492130979886) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 981877083783987240) (lf 1581121) (lf 1581121)) (node (lf 16712016103) (lf 828737101985251336) (lf 16712016103) (lf 16712016103)) (node (lf 3260709) (lf 16375513176) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1188972292932182020) (lf 3277145) (lf 1098986069003272260) (lf 1188972292932182020)) (node (lf 102815948431499) (lf 1080983768276009050) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523139655) (lf 8855401025763917086774) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896947) (lf 846770192460890148) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361898509) (lf 774708755769425936) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852204083) (lf 7600923328666862616592) (lf 7852204083) (lf 7852204083)) (node (lf 66526426882133) (lf 122604674023432) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283577) (lf 6936741474914936373286) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 927833893154439208) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 85770229153820) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1564760) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 108863999754296) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 927841589735833654) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 7084369473998944649260) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 9127460872) (lf 8255283307) (lf 8255283307)) (node (lf 3440943) (lf 846774591849726002) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 8560181064089500958776) (lf 1335429)) (node (lf 127005338443943) (lf 963877535123947578) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503843527) (lf 1116987273641623596) (lf 15503843527) (lf 15503843527)) (node (lf 13429788191944845590572) (lf 882782497342259212) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 3178857) (lf 1098999263142838360) (lf 13624254603)) (node (lf 59927477723149) (lf 702640715028725776) (lf 59927477723149) (lf 59927477723149)) (node (lf 50033618231379) (lf 105561438453824) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566549) (lf 828760191729549348) (lf 8389566549) (lf 8389566549))) (node (node (lf 1466515) (lf 1080971122617221136) (lf 1466515) (lf 1466515)) (node (lf 93696104730989123407757334) (lf 1116971880747565072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 122608163455012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 8117414160427787976742) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345229) (lf 837764092583575587) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 7600842277067709333544) (lf 4362575917) (lf 4362575917)) (node (lf 7047274567) (lf 1004418178241675324) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 115461874925636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 1098979471933505592) (lf 4630618117)) (node (lf 31338833158153) (lf 1080969474624847936) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979639883) (lf 837765196524503086) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 9395896332) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 3539313) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 7084324422609508073488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 9150666037728258162766) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 990895278289027108) (lf 16712130803) (lf 16712130803))) (node (node (lf 1499287) (lf 837759151358033948) (lf 1499287) (lf 1499287)) (node (lf 66524816023607) (lf 7600833263271384809500) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1004413778718703654) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 11409227818) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269911) (lf 1116999921515298860) (lf 1269911) (lf 1269911)) (node (lf 105565801365660) (lf 9150422822457658785832) (lf 105565801365660) (lf 105565801365660)) (node (lf 66528037642343) (lf 129757338239056) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 720976) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3162451) (lf 9002956967253887303740) (lf 13355786375)) (node (lf 127555698237576) (lf 117653516222499) (lf 127555698237576) (lf 127555698237576)) (node (lf 15906463885) (lf 9150666020136072118318) (lf 15906463885) (lf 15906463885)) (node (lf 132507192107241) (lf 1098955282677694476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 3359103) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 7084369458605781860368) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 48934106587159) (lf 105012487553032) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 115454627168292) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1946378259) (lf 107212853706780) (lf 1946378259) (lf 1946378259)) (node (lf 1116998273120780456) (lf 837755300919853084) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876131) (lf 12819333180) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 107764085456946) (lf 2056415) (lf 2056415))) (node (node (lf 532513) (lf 963877534318641198) (lf 532513) (lf 532513)) (node (lf 11806492703664705601568) (lf 8855401018067335692328) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145189) (lf 91268592222216) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 129757942218856) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11342520455) (lf 3178845) (lf 945864779305205830) (lf 11342520455)) (node (lf 129204361715851) (lf 119859854671962) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920481182758551566) (lf 8855301948771138011194) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846332147) (lf 945849385739436068) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512728584) (lf 878301992559493136) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4094107685) (lf 9150449830861283524624) (lf 4094107685) (lf 4094107685)) (node (lf 1794139) (lf 122604942032908) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 107763280150566) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1286173) (lf 963877533915988008) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 981870488995971100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 15839518828) (lf 7047258149) (lf 7047258149)) (node (lf 1056881) (lf 12348751928) (lf 1056881) (lf 1056881))) (node (node (lf 2751766533) (lf 963877534855512118) (lf 2751766533) (lf 2751766533)) (node (lf 1663171) (lf 7084387488397454164012) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 127552476479496) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 97862441107506) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 8560199078488010473528) (lf 1335431)) (node (lf 6715398561535624495238) (lf 1080971125435793466) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 963864886579478572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 6272640659568023879692) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624369291) (lf 3178861) (lf 9003074085033454960744) (lf 13624369291)) (node (lf 130303739125901) (lf 6862945479326081286160) (lf 130303739125901) (lf 130303739125901)) (node (lf 63227757748243) (lf 9150666030031676768320) (lf 63227757748243) (lf 63227757748243)) (node (lf 16645005554) (lf 97862440861732) (lf 16645005554) (lf 16645005554))) (node (node (lf 12013756563) (lf 107212048400400) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 6862945485923151052828) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 14965932068) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084829) (lf 1062940778772955174) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270363) (lf 864785697394393132) (lf 270363) (lf 270363)) (node (lf 68723839311917) (lf 6863008542915004121128) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 1004423676470984774) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 9003056044246666379320) (lf 13221568645)) (node (lf 10920724715757726105608) (lf 105564056027200) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175328519691862294538) (lf 8855301942174068244526) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 129751768203276) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 8855211853688846254096) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610195) (lf 1080983764853276756) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 945863679390810148) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 927831143905607708) (lf 12282159239) (lf 12282159239)) (node (lf 8120639529) (lf 8855211860285916020764) (lf 8120639529) (lf 8120639529)) (node (lf 1585337443753328672) (lf 1004423674323501094) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1007735) (lf 134151828045866) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 107213927448620) (lf 1237135) (lf 1237135)) (node (lf 532543) (lf 7896071247040891846696) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 1099000918718709842) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 16375513168) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 8560280145480326545468) (lf 13355901063)) (node (lf 32438747488267) (lf 131954482479188) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906611341) (lf 7600923349557583544374) (lf 15906611341) (lf 15906611341)) (node (lf 132507124990184) (lf 828753594659684388) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892722831) (lf 3539327) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 9150404794865009737744) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713788950) (lf 12818907144) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950812216) (lf 129749620555812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959644179) (lf 878296496611885096) (lf 3959644179) (lf 3959644179)) (node (lf 67623924949035) (lf 8855301932278463594524) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 13289119814) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 115460666966066) (lf 2023615) (lf 2023615))) (node (node (lf 1319057) (lf 1080971124630487086) (lf 1319057) (lf 1319057)) (node (lf 869299194305118368) (lf 9150566937645734903848) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241449) (lf 8560036922513145774088) (lf 15638241449) (lf 15638241449)) (node (lf 3457321) (lf 7305739413381651562546) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1187977) (lf 3408225) (lf 1098989367538155594) (lf 1187977)) (node (lf 8633913990596238000266) (lf 136350381604984) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532684431) (lf 102262903570490) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 12348489764) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 864780748316999696) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1387141674337452068) (lf 9150512881256066826256) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 67626072694859) (lf 1004411577950584844) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410180968632) (lf 120957419880486) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10478164982626875817996) (lf 1080971124227833896) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9224227823600260169882) (lf 6420241649148895789096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1004406082942500914) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 134152767569976) (lf 17249018049) (lf 17249018049))) (node (node (lf 88255274378863047984037892) (lf 1080971125167358006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459212463387459588) (lf 9150422824656682041388) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 990889780731117618) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 8117414170323392626744) (lf 548869)) (node (lf 30239724199943) (lf 864793393975787578) (lf 30239724199943) (lf 30239724199943)) (node (lf 1613957) (lf 9150449846254446313516) (lf 1613957) (lf 1613957)) (node (lf 9224444023324234301610) (lf 8560280116893024223240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3539297) (lf 1098999263142838352) (lf 2885787659)) (node (lf 59926403964965) (lf 6715317483540607893520) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 1080966173472718906) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 655396) (lf 2007157) (lf 2007157))) (node (node (lf 87970662154376) (lf 89619862028304) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772796967) (lf 1116971880478834704) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 122606686879780) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 6936777503711955402790) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361549) (lf 92369916493864) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 774711500521963560) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 1004406083345154104) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 115461338054716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3260741) (lf 945857082723811384) (lf 1335443)) (node (lf 1384489) (lf 927847087293972544) (lf 1384489) (lf 1384489)) (node (lf 15570878660) (lf 1116987273910353964) (lf 15570878660) (lf 15570878660)) (node (lf 7584211047) (lf 7748398199865981878284) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 8043537100045640073232) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 1080977167783460942) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 101160975794212) (lf 8121147507) (lf 8121147507))) (node (node (lf 10470178948) (lf 774704900767768604) (lf 10470178948) (lf 10470178948)) (node (lf 9076653869361651826838) (lf 8855193845887406506012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 1004396186532397094) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 9003056034351061729318) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 188431) (lf 963864889196724268) (lf 188431) (lf 188431)) (node (lf 68723570745373) (lf 8855256902879259574312) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 122609103208522) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 134153707094086) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 9002893916859104002108) (lf 1543577607)) (node (lf 128104447402121) (lf 981897979403911246) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698504331) (lf 963865983540953134) (lf 14698504331) (lf 14698504331)) (node (lf 62129722695761) (lf 9002839847275296391180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 7600842263873569800208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 136347764326484) (lf 64327672078421) (lf 64327672078421)) (node (lf 9150697582724241866934) (lf 1098987168514752548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416376969) (lf 981874339434151964) (lf 12416376969) (lf 12416376969)) (node (lf 12416639145) (lf 8855220867485170778140) (lf 12416639145) (lf 12416639145)) (node (lf 876647) (lf 122606955724842) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 8117414162626811232298) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 864786790262095907) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 8855364989270316662824) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 76974940848136) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178789) (lf 14764703832) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3424599) (lf 945863679793578052) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 1080981571400237142) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970471896088716) (lf 963870381587464246) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255348851) (lf 1062940778772611108) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892968591) (lf 878287698908119056) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 8855274904083629555728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553853078) (lf 1004411577682149384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 1099005860212703268) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 878304193193394216) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 981870486714220572) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 1564752) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 134152364916786) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 878304194132918326) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 783720898799976492) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063144) (lf 107761266884616) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391789) (lf 8560118010396182773810) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 882806687940509752) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 102265520816186) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 963864884029325356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 801717702841630732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3260771) (lf 8560280157574954451026) (lf 9597722763)) (node (lf 33538124849165) (lf 702640712344371216) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965201) (lf 981890277923520576) (lf 7583965201) (lf 7583965201)) (node (lf 8121131109) (lf 15570108452) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570453523) (lf 981874338628845584) (lf 5570453523) (lf 5570453523)) (node (lf 65424633159703) (lf 981863891926204432) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 105015306240036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 8560118003799113007142) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684894365) (lf 878297596391964716) (lf 12684894365) (lf 12684894365)) (node (lf 33539064438813) (lf 9150359772062875484200) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 1004410481660166204) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 129754989428796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 990893079266000952) (lf 2483101701)) (node (lf 31338833174537) (lf 963877535526600768) (lf 31338833174537) (lf 31338833174537)) (node (lf 15570878600) (lf 837765193840148526) (lf 15570878600) (lf 15570878600)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997285959254020) (lf 3457393) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 6420241635954756255760) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 9150548944137946316878) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896951) (lf 1098979471933243428) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 783715955829489692) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 6715389547731715719196) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 1004403883113906214) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 108863060230186) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319055) (lf 1080958479508570156) (lf 1319055) (lf 1319055)) (node (lf 106115557073053) (lf 837761895305265192) (lf 106115557073053) (lf 106115557073053)) (node (lf 15503777959) (lf 122609640030288) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 129755928952906) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 990895278289190972) (lf 9597689991)) (node (lf 127554691580040) (lf 1117005970372755534) (lf 127554691580040) (lf 127554691580040)) (node (lf 13624713357) (lf 95665833803822) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242064) (lf 990868890010189836) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 3441021) (lf 3154255887) (lf 3154255887)) (node (lf 3691405331) (lf 9150368766067990708240) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262711230532) (lf 1117024657305698416) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 70926621122649) (lf 120952453726244) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12416458889) (lf 1116982328255512604) (lf 12416458889) (lf 12416458889)) (node (lf 136902151184553) (lf 7084387479601361141788) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925349) (lf 14966734898) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 9003001993354556440618) (lf 2105535) (lf 2105535))) (node (node (lf 270365) (lf 927837191689322542) (lf 270365) (lf 270365)) (node (lf 11806208975238779568160) (lf 1080956277062533160) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136904835915945) (lf 846751500763168776) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 127558113624156) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907719) (lf 3359067) (lf 8560280149878373056580) (lf 9731907719)) (node (lf 129205167038635) (lf 1080983770423492698) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028331806795) (lf 9150666024534118629430) (lf 61028331806795) (lf 61028331806795)) (node (lf 8255332403) (lf 882798990016725028) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143082815497) (lf 878296495001272336) (lf 18143082815497) (lf 18143082815497)) (node (lf 4094058533) (lf 864770298930003984) (lf 4094058533) (lf 4094058533)) (node (lf 8120901719) (lf 1004423672310235144) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238713) (lf 97867675353126) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627467) (lf 927848736896958504) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 9150548916650155622428) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 14967079004) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 111063023042616) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400995) (lf 100066497560630) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 819749695819005996) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 115457848393736) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 846774592386596914) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 8707755016679445807160) (lf 1597573)) (node (lf 100616656707719) (lf 981886984287633466) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 94566322176044) (lf 13893165191) (lf 13893165191)) (node (lf 13429788193594314358828) (lf 945832893064970252) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 3211625) (lf 1062977062656868440) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 6346436645261274316816) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 47834460741651) (lf 8855401031261475225664) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676557187077582389332) (lf 846774590507466788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1728659) (lf 1116982327450206224) (lf 1728659) (lf 1728659)) (node (lf 101717107957927) (lf 6346436651858344083484) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 122608700391460) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 8560136018197622521894) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832607389) (lf 837764099630121004) (lf 14832607389) (lf 14832607389)) (node (lf 4362575901) (lf 783718699776720936) (lf 4362575901) (lf 4362575901)) (node (lf 7047274535) (lf 122608163684412) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 13154058308) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 8560280143281303289912) (lf 4630814725)) (node (lf 57728185999397) (lf 1080971125838446656) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081278475) (lf 7600923345159537033262) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 9395961868) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988683) (lf 3277173) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 7600833256674315042832) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 1080977168588996686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1044938474622779428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1761431) (lf 878304192388087836) (lf 1761431) (lf 1761431)) (node (lf 66524279136297) (lf 774704903452196892) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 122606687223846) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 120957688315946) (lf 1056891) (lf 1056891))) (node (node (lf 1269903) (lf 94566321848355) (lf 1269903) (lf 1269903)) (node (lf 864795044787617948) (lf 837761897989619752) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 62129454243881) (lf 122609640079442) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473693) (lf 14764703824) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3227987) (lf 1044938474623008828) (lf 11208351879)) (node (lf 1400875) (lf 117660831105108) (lf 1400875) (lf 1400875)) (node (lf 15906611397) (lf 1080959576402952238) (lf 15906611397) (lf 15906611397)) (node (lf 141303419347177) (lf 9003056020057410568204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 819734302656217104) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254343) (lf 122604673597448) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 1098993765584617508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946378251) (lf 774711497837576227) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 7600923335263932383260) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 14966816828) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 108863597101106) (lf 2056383) (lf 2056383))) (node (node (lf 1319069) (lf 981880387217866798) (lf 1319069) (lf 1319069)) (node (lf 11806492703664705568800) (lf 9150548923247225389096) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789388457) (lf 6789149491433807593480) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 134155988795496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9731907717) (lf 3277149) (lf 1098987168514900038) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 1117024662070427760) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920481182758518798) (lf 9150449853951027707962) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16443662547) (lf 93464394285092) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389081661512712200) (lf 837759150552727568) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7852236857) (lf 864770301614358544) (lf 7852236857) (lf 7852236857)) (node (lf 51133398278219) (lf 1004393985764278284) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 11140726822) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 981877088682983464) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227824150620029098) (lf 9150666010240467468316) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 16376127604) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 120958627840056) (lf 8657969217) (lf 8657969217))) (node (node (lf 6778331173) (lf 981884785264377910) (lf 6778331173) (lf 6778331173)) (node (lf 1728707) (lf 837764094328520748) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 129751499767816) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 990889780731052082) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 9002920936257845018680) (lf 1597575)) (node (lf 8486322024707362447522) (lf 1116994973108994106) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15637995717) (lf 8855419034664868462636) (lf 15637995717) (lf 15637995717)) (node (lf 16175177901) (lf 91268860657676) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624500363) (lf 3195245) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884109) (lf 7084306408210998558736) (lf 130304812884109) (lf 130304812884109)) (node (lf 102158438020456222141603906) (lf 1080969472007602240) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885498596) (lf 990889780730806308) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161240211) (lf 756690501989851164) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 7084306414808068325404) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605909) (lf 122609640030244) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 9002956955159259398182) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270359) (lf 878307491996762156) (lf 270359) (lf 270359)) (node (lf 68723839311901) (lf 7084369471799921393704) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 1062972120894373958) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 13288210502) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1155205) (lf 3260747) (lf 9003074058645175894072) (lf 1155205)) (node (lf 10920940896786378440740) (lf 107215269625920) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14698537163) (lf 9150449847353957941294) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 3424633) (lf 10537279629) (lf 10537279629)) (node (lf 131403384938639) (lf 9150359758868735950864) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 1117012562409111636) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 107758045659172) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023593) (lf 9150359765465805717532) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585337443753263136) (lf 1062972118746890278) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 1007727) (lf 6936777505910978658346) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 819750800632234030) (lf 1564823) (lf 1564823)) (node (lf 516155) (lf 8855301938875533361192) (lf 516155) (lf 516155)) (node (lf 13282160193960349040680) (lf 122610311200856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440927) (lf 14093582418) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 8707854098070271393852) (lf 13356032135)) (node (lf 58827831894059) (lf 136352529055828) (lf 58827831894059) (lf 58827831894059)) (node (lf 129757137682628) (lf 864791189650931766) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663541484) (lf 846767993437601828) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745222795) (lf 89619861889040) (lf 11745222795) (lf 11745222795)) (node (lf 837769598262853778) (lf 819734305340571664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12618104419557713690646) (lf 14966390792) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643491687329514818043960) (lf 134148203937828) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107127827) (lf 878297596123529256) (lf 6107127827) (lf 6107127827)) (node (lf 67623924883483) (lf 9150449837458353291292) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990891) (lf 14966898758) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 11946098738) (lf 1958111) (lf 1958111))) (node (node (lf 1581217) (lf 1116988376039227438) (lf 1581217) (lf 1581217)) (node (lf 1153027620231151800) (lf 9150666016837537234984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712081641) (lf 93467615510536) (lf 16712081641) (lf 16712081641)) (node (lf 3162411) (lf 828760193340211250) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342585993) (lf 3440993) (lf 115454627168336) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 136352529088632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 8855401027962940342330) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 12616957988) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 864770297789153296) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1387172460931514418) (lf 927820696397660176) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 12765561280206010400794) (lf 122604942393356) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056315) (lf 127554489745446) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 1116985074618007587) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548349) (lf 6715389554328785485864) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 107764756545596) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368103) (lf 1116992774085738550) (lf 1368103) (lf 1368103)) (node (lf 1459221259480481796) (lf 837764097012875308) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 8117414143935113560072) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 1098976173398622258) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 8560136028093227171896) (lf 90119)) (node (lf 56628540203047) (lf 878307492936286266) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 864785694777147436) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 9003001974662858768392) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3162467) (lf 1099005860212703312) (lf 5033271307)) (node (lf 33538124898317) (lf 6862891436130552741904) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965263) (lf 1116994970491748410) (lf 7583965263) (lf 7583965263)) (node (lf 68727329415253) (lf 14093533220) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 107212048072720) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 79173159387152) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 516132) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332443) (lf 9002812839971183280166) (lf 8255332443) (lf 8255332443))) (node (node (lf 12684861595) (lf 92367298781224) (lf 12684861595) (lf 12684861595)) (node (lf 4094124077) (lf 7895981175048344272936) (lf 4094124077) (lf 4094124077)) (node (lf 16443613413) (lf 1004411580903374904) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 12617187388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3293509) (lf 8117513249515194957880) (lf 1597587)) (node (lf 31338833174565) (lf 927848738507571264) (lf 31338833174565) (lf 31338833174565)) (node (lf 13289160840) (lf 819750795330633774) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 9002776796880513089548) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 8855193839290336739344) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120410953375891) (lf 1117005965339295822) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 990893079265738788) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150341751067296202780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 12819152934) (lf 8389369885) (lf 8389369885)) (node (lf 68727329235005) (lf 101166478721066) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10551816850932691550222) (lf 963877534184423468) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 106115557187757) (lf 9150404808059149271080) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911015) (lf 1004423676739420234) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 13556645962) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 9002902924058358759484) (lf 2617319431)) (node (lf 128105521160329) (lf 981897981551394894) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634058124478159274122) (lf 981880382318870574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225898279995991999184976) (lf 846753701665669132) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 783705505637187600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 9150666042126304673878) (lf 64327403610181) (lf 64327403610181)) (node (lf 2039929) (lf 111056580591652) (lf 2039929) (lf 2039929))) (node (node (lf 1319049) (lf 981891931620196380) (lf 1319049) (lf 1319049)) (node (lf 136901614297257) (lf 9150368772665060474908) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 1062972119015325738) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 8707709972986590625834) (lf 2105591) (lf 2105591))) (node (node (lf 1318945) (lf 864786796906020910) (lf 1318945) (lf 1318945)) (node (lf 1564855) (lf 9150512894450206359592) (lf 1564855) (lf 1564855)) (node (lf 16175145191) (lf 747672307484622856) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 15570108504) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972292462395396) (lf 3490135) (lf 9002956971651933814852) (lf 1188972292462395396)) (node (lf 96218878664843) (lf 1117010368419266646) (lf 96218878664843) (lf 96218878664843)) (node (lf 129757137633420) (lf 1080963973643927606) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679251) (lf 1098969576328445988) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 756694357259911184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094107699) (lf 9150422809263519252496) (lf 4094107699) (lf 4094107699)) (node (lf 9076798001593970114710) (lf 122604673957896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 1099008059235991588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698127515) (lf 864783498371137576) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 1080949679992766492) (lf 103916399648923) (lf 103916399648923)) (node (lf 1597603) (lf 1826896) (lf 1597603) (lf 1597603)) (node (lf 8658067569) (lf 103366441533496) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 565315) (lf 8855220876281263800364) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 108860778528776) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 8707691962986127622194) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8117450199120411656248) (lf 1138821)) (node (lf 100617059377319) (lf 107214866645050) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504384708614) (lf 981879282807242796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429734148749317144620) (lf 828739301008506892) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 3309923) (lf 9003002015344788996178) (lf 10403029131)) (node (lf 59927477723173) (lf 8855139796094808195088) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513271052884099088) (lf 1080969471202066496) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121131093) (lf 15838576676) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237139) (lf 981891930814890000) (lf 1237139) (lf 1237139)) (node (lf 93694038668630720082395158) (lf 9150666003643397701648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 122607492284452) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 8707691956389057855526) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832378013) (lf 819749701120606252) (lf 14832378013) (lf 14832378013)) (node (lf 68723570860077) (lf 774711503206318120) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449944167) (lf 1004411581171810364) (lf 7449944167) (lf 7449944167)) (node (lf 3326211) (lf 134153036005436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 1044936275599753272) (lf 4630585349)) (node (lf 57728185999399) (lf 981890282822516800) (lf 57728185999399) (lf 57728185999399)) (node (lf 15570862216) (lf 8855274920576303972398) (lf 15570862216) (lf 15570862216)) (node (lf 16175194347) (lf 107761535320076) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3482023) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026049810471) (lf 6715389541134645952528) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 8855419053356566134862) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 103359462211620) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237139) (lf 819744752848519196) (lf 1237139) (lf 1237139)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8120639543) (lf 8120639543)) (node (lf 14832844956) (lf 1004406082137194534) (lf 14832844956) (lf 14832844956)) (node (lf 114852675792889672658288700) (lf 111062083518506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564833) (lf 1080971124496269356) (lf 1564833) (lf 1564833)) (node (lf 864795044787617948) (lf 7896044225443127574568) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870068535266164902) (lf 14965997648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 134153975529546) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 1098981670956695612) (lf 10134560903)) (node (lf 1044936279962468488) (lf 113260637421646) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611403) (lf 8855401021365870575662) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323209296) (lf 1044912086343942156) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 3506557) (lf 5301739535) (lf 5301739535)) (node (lf 7717969971) (lf 783705508321542160) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 14965792804) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 129749620490276) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 101165808402568) (lf 1116999920441557020) (lf 101165808402568) (lf 101165808402568)) (node (lf 16711688377) (lf 8855274910680699322396) (lf 16711688377) (lf 16711688377)) (node (lf 1990885) (lf 12819300408) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 101167015591986) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 95668451049518) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705601592) (lf 1116985074618368040) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257833) (lf 990866690986508296) (lf 15638257833) (lf 15638257833)) (node (lf 3326245) (lf 129757136912476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3391835) (lf 8707908145663846449220) (lf 9731907719)) (node (lf 129204227498123) (lf 1117012567442522202) (lf 129204227498123) (lf 129204227498123)) (node (lf 12322920481182758551622) (lf 1080963974449463350) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7718199347) (lf 909820588183601188) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 783715955024183312) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236851) (lf 7896071233846752313360) (lf 7852236851) (lf 7852236851)) (node (lf 8120901717) (lf 1062972116733624328) (lf 8120901717) (lf 8120901717)) (node (lf 141303956185273) (lf 101166210285606) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111115) (lf 107213658685480) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 963856090486456348) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852597349) (lf 15570821224) (lf 7852597349) (lf 7852597349)) (node (lf 1056889) (lf 12348686392) (lf 1056889) (lf 1056889))) (node (node (lf 1466531) (lf 107214598209590) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 8855256905078282829868) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 9127526408) (lf 7315742763) (lf 7315742763)) (node (lf 3506479) (lf 8117414167024857743410) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 9002902921859335503928) (lf 1138823)) (node (lf 100617059360903) (lf 981891933633462330) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 8855401020266358947884) (lf 15503909063) (lf 15503909063)) (node (lf 16175177963) (lf 76971719819276) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3309929) (lf 1099008059235991640) (lf 13624270987)) (node (lf 103915460059277) (lf 6420223621556246741008) (lf 103915460059277) (lf 103915460059277)) (node (lf 63228026216531) (lf 9150548936441364922432) (lf 63228026216531) (lf 63228026216531)) (node (lf 136355885498596) (lf 97861903990820) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013723795) (lf 1116999919636250640) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 6420223628153316507676) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241869909) (lf 122608834625572) (lf 6241869909) (lf 6241869909)) (node (lf 1130536563082215610) (lf 9002857875967457067046) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121508719730829) (lf 837764093187670060) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389140541) (lf 9150368779262130241576) (lf 8389140541) (lf 8389140541)) (node (lf 7986798663) (lf 122608834707526) (lf 7986798663) (lf 7986798663)) (node (lf 3227913) (lf 120959433146436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 9003002001051137835064) (lf 9463472261)) (node (lf 57727112224777) (lf 1116998271643877440) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 864786791604420654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 120955675049996) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3309941) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 774698306382430224) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076883) (lf 981902372551442516) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130775) (lf 1062952873400696868) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 864780749122306076) (lf 12282159251) (lf 12282159251)) (node (lf 4362543145) (lf 7895981168451274506268) (lf 4362543145) (lf 4362543145)) (node (lf 6241853521) (lf 1004418176765280294) (lf 6241853521) (lf 6241853521)) (node (lf 1056887) (lf 127554758180906) (lf 1056887) (lf 1056887))) (node (node (lf 1564827) (lf 94568939749420) (lf 1564827) (lf 1564827)) (node (lf 103916332482716) (lf 7600923341861002149928) (lf 103916332482716) (lf 103916332482716)) (node (lf 66528037642341) (lf 1004423677276291154) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 15570108496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 1062952873400926268) (lf 13355835527)) (node (lf 32438747504683) (lf 119859854393428) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832672909) (lf 1116988373421981742) (lf 14832672909) (lf 14832672909)) (node (lf 1153054011731837160) (lf 765703198936973348) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 7896026197850478526480) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106488855) (lf 1004393985495842824) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 120952453791780) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3959660571) (lf 774711505823563816) (lf 3959660571) (lf 3959660571)) (node (lf 33539064487979) (lf 864776895999770652) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 13154902084) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 111062620389426) (lf 2023663) (lf 2023663))) (node (node (lf 10805813393) (lf 981891932828155950) (lf 10805813393) (lf 10805813393)) (node (lf 106115557171361) (lf 963862687556223016) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016101) (lf 6936723444023752441864) (lf 16712016101) (lf 16712016101)) (node (lf 3326247) (lf 134156257230956) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122437) (lf 3318163) (lf 9003002008747719229510) (lf 1122437)) (node (lf 8633913991695816810658) (lf 131952335093872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532717255) (lf 864793391358541882) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1098971775351734308) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 878304191582781456) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852204069) (lf 927820693713305616) (lf 7852204069) (lf 7852204069)) (node (lf 67626206978123) (lf 14966423564) (lf 67626206978123) (lf 67626206978123)) (node (lf 1121531563521933496) (lf 115459861659686) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569869) (lf 981891932425502760) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 1080949680798302236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 16376389748) (lf 7315693637) (lf 7315693637)) (node (lf 1056833) (lf 127555697705016) (lf 1056833) (lf 1056833))) (node (node (lf 3020201989) (lf 981891933365026870) (lf 3020201989) (lf 3020201989)) (node (lf 1613893) (lf 7896044227642150830124) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 134149546344456) (lf 15906726091) (lf 15906726091)) (node (lf 3375413) (lf 1098976173398556722) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 101160975990840) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1116999922454822970) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277897) (lf 981879285088993324) (lf 13356277897) (lf 13356277897)) (node (lf 15906676909) (lf 93467883945996) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103365704237196) (lf 7600815242275805528080) (lf 103365704237196) (lf 103365704237196)) (node (lf 102158438002440724053245970) (lf 1116998269026631744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443654372) (lf 1098976173398310948) (lf 16443654372) (lf 16443654372))) (node (node (lf 14161436819) (lf 756694358065217564) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 756690504942682140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 14965997604) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 8560280133385698639910) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270351) (lf 927836092177694764) (lf 270351) (lf 270351)) (node (lf 4094009373) (lf 7600878305864728363048) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 1098987168514752575) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 13288276038) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 7305793462074738245692) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 113260637093966) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15772278987) (lf 864786794288775214) (lf 15772278987) (lf 15772278987)) (node (lf 16040714415) (lf 6789203536828359393292) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 855780147877691534) (lf 774698309066784784) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 119855089664084) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 1044942872669356068) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 89620667334684) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719529) (lf 774704906136551452) (lf 106115288719529) (lf 106115288719529)) (node (lf 1585337443484827680) (lf 1099000915765919782) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1007679) (lf 6936804527508742930474) (lf 1007679) (lf 1007679))) (node (node (lf 1826967) (lf 878301994572759086) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 9150449844055423057960) (lf 516151) (lf 516151)) (node (lf 13282196222757368004648) (lf 129757338239064) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473695) (lf 120960372670546) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 9003002003250161090620) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 13087244372) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120959836651660) (lf 8855301946572114755638) (lf 120959836651660) (lf 120959836651660)) (node (lf 140753663541480) (lf 891803990382395428) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 92369916026920) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322978) (lf 7084387473004291375120) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553951430) (lf 1004400582565707784) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 1044956066809085988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107389979) (lf 819747502097350696) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665770) (lf 864776898684125212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925315) (lf 13557555274) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 120958225186866) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 1116999921649516590) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 1080956277868068904) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803241) (lf 97865662087176) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244331) (lf 7748461271151486107698) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1384585) (lf 3473761) (lf 120952453791824) (lf 1384585)) (node (lf 1417261) (lf 6198808649475800924176) (lf 1417261) (lf 1417261)) (node (lf 999912930287337614) (lf 963872583160873018) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 13153894436) (lf 16846315699) (lf 16846315699))) (node (node (lf 79724123619464) (lf 878307490117713936) (lf 79724123619464) (lf 79724123619464)) (node (lf 1387172460931465252) (lf 963849490866536464) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 12765696388745191374874) (lf 1004418175020449804) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615731) (lf 129753513033766) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 1116985077504344104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575931) (lf 6862963506918730334248) (lf 4362575931) (lf 4362575931)) (node (lf 6778560549) (lf 122607492595762) (lf 6778560549) (lf 6778560549)) (node (lf 141303889133760) (lf 108864268189756) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 30239724216359) (lf 1116999922186387510) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 7600923344060025405484) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 8560136001704948105224) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 9003001997752602951730) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p34291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47a60e5838323cf055c0be51e18ede4784249886d10de2354465887910c61f7c0ce84daa3cb1dbc277852523aa478e0e6888502fa1ee640e87b8a39b074c8e651e182be1c2c8efc49309fd4776318862f0ad1476e1e38133063d47660e685250ede1f7c36b91d790fa22f645f88bca3ab0734292853aa3a7168c2f244b18d0212c28e8c5330d7e105c27251cf8a66430c8e286bf09c912c608f84b0a39b1ddc29d914307a5472e1f986030ad11f8e2ac801d04410dde1e2837684c317bc042854904c2224440787e2a393045425951c7a382471275dcebb097a12dc75e4ebb9da6130c75d51c580a208828e1c5310a6612b28e0c5ab0b4e1d828dfc26506e946f61498e0aa3770fd408a84b0a3730fd425851b78b2601248dac5bf00ce46ce44b879990ee1e628d8c1db029d46be7d28faf08d63eea872c1eb0b4608723f3d0e50fcd46b606682b48cd7166433583090a9208343c8889086f30f141bc51ab82ca06628d4c603013a09ea8d3c7650d161cba162c3c9058946961e181d907b5468e70f8e2d051238ea8d0c5710b7d467e160863d8c7a18e42b4519d89a213c21fdc3e707f5466e0f3808504c546666f080ef1c55465e3a787450df1465609a84e2a3270f14339867706f543761f585f121ba46328c8c0330801463e1e286730cee0dd28c6c1e70116098a200c5770801209e43b8826a31706a40d9814ea31307bc09881170442155c17051878b0e1a628c2c5550aae1c5a861c5ad21851f7e277853a8f5712340e887730c520f04066835510f221fc46a88af0f761f9c46987ab115a460c15a80f101e6193432782550b2a011c042802b0bde15b413187e10fbe21dc45c878b11161f4c0058549041a04a435681a70e86054437e8378a30718a41e080cd0565460606c8100a2ff18a4306864ca2fb1dac1e8517b8ee6123429e517983be0f828bbc085223945d61f885350a66106a3f9c6e70dde1d82082c8c30fe503fe08281ad01fd41c68ba857d0af241c28bacec10aea3b0a779ce7f04523bca25ac11f09690c461df8310a2e700bc1fe806322e31e54410513f877644fa8b7c02f07f945b61f8805701ca106a8b5c315218545a6014813705b20c8a8b3c81122cb23543f3417b8a7a05ec8b1c87b22c3232c3d9515f83ba457609a814ea2b71dcc31384750c9e45668728842a2af077c8aac0d90205454e7428ef5045237aa10fc1eb043d430e0f590c287c70f0c3bd834307c545461148ecea29f0f0c1f1514d8b061bb42f2514b83be04128a4c6290c9d120629a80e50901451e0e9913f228b14f48a1c8191103220c4405141877e0cc489fc1d307a944f601e90e9005144ee09981dd0682053a89cc70b02be0d8289bc3c50e2618bc3b051358d02047c17051338ce215a435a869ca233152488c8612a263166c025840ea25f08a4896c1fb00ca44ae3e38795918a1e52894c6350cb9449e0899125807a064409246fb80ba10aa37bc6fb0e8e1bda891c89f0f91448611b81faa23f1c8c309511d805603bc055511b8a92446644d88c3110d445e32285ed0c1d44562f7828b0c1d444e062818503160712888c36b0389443e1fe8613221b208c44fc8b9113d442e1789032a2131b0c09f8322906f20dc461881ea20f20dc46187c4a20b051c0a081c4a20719543298760a20319fc38a82e2a1ff1b0c09f84e2a1fb02b487dc83711861e7287cc6e30dd21d8287bc6330cb943d60d681ab058a1d5c19250f38c6a0b12878c091018918562d182430632016411046118c2a150c30850ef829219860a181c48cb7196c3a48660a1db17b430950eb8a8a16f2874c111021e0712240c63f0901437e1e482c2a1af14d431f8484a15f07bc8574005800a000c86f47d78a6a12023c8c7910fad20ce43b88328fbb435c3ee50e78e86193c46990e591aa229a415c8c3106d1e0e3c1882a9cdf17bc2f68e6ea1c7230c3ee50e1905a20e242bc13503891e263c48856912b16fc3c2c7851129151e2df85470d2920b63c2882ca1bf17b421c50dd88721e343f050db8c26436641b90d79186226a41fc7670c9d0afe1e482be8f1b1e3441f47d191861f4286ac8b90fbd434e2ca85bea1a3045409240f581ea433e43f90cd915e1eaa865c139027a00a209bc13b026e00a2864c131025e00a21f0c3c307c1431e06680f2a18b19742c0865ea187017411050c18a6210f424050bf875207641f04c61900a235446343d387760f4a5d3c11305c11a863a6874904ce0b0a34dc6a10a9e1a6a5cecb9d06720cac19b8ba6973b2e74630832d177d2e76197833b173942f670f82911e7142ee7058e8f051639a285cc1eb056e09d285bc2911c7942d6600838718e142ce58284ed15fd42c685884b70986402a858d00d097a4092857c1130cee0b82856c1ab03660662800c1d50266053a750c1ad036a06620fdc1e303f53a560f5855705ae088a749ce931d2a3a827f8d0011fe20b9c1798e969fe33fac1748eae9d2b3a5475c82e91fe13a4e74982f505ce0bcc74f50a9a1520bd41798e90a1571d343a2816506ed3a5617582f71d293fa673e82f11ea13a867508e939fd20bbc17c8e929fd33ab41768fe8a15339ec17c8f7a9d433a847ec82f12011429e7c686451f1542967b186451ec140067ee8ea305da4002851c05500b20712850c03d0249427e14982891c3d4276144828f1cd1) (ReplayFast.packedGroup 6 0x1cc4468c7b911a14a2e03e80fea513057c3858362a50f057c280528582660c92941c07b24054a06028821ea4ff09dc13a87e30c2e02cc231527da45214f293dc5a3043d49e60b38510a4ef1c0c2805275a246184a92cc1cd24b1498605e81d724c149ce220809ea4e310f424052438e0a236c3148257114e45944029243056549be05e8100a4db22c4327526b887a49a60b887150a21499e208847e8e73104424186518eae1392325c6510e72192a932c1cb24c71dd41e9526181b6040292fc7ad1031497606c90dea4b71ddc1e95259a2f6495e8b1817ea4ab22043f7525381b248e2928c777228a0f4a927c0cf08e5493686680f2a183036c860524b915a193a924c15702fd491e40d88b2a48b48ec29f524383460d8a920c1590e06477a91fc6270c9d48f629e923b910222c291cc63521bd48de31f90dea46b18b415a523381e647e68fc864e8f6b43343da52318f122092917c3a705c548b643284daa45706ec0a752298e62489e45a887aa44b45ec911d0cf01e548861188e8ca43f223443c521d83b2453a027c04d009e071290dc78b0f8148662c085e4a41f07748a740f5891a03d48bd520d834e223a8fdc0f10c9a47e63d788b2a3ef16048e951e78c66195a8f0c41109c9476606780f2a39f39fc2bd8e90a38f1da4293853aa37f187489451bd915a19328d6c6350581467e4068884a313047c34082e2a2ff003400c8124a2fb1cbc2ba87308f570f143d5517787924832889c3c923f1098601e911283cf079c1305169878e45a2887c3e7221d151e2b78546858707ac161517383d6483a8b7c6a723c119ae0f2866aa2b70f248cf514783d6471a0bdc1cd02f545061f39172a25f00b4897511f83d647ea87ac4ef23b143760f591ce8fbf1dbc3ef48db8ece45fa46cc575223d235e1dd914691ab121c8ad48d381164372465c28f237923261e091ac918b0f248df48c38266462245fc3bb22f910061f3840091730f9c8b748af851645da441c77d0cb921de0d790f490e31ddc8a043d587760f52159c3c10565097e0f3825e84c7079c131481d839e431a204c3e90811103e1f4840e86270efc189420d83ca0832104c1e50411082e0f2820a856b0f0415a443987d610e2187c3bf061d0d7e1de835e85630f0415842d383d20b4a1e8c3bb07a10f3e1dd83ce879b0eec1e643fd87ce0ff21fcc3e707f1127e1f6849e88170fa4205440d87d2103224ec3ed0939128e1f684a28f7b20743de481b903a206a406c81d10191fc640e87f08f5f20743d741a79106069a3dbc8830f6d211e4418846901f220c43847ad91061eb2005c80f00151f3e40787ce8f4b203c3d2479b901e1e6a3fac80f0fe91e2e43b878a8f4721dc3d1485990ee2162456c8af1159211645788448fdb22bc3f647db915e1f6a42fc8bf10bd1fee45f87fa90cb22fc43248b591962322437c8cb10dd2176465885c900f232c40347f991961fe23f2c8cb0fc9223646a888c8f1f23543c7486d91aa21b2430c8d510c1210e46a8842900b235440247fd91aa1ff2452c8a5116921d6452887490d72294435484f9172213a41dc8b910751e8645c87a090d32314434484d918a2132443c8c3110d1e06461878090a7230c429474391ae1d0a448c8db0e85223e46c8742911b234c3a14549911a1522445c88b0a9122264448548910f221c2a447c3912215223e0c88f0a91069e3e081a68f7f1efc0d347bd8f86069a3ddc7bd034d1e3e3dd81a680171e3c005478b8f16002a3c3c78700151e063c0800a8f67073429e887b11961ecc8f34361877a0d821b1c3bd06c510de1f5843688770fac21d44a187da12828f7c1d323dd47160f591c4a32b14cc8ca51cb83da472a8e4c3f5239145ae2d6916aa2f707448bd513f8eee44fa8c6c5f1231946060ef9180896b1a0425a510183de440289cc3bd227144c61f49130a1e70f2487942c187920b02163c3c9058d121629a848484eb07b413a427983da09e213bc1ed04ed142e298850a888f0fcc2234ba783de2e9a23fc53508fd11f629a847c890714d42414321878e0c82192c3c706490c9e1e38326895b0fd4256437b878a0dea1bac3c506e90dce1e28372844307ac110421d83d60872111c1eb044509ee0f6827aa173025485c42dd83de0b72170c1ef05c112be1fa84ae843707ac10d44e78a66139a272c53309c9138e29984e2863f0f1c18f4323878e0c8a350c0dd0d4142fe1e290be85cb07bc17242df83de0b7a171c1ef05c509f60f6827c88370fc420d44b387ea12ca26fc53309bd138629984e087bb0f0c1ee43df87860f7a1edc3c307b5430631990c08a2714c4289450f8a62143a286c5310a1914462988510a3e30fc48fb51c3869247c28d4c3f523851f8e0f691a88acf159c3f150ff8a6643fa89ac1ef226944261e391088c2b07ac30a52178b061a6290ac6350cbd484e081921180aa087a161c21b0442169c161520fa18608842d1842aa41b0454874919522d9482e2c185e52413155c34c47d9917e1f62433c88310cd1ffe45f87fea40f18d432c520581b2480e0ed8102a403209c45b51ff83b20f828fec1dd07c147ee02a91f5043d1bee02886faa3f31d8415e81c4a3ef01742d6841aa3eb038406e802887ff0f9c1ff51f38ab2007410f51f1878e1ae40998322a3df1ddc29d44b187ea12c28f6c3c901b243ca8f5c13523a1)) (q (ReplayFast.packedGroup 6 0x508633a86968f931f24055541f8fe22242a0ec3c507925042a0dc08501591f263d087c8a83319d490b54178f9a209c1fe541583264282a09c6750d3d50460488274a81f164ca06c049081d502e03f814ea81319bc086849ea807500c1a954078cea4722a02c42109c9500e3a6875b0de150061e383c927ff014410d53fd8c5219329fdc397117d4fe61de870511194fde1c2812d0d620b2c1958311117e1ff440853f58eea4a660e79298a57300d41fc92b903f54fce0f681eb05814fc625484e6a7df1df495553ed8ef2177c32c52f38cfe4bca9f5c7050e614cf601491f526794fa6303865ca69b16c49a6842aa5ef034c97b53e78e8e1d5c32c53e58a321c0c3b481cd25ae0e8c9af53e3812e0234230536f83a2033c9b7853ea7c302f40eb8198a7bf07741ed53dd808e00bc033917107f54f6e0b887150a1d4d863b4936080eb035406b802880db01d40368028a4bf497c1ea53d982ae1c141b053d78d820c9a9eac7690a3214f29e9c3ad07c14c3e0e88489261d4f46358812d06254f161a693c4a59b0e9412b92cca79f149c0bf53cd8a4e2f429e5c2331d194a36293928ca79315fc1ff53c7a44e1cca9e2c77b229d4a361c8928ca7873a3c11a8fd2a78337847bb82371cf544f604881ed2279495e0e681590a36495c29d53bf8d520c4a9dece3905223a329ddce2b052239ea84dd3bb20721b4c84d53bb8d9e1b5481e523f8b7248fa9dcce891f920a4471a53b7827e139a9dac70324f94ece35386da8233047408c81c4a76306648d5816304f54ebe1e2816503894c66071863326314eb60b28378a757059c2218510a7531d143878713218a15a2653cca709122c129d3c0bd01fd2bee57d8b0f091232ca57dc48d090e2bea9d2c63f01ca120a9cdd39b184148062bd83fd24021a529d1c2831b914e860b1927381be49ca9cfce7d1c5a0a0c7945355825a4d52944c38104ae4a2292dc363273e0f4a385c1d304ae0e04385815f24b60d8c9cfc80710254e760489398a737123455e532da65a0ff29ccc5f904f14e5e8b382b2a72b074c92d52878e164a1a9c9c0c305514e461958adaa71f19dc34e538d839e460c3ba916510220f529c5c0a71c154bfe44692fea713033c0e48489270f4b5c9c2d0cf01e14e0e1328378a61b1dcc0e8930ca70304b435881a710060c4210bc0e1042e0b123dfc7bf01e14dfe01b80c4a6fb011c10653578c7e4d5a9bdc2bf03760c9a9bcc60104f54dde3818730a68b4d140be537585e237da9b9c74f0d7a1b0c8dd850ea6e31d3c8808322a6df11cc422c84510fd4db606183ab23554dae18f86bd05c544e61659138a6d3044c16e5367827e13929b2c1f11d214d8e09a84e4a6c314ec9afd2270e5d49f63b4927ca6bb47d4162535b87ea0fcc286535985963d429abc0e505894d563588310a6a712043f19236a6a311140b78510a69710f49a5534f8f7a21229a6c06101e54d2e3a28749269314440da87d699031c143818c80a66f0cfc8a787470e924cda9a3c8d102fd4d163db880aa51b055c382928d02fd46f6306848d0ed245ec914887f0e7a46f29a1c03d21e14d0601e80c4a67f149c3d9533d84ce437a99dc13523c14ce6164832291131e144445335841e0b0415f875726694b8623a84730b264b8421d5337841e0b1499ac1bb06494cce0ad8360a59f0e9c967523781ca48da998c0ab265f1e94414532d8b7e4cae3c28820a63b4c7412452f5878a4bd2027c039009e00a2994d2270a754c9e0da810289a7203c0ac8703034e134c27f5325882a11fa991d0c3085949460e99250a643153498fc55d0d394c76081825301ae172411185690d7a45a298dc86510f94c6620a8482a62f07540cc531590de21ea989c3d302fe4c463db8818a61f033c078530d8c4e033c8fd52d39f720a3c74252cfa5a609941f081a9035a4b3a985c75125254c2610b82d500514c1e3be9178a597055c965416182c2058c014530582d20712965c39125954c0e27f84bb0e551efe86687bea60307f419252ff914e1932974c629019a212442187af0fe2229c97452fd8c52033443c887f22ca433445692e9a3064ba407848a38f4a228a97dc2571e514be635d8760a5ef18b423952f58e1e0ddc979c67b0ec14bc60ec92ef8efa0f82976c62d05654bae0ec91aaa5d30a2c32652e78b7e4b963c287c6a5c72064440853ea5c31e343e052df8e260de296ec0cd0c5247ea96dc39d0ed60f4a96cc0cd01e14b5e29392d58ed214f2969c2650e8a1d241bc81b525254b4643f88ad219a21e48b280cd0c524524464823101e54b3e949875106f14b360ab92cb8e0a0d8a945c0bd2515215e2998856a5931dac96252c78efa197a962c3d30e624b0e45a8812a583048c0908028a55b18d495652bf84ae0d8a3cfc0ad0b7e1e143cf5245a48a1932914c773245245ea95ec43108e54aee0fe824c8c730afc162863904f54ae63e78828a56f433c29f52b5a2ca1e9a959c13706494ac60698474a54f149c95352af8e2a144a956c5e10cbd4aae0ee834b229d4aa60a9817ca54f073424680a722f6496443f81a3219a03c2952c6b1025a1372951c61d0cb54a8603c80fb83b603ea94fc48d24a14a760998322a49f189c927529b819a4a661e9925f01e14a563879294a52f035c081529582d20b6c1bd529384ca437a948d2470c994a3e2f0865aa51b) (q (ReplayFast.packedGroup 6 0x7ec3e687c70f461e14a2085bd091a36ca6b0c235029636226acc047225d125e6a180a929c6020466e8d7101421d743a58659054635a40f185730bde14cc29a8d591aba47c46948595092d35662f78593092f359c1f685330a62191488d8c17092e30726a3c8290f4a5102665c51b1995350e05494e31a85337614882831a8d020605494e301020a0c6a14081806235c42b9808110520ff466e40818a6202a429a85f7088e007c040800f00621e94056817302493376054844b1ab102a60548d0b2a0200c46b885731ac235cc1488cdd010e535a66ecd8b224208d466e814b1aa1540695b8d5505f235dc1768cbd1a994b9e97381faa9fb11aca7754f188d6226c4159490a9af14c43e687a3015a05cc29751218ae644829a7c57303f5367629985350092011c69ecd9d23e234f295bc1950a6214ba6d6c5f904f5365e2f888869a6b16542c98ce79a0a47c468b4cbd8cee51ea444c1d30eee0f548a191ee89331b3c44440a9815235b4a80849929721d2c3ac85310de2339c65884f5096e32f2673c5311b8236d425f8d34893335b405484992a0252e4299853119ce37046dd84b71b2d339e0508d710d9e36d425f8ce69ad352e46b44da1a69e11ca6cdc489019e074495b80f28f0f0faca3e810d0f0d366627c84f72419365e27a84ed196d34ee29985351a7e47c46d04d3589ea32f2054c0a9093133b62fc862095ff48ec32644998142117a054d1a91ae254040548dbd1b6e12646d88dbd014235c40e181bf0a6606c429a84e909de2bfc6cd91f1083e34ec07e8ced046203bc5518b0b06a2053a57fc74b0a661d6429a840708d610b4656814b0df112666d8808707d614cc29a849929e2366a24ccdb10142070c29981b10a6214d48f8841f1a7603f467681e5008e08c457f802b01de0194580879309321e02054d1a9015236d4658c5371b5902a605085310a6a13d467384b71b5e02a40778ceb083e366423584378a4632c2054cdaf010e02840e181b129fa03f420f8d991a3e11ac01884370a4a21043d280a899cf13d40e181b10a6214d46518ce70a6e11ac2448d9929ae2c02673c5310a6632dc6b8874b0eb214d46d784d109da365c65e91f1083e1be469a8ce706a208c45e555019b4a369c29b8da2a9ff149c65f54fd8a622c362918b0ca9f7148c5b9547d89ea51f2a7cc11305c553de8578d80a9eb0c5485754938cee524aa79c497110d53c6268846b194153be025859b08191e1e3c48786a9db20eca484401a3ae1b7a001c5ed10aa1e2441d88250876000c20054eb80a645d287ed0fd087550e6a1c87c2a9d3052c21748d985162362a73c53116d6146c65f54e586aa0eca887c577221d538e298853529c302743018446a9bf044ca6ec67705c5536e00b80c4a9b3181c39954d7883e03f2a6ac8a50d2912d629985310969534e1b283aea98b08a49ee52ed8cee1a7a584c0d325d92be6299853515f232aca628489161153460e694cfa98e14f2434c86910412bfe29985351942122457f539781a618b49cb54cd8eba1d2c32c54cb8f421e5aa62c1c303625312925d24b07a953263b9848d22f6531e91d864e95f3070c29981b10a6a121c2468af9298b01ec07e54c3808e4502a60c775079d492e9258816a97f4b0c39754bda25601aaa5dc79b289552e62998531296d46a633a91a8a96f045425744b587ea12d2a5ac1950a5d52ce67d91f119e952c63b48732a95f2dac5b2c51916c952b638a817106f14b163b58703258952ae0ee834f229d52a60f5824aa94f148c34487df294b475c36d54a38ef21be2a50c3450649527e36a822f0b7d3a5618a8e9505c152762d1948aa93711ac57b549986ca1f8aa13c365062a0b7288dd11b284d525e97281fa8217021c055408387da042c0418780a92b059c289549386ca0b8aa48c087291f17b421c548d8bde0a2c8cd548b862a08829bec59526f952262c985bea90f0c5417053b78d864edaa42c41b00a610ba86dc0870bda436c21c5483a4620ffaa40c50323914f2601a93c8a8ff1ddc29e531383964c4aa3ec10d0cde1282a3dc5870d3d51e62bf803507f951863cc9460a8ef17bc30954758b0e504a44bc81b1181209e8d08897104e0fe2a39c39d17f951c630382a0a8df17bc3075461808e019aa24c3c5078e4da26c5c29103f523662f788d89a4f362c6a594491a4d514e891860ea86301948d985bc9b173424a308d2728620ba4178842d28c2349c3a683c70eb60f2402894530446362c2a585570df21a72a36c087087151ae2c985bca8d302b445190eca8cf438421c54658fc21e8ca0d5463837a06bc0a75461878e349c1e490e5048a06bc12181bd029d517e33a8568a8bb45c41ff545b805e0ffc8b88064a82f505c0fd5459a1c6098aa15c3c5078e0f2413b942b04e91eee3ff87baa8af4ff43f388c8a8ab19d48dd545384825002a28d43b07f9513e363869aa8070f1c1e19402a89b0bc46a5544b8092019aa24c3c5078e0f24a23c2df05ba155ca22c0190445510e048827ca8830214055543f878a0f24a1ec603013a09f2a1dc82928731e6c0334889911216faa1bc5f1087120c63c48830a25744ac0fd54358ade1b3c8db543381a6069aa18c3c7079250be2d6805d044550b62ee86f0a857155400b8222a8534c440be5423810e508aa13c6450c1d509604585f10875508e3e687a30159) (ReplayFast.packedGroup 6 0x79e14581e6a2d3158c8b44da58d76369234ac5750d294f4e01983fc9afb1d946be53b58a324ed295cc57f25714dbe244936ea79f18a4a2b53cba77a3f4a986c48b26194eae0e693cea4870e3c921529b839e4a6a8b7c4ed22dd4cfe1c5933ea28f50048a3539d898e36a269cc59d1a7133ee0e88cfa99cf146c6734d8b8062362a88bc56d222d4df61e09432a6cf073c96c52a7874a4a9a94fc1d1253d490628f9240a5b71df48a74d33827634ca96bc39924c944860169120a36b08c49be5191826652828bac633090544be35d93f0a2370e449ec4dc38a5a4eaa6dfc1cb25b536f60e692d69b731ddc1e74db785364e726dacdb51b6e28841c189509b6f0e141ce89329b6b281451d8391126d36ce0f781ed1b630ec46d7c3b91b5705941bd4da98af60ffa6d3c195024936962b28563219600a420c84e49b4743a40924d9d8882037c23f4d978d864d9a6c7c59d0b3e1d826c3c527245136160ec93d29afb13bca534d698d520c426b0c091011a437a6aec53d108a11d26a4c65b08b203fa6a2c1670a1d34fe3ab87510d064772252c70d02ce1294296850e9a7717ec2234d398be616042b44d378ebe1d5c299813d09ca34d602b81c49a6708541924d3180c24f04697c239279534b67d98d2b9bde03bc71a4d299a4e08a466d4d25a382428c1104d03a5e60b8a657c4ed195d33fe16582fc99fb18dc2b44cfb819a12349c2917a91af1ddc46b4cf5819e122c313847499df024413d4ceb8ef652aa674c6272991339e0ac8cb099af07340be4cb783a212249ea4cb1839a05fa657c76f276532ae442881b227d2be62d88cab15f202046804af9995646a42d88caf096a32ac2d884d1010233dca668af919f932be0408cfe9957335c8d484b508ae32bc226875d0e9614cc29a85b108b2195c6588db11b6e369c6e1864508d613446554cb18eba1d2c2d88657196e35a4658853309a212dc27a8cb90c8a368a65bccb10a6614c426884b7196d32be66b8457089a46a425a85310a6a16c46d28dbd1b6a13d422c94cd1b7e36bc322846b195d3396268940899b3064404882972681335e25a84070b6210925e4c4ed17912f0e5e18487179922ee43088ba994b32942448b028ea714cc29a8ce68cc7044c09244b59aba14d429991f11a5112660c89340841716542c9820b19ae12646728753029612d224cc58d0b2a164c1058cd729d6126467584b4893353ac674420b99ea16342ca859319b234c48ba8019093233942d88081041634d4176866299b3164c299853523e235723a9c2e91a69126603081bf0362053c2c985950a8216c40408499041634d40898cef005a1d4c69d90af062a34c466c87cd03f60a3c3314cd98b1a1e6466c47538b6234d42ca859305f21d4a672c5330a6a339267ac2371a6933ae2c985950b6202041058d3505d20bcc6be91271b1d33a6698824100a2522a672cd7d23e234aa66cd1750086019a66bc5330a6a33948f88cd68ea7044c040820b1aba198e299853523e2449469744b58a6614d46c391f11a5912661048cf71ae216542c98d351a7612641788d2a893335c42c985330a6a47c41788d7c841714cc29a94b2841302046b885330a6a08242ca8593296635c4104859519ee164c69d8d0b0226082c892875303720de49b483151b39082e6b885950b2634ec2fc8cd90536024413d83651b3908266b88d0b19ee02041048d03093234fc11584531b5612d46dd83ed0ae6078c0a58cf1005a011c03387930f2a1f443e3820b26fa07ec155830304fe2e9c9ce86631b2e352224cc4531b5612d46dd83ed1ae215cc0f181fd062a336469d8ba71a92155c33185f119d2221c6788793046e00b4a2542099a1633dc1048315174e155c24c8ce98482471224cc31526d214d429991f102261d4c0dc849906f244940408d7119a233a467d4499862a4da429a853323e202046b8836519b233ec24c8ce9846e00b4a1a8d0099b30c545d3855d053636149ce42099a1633dc0408d710e961d640a586f119ea36a412c82090bf24e7404882ab04f60d946ce8499005a011c033820b0fa21e4a24cc2f919c50966115823719ad08262298d710ae6078c25a82091a6e34cc6928d3907da199c2f884988413114c0a58d710ae6078c25a82090d9e35146d28db519d60fac2f88667005a011ca1c4209829612d46b885330a6216fc44987d11ac20c0c1a2937d04122e345ea8bdb13023364674825929e53586089875303724da4892837899eb15cc67a8d0119a208ac3678d609b530a7417c8d549b3b0be46974d85812209ec1b2803d022607bc3a581b10eb20c545d383e10ac600a410886f106a534d629985351a6933de67b8d0a9af7024413c4d61805a011c8da4cf78102367467b85330a6a109421791f1290a35ec6b0814b1af135862aa85870eba1d2c14e8d609af706fc3ac90af02960c926bccd7905d20bcc6bd4d799b0a0bb46bc4d9d8102116467b4437886e328a6c4c783226103d60e880f49ae70b841bd4d699b5213d46dc4ccb99962dda6b0c65f0c4102060408d0a9a8705dc0564d3d8f72224266ed32b23411a56391869491b30f9c26488d9221a464224bc68f198502a600f8124810302a46b880811a86125c66e8cef8a6614d42ca85931a793376a718cdd006235846778d9d046e44843e6879900ca03bc6d94d618ae6538c66e80311ac2)))) (q (q (ReplayFast.packedGroup 6 0x587e3ba8649248e498a26cc6a709b158761f883ef0855586e1f883ef084d586605f8460ac2f028414f5615822a1a0a8cfcdbd233e4b2ab09d613070a0e745a8561396f20e0c64354a58ede5292abcc1512af14aee03f92baac231a2ca53c76f09da529c657560f87660aa2b06c1b30376027c864475d8ebe1d742fe827d1fd602540e24d699ad206841b0560b85460d94154560980fe0922b03c68909de148c9b0551b89da546aa89d227234d225e44b9512ac0b0b5c1d956038c3a5772b00c1ed053d57fe1d18af4a67f46249db420d80960832639c39718e530c63b9848d18624cfc62b4c6198c24b2a8e8d1d10ad157f61c4838b16bd57ee3458765039e0ce49fd9081912e4eca810d0210d9e408a80fd01f21061b4484055f980fe09325acc51916b157de0e9853eabeb0de4a7c4c73871631caa66c76f0d4e13b4a665531823e12ca9c8d3912a622bca9c8c339272157ce44687190dad505e2bf9416abe31da46ae55ef8d161a3c58355ed872e0e5454955e38396578aaf5c459084d44ae895806695af1a9c56b55e3872a546aaa5c41500bd4ca61659344a09f149c9944ff78ebe1d7408b954a9fd70264af14ed19fee0bb47684eaf9d5e3fac178904eabd3169420d55e78cee0b82af2c0db08fd56eeadd853aaa371dc4a8d512d805a44b2af1c5fd04f957865af851b19311fe63fc8812abbf34cc8b446e1a66e1b82ad6c37f072a0e5c5a941ab835656b2aeec1ed0545576e05f80feabb30a941bb827cabaf044caeb5539839a54e2aebd5d700e952ae2bb94aaabaf158c17055d5872a0e5c5bb55cd8ebe1d443ae87492b9956fe1bd83b2811f023c04681c4a2231d7c3ae95bf2aee44421b3c11b06ce0b72ae9c5fd04f157461659354895712ac28755cf81320712ae6d1c1044548b643e84912459558e0e69562ab97106c21655c980fe178412954d98a4e1dbc34484ef21ea47542d8887b0cb622d4a6c532783524c9a8eec027004a4a548ee55c7827e21dc19355c5836a0deaae1c1ed03de28bca918a0498c331849f555c1824e0c9a468c7030a42056446855598a4e55649d555bf8bfa09da31cc01701c218e2adec3b906ed56ee3538400a6f707b40f581ef26f54f460ff93d0ab73044ca0a43d183960e541e855b783d60922adac1d1091214faaa3c4ef0a4a0ce4aa355b38aae157432048d182fa23448d355b18d323a4aad7c323064204ec10f53d986ea4f641bb55ad8376040aab9c5292ae556ae0ab838902f956a62f98620ab4f07ac0f78320ab4b17f46bd46dda3ae1b72ad1c8c70e5d56862ce85e4a68b446c1c88157268933f631d8cfcab3f2cec1ce8c22ab3b1d9434486daab370e8c598559987ea0fc44d393b71321562e3a487570bc6562a99bc3f507e2137a43bc1ef07ea1a042b4433f867e4cdc1078876ab2f26c44d98568ab2b1d243ab81350de219d4271559385ae0ddaac8c1ed03d65282370d0cb09c91b7637087370db9563e1a28222ab1b059c259558b86a21be2ac4c07f04a5561e07381c4aaf71a2c3b7957aab0b0734544556d8ba601ecab695838b1210baac0c693099555fe03d80feaafb1a3c3458bd0aaf714e443e887b117a22d436d873b234d55e62488512aaef025413c55758e060564ab9c72f11a205f2ab8c68b0d26312aab7c70506bd4ca699493eaaadb174c32d5213a502484aab5c76f0a7d55a600f801901cd559e30d865aaacb04fc1935563874654e2ab0d3292961557e3b7868b278d541603d9504aabb221c3c9555b825a136a9e3c5271b7a0e8c9e351e3a3c614f255ac48d090e2ad2aacd1630a75555e45a94b0aaab1da4291853aaa07149c1ce9502aaa706cc1935249839a0e3492455518a22142c0b591b8aa9f0e4c97151458eee45146dc554d8ee614faa80c7730a7151ae024950128d552f601694bcaa97046c0e25549a1c6466aaa3c3952a05551609f8324a82f00d4a0b5543873a22faaa0c159268e4dda883d5170a21060e883843a830306040cd81829a7b34f49d5553f8a4a2e12a9ec15723c954ee1a7869aaa73149c6de9163030554de3b4933eaa6b47c48b682beaa671d249555531865e2b4aa97c197077154b664d832f18bd54ae5538487153d54a602c8220aa4f4624193552582c605b41db552382e20deaa90c05d043d45c68b8806aaa1b0164a86551f808e52aaa8ec4891911546e1e886df912e1b7aa52c68b294a14faa8cc68b27c9125e3458496aa2f05c40b383b6aa2b0b2c6b455138eca1a2c36d54db801a536aa88ced105d63a5a86dc68b21b5541ea838bf106563012a87c7990fc11f563ea88332261543618c8220a21f00bc88752e383a64b8aa85c783081d54261b5827aaa0f0cbc19c8beaaa0b036c9015503a3de450c6dc52e38eee4b8c6dc5501a3660192a79c1df229d4cb601985952659425e3689096a9d730543458c12a9c7007c06254d7817a0ee2a66c4010a7d1f4e3d087d2a9671aa436f54ab805e52aa605c489181552ae03291711171529e8eb853ea943036415f5485872e2e3aa2bc2b90c815106a20839706fe2ff2a20cbf30716301aa1cc0d903ae040a0f4c08703d150d6349868f184950ce08b82e08b7b16542de540197820e9458e53f1971e2c541ce8b80a7b3026413c4787857209da0f4c1e90f0d4cb62b8932ca67b4fcc99e53a98ea24ea2984c1ef2611) (ReplayFast.packedGroup 6 0x5b3633a919482df00e4092416b82de05aa049c03701255b2e1d692ee8e5b5b2c3965347a68e1cbab65d2c307a55b2621e9348ad8b05c438884b12d895b1e1d9843d0e215b1638a8376ad870d3c1ee51e18d6e4782b60c4112d755ae61f996b8ad630fcc2c396b0ace71d243a39672ad7f177432f56bd88224cec3ab847c82d705ac01456bb89c2137c0dd875709055ae621f8568ad6f11f423f87570376139a957c0bd08bd1c460b892ae8e1b1c343888568ad6b18cc3eb56b38b3e1aec2b456b18bee15a2427c84f105d5abe4268838ad5b1de435b86f08127024c01456ab811a024c3eb56a9822a00a28e8c3ef08064742044d0e30112098c0ad8780ad4f17b421d406580560192b52c6270a4a121ca6856a3aa9a4c6c26e56a18a4e0e7494f569f8ee614f28a2c1d322895a76a1e87d68ba317442e28568a147428c111569b8d7e13929bcc36d26f15a4e31a90f32d260b02b4cd69914be1a3c53e56998d261a2c52e467d802e037411090f28cf319f433c8760ad2f1aec3b0867d09cd5a563769216ad27037413d56918b460882b47c84f10455a3633986710ec15a2e376869aa103073c3b8908107a95a260e483a5014e05fab43c7030a3a1caab42c1cf2d070e6c1e956818bba195ab3fc77922514d7e3b485230d261c149af8538a46b034c91a567d8c5a07fc464567b8d6a1acc2b456798c4e122c326525f839e497ab3bd025206613048065233839e033c3ba8627091648cab3ac349250959ce20891e10376120a87dc5dd2945042e08590fb2921497e92f80f286230b3418856718ee659c236bc76d091a59c443e887f117a22b436b87410c9d59c60e8848d0a7d01ae35b84e480d301ac0008068a1773f2c7e884c31f35427e84f90bb046a08bc72c566f8bee111ab36c5a90ec15996abe9664acd703bc71e5669824604841e491f5038a058c9605667a7e600a48fa8051058959965e7869317c10b1e0f582c6acc7073c7315661868a4002b2fc38b072e31c2b2ec1cf07a5507e1e0862d283e0ad2b2dd25f01e14c7e2c3931f0c4159661f983ef0abe1544310845ca16b42d41c9837f17e9595e2ae8ba6acab152c2aa8620a13f3ddc84f8e7a8dbf1b7c1ea565383920e940539540aca317d4310564f8ea21d1432c5527827e365c87f934d2a4d0a9605082a4ac9b07fc7785637a14e3e0aae3c7510e8a197292dc133064d067e1c082570eea18a4ae382b3033e068c92d55c78fd24594403881106c6066c9314af995f235c2948c77525220f3aaa2c7790cbd54862c085550bea1fcc2f254d18ee6534258ecb1d17820e445d54f378ee61da464e4b238a4a2c8a71cce3905063cda9e9c57727a545be28b916ea2a317f48a855018afe5932a5ec6072c6d4ac631692b08f0f17f43c3539d805e4e726c5c5791b15515e3619544a69b16b4a90512f827244ba6e1c7111b8542f6322934ca1773bf41138e8ca13f08ac77750358ede14ea6a3c0331a8e0ff2730c22f046a3982788cf1104563ab2785cf0b206a08ac7534f0dac4e1b4c36a8fd4895f38442574e6da1763c6c85e82831c75395e3ec88149c432994536849314b5384684f8e271c220a147104e2785223c32712d5c721fd38562088d969c273a247e3822b1df137667098e251bb20a1c70a84c11c31389614682811c4a13047134d899b12207a711ce6d1715382670482871cad384e7098281051a388a6edcddb1f1550de7428fb704563bd26edce7d04563bc257fc77315fe54026e7cdcf1bb608dc1148f1e8b4f169c10e523d8ee648f4326521b8ae652f272dce5b2c5545462d394569e3742ec14290bc9cef39dc7e94f0d85160a4c7354e779bea08dc7474e019e3645447004e6d890e2e0a731ce5b24c5397e0e981cd1639396e923923a9c37022ca1b4e139cda0a1c7094e05851a0a0470d4dd99cee39b42608e729b9f37646e7822b1c092c8e28b8b229bf7012c90d4ddb9dbe08c47304dd59822121c6044dd3808e012472f4dd1867a0cd45f54dcb8466374a6e3ce5b1baa37446e3822f1b9537566ea8235044e376a6eacdd51bf5396e72d8239045a08cc7314e5b9e1a396c1188ea89e1b08dc1148f0cac9b15dc2b88ee2a0df15cc2bc857f20dd592e06c9212ac93169c10f4dd5845637528e7d1cf0afa15fc7cd564780924502b22c79b00c5590e3228df4a4433ccc1428fc89baf3c546f98dd71b913c5678a92211cb13c5611b82291df93ad66f982351b9137fe40f882b0875375e11b822b1ba5373675a8dff1b9a08ac6eb4eb59e2a3ad41188e5c9e2b08a411b8f14906f20dc21c56419bea37241428ddcac7f37bc77c82291d1158f67dc82851e6158ee6f78fc704623be2b1ccf371f160a047464eb787063adaa67c773299d574e15c95d2aa6343240a74e038972131c7015171917200bc8b85275852249d2340c6812a6158de2bb9070ac6b3a141488e32ac5f3f2c74482f71ee53ce679c962eac673a3479b82851fa5427679582851cfd3cb674082851e593ce684e8f3905023a3ab18c287213e3ce2b17cf291f1a0a1473e4eb782ae4c4a725c8090fda2c22257ce4b1e8e0a0c75b4119823212bab16c57f2a3d58ae3ba83d4ac533e54a0b8e88a4771dd4326464ba476192ab13cf731f8e1b447e55625a2ca0ad2922c7732489588e0e987770a7e450c9ca56218f6e05e2324c7750c91)) (q (ReplayFast.packedGroup 6 0xa5cbc251bf8efa46fabbdc1c92ef65c049c48a0aaef7458443d8dbca2734b3c05084852f1244e45118dbd10f64584bbd837d2e055dee9d58ce72ef544e62429789067e07240ab953707125e3428d8ce724b21ec48b0880510f644e429e89fb0ede18d430e93ed13fd5e361f983f514e64aac3a2850aaf170b2c88d578987de0fcc22e861d149712242468a4aaf0f121449e8023002a5d7406283ef07e6117405086070c3a4c344a5578587e60fd49ad850b036a1d4486f578387e60fd49ad850b03521d141f057818a3629cabbfcee11d3a0bac7534f5f9ebe3f441788e8aaefb38f471482f11c15444e18d9112aef7285c0a8935aaef3189c9225761814e07c470549478a4e14644a35089a11218d4bb057758f021e4c03357678d6e4cdab29c3f107ea1aa435389e9276e28b2844d76111fe121451383ef07e61224bb3845d03a2181c30e899d147a1da4844887b116a594c49c90d714621464bba56538a4e594a844cdbd27aa4222bbbd0d714615d9e2428a2711fe5d8424481d10a2a5d9c303861d133a28f43b4853d10f622d4b2989390a5a28c4bbac3a126ed594e0e887690a7a21ec8b083f307ea0e94b44965324fa054451886fd0a255dce0508460aecf5d84bb397718ef25a02bb3ca3d11fe121451384891452158c2a88a390d2e5d9aab9c6932ae55d86bb49760aedf178cb0e44958f0204ac24a84daaedb0fc41fa976b826a1382bb4c0612c355d862428a27146a23fcbb08a3caecf1a247dd57658a5a435a242c63f09095d8e50387030e2228c2bb0c0cf0916074407990cd10fe45ec65b8dbd0a2a422651890d7127112161f883f301ca1212834c3ef07ea422483484c121255d5e319847ca1af059c9ad470b92825d74bab816714ae059450781b52ec628a4bb087770142435c3858a410912030c4d1838125311c2e1f883f3090a18fc4e8870b2eb15d8e9789762a56b4c3c95a8b08aec75d5c0da80bd120e435c0e880a107de0fc41f98a5b0ee6123423f8a410c4e117430391faa1af0fc41f980cd019e435abb0c0bd120d42ae85591feaebf181c22e575d87de0fcc22f575b93de4edc52a50d79482435c4e85757a62e297cbab83a12eb3030c4d1575794be4d6c52b85191f115d5617c8e9aab471c0c92087650d1221b4ad156ad8bba5ab2ba9d0c326ad5d460ea93aeae9f07743be8341229d5a3e1c296068a131d842849184aa2f5a3c24751858cf212ca1b7d51706de4612ba6c34123b55d2e58d8b292dc62c62ba4c1cd0a36478aba3c38527d549f629381cd24f9555e04d8446aa87149caa1839d2aae204aa2fc3f1082e517cb8a57458be617d43b05503aa0629faafdc4ed2bf5561e0479586ae87148c5e74e25882e1b0c712574185ee0bcc82c573f8c3e18642b45305856e4c146d6573d8e8e453ab9dc63d0ad217e486f57398e8a1a0ab9bc5030a5d5cd62f985f924b95cce24096ce9817302c55d5731a6f20f643b0572f89122f12b96d565023f047c87f550180fe4d32837c67509653b063ab87490df13afe83795011d8215b475f5097875a469276cced90da23b7284ad09721295cae2469536adbb1decb6e566983aa59a2b94c3a318ed5c9e3a4925ca02313bc2748bd4a017402c25d9010ae4b18041bb539985324e62254c3f1082e04e427184a90ad13aa675486cf1d595c8e33a96b0ae432a741998a98ae3f0aa404882a0ae3b1d1c3ab865eabd318ccaf4571b9f763ecc2638f90ae33036cb5a5717826a5c5635b84e2ae27073428d853cae2317e414d8ceeae1f1de42ee9214aad70744ab55631826654a28d1c37d2c62468a465c8cb1d1e0a3471d55658d865592a32d46529195c36389837aa93f1654a4f570b808e5c2a24dc04907da1e0c3c0849b281d5b3eb6791f0ae1708b403357098442439402a90deae0f162c34f56758d7259d2b82c52511ad5c0e1a593de8e670e8c3458732ae03055c1c8817eaa831484aa056c38ef65b0a99fd33f22115bfe2a6855d0d3d5bf6ad695fd16995bee06181989a87021c6a156f98a06501a95ec819108e122c31380cf257a033c2458819102e1eb445680f12cf202843038462a5f30b2c7ec52cb95f25a321afc53325f10c3e165887d10f21ffc402836106be068412a830f03fa0b028bec48b1cc51abe40285270e0a055c965839127f24fac8be93ab0d5a1abc0f356cb83b25b2ab7bc3770e1e1a7ab54c0392d515bd629d84cd10bb217443d56f38ed605642909312ade31df41ee56ef891236f2b76d65524315bae3be94f2add3169c872865eadcf152c2ab869eadcb0e848de464b891a192c8bd56e387161fdaae7c275012a573ab70c33d227d5b7e11382291bc1372e6e58eeeadbb0d0c35c86f8a98f18a43b99671091a531ab6dc7732ce2123497e45d98b9a17642b4566f88be59bc23356d9a66e138c0e2811500e95b5e0ca82a8a0e715542a685e4a0c741cc83156d588d620dab69c5590aa21792b68c55b0aa61792163c1ed058d5b3e87f90c2aac3365c9a69456a8a715e4a298d8aa6c300e46d1818922094cc6451941a9bf707946fd5143a66222e241bc83728f141d63b49560a0e741d426090728943199c2504d698ae608dc89092e529111fde19782cb0e0a1a2c6b487f719fd35a63fe88051ad121be29381cd26c1218eb3891432c551cde39b87350926136c27f886f10c5) (q (ReplayFast.packedGroup 6 0xc3cb71970312c90c3e53a8a1f190245ec1c5830e859f0b340ec85630606009c17082cf12b64f144dd89b32dc626643fbc3a921550b3e2a881d907c6158c2af86210a5a1fdc34f8193059d1fde53c897b14da296c1d093c503a21c0cb038a74859f076428a96e513124f144659699032a3e3a166c01d06061564112822107c6145424282cd03e20b3c84b8d850ef65b4c1f2c14b1bad0b3e4d089af019e189c24581d122f6532443f823724990b360c985510ac61a7c1668d850ef65a6474842cd8ac6154434f852d003a0c0c2ac82250442009c170855f07ca0fbc1f883f307ea18843fb976d2da65a6475f8ee71daa3b247628e9f1dca3b0c70c8e671c4217b416782cd0b6a00cc0438dfa8fef0654b6146478ace191c67589531246252c2b18551129e5b4c34c85b90d163f52323c34b07c6159c4a58485127a122c28a895307ea07748a793c507b61d1c4a7837d065e55ec27691951285159e18186470ace4fbc49145678efa18d42af81d92d9642fc96d96930ace090c32f46478efa00742af8559044a0884323801d0ab2089411090f307c6121449e8489035a4bbc1be92db065206ec28a8ceb129e1fdcabd89528fef0fc41fa84ed09c2250a38bc4e7211210ac1f185150792158c00e85510046157c2ac87f711da244c0cb83a9075a09ec4798e6d0c4218d4b4992390a5a4b1c0e187170486440c18d82209227244c47983410ac6154450183a12d860d2c34c89ff12c21a2c0f88eb89227076496783e10ef65b2c489834113f5244e8bd887b116a0d0450189e513fe1c141c591a691e70d044c848ed83b215442af92db212e18842b180270046157c8d28197075209ec1718e6d119a26423fbc4850ac6009c49e893103ba0cfc1a092db1246252c24587f7259e200e17188cc8fef252c4a985510abe24ac31081f10c1a3b3a273d0890856139c96783e3090a1fdc0678a51141633ac40196e314991fde27392cf07c614543fb88038392158c0138ceb05c6200c46689ff140627943b28705072255cc4f748cd83ba0d04099973d0645200e01383f307ea05440ac8157142e2794289834102664dc23fbc485259e00742ac83f307ea0c0c1df87f702a205640ab8a171446282c2898ceb0dfa1d143a88a1f255647f41d187650d52469c197868b0442233446382c1117a223414c86d90c4e16c49038a1a8fef4b3c0e4848511da22146758803024e04b447988e519d60e443fb96ef149923ce1f883f509c2284a401c3bf0f1e069c3d88803101623cc51183a302f923cebc58a7d065e5452476c3bf259e07243de812d11ca33acbb68a132dc6299a472d76d14d11ed6244953689cf0f8c0e4848507e20fd43da89a11376033c472833f13220efc2448dbd10f223b43c78127025a4aac4d3874709cd23b61f983f502b2055c4d58711133123961f187b51376145424289a1019e07241f783f109121da46de887f219a22b447289af19d242f4b3c48e58ab2157c2a88563003a0fcc1fa8ceb2e9e565c11096930e2254644d547b587c612143da81730046005406288e52ec225b2472c0a7091238ca3dac7b50efa4ab23dac1730046005406285510abe0fbc1f9862108c110063da8ce687c7100448991bf0802244c3be83e30046157c472827b247206b41db83e091cb0f8c1fa83f30e2214ba200c40119d6245a468c60d27d51abe47993b71215100620088f70ee614541f188e5039a121448184870a7a21ec45a916110f2189c15583e511a223a419f88f30d5e246a200c3e311ca4b3c20088ec91a316e4a68440187ea0fcc388890f02b20e7c8f2890687c71214481851507e60fd41f188f3077e100448b876f0d5223444898627090e251c43c888d0dfa525484649478ede14e4276976d121523463be90bf23fe251c48d44018a2a0f8c0ec855f0ef64f142b384010c8f5b2c85f969288031dec2a880230abe361485f91ff11da188413d81971cd90f8e0ec840107c6245a200c3f107ea4edc48586a709da1dbc19f88e9090a240c19d974f1226121c2dc84010a7110ae844842b0c8e5d3c468506d8efa47f2468c6470efa47f448d8ceb122e191c3be83f307ea0df44a38711217e243c47281cd11a1251e1be88f30fee23da323cceb090a240c489862707de0fcc48b876d20da16c4b69833f11e642641df86a9111a21e4453848700fe191c303976d06965c0c232890b23160644276935b1236251c29c506d922e244c83685b911d201fcb0e509987e60fd437e850b211b243c381891aa0db241c2b1855107de0fd489c908d20da130434e9098a273149428b88e521ae243a215d089085644e2889c76f0ee629d2215d77b2eba435c0ec8563003a008c2af8559085618d43be90bf229e09ec38b96932a1a437c11081b50386444a215d75d2ef6076400e85510abe0fbc2ac83f30c4210ac110846503220d041ed442baeba0764011855f0856453c1ed874907525e02215d75d0aa2157c310977b07de0fcc215819108c910ae1f783f123fe1dec0a596d308555e0613d82c0aef75dec0ec834b03220f6abbdd0d7090a008c1f7966eaebb0eb4b8180c31b0a1d240ec83ad07b600742ac8ea1058a0d041105139a112121401180152eba028406292cf2f0e44e4bc497832ef65e0467591bf2f095e362b185510d3d5e16b69898914f229f42dc8fccaef7251cbbd5783af06) (ReplayFast.packedGroup 6 0xfc41fa86db195e1aa447f456787e20fd44df93b713a50056bb68014821b0cb49e84015932222a400a856715fe435c5308a550a2e1c2c4f98973065a043400a83ef07ea409c25c900e8e172bfc4b983490d7259d480090fb23e601ec24281d71216292c19b88d68acf13a400a81730e160df486b8a5700460fbc51c85190e06281c52d895b2452241c215856692b70fbc1f986070c1a5d6423248a9947a299a07ac62722f90056454976d002a13a452d976d002a13a44ad80a10a2a0fbc1f8842700c201ec07a890691530fbc1f888a92eda28f400a494384fe1ed673d94171ed1005651382cf1bb229a46fd8943144e075c4e982cf12b6028428a8023002a27fc48580c519f60e9c53288f314261ed45214dfb92b6065c51382cf1bb35b0c5334a2792b6028428a8a690326250c1ce8a272c36290c03d93891215320680584c7097240aa51ec4e914792bfe03f976e90d321a41fd4a35898e3e4a516c2a905460e9c13e4a298eea193a4ffc3ef07e227fa4adc95b2eda28c45148943145a299c51a8a6894cf29542778a66945b295453485630aa20fbc1fa8a2d14ce1a5c3448a79a0a612e48224a2d94d214541f783f107e614b45308703084a109c23085dd00f6181c5329229121528a64ad85150ac615441fa8a3914f228a451684c709721a7c8294a2d89da28b253cc4e9146a28f62768a5c947313a452f4a35ad860e5c1674a3182e62642516c3ef07e22974b6182cf084a109c2ee807b14b64a7c4834a2987de0fc41fa904109a240fa513c3f107e6289caf2890a944f4a7c4798a64942f50a4b2e44d38776134c40c8dbe940f0fbc1f888a893ff01ec21349e994ca4c1c48549998452377a4b0c1cb02b205f24a5c087006215fc14185f107fe516440f47f58fea3a2242ad2211d111fd679982831c6907e61488eb083ef0a44720400380061fd4176894b12b61fd44a381f903ee000c08683ef07e60fd48069025203240b4858885492972664b0d4855a90651f23fac0031d4a04360a5961a8007251c13f80230abe0fbc1f983f505ce0ba47588ebd1d8e3b4c4b0810d0cde256c76b894b28fa216c42a80030fea20ec76d94251cea4e6413d81d706aa0cac16949cb9d12089c77c43218d720c824ddc1d713a126760b2837292cb33ac167494792ca3a242b185510d3e586c0a58563004e0fbc1f9899d05ee0ba47fe907b20d60b8ca3c835506ca207c4a38f4a933b158c01383ef07e6268480682e328f20d541b2881f21c626724d0d10b1fc1267680c918d1e81259674489652f1a586c82c82f71333052c8014991804e005409249698f56123496849659d120bcc17c961b0ac6154434f814b2065258601383ef002a0fd475d8125032a3b5a4adc027002a369a4a5c3f307ea3b1c27a8ed287bb1dec1ee4947a1c6463249ec2f11f9524e63148627149a12144ef49358e9e1d1437a4923875a5b0a106c59b0419244e04585f11bfd23fe50193b714d1191e3038f1a8acf02f4b37442b87e20fccaf242cf947a159c167842b1272145428c97768acf159c30383ef07e6244c32388fe922712342448a3511e6289a167c76903ae272c48988ff019a074429e887f219a0b3c05080f0859f159c30382ce9227159c30383ef07e6191e32384608e2f07449c2853c8c8f10ac05e89388acf28a421589391246435c51885190ace1c5c3b4864703ae272c1e08913111e2234440880f118e14f429c872b033612ec27f4913885624e449190d7146214642b387690c8e1a8c489853910f622d449549238ed2191c28a8a29124624ae349872a924728a428a85670e2e1da432381d713960f0446788c71102223429c86a3122713a499b8a2c8acf1c5c2b38a350ed210ac49c864703ae272c1e080230abe0fbc1f988f3144e122447f928b017a25a48f9846108be187428a8279133a28a448988c722ca223491a965303fe28e4b3a89e892270fbc1fa87310e561a146ec48f387e20fccbab48a98bba10922b3c9130a2a23cc2b381d7139618a43b4842b1272191c2968a311452193491e8aff116222a40cd880f116a4c0a489c42b1272435c518851911e610ac49c83ef07e64aba2b3c3f107e6121c2b348f383ae272c31488ff11db0744246923c8c8f0fcc1fa87052ec510ae38b842b14721d94b2981d713960f041f983f5039a149c323853b10f2220444793f92ec51c5e0eb89cb07e20fcc311862d08fa289a323c4ed2eda28b22b3d5e5144d10ae0e6876907e60fd4514842b0e22281c273c15707221c14ab9442b945228c4187976714590c3e29381cd0ed213a492093150a750b3605f829e83af0b340eb830f12720fd41f9842b0e2228c40ac8a3d0e061da41d181cd2ae628a2215c2cd03ae0c3c5038a3d1272121451380230abe0fbc1f99537090e28d4929827b0c3a58621f1c93512a65b8c498430f8ac6009c18792cf05c6036400e8559119a0f8c11094a1058a1d248bc829723010f8e06c92ab2e064a843a4829724b90c3e187807922ad0c3e1f1925d01b20b1418781df003a15641108341119a0d941ed43e38e9218d495583e319d65b4a1f1c3ef07e21092187c1df0046157c1db827b2e4e0f82167c3ef07e611820ebc2cd03ae036493742cda11210ac27387170ace191c1f1851507e60fd416682cf259e0eb484b8d8506521d143a4877b292a0c3cb818988861f))))) (q (q (q (ReplayFast.packedGroup 6 0x1bca27dc5e304a111b60678489244656d2215c5e304a50fd6b6f8dca87df1da429d42cf8d1e0ce48404027805e5142011c015122e0fbc215846d0a4614e4442881b10fa22f4b4c80230ac6009c1f983f5135e0b3c27d82e10aa2279438889f727ca1fdc49845518d520cbcace44fb802a245c1f7842b08da148c29c8885103626bc1678563004e0fcc1fa84fb0e22200a27dc015122e0fbc215846d0a4614e4442881b135e0b3c0eb887f115a21ec45a887d117a220443c96990ede13ec39d873d0e7e1c0c4ad85512b3a0cec4bb455186824fbc4c88a6d11b626aa27dc34103ba1cbc1be83a107be1df44df88a888db5a6421583ef0ac6154434b8023122e00541f883f307ea288c3888a730a2e14e443e88bd0e160cbc19c833b14060b3c4c493b72e0629a41d484930a5e423a215c023122e0fcc1fa892b141e297c388876514ae1c0c215846d134e2902236c42b14be0fd41f98023141e1c4452b8703122e1d9449583ef002a146429c8879110a206c446862d13a226bc0eb442b87760f044dd43ef8046245c00a83ef07e60fd4215892b141e297c388876514ae1c0c27d8a41091211b448389410a5e117c05080bf24ae0e944d144fb890a269c1e089d088db0fd41f9871114ae146400a83ef0912121c4838a5b017a1184303861d134628f416783a9260d10ae236842b0abe158c2a88697004600541f783f107e60fd4297871112a6282c235906288db159c2b185510d2e005427d846d097a41a227dc5630aa21a5c00a84c920d110ae21584fb2d32435c2af85630aa21a5c01183f107e60fd42919077211e11ac35788f32bca11fcb5b8e21035a123447b936d2cb11abe4858493148d13ee1f783f308be02f4061891b2cb212244798a5088575a642b185510d2e10ac236c3f51f8510ae296855f0ac6154434b891708da26cc249842a88db14541f783f107e611ac6cf8193032a1184823860708da29cc2448487121e29b4983861d059e0e6c4d5446d88da13ec24988e5002a0fc41fa87652d0e233c4638881111a1aa4244848723de1abc167930713d24edc4fd442b885623cc485442b8856242ebb68a4288570fc41f983f508565adc4b7890a93670fc41f983f5148e10ac47996b7121e25be2468e208acf00541f783f50ace41924a9c42b11e623dc2468a1a8acf158c2a886970ace00541f7906a8acf008c48b83f307ea1a24511871114e6124c472455f8ac6154434b83f32d323eba29cc76f0a710f8e7e88fbf09823e5a0ced04309824142011c95314620d5448b8563004e008c4a08867059e0b8c46683e28047067486b8953122e008c52b85190ace5b8c4f74023a1ae245c4a985630aa21a5c1aa80270046157c1f783f30d12148c433856703ae0b9413e8fff1e9a0d5c82f819108bd067628a852d2eda0672433c70503a65a3a0cec953122e159c0ce89d72dc627ca0cec91712a61d9438283bd002a24ac52b8a5513de269c0af8a41033a2064447862d13a2075c1c289b28acf245c4a987650e0a0ef400a83f107ea4edc2b3892b14ae29540af89a7148206744058819111e18b44e881d7070a36e419e8363065225bc12a9334833b2204433880f0a7614e493b819d08d613724d3c015090a10ac47989d1120e296cb388629243d159e4a989170d120fc41fa93b706061d9438289d714c2057c4d3838f2c0e1cbc0e988c703ae201495f8566934f254c3828917134e030c1c5960703a2074c48582cf00f6452a4ebc953122e0e2c8b786a70d121d9438296070e5e07440e988c7121e075c9fc842b13ae18b452349539462254cbb28a73122e297c8b788e493670ccc6dc492b922e0fc41fa892a929f381470449398926556a495c6a70d525d6a48bca5d07de0fcc4958a752226253c537851714ce21fc4568a39149a277c49c891719f626cc9fe49399472299c43f88ad125629d449c911314fa1932526ca671256444c53a8939147221fc456864d14ba24ac53a8939129e29bc5338879108621fc86688ad110a206c51c81d7090a2934655891714fb181c657860d14f932be2b185510abe0fbc2ac83f32c32565a655c1d30a2e58ac91d930f019e33d4a6480f30ada00ac11c91b6947324ac53a848d1471299e52e894f14de145c495911314ea0054b3885391473245c243842b1499287e246864c929f287cbb2894e943f29f41fa83f30e22287c4959113002a0fbc0e6839102ae413caac89b38c0e5dca495ca5d07e60fd44958711143e29f43828769136614b44a781cd0722055cab949b3925629f43b483f507e61c4450f801507de435c4a781cd07225d7c827492b91e6293452e801500460fbc1f98a6f0a2e26cc53e87690e0659bc22e86071256233c44091d52b6a253c05e891692571da44958a5c936729bc53e852f147229f452e8517002a0fbc1f980bd08c2181c30e89b3147a0b3c0ca9306947b1da41cd91ef244e4dda51cc91711e6293465b887b116a1c0c3b48a5d0a2e0fbc1f9819308c2181c4954a27995657da509c3a91339274e7938e7b050a3de24e1c1d12db526fe1a08990935f0e5c19c8db89323158c01388cd245e4f7a4c6cf271cf60a0c715497383a2488a4adc3f307ea22349fc870313861c444eb48a98ac615442af85592b2e22a44d748ff8e8e4a12357c3f107ea1aba454c98d078218a444786a70d525662385c76f002a) (ReplayFast.packedGroup 6 0x7fc7838f1705da399a4ecc933014e23d212ec25d0cd5275e0f781ed12ae0e941c789631426247a4eac2291bc5159e0f6856693a309fc010801325e2031449649cf86520f324b2c0a112c927364e6838b074226524e6c9b7070e28824e5c1ef03d6476a4ddc13500d526ce3b9862723f24c3a455d537123113ee26a890886af030caee42c783d613ea05dc0bb058e56444dd89cf0912272c48842c7915602ec16381ef03d607b4ac893f3235a0afc47387570c461d243a88911036a4dec1bd92ab11ea07b447d81d306ae23ac1c08f311d0a0a14731435791f623c41ab89190656451428ec52312090d5e1be895b13650b1e45580bb03de07ac0f693f3057e1d5c3a881b526f60dec16389630a3a257a163c0bb058e4fcc3ab937b0e920d5c95589e686af02ec9f981eb03da0b1c1ab81ef0ea20afc0da837b140a14761658f5886b707acb044357aa664fca163c1d101d222ac05d851d03d607b43bb82c713a20d5c4d39395139a4fcc15f87570c46031c9bd835b13d50d5e16381ef03da3d641ab8f3093a3273c4e5897913a20e1453b49d1819e07440f581ed27e60afc3ab86230ea206d40dd937b13f22744194960893a31ddc1dd8db9228a206428a884708ea11cc203843109ca14445318a6b0d6204b46cc42c781760b1c0f781eb03da4fcc8d682bf0ea2571450c49cf8a3a07ac0f691ad14910b1e3bb81d10a3a0b1c9289395139a28242b18a450a32293a4e6c51525790b1e28e81ed06fa0b1c50489cd132a580415080a10c0e4c324e6c1ed139a4c34144828f1ce127360f68287051a39c21adc3bf03de07ac0f68775039e3d647988ef506b20d6c18383092419272e0f581ed235922ae05d81eb03da46b445548efae8e4b1447749c789de55524e0c76b2d0922ae05d851d2b2222ac4dd89111207122452448ab83d60894a1b96d119d602ec9f9875726f607b40f582bf018e56444558911146627e43bb833122a6018492f48ab8ee607aca1b85b103de02ec9f9875103da0afc0da837b0eae4dec06386232b22454c7428ef50c9e0184210822711564d8c481925f0ffe28ac50295d113cd26fe067925e937b0d3cb68490381761474480890311f526ee05d851d134712344d149b391f623d41c188e29357122492849a7a53e49444d1c48712012646293925093173c3c81c822b1d5519263249247298126260f781ed1b5525be1c289949257266c51d838f14090b1e0f781ed06e60dd40da8751058d03d60e780f491df24342b188f4906f0e14b2e451d81ca18fc16340bb906e02ec495851d13aa158c1d8451d93c214744f087031256271c3b588ef12de0f4c40988b5106e02ec4c592c50c0e18344ec89891b66469c3a8968113b9262641b80bb12561d146d9496f9256074c4e3451d8a3a273a4aec1672cdd20de47780bb131607b449688371e7124b60f6939e906f20dc477c0bb131624ac1c989c6906f257449681ed017a116422988ef1f063ca473e8f811efa122404585f1106d257622d89e10a4e3e2205dc1ed12ba02ec2b348bf83da0a8414f86070142550205dc0bb117d259630395dc917f2784496892b076625bc2b189d4817702ec4b289e08177251c4e0895d12b60df44f088bf11de02ecb0148bf8e0a24ac4e3876b039e22fc40988b50e5e1a4c4e7497b8bba479a4bbc1ef12db417c75982f11fdd257649589c713c2257449681cb117e20643db896f13aa158c4e083b312d925be49589c7039622fc40c87b7073a0564290817c92db24ac4e3839d0396055c0bc80a12c0125764ae892b138e07ac19c832b13ba59d44de495d8186278449589c7128e27041c289d912ba23bc94f89658a46273a4aec9e1128e270449589c7070a2764aee860724c2273431384872521256e061960092a715942a9869e917f24ac4e3839703de07ac45f83290656476c4de494783de07b41d5899c89f70d4427d494183d63bc2495c1ef03d624acba689bc925733ac4954939ada2427a495c9dd12562704b7189e0859b07b4166493182963732468c76711a124ae0f781ed1426009400981248ac705c42b140af8006076c09192c100ea02bc07e491b85aa0dea48bc76f2965243e55484ed1545242e2d182452389241e1bb83730c0235ea481c1d3090e189c00a48f789de2f22479c5950ae608ac2df48e98eae1d2437848e58ed652fc1e748a99fd23e3a400c0030e1e1c4c2e847fd8bde443a3edc4c5098612dc833456383de07b438a837a8ab3072c0e488fa87e318cc3bc96be847f000c0dd80df01c65aa40a74023872e0e545b540158eea492a001c003047e0fc401180152a9e2592001c23f0006008c00a89ff15fe1234474848583e23a221f9c48d25b908fe00a894683af0d342ef824a803b1de49034003890a0fcc00e85630ab2088445489fb003a158c2ac822107e6005445488e50b625db453280032ed20fc49aa88010ffa1f6c408823f03fe276c43881d691cb005470948a9802a008c2ee8e1287e70fcc4bd48038ef20d3ca79470b8ef250b2357c777144d159e30e82a08ac7008c1a483f1002a3dca2afc6b1127114ee29295aa87e30fc4242caff00450fc64ff83f107e7281c01143f1802a586c4a3806107e223a44bd81d10ee6270c236895d090a25b21f8c3f1002a47cc4e543f1802a0fc41f984851f3e3ea47d98a4b08d6240a29cc7790bbe)) (q (ReplayFast.packedGroup 6 0x95c6308eb7052239aa1e7c159060e0a9c06981ed0ed6072c9898e2725890abe0f781ed06e605942b182a7055e0d8e2938362855f07bc0f680d3055e0a9c1ba86fd060e0f3c2b3c6071e710f3e0e992c886c714644a242af86160abc190c9bd01a50abe0f781ed06e6059405083dd126e0a9c2b18a2f0a42277c4f3815106ea1bf418380bb078207ac22d8fef1e8a3c4c18482af0ed234f2185c307125a034a183c2a701a609fc1ee81ef03da0e6c1d2892b133a24da153c0d307ba07bc0f68a3b054e0e041cc8a21133a2542153c0d3017607b41538985128207fc50089df25f62882153c0d3017615940f7855303da0a9c51082571e7a39ac16582f114023d241668698854f07b479482a706520f7451d80bb03de07b41b9816512a2072c1e6881113be28041ba86fd078207ac1a88a7b0ee21aa444682af1de10a9e06980bb07ba28ec0f781ed060e095c510837313be05940a88a0112a2072c19582a710320f32183c1ef03d607b47758f3d1e7e0c148ed8a00855b1bf438187052b85054e1bf8152854f02ec1e081ef03d607b41958fd91e123cfc18382ad034d0a96408916510320f0406681cf11920c340d3425d8ed659746df88e284030d8412e836282a70cac97c40d387ba07bc0f68153040226dc0698567073a0dcc0b2892681a7034c15283510aca154c34c82a71f1d0a961ad80d28403054c06982a50402253a152c5650aa60a944ad8951072a0a9c7c783510d310a96b0080c305490a9e0f78fe8854b0ca41cb82a503da0a840f78fe90396181caa142a5872e0d442b285530d320a944a6415381a6054c1858351054d0c2e10082a6859b07bc0f5834706410a9e1ee8a3b0aca154c51b8699054b1a2c7c742018bc652a20a9c3dd1336054c1ee899b1476251c1d1893681a70f7415280d3040228ec4cd8a0507160f74185896684030a9c16680bb04020a941ee856503de154c2b081eb0ab607b44db89950ace1dac7788e7d1e5207fc1578227131e0f3cab28811134a4fe43538359acea565a153c20101a60a941ee8359136e265447585670ed6073c153965c86b30f74b00830b018636d2185c1ed054258040f58ef11cfa3ca46ed82290be2022c6f1845908423e0c7be96d51efd080615280bb078207bc0f581ed130a255c4b182010ed60b344738ef11e523d4406681cf106e0abc1ac88191022069c9fc812706161a8c193895e8acf25bc4cd40d3854a0f74069899b136e255c4ca876b070a074c9ca82a79032204405d83c103de07ac0f68ef11e523d440ff82af055a0d644c793f9034e055635195c081a70a940aa80d2840326141c2896282ab0f740a9c95b1b69034e06983dd02a6256c49b415381a6054c4ad895082a7034c9ca8813116a054cb0080c30a4624fa0a9c76b01a60a940f6815328e21cc20a9c1ed0e0a24cc061829e81a70a941ee80bb03c205cc6da80d30ace22fc0d1815702aa054c502896311c236fc2938815103220443fd87b722ca0a9c39e87010dfe0ad415981ff0406080413189e30fc243544e5878b11160ca40f9869106010a9e0f688e50c0e0a9c0508180917f0f7415281731b6a034c0f588bf1032233c6df8a050e0a1da40e685270e5e4ca434589e72cea28da45fc7b707ba0a940b98db501a6159c0f696172755159e4cd89951b7e055c29388190f6e335a069c3dd054a05cc6da89b71442034c0f682a11f12113c7c040d382ae0f7451d81cb0ace280428d8a71117e293c0698489123224be05f957e917f10f482485372095034e05d80d30c5a0f040f781eb25ee368442481271036273c18f4567930a02ec0f5964c854b0a944c289df140207bc0f6837302ca254405d81ff07ba28ec0f583951de10a960f781ed06e605941ee82a50ace0e5c49b456787460a961ee80bb054a159c0ff88bf12ad0a960f781ed06e605941ba86fd13be158c4f3898f13ea24bc0e585210549159e0f58e5d03de3c140f6837302ca0dd437e89df0ac60f742b388bf065a0bc47848f1706a61bb449848bf83de07b41b981650ac6259c4ba891f0ed6072c45f42a5ade60a9496448e583964b222b3c99b12ae26a449383310a420bc447243dd83de07b41ee82cd2e0627844ab856706ea1d144ed456787ba0b344f080bb0ace5c0c4ab81ff03de07ac4ca89cd05963c122b3c5530ac20f7498382cd0c42275c2b3434383de07ac1a149e18aa615841ee9307059a18844de49df83de07ac0f6837506e61d3caa949d193625b8c4ca49bd83da3ce22b3c1ed1e72263a1eec56706960f744a7c56503de154cad843dd869a0f722b3c94f137a27442b381eb2d865b446eb49dd93ae24ba4e8c94f0ace09fc05d81ed11ce25e44c281d10c5212344e8896313ba247c0ec89df19f60a9491e49df8a2a14644ba81672df5277638281ed0722149c0ab8d8724b20a9630382a493a3123446f80bb03de07840f68a130f5636f448f49bd8aca07bc2a996c30d32052c749494f8176154c2b081eb03da253c3108f3912ae26dc47589ad0ed2074424692d11b7a249c8d289bd07c9253e3be894f13b6255a1a1c3430641253e4a789d093af07bc0f5974c929f273405d81ef004207ac0f6801314260dd41b980c50e9e06cc4a7832713ae26140ff8a0093af02ec4eb83a503fe24ba4edc0bb0aca07bc2a981eb136e0774b6183df13621a641a0868b131e) (q (ReplayFast.packedGroup 6 0x7ac0058a09132a0834508956513c60a940ae86a9143a075c4b181ff03e23962152c703142a059c42b420d81a60ea41d6817300162824106815d0dfa1c0c50a84cf0aca009429691b91a89083635386b1143a0d0c4f1415d817618b43b481d107822234448888f10f21e9c3f88847196e4c3c8ec802b02b9002e05d81ed0016267c0adc2571e61002e382876901760f040f781eb0c5a002c3f7888f1612095c0ad89a52aca263c4d6967d03ae255a0adc5650aa615842ad86a70d62565c1a1898e801702ec31687050ed2074406683c111021eb44238cb72b6a4c3c8ec92f7256200ac024800b02b6135444887f102b9056e898840f0b2e507a005c3eb010e034c1be80bb03c220d441787a5001620ec056815b284a392c95f419b81a60df405d83c103de07ac48088eb11ea18b43b4870504ae2c243f787e90fda220442388070e864ac4ab792bf0596066c478853f2aca13ea0aac94901a60df40aa88fb24a2147448c4155855a28ec52780bb01a60df43bb929b272a20643d6881d005620448b2884724a2588c31692f725622c2491a808702aa13dc0aec9d10419055602483eb01a60df49ca881b0eee074405d80cd0782078444884d5226220d4417800b107650940ae851702aa0a944f642ad817603340f781eb133607443b48791144a0ab44f3862d059a55944b38a2b139614fc2368879108258924e5c1eb03de559451589cb09da0d2451b484183d63c5411682310bba533451b479181a60df405d939524a2206440885230a321eb44239165103a28fc106c061017607ac97b92b1161248d4a1288410f22454c106499b8176034c1be876913364e54928929b1032204429185190f5a211c8b2881d005628fc4e8d2f725622c24b3e9425297621024cdc1d101a60df405d8a2513a228141d58563133628bc9ea93b510f221fc8b290cd16120a2c98749d186aa034c1d883578c3a0d5a166c0bb078207bc0f59565059a28ac51b84ed0d4e487cab549ad936e27444c7494994d6252405d8a4901a60df453b876914da28cc1d683a9135a2864382825716121fa445a897514b129b653b80d306fa49442918a5894d724445248a7701a60df49c48527014e49444d68a33074e54dc50c4a69849a255a533d24311e90056314801494cb160c34f45d1a8f61bc42e88a638b021882530c05b1a69297e2eb85cb0ad12976053929894b7148c5eb4603813a180c13c4a5785c63a4a52ac0e3005129460e89606949b0dec0e282b72421292e24681d12449291e2c186750dda1a72521c4df1b2e1aec1704a4190b22282379c7570e921bca057c121015d28f627496228fab02c407e45c38faa08322e0c5a303d6160c37490f92d1a18042b445418b8615042e045a58b4a59b244bc339112e4fea001c0032cd128e6001973a9463000cb9f4a2980064d72513c0032d51176600185d88127000c049470d80061c32511c0032d6505ae001816a9437000cb33416180060582509c0032cf5283e00192b28ba3000c2e84a0b800654c2503c0032c19280e0018cfc93ff000c69f49fb800634e2036c00300d927de001933c80eb000c03a49f580064b024f9c003227918f6001863c93df000c9d449eb80064c22027c003009d27a6001931c93cb000c88f49e18006456a4efc003226504de001813693b7000c86449d98006432a014c003005115a600185688c231c8c30849cf9ec20bc47ea49cd85e23c024dec1eb133b0f9484f49099212074ca8d497b8ef225ea4bbc4ed2c4525d634985230e5d25be2bb914092b723c424489ea929f1d4432f435983de07ac1a98359128114ee0e6853a929b18a451449479a4e4b2a431c1d310c50c4609483109013159440449419b66034a2b3c5650acd246e0b4891a927f1ddcafb49319a523422496c77d225124ae3bb8f3691cb000c15580bb23e923460e691e2919f1484aba48c786523c3245fc5fd222120de19c95e290131af4aef47e783de575a398c769278d1a461df93808acf1af48b4450186fe57f21eec0e32a950f3e91b953486b31d3c193432183fe27f2185c3f51cb239ec1168dc8860f58f474242c783de07acab289a50aca154c2b0855b09da0d6206dc0db0fad0abe70f82811c150a9e03f82c684bb4e548b382b482ab02ec1e081ef03d61ddc9ca88191022069c0aa888c82bf18a43b991830fce287a069c0bb01a6057c12b81ed060e3ca20cfc8fb091228920afc2af054e057c2918a0c82bf034c0f6856707ba0abc0cf8a0502be0c1c1538f890a5a28540e992c4833f0c1c06980bb03da09720afc2af060e034c05d81ed02be4bec499415f82be0abc18382a701a60f7405d819f140a095c0ab92cd1016202440287b70fda231cb4488d111f628cc8608b091449067e18382a701a602ec6df88191022204c3db9165100a1f94966830b033e0a2c0c0419f854e36fc40988b5033e0c1c15394b10d0a25da185c15f055e0c1c069827f0176154c2b081ed1e8a2c24504830b1e8e0a5431090c113b10c2e15782a701a609fc01081ed002618347088a19018a1144b8c415f855e0c1c15380d307ba02ec0f6815f0d220f7406982a7060e0abc0af80bb03da0f3c502825d84ae3d140cfc30b08b60c820afc0bb126e2514499870304ae4a240af819f101620244028949101e1fb4408850116120974218971912751a465178a150ed6) (ReplayFast.packedGroup 6 0x5e44eb88f082f35b8c675891482bb0224488817906ae05e447d89191202022448881d311d623ec3b5815d11ea158c4c4890d0e8a1d4428c88fb0ed6034c1be83d3102622d49f488ee82f3238c2ac891911f61dac069837d02f2158c486870302b255cc482415d81a60df405d8257272e0f4a044c9a3001702ec005815d03ae02240e880cd0ee618a4424884325d21fc43d788a723060ad407980f127fa193c023802b0bde15b411886131142057e3cc80668113002c0ae81d7149e074405d87730c52493c67a815f0686022491e924509ee13e4186408981760d8c219843507d603340f0820122f6292c67d8ce910f200ac024856d0b2621b4309911911361c1c044849b09fd080605d836303a2146c27b84f904024c3c12e90cd10fe5532100c3eb03a202ec06687730c52034c1be83c1059a531caa6846d0ada21e4968802b00924594402888d28ca080415a42cd880e1dcc05d8629078207bc0f583f30c9e439c45888a70d4613549be9165024e0b3415a43f38b6215b42c989bd21da226c450889d0f061e8c3c2941b0b7e0004276840e86c710d40e880cd0ee618a48c192b50fde459444087ad114e5c4c07993fd0c9e00ac2b69468868713cc0eb81d100161dcc05d8565004a07b44e192fd0a7a13dc27c84f504ba0c34148828b096639ca186c407017618a41e081ef03d64f3c32692ff11621a8c26a937d024e0b36186832709ca27c212ec1d1017603343b9862907824c3c4d987bf0f4e16c426b9165111a26f415a830d0b85057e0eb800b02ba293c92781d1017603343b9862902be1fbc4589183056a4ff432785950b6215b412e9425059a20f441c89c325fa21d43c2853d137a14ac27785be84bb02ec06686290fde0ad467a804b2306493c045877311624ff4327856d07d60974166d47721b2509212ec173017618a43b988b10c9e15b42d885ef0fde0ad41e081ef00420784009827f05160a1406292e11c1a26f4336866b111d057e05d8a4f03a203343d680f101e61dcc440853d2ce20f049278cf5010e097426b84e9034e05d4295887310565a9ca12815e84bb0334314825d114e45948c182b5284a4384898425d8c524ff432796a721c2503a0ebc91902bb002c069837d04ba057428e89a682bb02ec47d81d711c636f443f88ad11b623ac0ae953711e909760058773017618a432180d306fa03340e8825d06c6193492283f3276a22c445387ad108e4594079802b06860b3411289bd19d65b421a1c0bb144a272c4e889e6859b07440058773017609741b183f3019a18a432688b10f5a03cc01588a722ca211c050923d0a4e034c1be93b5248a190c2a9856103da0b343108e6d01760d0c16389d1131d0b360e8877301760d8c1f980cd0c52193445887ad01e600ac4539165108e48f429380d306fa4ed492293cf04fe0eb4166834327f233d44e884d50b850d8e1b1860d0c0e02ec2938cfb0142033452580610c5253242d881d10ee636f496881eb2bba29a21b1c60d017618a4066877306860d8c93680bb019a18a40e883630fde0ad48c186090c1618343b981eb0b6213ec42487af01e603c40308231008e100412688de89f702ec066862906c61fbc15a91830c12182c3068773078207849278cf507d6022c02584fb046210049878cfb0f4e146438e888d25c21ab435585c289f702ec3f79183249e022c1f580cd0c520ad42ca85b10c12182c3b983c103c2292c28c871d137a5094970888f10721a9444a44019016034c1be80bb07820784015823128ca506c382879d111e022410043638c1218340e888810f5a211c9ea80f301e200ac927808721f90d0e069893b144a0eb44cf42a58c16183431481d1019a1dcc1e08819102222043d691652ce214f407980f123060ad438e802b046202142ca82a51119097605d800b0c5203343b980d306fa0f04b50966327ea269cb11939504ba1834305871d1032204440b888d0f5a45944568599103a460c4a6802b04620214152c6cb0f3d075e06980bb075a0ea453388ea82b702ec066862901a60df40ad419bada226f20bcc3b301a5056eb31896527e9002e005815b0336075c13f80bb019a034c1be81d1059a0a940bc83a71412288431685271b7a57c443c887b22ca210c8b092f725524e2491a80a3014a238405d81e100961e2c3f0918d161105e6069837d140a158c5178a3b02b205e2152c0d306fa4944293851b0a4a0a9450642cd81a60df44998563074e254449b836324a10ab68b0968883af00840058013018a066c0ad80d306fa07b40e881d7124e24cc2b1894512a2191c9da41d783a202ec0eb820d014e4b643d490cd22c221fc6de82a5055a149450642ad81a60df40c042a58ac629c2106c9950ac626a20ebc0d306fa05640eb8179136d075e0e880d306fa02ec053840125b1066e0ad800b01a60df447188f50ac624340ac891902f31da4ba4415d8ac624340ac80d306fa0e9c47d87772e91056e005815b1156238a0adc15b00162524069837d017603340e8819b0c3a577405080f10f4e1ea48b2916102ba055c0bc415d879602ec49d815d2cfa27720cdc00b29ca034a0aec93727de247a0adc00b01a60d541db415593ae263a005c0d3017607b40aa83ad0752002c4db815b1441002e069815507520eb44a4802101760aac00d80e70336034c1d483ad03b20f0c0b980bb03de)))) (q (q (ReplayFast.packedGroup 6 0x18c35481090622033c0e887ba89f7011c03180ef1a3503f617c84d7020235b422b8cf30296347c04084bb01f913dea5c8d1d1b760be46c944d7837e354226ac1131b4d096600f827a836306c41768d0a838704046b691a91ae2020457c8d1d19e6347c22b8d150972052c66a825927b906c62508d5481fb335467981011ada070c0d885350892107468d80fd1a32345c077949a8937052c66a43d39b2a04046b694b91b26020457c8d1319f2115c6c684b90296531467141bf89ae126c1e98039065206fc19b833b0eb21d2c08986f509ee135227ccd1d09a21d4a27bc1011ada1d2c29981b1024a06541ef8c9109d2325a1e9c1bf020235b427c82f7046633c20dfc4d707a6348c27b87532972347419481bf0e9614cc0d8875909aa1bd426886d328162f521e9c4d707a5128608092b71ad9126e24d84a11b05135e1948759037e135c19186770e961d6434d8a650df113e669182f5256e344a27bc1011ada0ca43ac81bf03fa0c9426b853107a6348c17a94b51a25135e19481011ada42bc95b8d791a1e0b9c68944d59b820bdc68f44b5850a51da250c2f71a1d126e17582e91a4511e62d0841a88db13442078831281110de15482a304da0eca21ac34f076510ce18a9368881f1344898440189a236221fcc5f9053218821f9c0ef22850026b53800909410fc62e7856887cb2d8c2768b6884b307f412c823119a9040608083f107ca539a1f8c5170a621494a7d43e5820214c42938b6487c3189c2438773249e456450f435b819e189c30691fa837301c40144101837206440e181b102020d6c6b343d385ee35da1b1c1d309da1a9c44b41b98a2a06c40dc85310332030c1b183cb8796305428c8c0e8797148c28b8c1e86c70d8c6c883cb0a46145c3a581b10a620e4c1f08c98879706c41b18d910e960f2c28c839307c2324a1e5c531074232fa1b1c51503724f841adc53506b6145c28c8ca909122c1a1adc5310a6a0d64244843686b32c34580435783a6398a190c047009212d2186c4ef23a90c1634985290e5d0b36358955a854f185c30d8568854b4e3cb3a90ae8517244ca3c4201948604e427041e18d9e0fe44128821114a1e142a34155902e22b43b38629091a5a849fe82a50c9d0226053938680170784100895303ae0b34186828b00160224319865d060a05544c2868b1f9505560f0820112a6075c18682a7011202ec0ff861d140205543459364861b02ec190897e860b07844a981d7059a002c05d81ef03da13b42778305267604d439c874f036a0dec4f681ff12c65b8c4c24305817627c40ff8970859b0b342d8820101a60df40f781eb2aca476c4eb813306520c9c351830511f6242448a43058266275c0f581ef23b6254c005808906ae18cc145865d060a0c34077814b04b90c1610081e101a60a741ac428b84020784044895303de07ac3a3877d05150b3610081e100160224319895303de07ac32f92c70e8e0a2e92d82a68403002c1f8808883c302240f585e12bf1066e7078e4505e238fa0afc1ef03d6476c4c7415ba24200b40af87cc811302240ad819b03c2239cb6883ca83c307acafc80891222066c19480d306fa056c48a834b11f6530440a88bd1022254c0eb82250eda02ec31485b1048e097432483450652245446e80bb0782078447886a9040e223436c80690bd61994346955c833702240ad835b03d624e4473415b8112254c05d81ef238623c40eb828b03fe08041a888e6811307bc0f5815b059a02244fe91db068a066c4bf408986c6056c0f781eb060a55948ed83452da226f4069837d12ce25c40448976879707ac1f2430586c6254c0eb82cd02b6034c1be80bb03d6279c4fc82a7039e0ce41e68225102e01fc456825d049a011c18285b112990d8e166895313ae27e42468356859b0b340ad89530176075c0ff828b04020d2c4bf96d1051608041a580bb03ae07fc0f7802500260d8c16589630fee04921b1cf651ec21b3c7ae428b83ae07bc145435783de0d0e7ac8fbb05e23a12166c95302b60c0c15380bb03ae08140ff800b08d207bc0f5807f04ba093418282cd1d090c360f7977c860b03bc4a981d7001611a406981ef004a0b348928e0a859b00b403387930f361e0c41494ef28f20b341788f55083a3d4a166cfa5083a3e6a153c353173a08020adc2a702b50a2e1828f6505ee39e20adc95319d6075c0f791c30176056c04481ff091a27e20adc0bb019a034c1be830d03fe279c4fc81cf059a18a40ad938d1cb64fd4145898e861b02ec06680d306fa259c4bc81cf059a18a40ad938d1cb64fd4145895683af07bc0f581d6859b0cdc195895e84bb07bc010425788f2117a100c1ef033f3dec73d82f11e9d05e60e880f082bb1dcc327408992f21234473400b92a6002a010cdc926ea377a005c15d001602ec01080891206067c0f781eb27de275c0bc895b03fe075e77689cd1cb1057601080890016240c0ae802100160f2c4a086fd01a60df42448a4f147e1ddc9ca92c312e905761ab815c82f312244b5415d80420f2c00580d306fa05740bc861d09124e5440c87b72bba02846738a450ac60eca0bcc0210016122449d415d87960ee4069402182ba022448893ef02ba246405d89010016034c0f7801b004215840f5855b11ce05e447a8563074e111c47581f11d06396423581ff1d0223c4ab2841a82f3) (ReplayFast.packedGroup 6 0x14645b84a498eae1d2437a4a458e1e1c4c2ec411f823e4422521c5a12d3527f61e284f70a3a27f20dec75b037a1392302c605144528fe387837a930b26143564a3b94261bc251bc52716b128ce2c38a2f8ea61882515c7152a451e463a786048ac31dec3c845538ac2154c310434d869a094a512c4410fad077e1db81df2ace02c405c9327129e4b1c081837b23ba035c0f78028929f1d144a74a219c9e1b447294a1f803e039a260c8f7098128763e8821a943751141704a199412246a508d42b035a284250ad55109592846abb85550cc928364d384f694131d3c1b4832292cf0f2416090df00aa28024b2c0550441020610c82ab01760f241b2827106d604dc04046b1802e25921ebc3d70d6102de05b8966940b09fc1dc4a018a6a0882100d135040117d62fa89fd8e1e15a24b2c00d12c90d7e1af86bf0ad127e635489f3865e52924f8c55d04f527b620b85ae93cf0744528873b1af9278e5838b0515aa5b8c57049dda6a647c24ebc5170a4632621acc3590a2e146458349d18e2615a24e6c1dd0c91272e2438af6937b426c84a45038a0653824d6ce410d9e390a0cbc19721e126a6b9b8460934f1b0435e8568934b0aac05d83c904e20dac4ed81c493471c344cfc16b0a2117fe2ff84f6933719ac34e46e58dca1bac27b49958d8a13da4c7c4f706f616643624989813236b24c2c36b038925e60d781c1020525de04a80e692e325c44bb90610da641524bbc6d10daa41624b8d009200e1b3c801496f8e8a0dda4b5c1fd1a4e166418e87530ad1259e1108161026e07124b2c0191435258e2bb95171171129e253852e92bf034c06c8a390c6a494c99385592e21256e12191d280b3024402c93408ec318d46b0803714360f2406997110ec205a409b811712160ddc3a2865e909f50041cc839b1651062e427848e80b30244130818b00b2158a4a9c1d510ad2546089888a85b70b6c2b4494981b24a0a4a2c0b908b227ac49dd0c30851244e06989129273011c4b74937829a05140474933829a05140e2491f868a50ba48cc315285d2456023859528610b56ad989fa84eb00dc0288d7b0122155416a8274922727bc1bc49118ef2197c3ab90fa921b528c37b858714250b560698029044605a416a8906921305840e24905822600a2394c7230e523e3a26cc4e90fbe4c6c26c490382b21c0c9a349018b16504a47dc70d0f1123d674890b71fad23c6b1a8fb891df05ac28748eb84da1812473c70d0a15238e3a387570cb91d563aa851091c33cb47d148df9d163cd41428fce91bb4eec7bc48dba2461842455c9d909c1060e2f681829143026c04b8646836318bc0d848979d96420c1788ff2912b38cc74282831e61222e2cc82e090770be41768ff88f1317fc22345498e1a14421f5c3c5100213da004ce911d063a3c72c8e8b1d0e07942ba85ed07d613d4333888b0a9220ec3c48008911f0a3c43ac28d1ca121ce1a7877b0de921ae17982e91ea121260b68169005121068b69500907b1a4c2778523212520e61e38133038920d66d783749063076c06c81c4900f288c37047f3a39617e423047f186ca46223f4c6890a5252c23e8c05900aa07121f9c02f07e51f262b790d28f7f19240c281c48f770cac6dc47af81ca45d2358c3c306360c6435887a9813207123cfc705072221ba3ccce911faa08dc6fb47918d6e1be209fc6c3027e549cb96802900ea05b40e24081810229323c5c08114c1170604085c08b4b02042d2476181024c123acc0812b0d1d4e04097448a130204284474b81024612383c0812ea11ac604097308007020400146ad8102573a355c0812db11a9604093608233020408c468d81025a5a33cc0811a05023e040808e8cdb020433c466b81025a32332c0812145198604095208c9302046d1464781024412316c0811a49184e0408d8e8b330204979459781024eba2b1c08113e5013e040804e8ab3020497a4545810245da130c08104c114d604091c08a6702048a3453181021fca295c08121f11476040913689ff020487744fb8102198227cc08121d113de0408760838b02040e244d79a5e3ad2260d011179d12860ab8705268d126e2a28438848b0144122927a87f30e748a243d380621f22190d4fd08d653b4417431182b25d22105c4270b421792104c54f0bc9070e2ae84468363185c32e408189420202080c291282d020e2c383f88103135c0a5808309ae06c40808d6d0386337c33b8113282a3344b4a8080838708240e181b1020235b40408d7f2b7234020e1c2090106135c0e182091ae2020c57c82310416135c0d8857307a633dc18885bf112622643e887cf236a4484181828f29ed0c46118832109ae06c429988f7068a42bc0ad828f1b010826041858309ae1bb40d8938f1a9906fe25c92b8810735dc0418d5481fb00b4023822900cd020e27b866709ae06c417c8d0f01fa34542bd84c1010635c468f814b0d9e3354104939d1a42209439294d4810713dc17c80fd1a2a06c468784d71a3e0c4440f8783037e341412185a3062a4714041431189ae4e7424d41bf85f2347c27b80830842103c68b410984865272041c2f919aa13dc17c80fd1a2a00bc26081b11a1e044c66786672972135c0df81011ada14cca0a8cf31a3e4e7440f8829104a1e0c429879b10d613ec3a98d0509f201248ce831514a6319424f840b0106)) (q (ReplayFast.packedGroup 6 0x1d3c302407d80fa02dc2748c1880fb01f4609413f878e04fa116cd270a6a08b41138cd28d8b3744602833117e114d66938ce10452344228ec4ed2ac22e1a13ad3db096228aa0ebc1fd043a349c29a40b789de01f62768c0c80df15542ae86c50a390016002827500de4c9c32a85812afe075c98385c712be36dc4898831000a55fc0eb82750b0201bc32a85c712be36dc03e864301d23ca47c180b71bc639f420e934d16c603e61148ef080df09d407c9253048a55fc002803703ae4c1c069806f0b8e10842298945017a02c41538a4f070125167948f831de23dfc2f88f8084eb01ecabf81d7000a01f413f894f264e09d42fc8db719de02448f6894506ed09d603d9327129e55fc0eb930700fa190c07492532c720de413a8831817a0e0213ace7d1bc62d942b9802d269a20c477840f9aafe03e40eb800504fe36dc13a91ec816f114c7bf80b71f0127ae1bb827113d5105e20b841913451d560b5850c836f06dc3aa4b4da79a2c7a470c07b085d077e1708db083af075c13f807b11c24b1c8ab80ff2b4a077a529c5250a462ca226bc4d72781077e05e81de93db1a34b4d85688d7f1afc4f64a05844e3c924b1cb9f06662eda4a4ce3d05073a441418f3a83af17740eb493994260faa12ece851dea089c7b741d7aafe02f4002957f11c201ec90191571b6e194c32a83c314a609fc2c080e9076e116405c8617239e171c03a81ef04ba075c0239141122b39fc7cd82f11ea52386abf80bd1409237e7798de4911f3c9c7b78eef1eda17c47b5484d9c5e39fc1418f2a800b001432d484b8a2e2dca02dc05b026a106a418c2311229179e70b888f1c8d166e2a59208894f026c0b58446800b17740024081807a282a002c0051d1e020403e84a712924d32253c0e9000a020420e84211f3237d477f818b8afe08a4a8f40b788d6123cb578e1a810300147d1957f1d1e3ee432180e90102108c6fa802d009211347d6846b091e59144284081800a3e64040894900fa166a040c0051f7203a4321827f1d1e51e4410884d091e11ac7d691ed0c06237a002c18b00fa00149a68421264e571ca1c925322ae430c2e985c704fe02043f191cb05ae56f2040c18b00fa00149a68421287255fc31a8d6100ba10740f585c72e32106cb6780b908ba129c0144005831601f42f380b7084655fc040864301d23a147408dc9089a01240028e82816f09fc05b80811d0a190c0748b4d00f63722040c081031601f42f3d2530b3749ec00c8017001a07ac03640818316171c040842303fa349c03e932703560ed60ed80f79062484a040c27f010202de4a48602810303a4321828f0102062c03d80b701ee09fcabf80bd0122574c44183b881ef3dfc7c089631ef902de6f48de7183e3792040c18b0af2171c07480811f2237acb238f9c810309fcabf80912ba6220c0fe8d2703d601f401b80f901ee091448586b12b8e212c04080b70769062e470957f0b3610742f3818b1cd217bc2268c6091c3166c20e85e7060e062e8f6827f0c8603a43018e831d0a39640c58e808bcf0a142cd841d2afe190c07485e7060e3ba4470818b089a3cba2f3c59b084601f420e81ab11c61394147957f23da09fc32180e92b4a180c44185e729ae3dfc7c0818b1de1179e8a984c11f65166e2cd8bd50bce03a45b889391cb1166e2f3859b181e237eabf885508a214dc46f4c0f97aa179c2cd8e6f1cd259042108c6097ab179c0748c0f050a179c5ea84211bb92f56abf85e7050a3ba42cd864301d22384799818b0a6e3cbc22888de8bcf179c03d8dc91cfe15dc07494c31cb12d3673f8e8112c63a0a0c5d4fd08d6062a2f3c59b2afe179c147827f23da569444180e9169a2f54a6b8f7c969b3be477885372a5e3bea2f3d57f0b3609fc8f695a5110601ec5a68def0a6e54bc6f8459b860e3a14abf827f23da50446bd85e70b3603a46f58ef50452011ca558f908b3702440f6842100de3a147c88ef51f3a212c0f194790af20f9c2cd8365144e207c4438f590cde3ec2630ce5911c2318474145f18be23186045846b28ce53f260fc46b2a2e51e2607c2851dd22dc45eac047045252aa5a6cdc91bea0a3c6f1484b9d0a3e0c1478fb8871b13e40144381871a0e045a6838f16bd0016235848f10962144415879b000a018a4b1c46b12c521d682b88751db52f2618d89fc83ef40c40fb8ea4895f468c2574b71a13a3e625b2ce7d1f16378c11b8b6496a7167c362467d8cfa09da1c0c38107362d4a1c6c399074a0e3463b407d80fa17846a4807d16d317842174b659cfa3e2c6f18f7f0ae600b4a354b639cfa3bc46f1962d1ef91d867e4828f1d1109d63b08274855f39f44358f6685033a141408f30851b0e4c1cf83a116bd0a1e9cf82af051a0a1c73448cb919639f471682911f192d662b8856d1f312c361918af90e8e1d5c8624499811e126257fc5f70fad2be64d3832295ef077496d4ae1934e4a7256ac1bb0c2a0b1253ec0992a1129ee13d96930b4619f253bc9a908cd29d60ee83c32276462c52841d983b24b6a539ca51049129c604c827a94df130442a40758ad24a5403a4a6d8ede0734aa04a6b9b4a12a48974a69a26a28aa533c7130e1e297a530c06f252d01b60368075240515ee2bd857f297a3b9a4e8c37b0e1e2742529c583133529462d1866485730ae41244a4fa52a00a2526cccb0a4e) (q (ReplayFast.packedGroup 6 0x34e47bb4d5182d6144a6a6c70d0a1d35263228fce99fb3a0472c8cfd1cf134feb99934c9a333ecc68c8fc69a7b0b8cad98678996b2c442448cb48bab4ae473d4117822e175269cc6451ef117c67d28f011e7617c47d7474d8eb61d3437c4d358ae64b9a682c2a31a0a0aa2697ce6d06ca232a694cd45076533de2c38cf69a4b39f495c8f7c9a471bb49054d218a060a8a68fc69f0bff56cc33545fb8bf617fa68ecb67091a2a3268dcbcd091a2a8268cc6451f91345e0898e929a2b0bbc17c8e969a2723cc2b994969a233a14687cfbb1a170bdc7b74d0584ca0eca49ece89127a3d72681c4c5096e3f0a680ce831eae0bc47d7475d88fe11f49d281ad03761d7267ec46d1d0d335e66b8ab699f3123424395ed15d533deb7f862099e7231c57d49ed878e1ae43a946518ca227b2506c3c7141933c6ba993a499c74d34212421984d2086264bc035192d1fce2aa854d0fe51b06360928099c33de47b786451eed337e1788f588de31d3c3a286f099af12346084cd58eae1d443418a0299a71234557450388c2140c23342098aae0822668c4bd21152eb65d692e317712eb65d68bb9070a2f42665d0bb19963e542648fc4999f3e3c2628f889997131c2628f96997f3bd47ce8f5908da3ec265bcd411ab617c46af4caf8a9e1882463c8c72c4e3ddc3678f7a99575ac422f4b6196c212245474ca9aa565cbc246952a9933280c2414c978066382a632c21713ed086610c85688d8b269c3624b518b722d42630d34d0b5a0f3a604cab70912302260fd41b015a021c7974a75848a29d202cd42b00b10fae3bc83ea94bb0e6452e4a398a525602167c4eb059d0c161d183049367121c4d949758ed225d211fc1ad047d0ed66028a38851b0a341da4b658e8e2d920cbc297032d284615b8a10908316b442042d58ca60b5225ac57909691f5606a87d494534fcc51449e1980a27822e2c5c51a9d293e33f8a4e983307348e3430d8ede0c32153c005054d303e245924e800b00140054c05ab22002a50bc1c9142d134e29084d297e7517c0354bd5874655ca5cfc1652ded2dce3b6923e96c7147cad14b579c4a365a399c7650e652c7614894528cc30e2c9af45f38be61982586c48126992be61dc828694db3e7c7998fb31f5217c477c4a0fa212086443b49e9973a274a3b0c7611f0d1f8e3f1846093ab4f8c07342db9cfe3e641488e2e82d305a416d49b79d023a0c72c8e850be239a23f9c55d0fe526c617c82ef1d390c8e19195a7026d255e06989f492272be40f5831e917f0a8cb05827c9107324c1d18b56900746ec28946c5ab4e283a30ac91b0765177e33684e285b7034c16d83788bab046c0e245c59a4e089c684416d803e05b46b94535a6220602036c07b00d90b6e13682db06ed12a6280972887eb19b4473435f93b2138a05fcb63232902e604c827c815f37c477d82291d1501e601284a8800b001405f960280eb56b458e406dabb6001600280b900ea01e409995b7240603fc06a803d00da044c2e28b0c800b02e403a8079015e076cb7580052a0e1de42ef835f04a101d6002807501725bac5c080af07ea14d42e4c339171914d605c86b921f50fd603a800501725bac5c080af01af0cac5be40af817214d403c95b707ea17542e481db240603fc993897901aa035c06c80af007a428412489e9022619942e2c61711c64a7229ac0750a6a00145c680b912ae0fd42d881db00f645745308b87015e13b458a8831170910a64dd81350842053a1afd2150cbe1714ae6420d8bba196a09fc35f09ed02e609f80b90482090c1a2920301b2083205cc13f0852168c05c4429827e01ec05c85ad085117160fe8d2700a24c9c3e8420da85e10a209fc075000a04fc9f78b8f000a4fbc03a930710062e341a08b7d2dc62dfc1d48b150d520df4002807529b22e1209fc20d0bc214d403a8005171e0d4c5c08b8d000a01d44ab81db23da55fc5308363170e00f409f420d841a01e4126420d80ea001432d8607129e47b4abf807b014236dc9d393270772397c1bc820c8a6b17741fac65b2afe116447043b58a6a566c603420d971e2e0458a8b7f0ed64a3207bcff705b901d6112807b122601d42d1963101ed057eb1883b480eb01ec03a822d2dd61714002820d0d8a0c0c0af81db2afe06ac530808f007a241418f420d87ea39ea03ac91300f6089403a85a30c2a03de0fe8d2703b64c9c07b40b983b6592c941407580ea076cabf8a6101720832163c3c70caa185c15389a70b320c9a106c22523da171403d81db000a58fc163813f00f902f673e89d51de101d6106807b23da244c0ed957f250655b42e393270356571c5b99307110622fc31780b9017a0edc03a81ef06f508368f6807b122603fc6db80a12406160430385c5000a171c5b9930706fa02e430b80bd076e0d5403a820d136e26c4536892696e717141128352922701ec9028b73044a4d3403d84288b8b01ec1128b9f17aa1714b18891323612f5603d891309ad2ede31a85a6922708945cf834912252e7e2ee8b7380f6375a5b2c1eb0e9e269c2994b638e9e0d7a53dc33b066e3012527c36905bd257e3e8821e928b174c2b447e38fc6564c8e544299a9210a249cc3b91ecd244e3bc81eb2dd2494c31a967f2e6a4854862893914f520c63b7868f0dba0c32302c39117e50e0e1c194728a6b0e5c1ca8b3e816f) (ReplayFast.packedGroup 6 0x2fc0d7817719d6057c005883711aa1f8c0ea8123029e281c2208a0a8fc720dc57c8260850317dc5314177835e02fc00a946316ba057c8c5828119d603ec005883702ee07544a98123029e04c450384790896109a0bbc8370c0e16c457c8b8b152a2e0c5c087e3162a192c0bb80f4906f1604676428196ba480c00589b3017e0054675815f19522d746db80a10b621f8c14083b91f0506be05f80150b622d740af918b035e33ac41b923713d203ec7368b8b152a2e045bd848d03a218a44a694c9116222cc28a87ad10364d9c931837d02ee4c5c58a49e996ba480c46ac00b13664d0400f90a0906f005467581af017e16c45ae815f106e03ec7368ca917162a545c18b810fc61dcc0e88627019e48cc674802b0c9e235445888b3108e206c60792632896532c6a1483796ba480c41b49b383aa02cc040483782be02fc65480a1035e16c418387e397162a544d98b82835f2d740f68dc11b6e20dc0ea8123141602743f18b5d1b8236dc05f81af02be32a447883af1f6520de5ae8dc11b6e005467580bf02be09841dc88ca8fc711fc39cc41d08c1147674294171f210ebe5c384e9170906be05f801528c62d740af8135236206ba130cb8117162a5458a96a1171d06be0f685d70e7214ac5f940bf8bba00560af8d7f017e00548fb921923d6167c942822c817f00541d78d7f16ba057c0369239017e4004ab081af15f236ca0d7d001035d02fe6bf815f017e08b20d7cb5d00da194c22987d7035d08b62608b9d1ee506bea6d84792bd502fe00a86530caa160409a915d148606bc036800b054e185c05f4015875e35fc0af801500b346c409981351b69005602c83af1afe16c45ae815f23160054800822d1cda36bc41b422d8b6202841168a6f171a2e1c5c58a95136613b4a638b83246e2dea116c2092ac244243f190de802b35fc02c83af0b622d740af822d1b6a45740e381af03aa536c16182bf13d22e345c08b7d17162a545bd848d0666005202cc3af16ba057c321923904c201647368b8d0a3a3ccc7e48e891b9638d202ccb5d04c2400402c8dcd91c64a12130cd7f075e190c0af8db504c239b45c68b8116fa0ccc7bc8e7b1c563c9c6e5c5ef163936d64f48b8d17022df45c3833309da3dca130c03d16ba01b409a915d035e098400f915d03aa04921d7c3af1b825bb46da4dc183da2d7407d8dbba36200f404889da9b6b0ebc6bf85b116ba057c6db822d200236bc6da8837971a2e045c38b1509da1a9c41b4db589824ee26d7c13323d617942c18738845b35fc0af8db523d617942c2822d171a2e045be83330f691ce639c8ca91a210ebe0f685c70ba636ec1e38133075e17e432a86530ad2166448943af9b7636bc5ae806d1b6e35fc800806d02be238c6d983af253936ee0368b5d1b6e36bc6bf815f173a3dcc6f08e2b1ede03bc4874db59afe36d26dbc1ed007a0244a0e89db04c136d60af822d1b672e345c38a9509da34b26d7c06d16ba45740d781d5268636bc2e985c703da17e432a86530ad202fe33680be9b5f04d439c88e309ca465420e85029aff057c0ee915f229e1df410484c1242e58ba63acb8d065e2df25aec1ad245520f65c7883d170927aeb908aa880b301b4a6d8059247249ea0afc4d702be36021d7c8cb1a5e0eba0afc30b0b4658c40a781d522fe057a2e0ce6d00f908b65ce88dc82bf0c2c2d19631029e07540d6822d03d636bcb48927b02be470c2eb85c11afe29222e0d0df0b820ee41dad0a916ba31d47c7415f861649ecb4885a32c62053c0d6918b076a08248fb8da102be437c91b8757253a1f8c7368db32d9e1184a4084668fc71d4489395f482bf0c2c2d183b50bca160c6d08daf231608b40af91f704125a44b18814f035a01643f189ea9b67365c03e49eb88c2119ca4090ff00f91f8e46e82db11ea1b4c263833719210ed6185927b2d22168cb18814f03aa06b48c5822d02be36bc2e9863521be01641da87e30082571c1dc89eb1196510453d8f66876b18d42d181eb0caa0ed44b586bd25391f8e8c5822d0616168c0af9631029e06b493d863521be01642e9969103aa36bcae383b90fc52fc619d832d17e136be26b81dd029e04c489d9691061536b627b86130c8136066c08f729b57120c071927a9b4f3a146f582331edd36968cc8f6e9b47220c5ee4da18b0a474a6cfc9a70649366676c82911441365696f856890d3168cb8444f190d213c26c9c02f00c5364652f852b8bfa18042954d8f9a7e10b26c6c11705c936269a6842693bb27749a64d678862359a586cb0d23e126b64d68e449b0f10fc22e4c9f8d6a327a6c1d02305e23a8a6c0cdef04663a226bfc6770c7935e63e8927a9aef1ba43358a649a53061c3e84ce78ce629922d5d0ff2186137c27085ab2a5104f6ab0821b269a087409e969a996b18a49224caf814e339a64fc6b3054d0de61758e788237046c1bc42f5ae823ac417a8edc98eb0bdc73e4c719d4a400c17c903296bb42a47b34afd940611f2441c48d1551212e2928523109521d65ae8c750722327a011c02311051e269ed8d288a0b119c23085050f11179e2ae8cae83f321d40fc85e68b8713442e145018a0256b46384293996a121c2468afc83f30a4c0fc4d738f0653ba6b8c4872ef1195eaf486569adb131c25d904096bb584c5ae4d6782b213f26adc4132d71355624091f09a73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34a48bf4db591ca437a6d9ce8b282e3e5a6d7d1950eb632026cccef11bc64f747be4d95a31e461a656c3dd195912a6b7e95ad0951360e243848d15d535fe10d90e50df535167038ee104523c826a1c2930d162bea5d0c29315f62e843458ca094ab037c52a4a8b890e2a2a690d25b06a534563148627172534365dd84e299f3380c25c84c71e3a08a476a4c5d98ba3aba0c7c18f031207120adc04702b533a663d842e99a3027c4ec4cada4e600a2193d369174e19fc9d64137826e0c9a650ceb9282e411263dd2190b42109a264c66d23750f8e26483e2833b067482f4baba20235123edd65f19260dfc63d44c98fb632842648baa99431f6c668906a98e307546384c91ae2e43fc1a94c81826a138c09fc747027d31d60b3850c827f1d3c3ab813e82c706640b189f498e346aca7c4c6988be11dcb37496d936225b262ecd151da126c64d88ee105da3ffa5f8cbf118ba0bbcbaa4c5d9ffa0bb476e4bf1a0b23fb41788eb097771d3c3ab875b027d2eae25f90648b4b16942b44ba1852633e41d18b6094f7242c86184248b9329ec2e445d58baa183a4c2c54b0aaa155ca7c8ae08d1b0b9c1798d0c83f307e430e868d13090946386851283f31a3412881f88d1b17743464b8397060ce41958c68971700bc0239450970731741978c9096c74a145ce4b0b95522aac53f8aa315422d8c5524a8d95520cbc54c496392c62f1a4a1c6d30daa3952044c1d101111a36346861d1286261612880148d1b250c32d44a59b8612942b44559826a1a32130c55904c226122e4c5c91701290e3c581c5012a00a251ece2d1f0603bc6f149f39aca1e2a4dec9db00bd26ce4d3928492870c2c1248af713662e744a18249002926ce94286bd0b3e0a9c47148898a4a22223d4c0950f5126162ac8d9480230044a7141c788ce071c230497197e231d24a9d5771309250619d832d18d1236e047934091ab2a345808521160d21d62a9948517011cb63b5872c870b2aac54e8385153520f63578b808cf32a042448b3287d71de4036800b07d619e241bcf8f1f1a1c8c7c443ef83a20fba3eaca9d2a062aaa2efd5ed2bfe2a222ead10d07f9154e1d08393178114d65d5838b178107e60fc865a8a0717547b44501990259da10cca430ad2288c2ef41f983f2168cb18814f03aa2d7400a917f24f608842e992390c6a4a4c1338af70432159c17ac03d2c1d03ee07d8f6682bf057c85942cf8c6a319210cc06d0016086491c41f98bba07e457b82cf1ee507e618582f503f21074471936309810bd657b82cf9b9a2e720fcc5c70ba60c2c00a88e3084e07e4317863300b6053c0ea84c1232a01e48508d2083f3238c18595c715ee1974260928528c62d748c5801512a659cc8ca9135059e0ddc0fc837a859f01d41d98f6681f7140427780fa84c309b42b441f9852e140a0fbc57911b607ea0e3c43d0a5d06be0af81538912054c27784e91959057e27784e91615054e653848909da328207dd61310e902c680d86cf203901660208a06802b005402c80fb0162465c4a086f728f65bfc48685e6817f185c48640b181f600540af80b117022e3405f80e9236204cc09a8b7d170e0ccc2768df9205e486c75240bf82be02c45c680fb17022a540a980bf1629054e0af80b1171a03ec5c0946316ba462c4a98b87059e2e1205fd547170902c602c8015017e01b40ed80b0817f03eca318b5d02be462c05f815301f60ee20a9c0fb00b20054a318b5d02be462c0a9900112a62e74260869b18e1054e427815312e2161ca1086970ce246542608f8682ef360c7ee4153909e2c9c5548bbf17c2029c2938535272903ee675869b02be457c260962e8163154c3ea40818082192202cd46316ba057c8c5817700b240044a980b101020df40c880fb02a62e2c5c08b87170a2a542468a3c81f701645ae8081032203ea0a9c9b3277222cc097c4e917a62a8c5dd8a5b253d020605880592316400400a815f01a6020437b9197215e0ddc0e38b8116fa054c5bf408181a602c402c8b5d28c6462c4a9900102ee00540af84c1173a0204817903117162e0432286ae816301645ae94632316254c00a815f016206440ca8ceb0d361304097883d171904be0fb81af179e148c5f040b180b22d74a31918b12a6057cb61869b09820bd463840819e7220dc0fc405996ba016407d91b1025e449402c81db16ba03ec06980b10101016602c8ceb07720982459cba106562ee2130c05919d605dc005815f04c2071e79c88371195016645981c71b8201620e3c8b311aa0df40bb815f038e2e2c58a8b81152a54fc94f41c7916605dc00588d506fa00545ae815f231626cc5ce8839038e26f45df8b2717ba2aa44418777272a297405389e99032068cb1049bd937a20dc9e586d5277126f642a86d52c6526ce46e8db713a522ce0bb801516ba057c89d915f240622cc5c68b8b162a2df45c389bd152922ce4d9869b118d1f563ea88b3085d26f6276848d171e1aa40e689f293672c9c5ee8aa9254e2f820fbc1f71b3226f24d2c9a5076d23560bb815f27be235479c826100b3057c02c48d5a7be034c00a815f106e232c5c68b151cbe1dbc4638685170a13bc29296f51f9238d40808e8891670104505483796ba36ec6db47e383ba282a116c68f294d06be8488ed7052239320bbc0150cb502fe8008953045900565ae9203002a) (ReplayFast.packedGroup 6 0x1f5414c8187195a32a47db8deb1dea056c74247d581720a7a0b1d403024201040a5842d02860524005877f06a6269c0b18187038a239452a934d1a7a34820b1c14b085a052419481631446017420a8dd7195236dc46a8bac8b5303840208589029610b430c844b08b2008c22a800b0faa0a641d98125252a044c088811514620dec6c785a90de234823eac041029610b43ea83490de2288c09290c30a16044c6eb83fb12d91f560a5804100160d4c5118125134e363c2a1c1131a4112fe69687d480bf017c34980ef06b23f4221cd4b702ce3742123c91703d1084e15b821a80bf37dc6f884bf1bd9008e0708041042611540a1814908b2112c1218247044a09fc512841d004605cc02f8299136e5df46808087006202b43ce87a310561f340fd85430afa46bc21c405f82c63a8402f4023842603840058041083a173c5188455144a11641218247024a008c14c8371a52a0eca011c125022a28d44988371136212dc0114213931e0a6430c80e10896002c2c4814b049a050c020842d123e017400190d109022ee41208213085a15a44ae841a931f038422c84551446263a51acd2d0bbe3e1a512c113024a05241a2936d05b9288e020811502960524092842d0332058c0b38419296d263e30c80e108961624005814b068a36bc126842d1aaa50ba4aec6bb2329255e6f88e8b1ad23e82498cccf1efe3bc47c2846d1ea107a66f58e851f3a3ed47ac8fa71c663ec4016804903d1245e7dd8fb5097e3ec247dcdf72cd63eea46ad07f210612fc83e488b9bb60d4a41dd4870aae522a413c571104d1d7652a848282d705ac12846ab84ce380a070c14b01c119fe654851c8c9700a452a8a248c8328a4b968dfe8beb360c578459d897628d2049ca55012611fa26ec3d90efd0fee5918b4c87e7076c355437190763a641778ed4857f02141f941199d223c041148df681f3288c9b140e181c2030c21780f9069e0d2c63d40f981c20a74217827f02321bb41a8834908b6109c86180f91996008a08cc42f18f6038422d827f044a1474b1485371b6503860708ceb085e046463d4261898258a208cc34b01c103dea1e875c81c303fc07b8299057e002c08c8349085e1bb4070858104fe172c1308173075607540ca8ccb1262050c091818702424da42f981c5195a2ee432083fb0a62025c47d42618b96002c37683b304c2332c58f82c1ac7e02bc29b915284c31604227852f02e229a412840f7885e0464376827f01ee355c6b58931098e35d207bc00b023210bc14f85f914be09fc37682bf01f2172c1a486ef01c20b040ea80f719964db43ed40f78bf2002c2c0844f084e14b413080f700b6063c04a805701cd0b062fc85cb0dda12a40118a6704ca332c2988641084e14bc0a181491c110afe08c834901c2430c2134261a6ae0f242f98581084e016c68682bb031d03e673e8de301f237e208cc42f18f60386217968b2bb610bc2f18371053210bc121827f0efe18640708345057e0eac0ea8195030e050c090812326d2002c11285810232071452a82d5043209846e942bf868a10bc112824306e20a6430c80e107660f1430c877f00160a642c082bf06ce293c89a86131902263c32092732d8e109c2978c68857f28ac297827f1b66332c6e088d5122a4ae46e6834281c3002c2c083c905820afc2ce81b50376038400183b313a221dc64083cf084d0dc6aed842f0bc61a6c3bf842f053e17e4112827f06e213741a281d50172113c08c85f903aa02e429680d30b02173c2138a3101ee0b5402d8219031209863c584788233355ca0b8d0881ef0754b5e841504c21d5c3a8875f08f6046434180f704d6255a26ec3710efe10bc0ea829f04ce090c9ab83c90bf2034c2c085cf1462109c686805b057607140c7895c86e30d14650877f085e0a7c2fc80d30b02173c51884dd08be109ca1f943d0bea05a4325888b06e22fc429b896c8c9711dc32044dd885e0a7c2fc80d30b9e28c41a28ca10efe08942d8827f0c0e0ca428a844f084e101c1b88ba12d7a37e42ef864b2baa317c64a84dd1935098606987d7036a037c130827c86e3317433f867b02864da4a24814909ee0dc448b8640994310bc14f8243044a09fc1329357095232841a28d431c0d34361e4866d1bfe2b5468648bb91763e0a704c171122f11ec0e248bb9f760be474244dd8d5213b409684dd1176245a4dec9bd005124c66ab893125723422703d36918b90fce73f83f31b91374e48a8ccb239e325c95c8dc91ba65142702d74b164d294e5298b4c9c07239415f4d6d995247c46eb466195362a843308aaa97a32f842938b2697972f4428c8bca82c7034c0b14a799ada29e250fd17f0c92287c0924dffa2da0b126fdcf7d282e39f26fccf7d1f1e34942638f86817306648d580b8868f09341a3942e9b6f36dc1a94de9862a511a6f3c5ad00ba31841e7958e9bcb17fc34e491f923e09326edc9a71a41376623f847d01c659226e8d1bb296e155c2a44dcd81de37226e5d4171229307e74894171f350fee48a977d192e307c1fd4dc19c164ae471747d3a36a00ac3e9941a994758a46d984c3191b12dc7c940f599462c0464680f51975307e9978c1e9b331f6c6cc4bb98582278415f87570ea223940899614963f2f445e68aa117725a8458f4d2983fa086c6938d289b773a147db82371bd536de5ab84c09a53)) (q (ReplayFast.packedGroup 6 0x4a7202cc12f00b21874070829904161bdc76082c10a6a107c2258455120211f4b73947b195219dc8e191c514da32fc7da84b71f6114d600580e1041604bc02c86f70b0e186450982c11d821d3403b80710c3a0a6413f85351462147433f86751a36192c6518121022231da29ac00b0a6a16ba160c0e1041604bc02c86f70b0e3b048cb874d19d601dc038829d0532002c84f86190a6a112c50396e705824a0230fce2b1cf63c9c7b6894b1ed10b060018db50766246c160420b8c3e1874070866108aa1a6c10588c71b45082e34d820b17c22f3c29196652109198630e861f04fe1094b14867f0c771044260461f825e0384286909f0b8a016430e82990016186430f8535089624c434d8cf28a6b109453d934d18c22734640450d9f6e3a1411a8f6e870b4a044c293fe80b30384097829d0532002c02c918b16ba1bdc76094752e2e10b4217844b0082027c3eb96e71416106c161c18d22fd016602c80e1025e135c14e8299001610bc020844b140e053c0c683b305862864092405981c204bc14e8299001607740a7842f08960162161cb9d1b4a25aa160c3c5058608840da8557174e0dea070c12f058203841d6861d1a46008a070c2c10b0204bc14c861d01c2112c691802307860d3c0ee89e1243210141fa8a1e858304bc14e829900160b041d681d50c3a038422580231202052c0a181870242048cb738c91085a363c656841b1ada27ca160c12f0532187407082c1080a54eca3d83b3252a0492160c61d01c21624225812f053a0df40058023069e0d0430c8455080a052c0928ba1022204546eb8daf0a1a13046968b0a853f1874070412f858204bc14f807f08561a6a157cf751ee614dc7b7429f855e0f24097800b070a030c0908123053e302c472826713b6063a1c2c2c10c3a04bc157947b0ce619dc46296ff0b0e002c57094752dce4f7c1e4917f095208849ab838518d206d463b8ff118ba29e429289ca870b002c8c5830b18ee143c1fd8c5c855f04bc160858700165bfca3d96e70ce60abc22a8459080a0a7c0b48c0b02490abe16096e728f619dc0978a4f043a19cc13f861d27be5bfc2c3800b070a01c403b8535028218ec14d80c3231e12a4157463b853e05a40928029181602540c745359a9e1a346a94169803e05a413e4385a7be462c18583771bf60e1429a8ff10c760dfc5da45af8b5e427c209867e825f0b0434d8351025d12fe69683591f8904be30e80e10582002c22a869b0896161cb73890111ce51ec33b86eb0dda1014b7f89df08b20a7c4a38d01232a052c0a4842d1bae04bc1d08b9f01c635b425f8661147a0d6482646618fb631ea25fcd2d0cc104be1948dd707f612fc58f815b1922177c0974d01ad861a6a4a3c1fd126245444a34ca5846a39f2160c61d058125ae54c8aa1153a2aac55489eb0d52074c6be415b82b63ed23eac96b15c10b0668b814b194a345c01191fd0e9207741a08d011a1a115420284590c3e18645d087d50016049408a81131b5e0b042608bf08fab3a8416287d49a2f343422a840508b2002c6058d170249343607083b49a035c0c01183b499a345fc1114ca58c3a0ed4b61802299430adc4bb4a5b88f2109a3edc7db09d2296a63dcff5209a0bb47664c77889e31ce128852e98d301dc0a3864898bb3acc7f782e92009302e0ea8123215a0e84038814e9777104c64c4bad8bc61bda535d17f253a57321adc76706b50b86170944081c7038c9924a5f81664e82109c055042529661d492ea8ed71dacb414a11836a28422fec5fd14bd24160f78904941f002c0368a5892d31dcc4b442c78eca57ca002c005058d200e38688029207153c53540b78eae02da290c521120525ae0f7896a8f7f00f43df435b89160d6a269c1cb09a527365079456906313bc4184995878627323bfc5e72ca21dfc4ca484b909652ba5d0d1f72645272e652848d13952d8655a864a887310e42a791ba969b2e9c7494b238e9236d255ac4150eb92a2e55a8c0a836706cc0dd8cd094f32d842468a8b16c129a66e38ca887130e245bf43a182c20662170c393070e0e8463b411b85c2046c16f456f94f23e1a0f0c56f098e0782120c243048210ba52fc2bb2aed0bbe1778e78949f155c35e95ae946b2394514c63d21bd06e603b81b8944b1d1c5dd420ba03e082c81049e1a3a608244f0421589ae474c185420b8da61b54843413b841610ba039c073042a04ec1ee4a2383a25612058c0b120311676744859d1d21280e19e833515a5263e503814e849f50bc1274117822e0b7231dc48d18e50fd6209863b08f906de2ab81b707e9255e1e383170ea50b8e1218241068a120448f82e2926312049a68dd891ab29542d4ca030fad0b8e23e847f00aa57320b1cddd1c3e03bc798415b9be203bc71b405f92ae3f32011c02301c21154005858908b2112c30c814b0292056c20e80f902c604849b6843918ea0b8c373834914be4da4341875108fa017c14c886914da091c65485438a6e02ba02fc247052622a4bbe805f0fb50b8e90c91f70412167c1718d2082c7056c07085890016186402084550296112c22c802302c61b9c2e58a5f024a45fc4d18113022a1a0c53383b3095228f41ac896c82c748648fb859f0a8604920adc0e10b1211540a181490296010430c84590046002c13f842d0b5204849b68163069223a48618a291bae) (q (ReplayFast.packedGroup 6 0x2cc21b8c29706e10fceacf8c02863f1c9c3948fd685c73f3c3928fd083b7181460341ab8aea15b47ea4117830e13ea081d20b14ca1ba42ff409f80f6027a06ac365022d027e9d3807b12f201ec902807b03b61dfc04f82e3083a076c03680ff020606ac993950514c200fc22b80d5120a049408a831f1af21d4c49e83f30a862f0c6818f5e87e7245c65f431f813e03fc01f8125022a115c1a882430d360c7c49e85371ebd0c7e7ac8fb31f623bd47ce891708d90b8e497809f084e076c03680e901fe06ac993950514c2023c23c803d2142133c482811512ba43fcb8a921714a20c7c09d8ce920e615ac6bd834307e62dc442a9641228245c445c804719f2207c42982e287e7388c6ea88df19f258fa18fc1db01fe00f404f8a61084e541423c81ab21420454b8a895d242e023c482822501d219c2116c31f0d824a7204fc07b013d03660da8feb2d39027e04f81db0efd027e21780ff08b200fc06c809f06820d3c1fd80d3085a430c8ab95db03b601b408181ab264e54148fe8dd70fce1d1c3ed83f304590fee21680d9013e0d048619157069e10bc07f844d007e076c03683d9020654145308dd70fce428422b8403004a04543aa8de507f63d7a116ca6f0459027e21780ff08b200fcaed80d9085a076c03687f5020645540d593272a0a298406a934d120a375c3ed8907013e3ce47118f828feb576c1dc40d9885a4a0c06c891e8fb755dcb9286ac8fab15e493a8d8a8eff06ac0a747539a46053a373c11528291afe34f86f68d1b232c4c482868c33011c30c467f94e6094a338d1cf122a45c401046618a4a148c59f457b8af641c2316d0051fde0bac82f438983d60174014409f813e0e2458a422d970a2c545c68b871c4625c40e6822c865b0cdc1968bea8a07274c281432b86560ce463646199b2600bca2e45f5a7863de22f8c74f0e8a28ca2d7c5af1e15173e7fd909305e23b5a2d7cedf044e3c7a2d2c6a915ad167e1228d888a6b4a4c1d944c98ed214fa24ccb890a322e3a1c3ca372bc10dd631886be85cb38e474642e39dda502477b42019b2e0802070c00500fe038216acf8705da3d72037c77900dd0386002835101c1046e34e86712d99038608d805901c24c7a08dc0e1000a089402c85e7085e09042ed8ced2ca20d141a5811b03be044c6d8411b80b2179c6769651001610bc4fd84272caa046c1ba82d50efe10446cc8ccb2e36116c1438a8a85ab34246a982f91ae90b0e2088afc858317d4246951c81c32da4002408b85c647c2002c05929d200142ee86e70dde022c210858114c628bc67685f701c1022e00294e90dde1b9c376808a857f3ebc7e884f51f85022e2ee858100b2298c2f38a2f19da17dc4f683c51a4e355c6b581e507ce35d466d8d411abe011c9ce802f0116207c3c0810705ca352c1788d0884331d4c2d2420b80b24c7a002c14b19d21a6c002416397da304c60a96e317e901beaf4865e800b052c02c800b085e16042e386550ca6109c15f820b00de04cc002406f8016016421785c70caa194c21382bf041616041a983c303ba050c10c8499001637fc26482c105aa0edc03789530fea213444a815f098233e40b182c285ab048c0908187038a1e2c52a8478858301f4160416382c603bc9d142c39b8a382ca628e1c858358fc14ecd2d1529082ea86820b05390afe213842f0ca6171c2c08059001641b41a98133000a194c32a85c70b02082c5e489dc853b16b4861934d13ba0d041dc916d0e0d08660d8821884c32ac45598abf10ce2af2105c58103fa54341058d270431082e0fe8d270bf21d4c18d8868825f0234073409f873e0e1c58d405980b2027c2f1958900b20d4404f40e19a4e32dc6b2409f8d3604bc02c820b04c2112c14e8299001601fc8c58b5d01c2094c020809f0b9e282c0c680410b120ecc33189d084c304bc8e7820b00b2089414e829904fe098428e40e180fe03841244261983e1ed403f82f71c160afc734420b8c3a016434d834b004503860fe8d2700fe462c5ae92ab03ba44ec129874921be294202cc05901c204bc14c827f0016082c211807100ee108413085dd0b9633ac51882c3003e367416a82c10cfd0b5652486772386242c70182d4858700a494a812107650b0609780e10b8a002c02c858104c2082c211807100ee10842ee82990b9618645098a31058209746bb89350586113c66589cb0906367411f89050d050b0e4db85f105ee223a160c90b048a2b8416c8db484c3016410584210846160413f800b0c3203e4130820b00b2187490c859f01c247dc942800b0b02568410480770846097490582c107ea2eec5b0844f047e0f8c4a08113033d0b0657d829306761a2c7bd42158faa26ca105c059042a172c2c080e1025e0a7414c800b0c3228c450982c305821d243a8875f1492462c1059193076607540918121141618b4701927305a90b06161812f05320a740708059042a0b0430c800b0b9628c42c08a130bba09fc8c58b5d28c6082c29a8ca924e6120c3eb841d082a113c21e8db313ea0fea29ac5811ede147420e844b08aa03e46e88d77122e22ca161cceb04290b0602c82150b961604070812f0016171418586191462284c8c58b5d19d658c410581c50586088210ac0590b0203840058b5d0c3a48648fb8209042a482c2cf91eb17764a146548ba70982225a105d0012c0a) (ReplayFast.packedGroup 6 0x2c0278a0a88eb048c0908165013e002c0ca8475064e137c1bb90af14921a945b086548d4b048c09083c503aa027c00588e504e21a945054655832a0c9c0918165078a075404f800b0caa165c35289db04d619b633f80148cab027c5ae80950a85137e8cb89350e1e2992193c165064e0dca23ac123024205941e281d5013e002cb3a900110721f444728a5512ee09148cb93ac880311f42fe847e80bf126402f4359806208ac68943578442155c6c642478c4e121c1ab41b7a61623120d8c771067a1b7a09fc5e1027301b409c80e1083a108c2e385dd0f42195432985810016185c22a844b08b20a9c4cd81b70cda166409f824703620d6429b8d2a83633f140ad815e827304e42e3806d00b217743d086550ca60054211842112162bdc153866d173a39ec7b58f691ee63bbc7b8840128f104e6329813900da002c2e380590caa1604ba783b113de185c50641398caa06c409c413f827e137a09cc6530caa1e84036800b0b02171c2b4866b0b3201643d7841d0bba101422c847502720a1c03e8bf088eb194c32a87a100da16042e380590f5e108c2ee840508aa11648fe806d001615a42cc801506a6222c4d389fd04f642e400f847502491ebe2e3806d0f42195432980e1054e16643358e928f4317742f083c707860d4c1e183c7173a353a3cec0ef03151dfe0a5929c8edb027c09080108eab1e8c88e4753813e01622eac5770ba91d2e36a8826815b021486a87a1113e5234056839128ed1cbe0c881490286236a395c7470efa348237ec7d12d211a762918b8486bf4c8434e89df0cea0d7a36ed457269a4cfa33cd2552305195e02c82a88b5f011c11486048a7300c4a1186508a2f00c40168dc489ef4de42fe84f682ff506c451947681d7068c075817e89c3139427087470e9e14443a544c99e1639842d744959d521b543698ee488eb075408b93b08827050400143fb876e07641d843c984a6005219fc6450ba9085673c89991dd903c60ac91de818b18d4ad440bf8d0a1bda002cb35013e2a0405f8005091a2cea05fc09f1502074405f84ef09d22cf459b86b7137604d48f084071666033c59f86610ed257c429e873d0c4e21ec59d88b52d5a43ec342834f051a1cba05fc09f150207440788b3b167e132443c9165042a02fc06293ef067d031604f8a8116562cb458a81ff2cfa2ccc98c821b1e3102fe10a8b2d167e027c54081d1017e2cc467589f9167902fe1e48215165a027c54081d1167e1324442881b10f622d43b480f11676031443886af162a0ccc59e93ed0c0e327c1a88779167e031427b85390dfa1a1405f872a842b085419fc28d07f50856078974f167503c62098b3d013e2a040e8954d110a206c59f8475165a1a2c4d78b3101e20cfc58a85b90dad03c604f8a8103a2553423a887f219a21e48b28b2b042a18a48c180cd298e23243e980f088eb2cfc2098b3d013e2a040e889f88827027c54081d12a9a221440d877319d6027c5408b31051a597205fc6611669001603680c5124e001433c8405017e4c6432580110a2d08568638b2a818b1d5c04f821508262cec33c80c5167a43ec59a8329069e198446b8b30818b085404f86791666031454044138c86104c10a8b33013e2a0424580c5819e0744062847501e1104e59d849508262cd210ac7572676085224acb3b167a1d243ab809f15021be4194834f16622cd4246866111ad104e04f8a810b62188c33094c8842b2cdc23486330c7e2cec2098657092a085232bc215167a2cec3b98b2b03a2562c58a92d10a7e13a459a4495966618fc59580cd0eae12540bc933b219a2cdc43f84ed2ad51256599863f165603343198b3b0eda188c3ab81d126762cdc276956b298e21f443c887f25a216cc4329165219a2c5446480f303fa011c015806723221e4c5968783081a4a9223ac65703a203148ec80cf0ede188cab5936f10f2210c23a8407009255ac43e8865010e00ac3ab8929124a4d8c59b8b350d4e02b424a879c8caf13bc59a40c5819e188c3ab87a7219a210c43f84752ad6101c2769363166d02fe05f80c5000a2cec209c48d042b027c54040db975a0052062c44908962cd404f8a81091a2cecbb88b3d09de3f1205fc0db0fae11f454080df091a2cec2088005166e101420f8b35018a13a4695400580da19e4319806d150207443a980050b6217742f08b3d0eaa10846ce847d086210f421f86dd1671001698c863300da249c217842500fe10442098b15042a2cf4bb88005017d085659b840700da2a040e8892709da40d443e888510ca206c95296e1165a2cc43be83410cae185c30d82148dbb18cc0368a8103a2249c2d885dd0bc2171c2e98b3d0ad21d5403b84210eba201c24187af166e55dc2769295206a2cbc36e88788eab1dbc213801508220ca459b84ed2b751d4e319806d0a2e5aac9a045178a2a18cc4938517087a117c9a483f508061c3228bcb390a2e2cd2394ca5b085d09667368d2f04b20b72393c2dd05be007c4f845fb8bf636b2131c5ef04c517ce2f98a628e4b339491893c88dbb21b4943437186e20ee2360c2a32e3e09ac1d946718d121b74aaa4651806207ea302c02d225509e60f689db04f609e447287068c0306447c74543809a039a284cf611bbe08dc73c4139944a194426f81b30272142227dc7472e7111e6300827888db0ddca2143fbac46)))) (q (q (ReplayFast.packedGroup 6 0x3c05442d785ae0e0cb6182e106921c2216bc2d707060d241da42d7a3860b5c34f8023238621ac438c0390cc521ae2c1834907910e0e67583818762008c1dc41db870200141c181da90d305b413d827714e2037427f46ab801e1aaa433c265054121360b687a9071920f60b681d512111aae00f86aa906f04cc00143f98a4e0fe2416c16d1a3d209e22682a2836f12a40db828c90032c142468cc08b53356c2d446398b2e18e23fad6e316e91f9e09c83528e1f50bc87f91f0881b31c43314401a74a180c200427d8c664e946d54169881a4b946c540d381a615a413e870f02d10a16142946e8d8b027c070407b80f6107c070417f806215e40bf4373808200f4233426d84da09ac36241b784ca0dcc0da81b68b273edc2c98f9c8fb715e42b98fd2823f047c1c447d3819a05e23e4c02d0452344a32bc09f0cad1efe02c82a28f7b0a7c15447af8bde175237cc6130df11e8652a847e8f2338ec0778fb880cb011c367806523661d923c1c5ab18c11d9611887c88ebf13b481a44098ada10223adc13f2a891d3658d8b51169d1d2e077802b0f361e94031800722391d0e18c8a1c8e5f345492247099ece0ed473e94df10d50ad631482b486030c0417f8329267100062c994891a6a224c000950a89571d4422884ab1a751bbe3a28d508acb15742b246df827e2432329c16d0f7d0706a24895080af070402b451f82da1cba078c51f01e1006e00d86528ac705b42b143758b8e0dd2352c05519411a06110855703d6152c514821a8cdb074c04f8a228cc307444b44093806e024a1a3c34704a519760f68a4282a703a40a945658aca240a329c00d1569156e6028a348743034c1d0455982da236a153c55b130906f631991eb2d7a104499d9673037a10fc2ac8a25054e174c9f34631813e2a52317c87922ca22141e087bd056a049c98045d1877e1d9435487428b8b0aa4146428389da2e8c5eb96e3175d04e609c82830cb5170647193628a3b09dc13d8ad50f5112668a9851c85070a0c0a58af685072bdca9d974f20da33ac09c877d0ba60a0c471841d26c612649b48041217e198a24cc77d0cba01b4005862f225227fc1e18d85217e09dc49e81910b810f0e02090d0850704e43be865d00da002c2e9828313fe1df409c865d0c6243dc83681dd0786109c02d8115224a12640c38a76893343dc894806d0f1627540e242838efa04e487b88e320da5d3c0ee83c306ce44d48ca84270f161ca209cc28327de1df409c865e8507194c2e293ef0c6a1d4457b906d19d618743be806d01c2112c22a8459220e1a6cb328fd11c7a294c24c90bf24fe0a0a2e2caf702961df4ba793ef1bae2edc32f43f18bb60fc22ddc5812b05166600286610a4e30522cacf67194a3e2a288c58700b2188227bc9cb0a460a4a25ec2912571126e01681fb1ab21f142458d728813191423591170812227223cd49f23665c2a11cc2390daa46da23ac8a3222910262c9882d0f0a102427685ba882708cc302440d8ae619148758b1c87d70ba47b243c781de44b21e2c82b0f060124235849b08190ebe1718b8e863f00a43c589d91a6e1382171c837063e0b8a1afc2c105260e6c5454327864e32347ca4327897a130c7de42d19ece3e147c38f7d1de23e2c25c85950e9509d62bb802684e35c5c1af42018f22138a0b6d44902da3424a268d7483bf14448e4416d9a4e05b4100827104ea34246b78d4f19b6077c36388f3236603f213ac2710296353a138c20102da0f1c1e183290e9a2e72100c09f04021bb4a3182010dda05b4210875f0382171424185dd19523592100c16d040210840de81df0b8a13046b5420182da518c0efc3c7215e349c0fe875b078634820b6cd2703fa5824b4592bb1a4d040e22c80e0812b3a2c71b82911f9d01ae38482d12665017e10084b080af025427b402382ca0f140ea809f0016048409181030296050c02b8a43085a040c0a1870700ae0254091812111ca0d3c0b283c5013e002c376805f075609b40358193004604fc40088bf2bb1008e01182a880d70f1408181430e0e048c09088e500ae017c0ea936c80bf02542fe84790a61015e0ea810306a20d241e28165024604840a1870711ca287404f800b14aa0d3c0a586c7064e0eac0c8819502da27d402b806b04ea09c45d381df2e1a1d3c3a285d11cda0fac6eb805e84e30c9c0ca8275075606440b2800b0d8e15742a78a3f04e2375c1d7805f0ef2188412c42718e1e0f14209853082db040c1a48327032a048c09081430e0e23941a8809f069e0eac0c881d5078a059450e800b14aa052c00b809724d209c4648816d0dde0fac51f859908271774ad943eb8016299c0ef416d801605b43bc83af174e077cb86874f0ba2593a1d7c55d0a9e464c51d4271a3921a0451f416d9bae32a4194816d1cda0ebc41e416dacaa572a081c123024205941e281d5013e002c23a8655002e1a94323841311420234081967523860b5c12286bf0dee162c2c3846482070f140b286a50c8e11d40ea8121024619540468ea10756296404f800b14aa228400b841304e219b4211816d126a2004522810282db0f140b68db10aba153c33b867b14920fac31084648d4b09c40ea83c502ca0484091865520020c9c1d580150bc619b637b9197232605b2138c1d5078a059409081230caa0254138826b1072191c3364655813e) (ReplayFast.packedGroup 6 0x15f62589457226908be1178e66845b1bcc2c380c4836b044ca1340dd80a2077404f800b029600e406e857d124a06d411682b711ca453c1ed8663022a1d141bd83b7112e1efa116c05101ba15f40a58141043621c4116457d829605860ca93de81bb014401c814b0282077404f800b01ba15f400183c502c20e1404683a9033103760a5814100a221c406e822d0435037643880510072052c0ee809f00160374513838d036a23348a791c50e8a5b9c287892790963d7a06ec871028201440ee87a901ba233434042a794b20a9a492c0391329248e28796e70e19246e33b9706922f044c4fb491197c20cbc5d4467d811a194a13dc67d04f524360ac81a68c9701b4005864a90ab21549dc4909828e2132307ca410c1d0a3e7dc8e8504fe0a3c478851f1f05241e108800291cf110c47344ad900612b242ac27f0db24d0c42a48db81224dfa18bc317063a092246bc43f15f9231657d83390581211e2f19216905f505c747463da19e59c205dc2ab017618f23fcc0d717022df45bf913f0ff233fa3b0c143028200523a0c14300051bd673681911e711b663b0819127710b5616a8e888d7f07543d482788647241419146af850e37e22e4c047287515f6091883c865b22547dd8e851c663e9c2be853881af172416b832d01ae2e02219c14b216a2e14454843301791ab60c281650d19045e0c681168d47184c11043bfa06e3a9c1788fe2859b04b41df887d10f221943c795790599194e0a181490ca518ae09f891100da040a2e6c4b91f0905b60b686130b99129636a8235234107ee016822903f511cea6f866300461a6a1ffc57107fd0f861489120878b01c44fa438f810e0f1213bc1cf2cb5091e04f800b11ca099c123424f933a21aa026c09f0016013406f89f4848f276c06941b1813e091c02c8473189206c4563848d049e178c5ca8277186e0e3c6d38fb903620ca437688d71f761c8c626438f8362093c2f18473013e2b1c6248b95091a09140a5825c84ef091c2398c490362027c56396c312460e9c5a188c51899093e0d8824f172a09dc038899d27fe087c1a4835b8a96155c35f4277885a4d344ce424f836201fc1a8842d085e101412796610cc6470a123c09f158e11cc62481b1091a07445f280bb189a4a9c3068b43004630b41c793b5188e370c13b8247087a297c07189f4848f027c56381b103a22f94626847318924a9c5a18023185a0e3c2468705237a1454306877305ae309c1df8c41048e189c1ad83e1186e4bfc0508431069e1dec35184630d5a1bd2239c1b10bba196c0d887790bba027c05d805905ae185c36f8351172a5ba44ce41b1836230dc09c88da88e3115407041b1920e027c484913f103222045ca8ac7039e236c62580bb08e212246208633037a311435384ed0ebe06c428a85b10cbe4d2c48b447191b6241c04f8909227e206442387ad102a22f45ca8c4b0ee2190c56380bb11ae1abc28a84ed188a47ac0de8c41019e26fc98780610142129413f805908c610c423984710e8218ac203940d1b2e10b4417821d0b62227c36c86111c01129604f8ac7120e44fc40c87ad0176236c62586af09da31140de8c41261e02843b889bf00c2033c46b8be514ba2d0c252813f11e124264838909121a2d0c1fc8c4c921b242403f88db0bc2312c483890d09da311446b84a5a3d602ec2178403094a245e62385191899243648386ae9213236c625809f158e02ec2448c41037a3114afd8c4c920f236c4838139186d241e19c8c4a91b7236c6244903911e289a46dc09f158e1234626869b2ae23eea462d72b185922fe2d8899c848f3134620839b0c1a091a285c44d0a150e4e1ca83930009125e24b8cc09173183491e48b3a6c601f23eec7dd28ed228e31996c88e871d0c11382351e451d0e771822f1cc905b60b687428a3b05b428e46f982da1be2450c16d12650d5e0b68356863f05b418f465582da1952449c16d126d223e0b688a08f5305b43d444e182da13822f9c16d0be51bf60b686fc8bf705b42fd411782da045a040c16d010103560b680d48cff05b433f421982da086242bc16d12bd063e0b6818e8fa305b450f465d82da19723c5c16d1af11d660b68d768a5705b429546e582da28ba2f8c16d0be117fe0b685fe8d5b05b4519466b82da266a1c6c16d071919960b68a008c9305b4372464782da2872309c16d0fa117660b6878a8b9b05b43ac456382da1ab2047c16d011d14c60b6866a89ff05b433244f982da1922255c16d10ad12060b6864688db05b4309404f82da013a15dc16d0a610ae60b684fe838b05b427c40d382da071200ec69b112600f4447829701220074ac4816d03da14ac37485830bb2173433581250222034c15c82bb0c8d00760b68893007a198c00e85830a56470c048888f052e4f7c0f696e7024a45fc5328d770442045408880d30ce618fc15d81b70956191c6a8830b0a5e228a00ec88f003a0a5c240919708d91206449917e88db00f404881ed00520444b7f846c803b224c44782970536099400e94df238612044ce84d7042601440a3856289034f7c04f80a100ea228c22884812c6e32a4592953917bd228e5298c5c913b05b40f68d90912f14bc2288d509127030c447484b9096146c29294fe911f027c34d96ff19de008c9a1488b8a4e07346de91632e0121ae79c8b8116fe2df41bf93588153)) (q (ReplayFast.packedGroup 6 0x4f2441487cf0afe37ac77a9153008e07eca2d80e901c1042612085ab2d9e45ac58684770cd60d0a00bc0171f6a017c7d88fb30082115422b841d11e23e74268976b181a0aa4b4581950cc60d0a00bc1092d1604242c18e85002e3e4401a8f6f04ba37ac6d393c925720ba417994c510523d647c18ef50f3607bc0898677215e537ca49831d03660da49c7963d0dd2086212ecf6f0212160c02f8fb11d0a3ecc01c82e905e63d647c181130cee42bca49855b060609142108ef504ba170c7ce41e9a5a60c1c66c8f8282133a147dd8d0b02963eec7428cdf1d0a3eec02f8fb11f66005c7c88deb273a209445282f91f06208c44f86670b62358c08991250d8a3ee447887230d2a443c30886c90d9a17ac2f490e6802f1454742801702123eec17b81c380f63dba084c04100be1164211844b083a11cc0f440178b0a010402f8fb11f66005c7dd8423083a3e7408481c319ca3d64a7a90af2002198a0e1ce851bd600b442d879b2d16369ca2541099f660a9465f40179d0a3ee42bc805f1f621a1433384231bd60bdc7b780170f9a22dc17c86951f060d0c36381091dea07ec04f828e8213044c02085a304860c540da8da113ca48e410e401780be3ec474284231bd60bdc7b786671f6620cc42c841d1f3a012467284d1081e3d6424e840b1dea044c08484f309ea11a4a43801703863e9a02fce8500be3dbc17b8fbb0cea299202fc32d05163a145238fbb06ea291c02f43759f6a3ee43918fb3098a3e449e48823113e0be417884b51f063d643f88f30865b0a2c03d8f6f1d0a0b6617b94751f750a2e14582d9013e11c468842d98516045416c832d1d0a3e44b8d8fb91f760be47c1814b224a109c71988f1097a0d0c24c822522d50cb6145805f883a017c1a142d99a220a2e7428a471ede51d4145801d1f210a2e74281c19236070200ed6f91f4e3ee42f6940709e60a2ca3c8f31103e20ac21d8087003a38ca130c58f0b224bfa070c0e1051d07061748f58836706cc6f541b78d0a3e447d9971b07fe1b3c66e41b3a8963e72081d1c907c50316a4f932b07fd02660999432811701c403b884880f7027c07080590b120104081807b0bce18840378ba7081a255c16b84dc80df027c02c80e10b1201ecb2885e719da01bc0a5842d0be60d2c4238db1106a0b84454407b80de04fc0a5842c80f30f2c0ad826080df027c070841d00f6040c02c8589089601bc67685e72caa56a4b2880792aa20f3c8dd891f0f0612fc6eb84c1069e19241a48ba710ea36c441a8ccf050e10ca03cc09f00b203842c4806f2ca256a42f38ced083a01ec08180410896002c20b841103664724b8a84e321fe4c7c3a381c100f20524070844b0016162402c8ced0366138c3a384192ca256a420e807b192236c4126891f074206dc1e28f8280f30d2c0ee878312ce1f446eb817319520cb2037c1390c2e027c070841d00f601042c4844b00de0934045800b049a16b42b4971d00f215940a18149123e1ea4472923880df027c070841d00f6016402085890896002c03785ad269a363c02e950d018a045401488e51b6a02640a480d280df027c02c80e1083a253c30b807b02061624225800b1bae0b6493c84bf00de2d5c1ba856906a656543ad406fae3a1304385806f00460d240a486850bb20ec4170868d0ff11c3e46a855b0e1d040e04f8102921718a45f1489994f22a2c1cc82c0909f0a3449c48379d1e0bc47b146fd86520facbbf426184c22ada372c29313962bec3448f7a8d63108c00a466b8eb21a6a05dc0bb21bd194621e96bc87a70f4c6c545bd9a923f3208ec11d2b190fae17b83ea878b0f1422c842e878b07ac07f875301c2179c67686e508960b0c35b866b13962a2c1498afb0d12252216cc05901c2115422c813f0c860b644ce8e371f9a3a2c77d85730b7a22643e78651109e0ee47c442f5909e4fc216cc99d14a50b164f58a03129503de9d280f6850b0b641a940fb8296000e2f089530e8e03ec00a8003026a5012001c5e101f60054211806d12ba04fcb8786350c86000c7b48e7b1ef215fca3c8823113e0a1479382c511ba01f2162c0150016236c6b083c4800718d42f080fb002a1ac44a9877d0e8e04fc036800b12be168cb18800307720b1446588db1e710b162f080fb12a61df406b40fb92a61d1c31a82f50bc2254c3be80fb2e1e2e7207dc95d12a61df42f0970f0c6a245c1628b5d231643cc94986fd03aa0ecc07d42c592a61df4b87863500da002c358890b058a46b435581bb04ca289c00188370d3613ec1d98b4c922f254c3a3863505eb085c94e82f5106f00e448b42f58c6a085c036800b106e254c3a3929d0efa04fc5ae929302260bd4632495d9ee6254c3be87470bc225744afd70f16c5257631a895d0d62254c3a3806d0016242c94e883710e125764a9877d027e178431a801516ba43cc91c92930b4658c40a781d512ba00545ae92932c1d257600a82971b0201d47c34953827e44a24a8c39d1321252e5548af306622b6a489d33128dd19c643b891282d308dc0b4465f827e197a1b7c4ef0ce10bbe17c82ee83af0874323836f03ad251e10e899c926f00f40e283888eab03bc2bc8651225a1f34003875492671cf4159442b80fe10aa494c4ed2ce115860ee834f08521582492ce911bee16bc78047bfa9e2445a379cf11207508ae781822b1fc9) (q (ReplayFast.packedGroup 6 0x6400d42d1933a0b4212cc27f04b10da63ab8a6a867f052c1c242898ae20cfa056c28901590d8648f825286b31d0c4c540eb839203aa181c557177508be21e893084331bcc1818235045d07ae0f58557043208821a1c5e72caa32aa10cc55d0cee2b8202dc1dd00b6053a0cdc19b07d6086470c4303940a3b92156cabd065e2aba0dec38b06062efc0de8358811302246de81a3055a21ea181cbe107162c9c181834317ba01b45548b8d014e4e245e3877d06310d0e5f0838b164e0c0c5c68343013e220a181cbe106062ecc382838b164e055c3b481cd17aa2f3a181c38b17a22f845938303177e0d641ba836917b50c0e1d3897d13020e2c5e8827f06c22e5c4978aa906060de21b0cbe107162f4459392cf04ca2efc1ac839d00da2aa491b8360877f022c8c5438b87162f741df8bbf037b06f45f043bf87160de61bc8bdc87172f8404f8aa92e860e2cb728b8c87170e2c00043a18186195a1c5cbe10742220c5ee96cb177e06f61c581bc874301b45ee848724c22f1a1bcc06d15521df41bc8000837b2f3c291806d155225fc92891cd091213040de8bc687170e5c5f0437989120c645e3437582b21ddc0368aa9073a285a1b4c06d15522f841ce9251239a12245e38633087a18ec23e436193562f1a1accbdd17c22efc59396a1013e2aa21a1c3a5039a149c30688b90e7a49f214ac399014e0a52196c1d52cc213fa195cb5d22e90c9e80986cf202d0c76498899c863318cc32f90f68167030c05981d5030a1db432a40c58ae20312183c3271f7e3f1425c8f96856f123415b43038f5645ea16cd1db0d7a53e215bc32b2a590a962f1842e851f3a447eb8f9b1c7a1e64080428b86161ed213cc123001d067e10a82f10231003e3a9800e8027067c1f583791d21003e020803d08ce26a40e38039001a003cb8b8728801f003c020803d038e141415187f308ce26a4000892f0072004c006869b085e1ca48ca8daf21fe1d1c47185db0cca0a4c4e58ca90d260462138c319056e034a130d4f907d509768b0853a84330bac70641fb808200f40e341ed813e07b4048803d26821fdc08983412cae09e20f6c03d03da030c8bf8663109225bc8fe41efa2fe044c43888c31076053a0f4c4030849078e2e3894483870df42e241c187d605da0dbc47b0a621a7a0d9c6670976134424f4197abca002c3d0409b94aa00a404d87d683071bf41df411fa7c6026e04d80d28213515c08f86e081ff05cc32d894f089649e41e58fcd1c6e3a2c7ba8fab046a15cc29c40e985c21c22070c70505960e2c1b0408788aa0a7a041d43529d501be9a685a70905017e23e87a102263352018c4e91545005e04f82d70022579a000cfb3002e3edc00086c70d9e1a6c7dd400180be01bc22c805f00de020c7ac891b1f7611547da8607002e03840008e851f6e15cc6b180871d0a38cc018805f00de246c7dd801701c23edc17b934f1ede22ec13f88950bf20d9443440878f961f1c45287850a8e15042df87210e360982041ce8500be01bc22a82e9038501be03783431d0a005c0378d0f03de3ecc7db8fbb0d9e017c02080e10ae6198c04f814b051e37ac6b487c90c0a3e7477a80430e822462037c05f0d0a3ee400b80e11d0a3edc2b9806f1f6a115c48d84491c6623c47ac8fa701fe021c2f6853907a61f5458e81c90ece0bb4467406f80be162c03792ed1eb101be02f858b0d3e19cc28a869b1202005c07080011d0a0ba41768f6f1f0654ec1a887891795017e00b80e100023a147c892b900be4b4c18388f11f06238466c405f80be3ed47c880011d0a005c9e488210f0a2094452803501c23edc7d98d630c0e01bc7dd81b70d9e163c2c885470a821c8438d92fe80df017c041806f0106161c0008e851f22005c7db93c910421e1433b94f51dea23cc36386988107161c0008e851f22005c07092b904fe4f244108785006a3edc2b98fb31ede0f2406286d5094a0ba417982d900723bd42a0858d0b263d647c181eb0c86044c33b80832d621c3a02fce85002e038402f80e91ede0bdc1748fbb197a3d62074c01729d103866dd814b0a19017e7c880011d0a4ae4969830711e23e0c01e801d813e065a000c0171d0a3ecc0008f912e36130c25c8fb51f625be408a940709e6017c00e814b282a36ec07f405f80025c6c7d98f91097251d47d84001802e3edc7d9805f1ede143436a80e91f6203847da84c51f76162ca03945528ea133c279811500823a1400b8fb70ae6042471988f101fe0d6400084451dea0e247ce4109899e010474280171f6e15cc226809f0016105c7ce81e9000103fe7d38fb91c66362c043818281c3017c0748fb1002e143407040e99f66017c7b78e85097607047dd405f80be052c6f5405f802e3edc7428fb3046e017c7dd84c509763ed47d880e188923e9c22a8e85002e3edc2b986e7078638cc47881730a71017e02f89011f61017e00b8061085a01042c58fb71d0a08dc2b981e31f6612441f684b71f6a115422b891b08923ee471980ff11e23d647d383e1001614e433785ed0f8a05cc4158887024a52442c68149003e071423487d104e245b200bce851f66017c7d88017097212dc25d8f911f6a3eec22a8457083a108c7dc88f11f3a37ac2bc804908265a2c7b740179d0a005c7b782f705d23eec7ac858325d9005e00b814b00be109c0848f911d0a) (ReplayFast.packedGroup 6 0x5940118009075607540278199010e0aa2027c0c30011008e00490970012027c02c800907560a84011869b0012059403c81210246075404f800b04d627d402786130616599413f809f00163dec5ce826d0ad62492004c0790242048c0ea809f00161d8403d8009011e059401187070d36295405780d30dea1ea4352804f0616154c0de957d0c0223d2069c69b0106035c7bd40af87524f7a047c07b00f21d84090812303aa023c06988e50ac61bd409080790ec20024057812303aa023c06988e507620a9c07a8191032a158c03d817301b203fc34d808302c63d0c81e90371c8a3ab4291817e81ff02bc67583b081eb4dac94240d9815e048409180790ec2075404780d311ca00241d882a719d6487447f8970815f01e43b081d50242048c04780d311ca158c004807b27be0b847b386f501ad023e004818727be059c0c38189001201e4170808f01ae0f2c802408f830e0614004807b00f21d840908123095e1afc2ae96ff14ad00260a5807b00f21d84090812303aa00240c48195031e239404780af00460b5c2b182e126d2191c05e886a815f023c090812300f21d84004818f11ca505403d8195119606240a581d50d36020c7e58f8f00fa21d48f588570231023e090812300f21d84004818f11ca505403d8195119606240a581d5069e0d04a9d80830c8e3a447eb8df702323c042bc80470c0900260a5807b00f21d84090812303aa00241a783412a76023c47282b9022e165c0b386ad01b24da41e589b0811f023c37a80831fa23a447eb85790796059c3238924811f158c1d481ed14b1002603d80790ec2048409181d5013e002c07a80d311ca2954004808f0dea1b6435f865d0bfa158c30186a50aaa153401184e10bca2674260408f8012023c03c812102461d840ea80f501a623940a5807b015e0d4c0418fd11d223f5c7e583cb0af201f49b98925269a1392057c121024601e43b081d501ea034c472807b00460b5c1d882e10c8e02f41d7408f813e002c090812300f21d840ea80f501a62954472807b0d365b9c37596ff0bfe453401182d710ae1afca7c899d076221aa004c121024601e43b081d501ea034c472807b00121a6cb7396ff00460b5c376827b10ae0ec4a6e824e8013190c04f800b0242048c03c876103aa03d40698a5511ca052c03d808f01fe1bd436c86bf0f52158c30186a50aaa15342ae831f004612b42608119015e07c42628e590012080c0d840ff8242048c03c876103aa03d406988e5029601ec0b9809f01fe06441d8802301063f447488fd71c7a0f2c2bc851724d2244c3018f3a81ff002c52a88e5075e3a84171867d02da113460a831f2c7e13a460d40f5830e1ab40c9408f80f2332c0a5807b0ec2048409181d5013e002c0698a550002302437a865d084d01ee16e808f032a01ec07a82dd011e01e409081230ec207540c380d311ca027c0058a5501fe5954531885702050766654800081ff0b7404780790242048c3b081d5030e034c472809f001629540c8819503b20fec011869b057e34a4309878b141227d404b935108be0cb400080ff12920b9436881bd194e07c419b89d71d150afe16e808f00f204841fd802303b203d40c88195013e002c15f857d17560cb45ce861b13650cb67ba898d07950afe34d8012854f061c0c8819500f2075469482a710ad03d603c82dd011e065409081230ec207540c380d311ca027c0058a5500f6155442b861701ea1ac4081c001133a32a207ac2dd011e065403d96ff0aba03d41d494f9002503d6090812300f21d840ea82dd011e061c06988e50aba065404f800b0aaa17dc2a685492dfe040c0d8861714aa01ec259819106fa181c1d880f506aa008c15f861f092e0f741cb86290a3223b216ec0790ec2048409185f90d7d023e0478273813e11c403d4193831205940b382e107963e22047c1d507b6023c03c80d71ece0b840118d9501063dea047c0790ec2048409181d503260a1c0c2808f0ca9064e143819300f501e6090812307c6050c03c818f11ca052c13983610859036634d80d880f30f8c03d807904e6196a06cc0830796417a03cc32d07da4e4c1f6832d07c60d2c0a1814b06a2048409181d5013e002c34d82dd05c600041498a550572194c2cb816701b212bc03c42dd87c6050c090812303aa027c00588e50e820b7431c43ed80f60f8a196c09f0016048409183e3022e29544728187032206540a1814b06a209cc0ea824d06c20cb430986a50aae5a6c4fa91bb012e31d403d869b054639b403e83cb0106424a16cc2d906490f8e03f827304a50f76662833919250e5e582833915d90b7604f800b120d09ce03f96610bc6048409181d5013e002c34d839706965c0c8a7915f231619540ca83a90e920b7433f8db504e602741f8843909f50e5e03f96610242048c0ea809f00160e5c52a83dd2316195433f92370c7e02743eb43e1888211821eec07f0286090c1ee43978bc61a6c03f85e1044a027c1f0824300020a4c6a182c11d2237dc780839701fa3e3c3ca819503221f1c03d8e3d1b163f5a1f0c69b013e000446286e487bb0484091809f001629541ee883c805f00bc01a8dc887a70fac4d042ef85de3fa21e7c07f05490f1638988ea871712e439243858c66192a026c04d16b90de624687d284fb178413e43758d6a1be2181c54b0605006e35d85648033))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c12e8dbc8333066412b8329085506660cc8cb904d2330413588191102027c581800916ce0724276875f0a2a06da0ccc19904d3330c0048b6701d60fe20ccc00916ce3304135881902b232ec12e83f919850566440809f160600245b381c90332146c0ac8269139509ae3b8800907a22d9a086cc8f00b333ac660809f1606068401189cb0ede330c24b8b6703a20e8c29380590a42128465d8c7904ba10f41d396c480b3027c58180a101de016434d84971bed016604f81a100b2008c4e581c7083e195c15183a701ed03ae661839d0a4e05cc3b4809f1606272c10b8cb901d614bc938843d03620fd4071965d102a1ffc13583cf030208bc086967518cd09ae50784050806091c0b540eb873a1da404f8b03139609ac63391c3059209b440c881101d6201465d911b24d631e2136c09f2cba2c0a075c39d11021edc8f780eb09a509ae1ce83bb013e2c0c4e581d10f764fdc096881918f21edc93580eb121a32ea134c881101e1d7c65c84112d7a5dac218849109f906860d0800916cd06860d0852719850686078839f19d633041348151813e2c0c053924918f2272c0e48cb1195e06840a88cbb0e2a097421e8cb90a261a9c3af84ed245909a68b0887b0f6221b404f8b030392272c6758cc10ebe32e420896bb04ba5af42488d671975097604f8651139506de04f8a0f127e272c02c81b7197610f407183f508ba118c01f8403134506de04f8b03036e330a12bc3391981093e39a873d0c9d091e00483c282431044090421b94fe149c55542178d6e4cea04cc48b23b101be0fe88be80ab33c410d805500dd022e3a980b508c5009613981dd229e1dec3be8753263e179cb2a87450e8e0f6c04f800b00120edc0458025077e02641bd85f919da298c2dd81e9090205bc66c825681332e9c04c8113064a44ec41c807f00ee2792045c009013e002c3a9844b08b21624020862119da085c438808b2e19085e0ee898e841727ec760416f99e60002012c44f004a1b140b0852f27be04e41db85e70e2204548dd816f22bd0096227829f04f2425c297917f024a483c01281150ddd07b62f085e303b7027c10541c1801205ba0c3c44d08f906060c08009164906065e6809f154e07240c381bd03022ec429287df04ba21ea0c3c18703032f340c08bd309d2027c5538bdf0ed20e8c187869303822f6443784910e221cf4218843d26de2f120c3cbcd03022f4c27485251762061c6758bbc83032f7c3b48bcd0a4a04d404f8aa703920e8c0c081bd1376101c8f08bc51952033c6ae8dbd0e7a21ec45a89748383306442e8a3883032f3434983a30a4a027c55381c913ce1f7cb0384ef065e21f443d870120ea2e943fd91610d860c0458e8180836f14641f741a5874e5b0a044c527011106660e5851b28fd064eb218df2831f12343ba81cf014e4b5c1cc89e914b906263598682830f47a48b191ee830b189c3b9936e80374d3413e400f827e002406c82a9001e01b400d844d083a5d5c85095690ca5006e06c827911c6003c2f0859f0cc604e4690400f801201b400580d9027e0a8413481e30552174c2e38189030a18d4b8785e1001e113422b803f06a6085c16789a3050a212c4b6400f80da002c06c813f054209a40f1971f055203ec2e38635084e003c00d916d1bfe052449b4185ae1e1a6a06cc13f030a00240c380af01b211843018467000201b429789a9038e52b460481770272076a06cc0af027e238c2f085dd0b8e06140c38423083a036410e831511660b5206cc8e300da22ccb1f80d8815f00240574187801204fc0c28189030e03ecb87806d051a28f47c38ab709de2af20c4c13f1259061e03686351ac200249a0418584fe232c79c806d00124d0a0a9c09f02a6057a0bfc4ef09d22db20bbcf870b9a3df20b6c071013e002c5134165850606f2091c11f08c103d60898009024903c60b38c11013e2aec0e88123182e13a4611955510fa217c0b28a8b01e2307421e816d01ea2fe20b6c76903a2139a078cc110a4a027c0b28a8b157612240918c1709d207440ac80f118420b5c5f7812d0abe1cdc430887923a903c60ac8123182e124c29284e9061a1a9c8b784d910fa21e4203886522ca21b49d284db09fa03c45f381a511a624ca0b2c16502cf00240024165984636f443d88b510fa217c3b48123182e30442748529013e2aec34983050e62558c2668701014a17520b1c5a91931048e61181230a463042091cc11184600240028769013e2aec0e884cf02c6308418684ef0d1221f443c887b117a458445a83a3060a048c39981810e761cf439f87012dea0b1c052828882c7002409a809f0ac2478460183f315164942091c76903a214fc43d88b522c221f442f83a3060a1a4c51c92a920ea0c4437f87012dea128c2bb860e822f05dc0e0951081ff03fc02c81210bee045a090c05901fe11f431b811794c6109207fc0590b12112cad4847c81eb1c442488a3881b3195c14e40d3878a15a205cd1952ed610749f340af813e05240a18558811f06dc20d40878c56196a03dc99d118e06f203cc4ed2766475c3af4023875a0e82004c0230012027c02c804f8542064415140238012048409181d50046091c0c281870cad008e02780790322002414c8023287a118a03cc00901860754004804f05520a6c2fc80b8809f002404f805900120484a0a96d68047) (ReplayFast.packedGroup 6 0x1c32218c09f2bdd109604f939a8837027c9bf4417813e4d02209c09f15f5103e04f90f0881b002c4ed40e7813e039a205c09f15810fee04f88fc87f3027c47c4029801600a21f9c09f15450fbe04f8a9687db027c54c43e3813e29fa1eec09f15390f6e04f8abe87a3027c55943cb813e2af21e3c09f15c90f1604f8ad08787027c57343bd813e2ac21ddc09f15bd0ede04f8ae8875f027c57143ab813e2a6a1d4c09f15050e9604f8aac8743027c567439f813e2b0a1cbc09f153d0e3604f8ac486f7027c5754363813e2a8219ac09f160d0cc604f8b04865b027c5804325813e2bb20afc09f02bd0c7e04f8af08623027c564430d813e2b32181c09f15710c0604f8aaa85eb027c56e42e5813e2c4a170c09f15a50b7604f8a8885ab027c54742d1813e2a1a167c09f15090b0e04f8a90857f027c587429f813e2b6214ec09f16210a6e04f8aca84fb027c577422d813e2bca111c09f1525080604f8af483db027c552400b813e002a0ecd6d120e6474c6cf41d5877a0afa0e4c2011b5d070e08a81c0835317b440f882b087613cc297419980da0602003c02d01de001c1e34193866e0ce40de41898bc201b20b5d51325a904fe2b6802b08f1045e4b18199066a0cf462d410380a6361a074c039121101ee005899f24f2536a036c65b00a704fc13995c901d25c74069861d0c2e186c036800b04e610bc36f802500a600e40048147028215640818a7b00f626741dc942105ea0b42081c009253a0c8c1dc938f0f520a342ca86ae81d3034c212407b849601ea069c04101ea034c14d827301d21d4c081841f0791040e22a824701a6112c139809f001600040c180410b12040a074c0e908aa09cc0c18117048e01040698589013e1074005844b0207017c27b40e984e607b4211829c81a704fc13980d31d265bc43a9869b28f6551411681c901d1034e123806d0016162495180d313fe4b1c07bc0090771034e036800b053d0226b45830a8063023c0a38149008207540ee81ad035200c404f800b01a6162c33191c3048e45fcb8b892301ee02241bb837b053e000466c846329c20c0c42583b904fe09941118e8b1be238dc7e7830b0ea903de0208125003e45fc08185e3083a1ac43ac96910ea60c2c07b844d08fe076207bc463054603dc69d4103a2fe3b04216835b08361f5c226844b10960ecc2548eb3209a37f482e905b02d23922069c08f029207540d48031126a0104123850f1096198c0c1408f82d6040c123971702960024020842d01a6162c37584f922fe5b9c04740d382060d4414291c302d6052c21690c3048e00241a782730062027c00586f111d20624000819304fa0ee43c4884b1b9e32a42018d5b07ea034a0c9c1931b9e14dcb1d419394a625b20b5c103029601041a88285238600c4b4585cb032605ac00041938b0a027c005810304e600c4b45841d048e00241a7828519aa11f415d844d087a299c0e1884b04fa3e220b5c009013e29e44e58ca9052613e4349852912ca3512081c009050a470c018809f00160104081816b232e112c0c9807100fe223c481838d06b623bc4b2884b000213242de818083272d7427c416b8012108c5ae80808207040c020800909f1040e5ae842306b62d7420f84231d8211f403f82852386027c4b2810280630a1404f800b05860b3c0c980310ef209cc0b5865883271bac2c585312dfe5b9c2b4403180020b0c1a8834902d6052c21690c3048e5c5c04f8273133a115c0c08d1b032624f4bbe80ef00610b3e0b588e90ea2027c0058449080a0024480852f22fe3542163c09f001205243e8416b8b96161404f800b00820024123917f089205ac29742c3813e002c1618585083a172c21180091376462c22482c7238612c463942c7858610742118b5d089211fc04f85dd0bc6172c004917f044200041858ca88587562400086f71236470c76084552ee21124161809f16ba10b43eb90c314d10b0e37b8041089200248cb809f001601c420f89bb28aa354429742bf82ae069a032c23100c908b6139822c856f48dca1742a784a606f214fc2730ea607fc34d429d8ea6005214dd47b0ea6179a14cc07f03790a2602084d4850b010407a42839a0a0ee213ec009086909ee872813d149e46e2136c279120909ae607884522f509a60668a4a84bb099451542578dee01ea0ffd6ff0dbe33da0e5ce9b05d63b720e4c55d0ce619dc9ec41b789da270a0d0c6370fad06666318331191502f605e8d2482ff05fc1f240d98cae0362055c55d087e0b0a003c0070155056615b939082a3235c1f8410d839e072c54740eba30606c2044ca67232d016602c8ceb02190166660805902a2330a02cccc1021a00245b38cc3092e1a6c04492cf00b2095a044c10d03ba03ac0c0833b01120d047bd4089836200245b383a301120434075818118ce5b8c0ff8c79074e05c43238f16811332ec086800916ce027c5818cc302b2066404495371822069463c419980b204320acc00916ce330c086849700b24f92086ccc3013e2c0c0048b670392323c075839503020cdc1e68819110209a4660836302b232e40db8cba81d7330c0d0800916ce027c581819901e20224075810c834306646618cc102a300245b380f1074a027c5818527011206840a88c8f22c2204c4e0419999860664647805900122d9cb8183a704af54dc63c41b78012)) (q (ReplayFast.packedGroup 6 0x12ba058c161227621c446640ab816a1b0200fcf691bc2077c00080b300fe3dcc055801f089a108c05886c702a60c7447b40b1889a107c2118d9726c61d1c3a787570a6611f40d540ab803e02ac7b980b1026a107c27286bb1b2e43742118435087e06ae4ce845c81631b1c0a988f700ab01c401d8423087e1104201899d00aa2d9419140ab883e513c7b9842303560c9c24a80ab016211ac14890db03d502ce0ef8de101663db40fd801908465c74a51841f1ee6134c9b181ae83f707ec018841283f7108c0088d39089210f40048a4d1ee902ce059841f1ee6108c7bb84091ed502ce01d801104fe07ec4e980b309b907ee00888dc83d7108c81d82910f7e107c80b41df80223de20ccc25309ae0662094c045008e4efa07ecdf51d1e03f477f40ad808e01aa042c1292ee901ae2f780850056019cbba87930f2e438c44380ad00d6098a044c08911be58fc263811883b70b74244848d16aa00645ad41cb8cc214f203cc76f00f1071e367876482231534088419580a633b20c3c05311c5060e02995c682f708c42e441638022071a09ec01113510486114849a823b153c0f541098d860422088c55d09e5040e1788e28801f003c03640ff891a18f40bc40e59ee60f4c0e540dba38a462c35140bf891a25ccb3840ab935a250c510407b891a0002026c17b03461c5a008c75300a60004069804d08f6009400885e706be01ec29691c9032a05da03dc0530bce59541838ccb023a17c421d81de80230004029804d08f6034c3a980ab08a6116c0088307199641bc2f8803d00f502ae0008053009a00943a9843908f602ac2c08ced15f102ae0008053004a124c0e6875309c60b0421c80d301560d0c66540ab80a609cc303851505261dac40988b50fd252c405f8412809b0004069875300a609cc055804d01b6039466584d1118e16042f380ff050259442088a1481cb014c98f40db809a1d4c029844f0bce04848dd404d8156034c3a9805304e60134227931f01fe036c217807f1262095a06dc75300a609cc53181a108422d72026d6c10156009400080d30ea6014c139830709a2016425980db118e160407c8103093a013407241038b62014c02c82730c0e073496b83991026587c3f2862903624d5c91b91f704aa083c14a8b8302be3dca07cc48d0649036e02981da8157009400080d30ea6014c30380ab01b60c1c02c84b3091a0c940e980f90d0a161c25f9655066a13641cd872d0e060cb207cc05304e603e206dc75300a609cc22785e7041611f408180db0ded040e139875303fd02ae02982730156113c2f3820b047e1f5a055c05304e602ac07cc6f701fe036e21080da8157014c2c385f1097e19d42fb80ab1429039602986212b522bfa06fc27901e902e6b8f826c816f014c106409b8ba61784029809b000604f405b81f9048e02e205bc07108425dac9b180f902da138413780b68137178402980150842170200fc42300d9006e077874b10a2123a00cc09b00a625ec18c877d0036007c00487450e8e18cc00c83850806044408a81130d3613ec1bb81630952039406f82f500d9037e34d863300a6115c0c3850b251e4d344258d210c59026e029897b0632007c00487450c6600641c281150226071c34d84fb0986040c45181e3109653a40c1401f801207ea00dc3190efa03dc13c809b06321df43a286330032071406f96b500a618cc00c83190e8a1df4947809b038a007c59184b1269a006c44781f9065601b20e2c009120a00a408895be8137014c004801b09b6196c19581c680370c643be805312f618cc00c8009028605241dc928f04f2026c0e2811301ca1cac00d865a8657108c20e832a838b071404d42f58ba6078c279843f0e710b9613c89f7003e0c8a111c22311820bd428682e50a1e1212288c1dd069601fc8ae44858ede1aa421886da84470bd4286837d1036088c6dc820084471ee424283ad074e088c1db853b0669121617a850d05ca0f6c2878f7306961214180450f89de0cd2286c32f05c9141674a8de8839320bc7cc41b996962ddc3fa8b4e8017002c0e4409f801606e203dc09f00f503a600580e8821b027c08644ff80163532055c00b015507fe00581fe82a3002c0a84159813e0562105c00b04150efe00583be8243027c09044fd80161f8a10dc09f043505be04f816e8687002c1a140ff813e03fa27bc00b137913d604f88c486bf027c1af410980160422156c09f0559017e005805e83c7002c0f144f38016235a04dc00b0135138e04f889889c3002c48144dd813e236a26dc09f19b104be04f812e89b3002c47344d5813e2152269c09f194d134604f88008993002c42641638016058a261c00b112d0fc600583f0897f027c28844bd813e147a09bc00b026d12de04f8542896b027c2d242c1813e0b02259c09f19ad0cfe005833e81f3002c07c44b180161d72049c00b012512be0058dae8023027c00844ad813e2a32253c09f0ab10b1604f82c4835f027c0d7425180160942252c09f0bbd128e00584a68527027c14944a18016326224ec09f1a39126604f8d1a892f002c4554493813e29e205bc00b016d122e005880288f7027c4e54477813e334a239c00b134511c60058a6688bf027c4f1445d813e32a222cc00b100d115604f890e847f002c11f444b80162fca21dc00b2e4510e604f8a8a886b002c8e844338016) (q (ReplayFast.packedGroup 6 0xc61440b7800631b2059c0031929029e0018c9c813f000c664409b800631ba04bc003190902460018c54811f000c666408d80063142036c003029201b4047869a80db5a2ca74406580060004032844d00b209cc22b806d05c60a4a036c403007e09cc00480af09b602d4123814b0ca645fc0a1842d01ce2ee4005c2bd0016379a032c457080611341fa803f01c611cc00480f5124d016602a80590076107c0f4844d00061bdc01a816e80ab231c37b80590532000c02c801100ca118c37b822500aa05ba032c00300b2107c0f48001118e1bdc01d8449006a104a02cc05900ca3ddc17b8fd480cb000c26b825303020194000405f918e017a032c0d300c7191400b40598006000474680d3002e19140cc803b1cf63a4436886f71d12107c0318e8b098a0162031c0031d023a44000805909763a1c22481151d06065c2358cb280bf135c153405d91960aa40048003000a0e8c078807b07b5014e9e98823113e20a43d2881f21c615d446c8d47291a506ca3b80ed268901463fe8e68806b065c08a805e8067000c02c402985de22a41768f64803305a40004017800e37d400b80291fad005e7e480071bea005c7cc8e8f12363d8c0a582e91ef1005e0038df5002e12e40e18fc0802f000c0198f7900323f5c74780071bea00d42c18017044e108477f8245274a02cc00040179d1e4ae4174827f1ec60bcc0368f8d0322005c9c7403580663de400c8fd71d1e00d40038df500723f4c2fa80c51dfe4ae417982e900a209fc7c68f63120a01b40469525090100ce003814b1be900a6019814b1ef1006674780071bea052c17b8f78800f3f240308053000e094c7bc8e8f0fb600b473b8fd308f21b5411c83c91dfe06f47d1805d21864d3476086b905c9001e0318e3b00a63a3c3ed80611cee3f4c0038fc900323f5c03188cb1cda014c7e98e3b0f220194014401980620062003d1210f9a1e8c00380008063000c018869a804f000c018401980c6014c747802d00c239dc7cc81c928f209fc4658e6d10521e6ca258fa3004e3f5c00c8eff01220dac04b809b269a0d1c34d409b86d60524138409794220ae2048ce8f005a014c7cc947910521e6c0308e7728963e8c00c8eff00ba16b403181c9004e3f5c73688cb04fe0ec485c878707ae08841a6869a8033014c0308e7700323f4a036cd2f29bd009e7478f9928f220843c2806300a6018473b81c91cda232c7e48fd3106e071c013406380a6018473b806d039209fc03183c880db3f24000845700d9018e004803d04fe12f42078f3880a700040298f991f92018c2a785db0bae160c7478fd7012e024471d879108c21e74a408eff0b56057a048c03d0121025e1b9809181ea20da031c0011f92018c036c5371f9d018e001805300c23e6403187911d1e51e4414879b01fa01b44ad8f7905ee1a6c7eb406d884e114415286e71a7d018e00180531f323a3c2bf818b228245c477f8043044a08cc8e9969106923de2029c41d1f460004024805308ae112471d87911f5a00ac1c7879300c5014e7e78fc90a6e0002025c003030212341f9403385ee3a3a014c837004f06d477f4019808e2d640138f988007000c036400f8b5a15141c440038006003c06c801903c604e40048053086e024200cc0030032003c029855d0052108c038814500ee053423084a3023e03ec04f402980521014001813900120064007805301b2024468282c68053000c014855d0ba6002400c800f00a611842338427027a141c257872902921762014c009001e014c014855d00060064aab8447012e0ae2014c52f08c5000e00480190066000c014855d0152111a014c0330032000ca7080290892108c2ee85d30012000400780530c86212c34b8f351c6e3f3c6f880b71fa100ce014841d027200cc0658d970266108c8c585c70ba60024007805308c614bc128848b0aba19c2019c029084617740078f73013636940af4003805211240c480030846462c5ae841d080a171c2e984ff088a110c08a887704f613da014c13900a6003c23085dd0012062432181870006167c0fc9285084201c403b80cb26c63dcc7bc8e2b1ed63da4777815f02fe4f4c01980a307d2012c0f280a7103e1ebc3c08f27020e027401440cb8bba000400c8189058a122408b40b78aea046a04fc4b71141024609c80f6810f032c079400f816e021c036800f003200dc0388003025e027c048840d01d1027e04f80870012014c0a381410542129a04fc00902720ee40438139030601c401b8297016a0712007c0870312224c00781390012027c20d8297030618543f34161852e35ea043c161084e0024043806d0bba171c00c81890fce00f432990a1058e45b408a90fe82c301b4004844d007e171c2e9845702c2212c8bf847282c3115c043806d2d1606242ee841d0fce365c00c800102a6424c2e79665062a58fa043c1610bba021c0b0c69b007a04d607a8012823711d445740bb87720a346f140b3ad1602cc7b980bb19d6178c160833708b902ee53280112d1602cc26a843904f23dcc004820900fe2d744ca84f4816700242498583023611ec059815328aa33ac374829305820e7418381770a5e0ecc976838104ba20b2059c583023604d48f580b3079e10a44dd9717089611740d68147083219d4295830b0176087a059c583283202ca08dc58b0062046c0a940b3a642) (ReplayFast.packedGroup 6 0x654000811b040204f40fc80f9061e085c13e40078012001c1c3852f1f89001e02a800700de042c08f83d105ba14b406180a91c6d047e0378007033201540e8811f1c6a04a429f887f219a05e40668be301862d02094c00903b5047e0378007001204bc07f80cf02e5042e037800916bd001e08f801100aa00ac0038129027a00040fc8487087a042c7d44129823e03bc000411f80de047c09480090332366c0b9d27116a904a608f806f001204bc5a080cd017d047e03781948153148c192406f823e080460c887f115a01541e8813d039a06640a3806f24e207e41bd86271ae20574192813d0b6a080430582ab183221f43fd83fb02e602a41dd825d094a0b2434982ff046a0bf2054d19f0f3e04a4445406f90fe22b443c9165027a051c1cf80a903f20dec8a4806f246902a60e6811b087a02a4117827d01ee59d4170411f839a046c0a3800103f21234938822f087a029c0bf8033133a02a41fa9555019a175c0598433059a59d408f41298d0e079a08dc0010312046c019813d03a213bc053955510fa22f40fc814706761544094811f1c2a02ca0c4c147091a08b42dc8189064a20c40cac00905b90626246822d0676051e0c0807b07b903ae33c9670809303ac0194045aeea011402496a281b3045c04880d92dc6031209fc48d27c904ce19c886282531a9c275959c82031dcc31480cd06f209dc07f87ad0daa22c40ae40c98c521fbc45888c90c9e07f42d8824a80d716dc03540998c1204043b987c30f821e6c3c6809927121c5c064948e813345ec43f88ad219a21e442181d1014a51b467a8b7328960262091c62910f221fc4429165219a22b440d88c9103a2534326813f07a9040e1d39702820316cc31294d081ef21f443292a5080e11fc23e80c70ea20b3206ac01d1bc102a68f081bb24cd025605a83e0803b004400e8061003e03dc0a38eab038640a49e4881f10a6015495c800900723dcc43884f91fce3394a049015099e10844208358803b39ec0088061003e051c004803907ee03d427c8101003a1a6c675809519ce1ba4371884f1a0a058c0fd8460812b01fc030801f0d8e470c1ad896501a9007601c8009028e004407b807109f204040e182af001203d4019801d1fe202540f180f9072a3d9a00ec009015200cc34d801d19c233ac67381c48203018400f80f70382041c01c80f5038604043b6827f2572040c7bd410181ee018400f93c9103e214c7b9819b0202040c8158f650716502480b84cf0842210410c410381ee018400f93c9103e214c7b982f11fbe199c0d9849f1fb6133c2108841045503de030801f1ee612e40e18f7081ab26747bb8eef265a38aa058c0b5024502561ef8745098501de02a80f080af505c02ac27f00aa0024054841680ab09fc10f80110706087c0ca827f002e39b447a80550462015c46e82eb02525264697846504fe02c4393405784fe0254118807700aa0b6c64b819511ea4ee42638e6d043e0d2c1a083d9038e06ac53e84f10572133c5a98056812b08c403b805505b6065447a93b9098e005c36993bb06960d040d58259001210c4019860d02064e2c5b54077843e09fc07b80172772015416d93bd032a23d4367827f098e325c1ff88210f0a07844ce86fb044a39b40ee809511ba00541758077025234bc85c84c902660d5a04ac0172772015416d93bd032a23d436784c7192e0ffc410878503c2267437d82250682052c8b94055832a23d473693b9002e087c13f823103ba02549de80550d9e0d2c1a083d9037a267410981d7001201044d24095846207740ca88f51cda4ee400b821f04fe161404a86d327760d2c1ec81970356062428e836d08d902561188423227610742c281dd032a23d4736821f01aa082c1a581bd03e2025206acb5d01aa004a118c21f04fe03da10fc0111195065613f821f11960a1c2c38194843f09fc1c1869a83d733ac03f81e883c3150430681e082070a4408141299cf20a4471440959cb2382c0008e6d002e09fc2008e8106423a0c22480950e4607aa043c129010d02b605682b480a709cc0578e6d029601b405d83b9051a3ca47c78083004e014a106c0f1091a0e920c7c0f107a23004b52848d0a4a2ffca6792371215014e73e85171c5a005c7be82f100a501d635582670d01012e0048a5300962f040048b29041a0604180818f171e260c4c387730cda14f4928837d00ea19841df84df27062e62106c04b03021234180404b80120604000804b091a0f72025c181035e085c02581b9073a499440c888103023064b5084e906c506e60c0848d07c5000e00181b883b3000c0ec410d80060432105c00312b5056600181588303000c0c040f1800603c2104c00309e907fe001874c83f7000c2fd41f980060b0209dc003027507ae001829283d3000c90541e3800612720efc003093107260018492838f000c10441b5800611ea0d7c00308b906b600184388357000c8394199800624aa0cbc0032b41064600184248317000c8e94189800617920c3c003078d060e0018c8282ff000c61d4177800632220b7c003188505a60018c4e829b000c63e4145800631aa09ec003063d04e600182d4825f000c5ad411f8006317a08dc0031935045e0018c5281fb000c15f40fb80060a7a076c003053903a6001829a81c7000c62c40d9800630ba069c003198d032e0018b44818b)))) (q (q (ReplayFast.packedGroup 6 0x13635481d10c5203343b983c10e0a4fe42e890e725fe22443d387ed0b6e16cc4068379009a03ca035c08b004a33ac0e681810ee618a401181dd078206f4035830104360fb4354808110f245949fc888d07561c0c1d381ed295a05c412a82b31612031c1cb84ab087a0fcc22a80f680d7008c04281810c5209fc066848d00d6149c6de953711da33ec13488790c120294023806722ca1e4caa482b280d7060424680cd03ca07343b986290782261c5d486a9040e0814043887910fe4594402888d219a22b4159824f06f203cc03593fc810f0604529917a810b07340c08629011a033424688c90fd61fbc8b287ff11021eb445396711b7a0de4079815d0daa1b2c4c389831752028c0528313010e0212046c1810ee618a41e0830104360fb4354808110f245949fc888d05620eac3818255074e52b40f6408b868200940c086290046077467593df119a453c0de83a705921d1c36e928503fa022c1f18b2111924954494408b830218a40e6808b06022ed45eb80cd02ae18bc494408b839a06043148527010221e48b288051192446c1d5408183025a7c3ef81de80a30334314917b299209a443c856d0b664594402804d815a460a012c051004a01341a8842a80a302040288c568103022c0408051187e0244046813281170144045802316920094026810318660d2c9ef837d2a7a06c2045c05100aa2fa2040c3a100a30144040805507490206028830d012a0e7c04589af10322204040409581161da4012804d00460ea408180a70815022e0e681d30752008c1cf405180120142040c9c703610146028807b0195014604a808b02fe2544040805081170254b508c3d091a272429389c503a20e8c345955f02d6022c30586ff013209ac61a843d0d3641e204ac07b0a4e074408b868b004a0134288807f02d201e4197913b0189022e0bf813f187101462468050804b08940124051891205ba012c04d014201840128d3101160134016830b227635fa012c095011633ac0268341016601440ee8025145a0a8c0a187a880a301340458ceb06820274060804d011633ac1a080b3012a028403080cf02c20e9c04e8023004a005c02a802d038e439416f81191de6085405482f10d160142067c04d011633ac1a0809d0182071c8728ba705de0462060c99d00ca35fa059c5550356251a053c4e70361028604a808b01420eb41d3804d19d6029c054833b1bc20d0404e80d91bee16e43458df3185630cc0e382cb174e377a054c117061a30c45a340a7811633ac1d3804d02960cfc0a080a7133a07a400940a18116013467593df068202740a58de31bee0be46e4409dad16166c4a3409580aa0834000408d89de06c2045c1b1011a022c003804d012a0cdc00483a911125c1427484870622085c1c6409580f6022a046c08b000e01340d8808d00f60c32046c1d30b720cf4277836f10c60e82045c0e9000e0004244816f01160024065408b812202060d88527073a473405484e9011a19440b4407399c62672026cb99009a001c1f78181091a25440048b16809b06c41f78181091a07443b98081162e149429e887b22c221f442f80730a762e4402681a5074e028405280a3037a13bc34786d7099a132c2db83f707fa12440b18b990d362e4c39783a3033a06a40c24081804601ce02a8b7a809f178c0278ceb003a016e0258337000d013e2f1801504f204d42f1804f113a00248bf8ceb00960474185404f8bc6005413c801105420a8c0278a65024a33ac1b8403f866e007201ac011001209fc01684270b4200d42ed807300b606bc104803f04f20c2c8f890c3050602d40844073805a109c01a854f0bb6160c5ae80090822105403983a7227653e4b4880e506160592039c27f000e064c01f863f0a6900fe016859f051500d60168427027600fc20a803507e20044004809502c6030414b82490ace0ada01fc225005a109c2d0827f007d00d6016813b044a109c2d08b5d04fe00d401fc05b04121ed201ac43f034100b6016807d084600d484b8b5d03ba020201ac0350bc600b420e842300122d740208001048e5dac01f8f7302a603d49d2848306d2092201fc423005a00d4000804116ba178c03e8011083a16141048159094201cc23f8567013a209a01ac02d006a101409a4035804e07a2016c0010b0a107403e968b004e082c016803f048e002422b844d011600d424b80f50ca645fc0738bb902a6136c5f8402d8082108c20e807d2d161614013820b005a091cb45841d01ea5dac0af893c805b09fc00882a9002e23ec2ba80b301de382c7188e1d2efa00b40908229051207dc0ad40b3808203d4010407d804e10742c2800100aa10140d681111b3a116407880b32d160044211820b00fa3f246f78f9f1f963a2477c8575024102ce2118015008200242f1841d0b0a16c402a800101e200140c881ad039a10046ce811102a213f422c8809031e01f423b83331ee502a66df88190f6e0e742948960814f0b649b4406f8326001e03781d10332001c08d80a9014e00cc29184e9016626ec10b840703f205dc29e80cf2be221ec39e88b500120c1409740a980f601be003806f04fa13a4192406f823601bc1008199028e0c9410b89bb03f20dec203813d0c4e148c1fc83fb001219b416e969f247a533c6ae88790c1618242da81a301a2210c23796a70f1a1f0437f8bd480df) (q (ReplayFast.packedGroup 6 0x2454057977d003e00849e98029105100f6036800d003e1424178879880330054036800d003e008411b8019007e00f406180410b46003400588cd00890106036800d003e008411b8019007e030c0288349008101462d1800b008b45fc1104041801601b401f800d003e008411b8019005a167c00583530636052405a802d04f2007c0078426807f003400f819e807b01b400a81f3001a007c0108237003200b448a81f507fa20a402a977d00531d2c000401580520054016803b80da019200ac06d005a003400f8019002a0082005c01f0016094c112802d0073015c0068f5305d23da2005c225001600a60368055001a372a005c00b005a01b400cc00d139d002e005800d00da00a2005c00b0b6200e2005c01f0b6209341398041048e006405784db089a02d421684030712194c087800b06c100660368273002a003400f8020802b003400b80192ef90036142801500da003400a8009029207bc00a82730af600fc01e80af00a5003601c801504e6003401f8243008a02bc02e803b226a15bc028404584e60a84132834526d100f6004811321421ef200ac00d007e007c008803d002a0a8413294df076900f601f800d003e092410790af076900360228273002e15e401f800d01ea00f4029c05d00aa007c6f185af1de1014602a801f00a20be47cd81192571014602a801f0179003608980f5001a1412022c009007e007c02283b50226537c00a80112142582a022c03f003e094c00882490b46011433b8a1b062e34cc05c82d7242d01161da803f801200fc028804526d20d945d38367215e01540088113003e01ac01e827900ce014c67581c701060a3a035c8e5057100fe004801f007e0144022936906ca44d485780550022007c112806b16ba437c3a48a492556541c280850280d7014400f8249042201149b48011074e02ac136405180120114028936906ca2e9c33d90af00d6037c01c81c710e6014a035c05101be01149b4836500cf0d2c0294051808a0d9c5d390af003e019c33f818d00a1019e2ab821d04ae018602781c680a301145d38557003e334412440458012011400f913b01be534c02940458076007c01fc0df002900ee00f83450492083c11280f504f2001201cc01f085d00de2c1804f0315007e01b806100720fdc016801100760004022806d003e0ba4852803e808b00e401d806107d6011201dc03b01e900fe03f81808073052c01c806101aa0ba40e18055006e3d4c7ae81bf1eb500e601c80f4806f052c1128037007e001a01bc061006e08d4022403780ce33ac11281c7006e01840288657074e07a4130804480cf052c675806101aa0bdc34d8fd480a3000467581f100c2064419d8044809b0f34a60810c806f00dc03080458296035201bc225006e08d41138efd066e03740034037844e0ca401b82250842013c02a8001008a02d4206804d03b2160c09a404d8652013c0168a7b05ee2e740f58f00808b01c43b68093035900ae004802b008a06f401284ef06c619b40c080070eea12340808123010d00ae002875300aa060468c802d2c5100160048045009a01fc03b8055004a001405d828d07720144033802b07a1019e01280770c5201546df881122ca004400b860b00d6019c464406b802245c44a88f7d00fa429a033c5af1cf90146022828d008a01dc02a83db180e166494f404d80ee015401280070c62073c5c780d702aa4fea022c025000601140c0805512aa25643188ceb037a2e3c34e862911da014467d402b8a4e01341c8802a809b12343b985270f6600aa022cceb0006011403b404789de13a40694045800601141aa8511004a013402a806b00120014293802b079613b4181402b8c520334476826919f645ec304802b10f2459415a82b3008e466ca87806680d70d54012800300d603340e8848d2ce203fc07580bf196a21e42f7919b005645943f09461056901ae03f834b22760ab47b9404d8a2201541aa8c1b184a0f6c27680cd03a21234a6380ff01d632d42b685ef0fba466a022c0250c52144400183c10ee601340358055183626d461289b907b61a9c27680cd03a2123449480ff01d602fc43c825b00562234022835d02561e3a035cc8717fa0edc0db8c7e809b009400187730c5214441e0804d00aa264c5fb8997077a2fec2768929019a074424680ff0d4e21e465a888d0e3a0142026c02500aa059c01187730c5214440e685270722055c0be88d10f6212340c884b527f1008e03f913a80070094026807f227614440818ceb0046000c0e6806b0102033403c808f012e027c04d815705960cbc3484079839a01e40c180d3016e055c070812d03aa202a03cc527039a1a2c042814d01c60cbc03c40858d165b8c3cf84ed0289020607e80fb01da5b8c0c3406b804633ac08181dd0006073403f913b25561d8cb8185110696004403582230102018c04283c309ce0cc2042cceb00fe44ecb8182230a22040c34584b521ea117a040c1cd2a6e0f0c1d783c5065e5842035c1cd0782033424680c911021eb48bd837902ea053c09381a6800701fc89d92ab0ec65c0c288834b00060204246806b01922de45b788811251020611182c3059e5b8c168406ba5561d8c288834b091a0324440917b2ce2148c1f2404d804609fc01281810ee6022c03583e303722ca4490891d1632074467581bd009a2c6c1d38a530395) (ReplayFast.packedGroup 5 0xd0408a807d08be00b403e807b0065003e17780388017052c005800304f25a2c01c80f505dd002e004827906fa000cb458329005a16c43a9800b0d8e178c00a800700ca005c02c805d008200e4311804d005e4e7426388151022205c40f88290fb21fec45681050f3600f433492010e3e1c641d9888d06aa003c029830905a6041c092400f830220fc24680688017000c0058243044a00b43a9968b0019002e1be8003005a1d4cb45857b0652001c007800b0056005c044805d008200e4026802907ce00bc6d48619102a20440f28203103e03343fd9165007a19a444385e90bde0aca005c00f02860d4c13c80032d1600b404080df026e4f5c3ab807900ee045403e800b00b1003e003837d0652000c2d881fd001e00ac0268e5700a5003e00183530636052413c802d0ea6021405a800f084d005615d8471076500362bd805d00822e2c0144003801200346758003002a007400681dd00fe4f7c8a783a70e8e03744ce9285030206f448884ad1c0a0cbc2469537173500560a58003801a00541a78253002a00343bd834f232e0dd4b6e800d03ba036c0014015802a094c00a801b000700340ee8b5d2276053c0988279133a13f400180748037005400681dd231644ec351859b00bd0056006834b00da00341a09323133a599401c400d802a003401f801b00fe016a00dc4d704a6012a006c015004e0d440a5806d001a019c02c805d008200e4014802f02f64e7200ac015065256240374015807e002400a807f049a0904216807100761d4c041401586a6001c00d801f0ea60a8412a801700ce01140008059227e191400a8395102200940e4813922ca38540238048803f1d4c13f829707660d5400b8067000200dc2b686450bde51bc0c0889b21c6463412f801f089a01ca00dc0070ea609fc32b837d002e019c018804d00020164322881503021f644ce81fd00ae006c077846901fa13bc0da402590ce0092024c2ab0091000e155800280570aac015400585560012039c2ab00e501d603a8024801f003c012408585060092005c00b19f9020e682802481031aac012407d8016167203cc641004901de632802480e30aac1b0406b855629d2033c00b1d1901960058d0680bb002c73f405980163a2202bc00b0475014e005823c80a3002c73c4045801639f2020c00b1b9100fe0058e7a807b002c17d403980163a4201bc00b1cd100c60058e0a8053002c72c40218d42009200fc00b1d0500661078024802b0dfc1ca81fe801b009c1a4893a8017004400a800b001a007c00c84d7061600dc00940198032005401c4019802a00b40188058802b006400b8055002a00f4016806d001a))) (q (ReplayFast.packedGroup 3 0x5600195068027000c318400f80060f6a006c0030795002eb45802d04e60032001c00f0006004c005801d0842013c016875303ba01fc03081e927be453c0a083a70e8e139405894f90efe05b407284c100fa2502009c0130006002c027869a8027004c0058249001e004c13c800b00064aac035802109f9004e007800b00060184009913b174d004e0058012801f002c007801d0006013c03f806e801f00540058003009e003c112803f000600b43a98017008a010402e827505ce010c05c8050802b000c005804f006a0002007c06f007d002e0058ceb00065a2c13c80f5001e09e400580032d1600b41d383ad024a) (q (ReplayFast.packedGroup 2 0x33ac1a58005003600fa001c07b0005001e345806d0071001601180008007015400e400180020024003801f002e0112000c225000601fc002801100ce015400e80630001000e02a822500fe10ac01f8249002a000c00c40058486002a001c0030009007e0018392803b000c078401b80060ab200bc0030771) (ReplayFast.packedGroup 1 0x300aa0004675800d000a001c0074005800201540018005002633ac006833b007d001600080550006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34291 : (runProg 6 (evenMask 217) (s34291,get4 s34291 0) p34291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h48 h74 h76 h82 h88 h90 h100 h102 h104 h106 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R Z7636 u104 104),(R u1 Z3 1)⟩,⟨Z923,(R Z4466 u126 126),Z923,Z923⟩,⟨(R Z1737 u38 38),(R Z5366 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6867 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3762,(R (R Z7824 u104 104) u108 108),Z194⟩,⟨Z1081,Z4752,Z1081,Z1081⟩,⟨(R Z2027 u104 104),Z5700,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4018,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 (R Z1314 u10 10) 26),(R Z4884 u106 106),(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨(R Z2319 u47 47),(R Z6084 u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3126 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z696 u10 10),Z4247,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1502,Z5197,Z1502,Z1502⟩,⟨(R u113 Z2568 113),Z6444,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,(R (R Z7514 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7670 u104 104),(R u65 Z29 65)⟩,⟨Z967,(R Z4510 u126 126),Z967,Z967⟩,⟨(R u100 Z1854 100),Z5415,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2801 u126 126),Z6935,(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4777 u106 106),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2108,(R Z5817 u106 106),Z2108,Z2108⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),(R Z7227 u82 82),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4123,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1389,Z5067,Z1389,Z1389⟩,⟨Z2358,(R Z6228 u82 82),Z2358,Z2358⟩,⟨Z3189,Z7394,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z731 15),Z4284,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1518 26),(R Z5240 u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2623 113),Z6600,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z7535 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3670,Z7691,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1004,(R Z4624 u106 106),Z1004,Z1004⟩,⟨(R u102 Z1901 102),(R Z5481 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2855,(R Z6977 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z292 102),Z3864,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1177 u88 88),Z4801,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2144,(R Z5850 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z7255 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4164 u106 106),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u76 Z1426 76),Z5091,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2509 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R Z7429 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4322,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5267 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2672 u36 36),(R Z6688 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3465,(R (R Z7555 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z7731,Z141⟩,⟨Z1046,Z4676,Z1046,Z1046⟩,⟨(R (R u102 Z1973 102) u104 104),Z5606,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7184 u82 82),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3927,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z4842 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2237 u108 108),Z5982,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3097,(R Z7289 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z645 79),Z4204,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,Z5169,Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z811,(R Z4366 u126 126),Z811,Z811⟩,⟨(R Z1656 u88 88),(R Z5312 u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2692 100),(R (R Z6794 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3524,(R Z7573 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7642,(R u1 Z12 1)⟩,⟨Z939,Z4482,Z939,Z939⟩,⟨(R Z1786 u36 36),(R Z5390 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,(R Z6901 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z211 1),Z3767,(R Z7833 u108 108),(R u1 Z211 1)⟩,⟨Z1085,Z4757,Z1085,Z1085⟩,⟨(R u48 Z2039 48),Z5729,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2977,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z421 1),Z4026,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1356,Z4891,Z1356,Z1356⟩,⟨Z2338,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2338,Z2338⟩,⟨(R u63 Z3137 63),Z7332,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4252 u126 126),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u26 Z1506 26),Z5203,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2573 113),Z6488,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,(R (R Z7518 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,Z7676,(R u65 Z34 65)⟩,⟨Z973,(R Z4528 u106 106),Z973,Z973⟩,⟨(R (R u100 Z1867 100) u104 104),Z5440,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6946 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3827,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4782,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2125,(R (R Z5822 u106 106) u126 126),Z2125,Z2125⟩,⟨(R u63 Z3025 63),(R Z7235 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4127,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1394,(R Z5072 u126 126),Z1394,Z1394⟩,⟨Z2367,(R (R Z6240 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3197,(R (R Z7400 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),Z4294,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1529,(R Z5246 u126 126),Z1529,Z1529⟩,⟨(R u113 Z2634 113),Z6624,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R Z7705 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4638,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1955 102),(R Z5491 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2881 u24 24),Z6988,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,Z4807,Z1235,Z1235⟩,⟨Z2153,(R Z5861 u126 126),Z2153,Z2153⟩,⟨Z3074,(R Z7271 u82 82),Z3074,Z3074⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4178,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u76 Z1430 76),(R Z5101 u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2524 49),Z6348,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z7443,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4327,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5292 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2680,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2680,Z2680⟩,⟨Z3491,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3726,(R Z7759 u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨Z1053,(R Z4692 u126 126),Z1053,Z1053⟩,⟨Z1977,(R Z5636 u106 106),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,⟨(R u26 Z1290 26),(R Z4848 u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u48 Z2243 48),Z6008,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,(R (R Z7293 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),Z4212,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,(R Z5176 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2540 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7502 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4428,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5326 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3538,Z7577,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,Z7651,(R u65 Z21 65)⟩,⟨Z949,Z4490,Z949,Z949⟩,⟨(R u100 Z1796 100),(R Z5400 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2777 u38 38),(R Z6906 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R Z7844 u108 108),(R u65 Z226 65)⟩,⟨Z1095,Z4766,Z1095,Z1095⟩,⟨Z2083,(R Z5736 u106 106),Z2083,Z2083⟩,⟨(R u26 Z2983 26),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4038,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1364,(R Z4902 u126 126),Z1364,Z1364⟩,⟨Z2345,(R Z6186 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z7342,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u74 Z714 74),Z4264,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1510,Z5210,Z1510,Z1510⟩,⟨(R u49 Z2596 49),(R Z6508 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7680 u108 108),(R u1 Z41 1)⟩,⟨Z980,Z4536,Z980,Z980⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z6950 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z277 102),Z3831,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1151 u24 24),Z4787,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5831 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),(R (R Z7243 u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4140,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,Z5077,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6260,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z746 79),Z4306,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5255,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2647,(R Z6640 u104 104),Z2647,Z2647⟩,⟨Z3451,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,Z7719,(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R Z4648 u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1959 102),Z5500,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2885 u24 24),(R Z7029 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3879,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1254,Z4826,Z1254,Z1254⟩,⟨Z2191,Z5956,Z2191,Z2191⟩,⟨Z3086,(R (R Z7277 u82 82) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z618,(R Z4186 u126 126),Z618,Z618⟩,⟨(R u76 Z1440 76),Z5136,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2528 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4344 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1629,(R (R Z5297 u106 106) u126 126),Z1629,Z1629⟩,⟨Z2684,(R Z6761 u82 82),Z2684,Z2684⟩,⟨Z3498,(R (R Z7563 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3739,Z7768,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1063,(R Z4706 u126 126),Z1063,Z1063⟩,⟨(R Z1999 u47 47),(R Z5656 u106 106),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2940 113),(R (R Z7195 u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3998,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1297 26),Z4856,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6028,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3118 u108 108),(R (R Z7309 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4230,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z5184,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u26 Z875 26),Z4446,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5350,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,Z7587,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7662 u108 108),(R u65 Z25 65)⟩,⟨Z961,Z4502,Z961,Z961⟩,⟨(R u100 Z1800 100),Z5406,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2789 102),(R Z6916 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,Z7850,(R u65 Z237 65)⟩,⟨Z1111,Z4771,Z1111,Z1111⟩,⟨Z2096,(R Z5746 u126 126),Z2096,Z2096⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7221 u82 82),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4046 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5060,Z1375,Z1375⟩,⟨(R u48 Z2351 48),(R Z6204 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3182,(R (R Z7378 u104 104) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z721,Z4268,Z721,Z721⟩,⟨Z1514,(R Z5221 u126 126),Z1514,Z1514⟩,⟨(R u49 Z2609 49),(R Z6584 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,(R (R Z7529 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3663,Z7685,(R u74 (R u65 Z63 65) 74)⟩,⟨Z990,Z4548,Z990,Z990⟩,⟨(R Z1894 u38 38),Z5459,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),(R (R Z6956 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3854,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1168,Z4793,Z1168,Z1168⟩,⟨Z2138,(R Z5840 u106 106),Z2138,Z2138⟩,⟨(R u127 Z3051 127),(R Z7247 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4148,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1407 26),Z5083,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6276 u108 108),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u63 Z3234 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4311 u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5261 u106 106),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2665,Z6668,Z2665,Z2665⟩,⟨Z3458,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,(R Z7726 u108 108),(R u65 Z128 65)⟩,⟨Z1027,(R Z4662 u106 106),Z1027,Z1027⟩,⟨(R u102 Z1969 102),Z5595,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2907 u88 88),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1277,Z4835,Z1277,Z1277⟩,⟨(R Z2210 u47 47),Z5972,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3093,(R (R Z7284 u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z622 15),Z4191,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,Z5143,Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4358,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1645,Z5304,Z1645,Z1645⟩,⟨Z2688,Z6775,Z2688,Z2688⟩,⟨Z3510,Z7567,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3758,(R Z7802 u104 104),(R u76 Z184 76)⟩,⟨Z1072,(R Z4728 u126 126),Z1072,Z1072⟩,⟨Z2016,(R Z5690 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z390,Z4005,Z390,Z390⟩,⟨(R u26 Z1306 26),Z4877,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2304,Z6060,Z2304,Z2304⟩,⟨(R Z3122 u108 108),(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z692 u10 10),Z4242,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1497,(R Z5192 u126 126),Z1497,Z1497⟩,⟨(R u49 Z2548 49),Z6404,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R (R Z7510 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u26 Z882 26),Z4458,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5360,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R Z6824 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3564,Z7622,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R Z7638 u108 108),(R u1 Z4 1)⟩,⟨Z924,(R Z4468 u126 126),Z924,Z924⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5370,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2745 113),Z6873,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3763,(R (R Z7826 u104 104) u108 108),(R u1 Z199 1)⟩,⟨Z1082,Z4753,Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z5705,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4020,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1341,(R Z4886 u106 106),Z1341,Z1341⟩,⟨Z2326,Z6100,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z7320,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4249 u126 126),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1503,Z5200,Z1503,Z1503⟩,⟨(R u113 Z2569 113),Z6448,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7672 u104 104),(R u65 Z30 65)⟩,⟨Z969,(R Z4512 u126 126),Z969,Z969⟩,⟨(R u100 Z1860 100),(R Z5416 u126 126),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2806,Z6936,Z2806,Z2806⟩⟩,⟨⟨Z249,Z3817,Z249,Z249⟩,⟨(R (R Z1125 u82 82) u88 88),Z4778,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2109,(R Z5818 u106 106),Z2109,Z2109⟩,⟨Z3018,(R (R Z7231 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4124,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1390,Z5068,Z1390,Z1390⟩,⟨(R u48 Z2360 48),(R Z6232 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3194,Z7395,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),(R Z4288 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1519 26),Z5241,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2624 113),(R Z6604 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R Z7537 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7693,Z88⟩,⟨Z1005,Z4628,Z1005,Z1005⟩,⟨(R u102 Z1905 102),Z5485,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2859,Z6979,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z293 102),Z3866,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),Z4802,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2147,(R (R Z5851 u106 106) u126 126),Z2147,Z2147⟩,⟨(R u127 Z3063 127),(R Z7256 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4168,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1427,(R Z5095 u106 106),Z1427,Z1427⟩,⟨(R u49 Z2510 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7433,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4324,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5285 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2673 u36 36),Z6696,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3467,(R (R Z7556 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3718,(R Z7736 u108 108),(R (R Z163 u12 12) u36 36)⟩,⟨Z1048,Z4682,Z1048,Z1048⟩,⟨(R (R u102 Z1974 102) u104 104),Z5630,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2912,(R Z7185 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3978,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),Z4843,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2238 u108 108),Z5988,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,(R Z7290 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z646 79),Z4206,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R Z5172 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2537 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R (R Z7499 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4422,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1657 u88 88),Z5316,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2693 100),(R (R Z6795 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3525,Z7574,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7646,(R u1 Z18 1)⟩,⟨Z940,Z4484,Z940,Z940⟩,⟨(R Z1787 u36 36),Z5394,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3769,(R Z7836 u108 108),(R u1 Z213 1)⟩,⟨Z1086,Z4760,Z1086,Z1086⟩,⟨Z2040,Z5730,Z2040,Z2040⟩,⟨(R u26 Z2978 26),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u1 Z424 1),Z4028,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1357,Z4892,Z1357,Z1357⟩,⟨Z2342,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z7339,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u74 Z708 74),Z4254,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u26 Z1507 26),Z5205,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2575 113),Z6490,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R (R Z7519 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7677,(R u1 Z36 1)⟩,⟨Z974,Z4530,Z974,Z974⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5442 u126 126),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2823 63),(R (R Z6947 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3828,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1129,(R Z4783 u126 126),Z1129,Z1129⟩,⟨Z2128,Z5825,Z2128,Z2128⟩,⟨(R u63 Z3030 63),(R Z7236 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4128,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1395 26),Z5073,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2373 u38 38),Z6244,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3198,(R (R Z7401 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z743 79),Z4296,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1534,Z5247,Z1534,Z1534⟩,⟨(R u113 Z2635 113),Z6628,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R (R Z7542 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R Z7707 u108 108),(R u1 Z104 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4640,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1956 102),(R Z5492 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2882 u24 24),Z6990,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1236 26),Z4810,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2159 u10 10),(R Z5867 u126 126),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3079,(R (R (R Z7273 u82 82) u104 104) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4180,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u76 Z1437 76),Z5124,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2525 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),(R Z7482 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4328,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1606,(R Z5293 u106 106),Z1606,Z1606⟩,⟨(R u100 Z2681 100),(R Z6752 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3493,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3729,(R Z7762 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨Z1057,Z4698,Z1057,Z1057⟩,⟨Z1978,Z5640,Z1978,Z1978⟩,⟨(R u49 Z2927 49),(R Z7191 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z357,Z3986,Z357,Z357⟩,⟨(R u26 Z1292 26),Z4851,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2245,(R Z6012 u108 108),Z2245,Z2245⟩,⟨Z3110,Z7296,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),Z4222,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R (R Z5177 u106 106) u126 126),Z1481,Z1481⟩,⟨Z2541,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2541,Z2541⟩,⟨(R u63 Z3268 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4438,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5341,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3539,(R Z7581 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z7657,(R u65 Z22 65)⟩,⟨Z950,Z4492,Z950,Z950⟩,⟨(R u100 Z1797 100),(R Z5401 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2778 u38 38),(R Z6907 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R Z7845 u108 108),(R u65 Z227 65)⟩,⟨Z1096,(R Z4767 u126 126),Z1096,Z1096⟩,⟨Z2084,(R (R Z5737 u106 106) u126 126),Z2084,Z2084⟩,⟨(R u26 Z2984 26),(R Z7215 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4040,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1366,(R Z4903 u126 126),Z1366,Z1366⟩,⟨Z2347,(R Z6192 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7349,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u74 Z715 74),Z4265,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u26 Z1511 26),Z5214,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2597 49),Z6512,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R (R Z7525 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7681 u108 108),(R u1 Z42 1)⟩,⟨Z984,Z4542,Z984,Z984⟩,⟨Z1885,(R Z5453 u126 126),Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3832,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1153 u24 24),Z4788,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),Z5835,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),(R Z7244 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4142,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,Z5080,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6264,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z747 79),Z4308,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5256,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2652,(R Z6648 u104 104),Z2652,Z2652⟩,⟨Z3452,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,Z7722,(R u65 Z118 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4649 u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),Z5506,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2886,(R Z7030 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1261,Z4827,Z1261,Z1261⟩,⟨Z2193,(R Z5962 u82 82),Z2193,Z2193⟩,⟨Z3087,(R (R Z7278 u82 82) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z619 15),(R Z4188 u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1442 u90 90),(R Z5137 u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2529 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4348,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1630 u24 24),Z5300,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2685 100),(R (R Z6765 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3501,(R (R Z7564 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3742,(R Z7782 u108 108),(R u100 Z177 100)⟩,⟨Z1065,(R Z4708 u126 126),Z1065,Z1065⟩,⟨(R Z2001 u47 47),Z5660,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2943 113),(R Z7196 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4000,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1299 26),Z4857,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2295,(R Z6036 u82 82),Z2295,Z2295⟩,⟨Z3119,(R (R Z7310 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z671,Z4232,Z671,Z671⟩,⟨Z1494,(R Z5186 u126 126),Z1494,Z1494⟩,⟨(R u49 Z2545 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u26 Z878 26),Z4448,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5352,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R (R Z7613 u104 104) u108 108),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,Z7664,(R u65 Z26 65)⟩,⟨Z964,Z4504,Z964,Z964⟩,⟨Z1817,(R Z5407 u126 126),Z1817,Z1817⟩,⟨(R u102 Z2791 102),Z6917,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3810,Z7852,(R u65 Z238 65)⟩,⟨Z1112,Z4772,Z1112,Z1112⟩,⟨Z2099,Z5750,Z2099,Z2099⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R Z7222 u82 82) u108 108),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4048 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,Z5061,Z1376,Z1376⟩,⟨(R u48 Z2352 48),(R (R Z6208 u82 82) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3183,(R Z7381 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z726 15),Z4270,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1515,Z5235,Z1515,Z1515⟩,⟨(R u49 Z2610 49),Z6588,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R (R Z7530 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,Z7686,(R u65 Z65 65)⟩,⟨(R Z991 u24 24),(R Z4550 u126 126),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z1896 u38 38),Z5461,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨Z1171,Z4796,Z1171,Z1171⟩,⟨Z2139,(R Z5844 u106 106),Z2139,Z2139⟩,⟨(R u127 Z3056 127),(R Z7251 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4158,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1409 26),Z5085,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6280,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3237 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4312 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5262,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),Z6672,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,Z7727,(R u65 Z129 65)⟩,⟨Z1037,(R Z4664 u106 106),Z1037,Z1037⟩,⟨(R u102 Z1970 102),Z5600,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7176 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,Z4836,Z1280,Z1280⟩,⟨(R Z2212 u47 47),(R (R Z5974 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3094,(R (R Z7285 u82 82) u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z630 15),Z4192,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1465,Z5145,Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4360,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1653 u88 88),Z5305,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2689 100),Z6776,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3512,Z7569,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3759,(R Z7811 u108 108),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1074,(R Z4730 u126 126),Z1074,Z1074⟩,⟨Z2022,(R (R Z5692 u106 106) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4006,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 (R Z1309 u10 10) 26),Z4881,(R u26 (R Z1309 u10 10) 26),(R u26 (R Z1309 u10 10) 26)⟩,⟨Z2312,Z6068,Z2312,Z2312⟩,⟨(R Z3123 u108 108),(R (R Z7316 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z693 u10 10),Z4244,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1499,Z5193,Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6408,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z887,Z4460,Z887,Z887⟩,⟨(R (R Z1734 u36 36) u38 38),Z5361,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),Z6826,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,(R Z7623 u108 108),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7639,(R u1 Z7 1)⟩,⟨Z934,Z4470,Z934,Z934⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5371,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨Z2750,Z6878,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R Z7829 u104 104),(R u1 Z200 1)⟩,⟨Z1083,Z4755,Z1083,Z1083⟩,⟨Z2029,(R Z5706 u126 126),Z2029,Z2029⟩,⟨Z2965,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4022 u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1343,(R Z4887 u106 106),Z1343,Z1343⟩,⟨Z2329,(R Z6172 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3128 63),Z7321,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4250 u126 126),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,(R Z5201 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2570 113),Z6452,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,(R (R Z7516 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7673 u108 108),(R u65 Z31 65)⟩,⟨Z970,Z4522,Z970,Z970⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5417 u126 126),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u63 Z2811 63),Z6940,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3823,Z258,Z258⟩,⟨(R Z1126 u88 88),Z4779,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2121,(R Z5820 u106 106),Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R (R Z7233 u82 82) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R (R u74 Z510 74) u90 90) u106 106),Z4125,(R (R (R u74 Z510 74) u90 90) u106 106),(R (R (R u74 Z510 74) u90 90) u106 106)⟩,⟨Z1392,Z5070,Z1392,Z1392⟩,⟨(R u48 Z2361 48),Z6236,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3195,Z7396,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z735 15),Z4290,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1520,Z5244,Z1520,Z1520⟩,⟨(R u113 Z2632 113),(R Z6612 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R (R Z7538 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,Z7696,(R u1 Z90 1)⟩,⟨Z1006,Z4630,Z1006,Z1006⟩,⟨(R u102 Z1906 102),(R Z5488 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2871,Z6981,Z2871,Z2871⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨(R Z1180 u88 88),Z4805,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2148,(R (R Z5852 u106 106) u126 126),Z2148,Z2148⟩,⟨Z3068,(R Z7264 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z599 76),Z4170,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1428 76),Z5099,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2514 49),(R Z6332 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z7440,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4325,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5289,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,(R (R Z6717 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3488,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3719,(R Z7754 u108 108),(R Z164 u36 36)⟩,⟨Z1051,Z4684,Z1051,Z1051⟩,⟨(R u102 Z1975 102),(R Z5632 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2917 49),(R Z7186 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3980,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,Z4846,Z1287,Z1287⟩,⟨(R Z2240 u108 108),Z5996,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,(R Z7291 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),Z4208,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R Z5173 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4424,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,(R Z5320 u106 106),Z1659,Z1659⟩,⟨Z2695,(R (R Z6796 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3528,Z7575,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z7647 u108 108),(R u65 Z19 65)⟩,⟨Z941,(R Z4486 u106 106),Z941,Z941⟩,⟨(R Z1788 u36 36),(R Z5397 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,(R Z6904 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3771,Z7837,(R u65 Z221 65)⟩,⟨Z1093,(R Z4761 u106 106),Z1093,Z1093⟩,⟨(R u48 Z2050 48),(R Z5733 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u26 Z2980 26),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u1 Z426 1),Z4030,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1361,(R Z4897 u126 126),Z1361,Z1361⟩,⟨Z2343,(R Z6182 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z7340,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u74 Z709 74),Z4256,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1508,Z5206,Z1508,Z1508⟩,⟨Z2594,Z6496,Z2594,Z2594⟩,⟨Z3326,(R (R Z7520 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R Z7678 u108 108),(R u1 Z38 1)⟩,⟨Z978,Z4532,Z978,Z978⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5447 u106 106),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R (R Z6948 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3829,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1141,Z4784,Z1141,Z1141⟩,⟨(R Z2130 u106 106),Z5826,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3031 63),(R Z7237 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4130,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1396 26),Z5075,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u102 Z2383 102),Z6248,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3199,(R (R Z7402 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z744 79),Z4302,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1540,(R Z5251 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2636 113),(R Z6632 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R (R Z7544 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R Z7714 u104 104),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4644,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1957 102),(R (R Z5493 u106 106) u126 126),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2883 u24 24),(R Z7027 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1238 26),Z4811,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R Z2162 u10 10),(R Z5872 u126 126),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3083,(R (R Z7274 u82 82) u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z608 76),Z4182,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1438,Z5127,Z1438,Z1438⟩,⟨(R u113 Z2526 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z7485,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4338,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1627 u24 24),(R Z5295 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2682,(R Z6753 u82 82),Z2682,Z2682⟩,⟨Z3495,(R (R Z7561 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3733,Z7763,(R u76 Z172 76)⟩,⟨Z1058,Z4700,Z1058,Z1058⟩,⟨Z1980,Z5650,Z1980,Z1980⟩,⟨(R u49 Z2930 49),(R Z7192 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z364,Z3988,Z364,Z364⟩,⟨(R u26 Z1293 26),(R Z4852 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u48 Z2248 48),Z6016,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3112,(R (R Z7307 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z658 79),Z4224,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,Z5181,Z1482,Z1482⟩,⟨(R u49 Z2542 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4442 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5345 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,(R Z7583 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z7658,(R u65 Z23 65)⟩,⟨Z951,Z4494,Z951,Z951⟩,⟨(R u100 Z1798 100),(R (R Z5402 u106 106) u126 126),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2779 u38 38),(R Z6911 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R Z7846 u108 108),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),Z4768,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2087,Z5740,Z2087,Z2087⟩,⟨Z2986,(R Z7216 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4042,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1369,Z5057,Z1369,Z1369⟩,⟨Z2348,(R Z6196 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7350,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u74 Z716 74),Z4266,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u26 Z1512 26),(R Z5215 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2598 49),(R Z6516 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7682,(R u1 Z45 1)⟩,⟨Z985,Z4544,Z985,Z985⟩,⟨Z1886,Z5456,Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3847,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1154 u24 24),Z4791,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z5836 u126 126),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R Z7245 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4144,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,(R Z5081 u106 106),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6268 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4309 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1550 u126 126),(R Z5257 u126 126),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨Z2654,(R Z6656 u108 108),Z2654,Z2654⟩,⟨Z3455,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R Z7724 u108 108),(R u65 Z126 65)⟩,⟨Z1023,(R Z4652 u106 106),Z1023,Z1023⟩,⟨(R u102 Z1967 102),(R Z5507 u126 126),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2896,Z7035,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R Z4831 u106 106),Z1273,Z1273⟩,⟨Z2197,(R Z5964 u82 82),Z2197,Z2197⟩,⟨Z3091,(R Z7282 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z620 15),Z4189,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1447,Z5140,Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4350,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1631 u24 24),Z5301,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2686,Z6767,Z2686,Z2686⟩,⟨Z3505,(R (R Z7565 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3746,(R Z7790 u108 108),(R u76 Z178 76)⟩,⟨Z1070,Z4724,Z1070,Z1070⟩,⟨(R Z2002 u47 47),Z5661,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2946 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4002,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1301 26),(R Z4858 u126 126),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2300,Z6040,Z2300,Z2300⟩,⟨(R Z3120 u108 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z680,Z4234,Z680,Z680⟩,⟨Z1495,Z5190,Z1495,Z1495⟩,⟨(R u49 Z2546 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u26 Z879 26),Z4450,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5356 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,(R Z7614 u104 104),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,Z7666,(R u65 Z27 65)⟩,⟨Z965,Z4506,Z965,Z965⟩,⟨(R u100 Z1847 100),Z5409,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u102 Z2795 102),(R (R Z6918 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3811,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,Z4773,Z1122,Z1122⟩,⟨Z2104,(R Z5751 u126 126),Z2104,Z2104⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7223 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4121,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,Z5062,Z1382,Z1382⟩,⟨Z2354,(R Z6212 u82 82),Z2354,Z2354⟩,⟨Z3185,Z7387,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z727 15),Z4272,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1516,Z5236,Z1516,Z1516⟩,⟨(R u113 Z2621 113),Z6596,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3666,Z7687,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z992 u24 24),(R Z4552 u126 126),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1899 102),Z5462,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2850 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3860,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1174,Z4797,Z1174,Z1174⟩,⟨Z2141,(R Z5845 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R (R Z7252 u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1412,Z5086,Z1412,Z1412⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6288,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3238 63),Z7412,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5265,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u36 36),(R Z6676 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3463,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,Z7728,(R u65 Z130 65)⟩,⟨Z1038,(R Z4668 u106 106),Z1038,Z1038⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5601 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7177 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3895,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R Z4837 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2214 u47 47),(R (R Z5976 u24 24) u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3095,(R (R Z7286 u82 82) u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z631 15),Z4196,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1467,Z5146,Z1467,Z1467⟩,⟨(R u113 Z2534 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4362,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1654 u88 88),Z5310,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2690 100),(R (R Z6779 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3517,(R Z7571 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3760,(R (R Z7818 u104 104) u108 108),(R u100 Z186 100)⟩,⟨Z1075,(R Z4732 u126 126),Z1075,Z1075⟩,⟨(R Z2024 u104 104),Z5695,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4007,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 (R Z1311 u10 10) 26),(R Z4882 u126 126),(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R Z2317 u47 47),(R Z6076 u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3124,(R (R Z7317 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z694 u10 10),Z4245,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1500,Z5195,Z1500,Z1500⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z917,Z4462,Z917,Z917⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5362 u126 126),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),Z6835,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,(R Z7626 u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,Z7640,(R u1 Z8 1)⟩,⟨Z935,Z4472,Z935,Z935⟩,⟨Z1765,(R Z5372 u126 126),Z1765,Z1765⟩,⟨Z2753,Z6880,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R Z7831 u104 104),(R u1 Z201 1)⟩,⟨Z1084,Z4756,Z1084,Z1084⟩,⟨(R u48 Z2038 48),(R Z5707 u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2971,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2971,Z2971⟩⟩,⟨⟨Z406,(R Z4024 u106 106),Z406,Z406⟩,⟨Z1355,(R (R Z4888 u106 106) u126 126),Z1355,Z1355⟩,⟨Z2330,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2330,Z2330⟩,⟨(R u63 Z3136 63),Z7331,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4251 u126 126),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u26 Z1505 26),Z5202,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2572 113),Z6460,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,Z7674,(R u65 Z32 65)⟩,⟨Z972,Z4524,Z972,Z972⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5436 u106 106),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),Z6945,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨(R Z1127 u82 82),Z4781,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2122,(R Z5821 u106 106),Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z7234 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,⟨Z1393,Z5071,Z1393,Z1393⟩,⟨(R u48 Z2364 48),(R (R Z6238 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3196,(R (R Z7399 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4292,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1528,Z5245,Z1528,Z1528⟩,⟨(R u113 Z2633 113),Z6616,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z7704,(R u1 Z91 1)⟩,⟨Z1016,Z4632,Z1016,Z1016⟩,⟨Z1923,(R Z5489 u106 106),Z1923,Z1923⟩,⟨Z2880,(R Z6987 u108 108),Z2880,Z2880⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1181,(R Z4806 u106 106),Z1181,Z1181⟩,⟨Z2150,Z5860,Z2150,Z2150⟩,⟨Z3071,(R (R Z7267 u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4172,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1429,Z5100,Z1429,Z1429⟩,⟨(R u49 Z2515 49),Z6344,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z7442,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z758,Z4326,Z758,Z758⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5290,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2679 100),(R Z6748 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3489,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3722,Z7758,(R (R Z165 u12 12) u36 36)⟩,⟨Z1052,Z4688,Z1052,Z1052⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5635 u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z7187 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3982,Z349,Z349⟩,⟨(R u26 Z1289 26),Z4847,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2241,(R Z6004 u104 104),Z2241,Z2241⟩,⟨Z3106,(R Z7292 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z648 79),Z4210,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,(R Z5175 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2539 113),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3266 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4426,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5324,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z6797 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3536,Z7576,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7648,(R u65 Z20 65)⟩,⟨Z948,(R Z4488 u106 106),Z948,Z948⟩,⟨(R Z1789 u36 36),(R Z5398 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2776 u38 38),(R Z6905 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,Z7839,(R u65 Z225 65)⟩,⟨Z1094,Z4765,Z1094,Z1094⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5735 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u26 Z2981 26),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4032,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1362,Z4901,Z1362,Z1362⟩,⟨Z2344,(R Z6184 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z7341,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u74 Z710 74),Z4262,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1509,(R Z5207 u126 126),Z1509,Z1509⟩,⟨(R u49 Z2595 49),Z6500,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3327,(R (R Z7521 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7679 u108 108),(R u1 Z39 1)⟩,⟨Z979,Z4534,Z979,Z979⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5451,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R (R Z6949 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3830,Z275,Z275⟩,⟨Z1142,Z4786,Z1142,Z1142⟩,⟨(R Z2131 u106 106),Z5829,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3036 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4138,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1398 26),Z5076,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),Z6252,(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3200,(R (R Z7403 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z745 79),Z4304,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1547 u90 90),Z5252,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2645,(R (R Z6636 u104 104) u108 108),Z2645,Z2645⟩,⟨Z3399,(R (R Z7545 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R Z7717 u104 104),(R u65 Z116 65)⟩,⟨(R Z1020 u82 82),(R Z4646 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u102 Z1958 102),Z5496,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2884 u24 24),(R Z7028 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1239 26),(R Z4812 u126 126),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2189,(R Z5886 u82 82),Z2189,Z2189⟩,⟨Z3085,(R (R Z7276 u82 82) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4184,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1439 76),Z5135,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2527 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4342 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1628 u24 24),(R Z5296 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u100 Z2683 100),(R Z6760 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3496,(R (R Z7562 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3735,Z7766,(R u100 Z174 100)⟩,⟨Z1059,Z4704,Z1059,Z1059⟩,⟨(R Z1998 u47 47),(R Z5651 u126 126),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u49 Z2932 49),(R Z7194 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,Z3990,Z366,Z366⟩,⟨(R u26 Z1295 26),Z4853,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u48 Z2254 48),Z6024,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,(R (R Z7308 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z659 79),(R Z4228 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,(R Z5182 u126 126),Z1483,Z1483⟩,⟨(R u49 Z2543 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4444 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5349,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3542,Z7584,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z7659,(R u65 Z24 65)⟩,⟨Z960,Z4496,Z960,Z960⟩,⟨(R u100 Z1799 100),Z5405,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u102 Z2782 102),(R (R Z6912 u82 82) u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R Z7848 u108 108),(R u65 Z233 65)⟩,⟨Z1110,Z4769,Z1110,Z1110⟩,⟨Z2095,Z5741,Z2095,Z2095⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z7220 u82 82) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,Z5058,Z1371,Z1371⟩,⟨(R u48 Z2349 48),(R Z6200 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3175 u126 126),Z7352,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z717,Z4267,Z717,Z717⟩,⟨(R u26 Z1513 26),Z5220,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2608 49),(R Z6576 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3353,(R (R Z7527 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7684,(R u65 Z62 65)⟩,⟨Z986,Z4546,Z986,Z986⟩,⟨(R Z1893 u38 38),(R Z5457 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z6955 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3848,Z284,Z284⟩,⟨Z1167,(R Z4792 u106 106),Z1167,Z1167⟩,⟨Z2137,(R Z5838 u106 106),Z2137,Z2137⟩,⟨(R u127 Z3050 127),(R Z7246 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4146,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1405 26),Z5082,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u48 Z2465 48),Z6272,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u63 Z3233 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4310 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5260,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2658,Z6660,Z2658,Z2658⟩,⟨Z3456,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R Z7725 u108 108),(R u65 Z127 65)⟩,⟨Z1025,(R Z4656 u106 106),Z1025,Z1025⟩,⟨(R u102 Z1968 102),(R Z5508 u126 126),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2906 u104 104),(R Z7173 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,Z4832,Z1274,Z1274⟩,⟨Z2198,Z5968,Z2198,Z2198⟩,⟨Z3092,(R (R Z7283 u82 82) u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z621 15),Z4190,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1452,(R Z5141 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4352,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1644,(R Z5302 u126 126),Z1644,Z1644⟩,⟨(R u100 Z2687 100),Z6768,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3506,(R (R Z7566 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3756,Z7793,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1071,(R Z4726 u126 126),Z1071,Z1071⟩,⟨Z2015,(R Z5662 u126 126),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z7201 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z380,Z4004,Z380,Z380⟩,⟨(R u26 Z1303 26),(R Z4876 u106 106),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2303,(R (R Z6048 u24 24) u88 88),Z2303,Z2303⟩,⟨(R Z3121 u108 108),(R (R Z7314 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z691,Z4236,Z691,Z691⟩,⟨Z1496,(R Z5191 u126 126),Z1496,Z1496⟩,⟨(R u49 Z2547 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7509 u24 24) u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u26 Z881 26),Z4452,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3563,(R Z7617 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7668 u104 104) u108 108),(R u65 Z28 65)⟩,⟨Z966,Z4508,Z966,Z966⟩,⟨(R u100 Z1848 100),(R Z5411 u126 126),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 Z2798 102),(R (R Z6932 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z244,Z3813,Z244,Z244⟩,⟨(R (R Z1123 u82 82) u88 88),Z4776,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2107,(R Z5752 u126 126),Z2107,Z2107⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z7226 u82 82),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4122,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z5066 u106 106),Z1388,Z1388⟩,⟨Z2355,(R (R Z6216 u82 82) u108 108),Z2355,Z2355⟩,⟨Z3188,Z7392,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z728 15),Z4282,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1517 26),Z5239,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2622 113),Z6597,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,Z7688,(R u65 Z68 65)⟩,⟨(R Z995 u24 24),(R Z4622 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1900 102),(R Z5463 u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2852 127),Z6959,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3861,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1176 u88 88),(R Z4798 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,(R (R Z5846 u106 106) u126 126),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z7254 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4162 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1425,(R Z5087 u126 126),Z1425,Z1425⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6292,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u63 Z3240 63),Z7423,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4320,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5266,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u36 36),(R Z6684 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3464,(R (R Z7553 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z7729,Z139⟩,⟨Z1045,(R (R Z4672 u106 106) u126 126),Z1045,Z1045⟩,⟨(R (R u102 Z1972 102) u104 104),Z5605,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7179 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3907,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),Z4838,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2236 u108 108),Z5980,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3096,(R Z7287 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z634 15),Z4202,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1469,(R Z5147 u126 126),Z1469,Z1469⟩,⟨(R u113 Z2535 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4364,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1655,(R Z5311 u126 126),Z1655,Z1655⟩,⟨Z2691,(R (R Z6793 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3521,Z7572,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3761,(R (R Z7823 u104 104) u108 108),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1076,Z4751,Z1076,Z1076⟩,⟨(R Z2025 u104 104),(R Z5697 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4008,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 (R Z1313 u10 10) 26),(R Z4883 u106 106),(R u26 (R Z1313 u10 10) 26),(R u26 (R Z1313 u10 10) 26)⟩,⟨(R Z2318 u47 47),Z6080,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3125 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,Z4246,Z695,Z695⟩,⟨(R u26 Z1501 26),Z5196,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2551 49),(R Z6432 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R (R Z3316 u112 112) u126 126),(R (R Z7513 u24 24) u88 88),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z922,Z4464,Z922,Z922⟩,⟨(R Z1736 u36 36),Z5365,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),Z6836,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,Z7629,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34291 ok34291)
