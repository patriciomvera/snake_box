import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s28551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 1080949680529866780) (lf 2751782921) (lf 2751782921)) (node (lf 131405666967755) (lf 990896933730746424) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852679219) (lf 1044943972181000240) (lf 7852679219) (lf 7852679219))) (node (node (lf 92368641532038) (lf 107215269232704) (lf 92368641532038) (lf 92368641532038)) (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 6789068426640514777096) (lf 117112149942421) (lf 117112149942421)) (node (lf 114852675792889672121417788) (lf 9002947957855609290808) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161240211) (lf 837748703581650960) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 131955623329876) (lf 66524816023577) (lf 66524816023577)) (node (lf 1135028616763703452) (lf 1044916484390125588) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3490065) (lf 9003056064037875679324) (lf 3490065) (lf 3490065))) (node (node (lf 12684894365) (lf 13825064984) (lf 12684894365) (lf 12684894365)) (node (lf 1153027620231151800) (lf 1044909887320743944) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860044900) (lf 1098969576328527910) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227975))) (node (node (node (lf 1204363) (lf 756694357259911184) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513254010252525584) (lf 909834883244310596) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121131093) (lf 120953527566384) (lf 8121131093) (lf 8121131093))) (node (node (lf 1286283) (lf 16912449603) (lf 1286283) (lf 1286283)) (node (lf 499763) (lf 12483231802) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 846751500763267080) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056887) (lf 7674755365147364638780) (lf 1056887) (lf 1056887))) (node (node (lf 116558702747780) (lf 963849490866470928) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 963886874261880908) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 7748461254658811691028) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 778255) (lf 981897974504865816) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 990873288258060308) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 801734195516145706) (lf 7181262891) (lf 7181262891)) (lf 3293521))) (node (node (node (lf 1613957) (lf 102259078152216) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 102266258800686) (lf 12550758539) (lf 12550758539)) (node (lf 133605361377491) (lf 108858899685446) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 9002893911361545863218) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 927820693310210064) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 138551351017536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 828737105475076104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 9002920942854914785348) (lf 2023615) (lf 2023615))) (node (node (lf 3825410057) (lf 10469212184) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860061) (lf 9298122896727891165262) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 7748515297854340235284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 2214797329) (lf 819740899189112860) (lf 2214797329) (lf 2214797329)) (node (lf 963883583311200390) (lf 93465736896554) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584210991) (lf 936846584397054000) (lf 7584210991) (lf 7584210991)) (lf 3277149))) (node (node (node (lf 13356032135) (lf 1080971124227833896) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 981880382318805038) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 1044950575089516626) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 7305793459875714990136) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805715081) (lf 92368640737296) (lf 10805715081) (lf 10805715081)) (node (lf 4362543159) (lf 1135012667536113728) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 8560036929110215540756) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 936857581392625734) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 1135002771930857496) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 860285394489851912) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 945837292856688660) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 10847144907794660253702) (lf 119857237147676) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8634058124478159274122) (lf 134153237332016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722499121) (lf 891816085010481200) (lf 62129722499121) (lf 62129722499121)) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 8855220874082240544808) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717255) (lf 105015709368376) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 945866977925742640) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 1080971125838446656) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 1080963973643862070) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206549) (lf 8117233999950018412552) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067245757) (lf 9003002001051137835064) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946361877) (lf 7896071233846752313360) (lf 1946361877) (lf 1946361877)) (node (lf 12886417590) (lf 131955757547606) (lf 12886417590) (lf 12886417590)) (node (lf 17248788689) (lf 6936777493816350752788) (lf 17248788689) (lf 17248788689)) (lf 3326229)) (node (node (lf 121508719730837) (lf 16107044888) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 1098953083654496264) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 8560118003799113007142) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 10939924496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698237606) (lf 138549740404776) (lf 127555698237606) (lf 127555698237606)) (node (lf 16174948497) (lf 1044942878508122180) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461525) (lf 134148204101680) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286277) (lf 131952334995532) (lf 1286277) (lf 1286277)) (node (lf 499769) (lf 102262635069498) (lf 499769) (lf 499769)) (node (lf 118211594469526) (lf 990866690986606600) (lf 118211594469526) (lf 118211594469526)) (node (lf 1007711) (lf 8117504244514963456060) (lf 1007711) (lf 1007711))) (node (node (lf 5838921751) (lf 1134986279256686608) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 1080981565829988428) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 9002839851673342902292) (lf 1990885) (lf 1990885)) (lf 3326245)) (node (node (lf 1319055) (lf 131949449314328) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 1098983322371915796) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 945849385739485226) (lf 16846250155) (lf 16846250155)) (lf 3277139))) (node (node (node (lf 2617319431) (lf 131952334995480) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 7822284274044454305838) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 945866978798223434) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 936846586276347954) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 1080943082922508304) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1080969471202000960) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 7674728314962298044424) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067569) (lf 8117513256112264724548) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 85769960259608) (lf 3959660571) (lf 3959660571)) (node (lf 8389107741) (lf 8855401042256591503444) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 9002893894868871446548) (lf 7047258181) (lf 7047258181)) (lf 3424565)) (node (node (lf 12953329821) (lf 837755300651417628) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 107758515421232) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 1098976173398310960) (lf 16175194319) (lf 16175194319)) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 1080971124630487086) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189333009) (lf 8855401021365870575662) (lf 26941189333009) (lf 26941189333009)) (node (lf 6241820693) (lf 1044956072647655516) (lf 6241820693) (lf 6241820693)) (node (lf 16846315707) (lf 8117450199120411656248) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 7084333429808762830864) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 14630469708) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 6936741465019331723284) (lf 68725718491165) (lf 68725718491165)) (node (lf 3318163) (lf 8560280153176907939914) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799962132) (lf 1080963973643681816) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564859) (lf 882810539452432392) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 9003001981259928535060) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 127005338443943) (lf 927827290380402716) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551710789) (lf 882810542271004722) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991998988336) (lf 1044938474622779440) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 3288670217) (lf 837761897721184296) (lf 3288670217) (lf 3288670217)) (node (lf 1071971074416623758) (lf 891816086688284732) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577880243) (lf 945870276460675120) (lf 16577880243) (lf 16577880243))) (node (node (lf 1663115) (lf 13825761358) (lf 1663115) (lf 1663115)) (node (lf 837769598262853778) (lf 105565599039546) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 747672308155727880) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304224522429) (lf 7305793462074738245692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 83418980732527781374738436) (lf 113259361976336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 14630715482) (lf 1531963) (lf 1531963)) (node (lf 17181671584) (lf 8560090972305744085012) (lf 17181671584) (lf 17181671584)) (lf 3391773)) (node (node (lf 270359) (lf 116553870311448) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 801722103908155412) (lf 1614019) (lf 1614019)) (node (lf 131957033582820) (lf 8560172046994641551398) (lf 131957033582820) (lf 131957033582820)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 954852740864573456) (lf 4630585349) (lf 4630585349)) (node (lf 127555698237576) (lf 92367030419496) (lf 127555698237576) (lf 127555698237576)) (node (lf 102157552558725185994768402) (lf 1098986069003329604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 134706416615636) (lf 7674674294856513683506) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5301739535) (lf 1135039058432458864) (lf 5301739535) (lf 5301739535)) (node (lf 499733) (lf 1080966173204283450) (lf 499733) (lf 499733)) (node (lf 8120885333) (lf 7674647250169005228040) (lf 8120885333) (lf 8120885333)) (node (lf 115457138689183988937637950) (lf 9002956967253887303740) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 954842293893496848) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 1135026961187029068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 7674692292762348781588) (lf 1990887) (lf 1990887)) (lf 3326247)) (node (node (lf 1564827) (lf 7822176177757792567324) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 990883183862710310) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930637) (lf 7674728333653995716650) (lf 68727060930637) (lf 68727060930637)) (lf 3227993))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 11677564974) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241820755) (lf 111057922941002) (lf 6241820755) (lf 6241820755)) (node (lf 8121131065) (lf 9003056040948131495986) (lf 8121131065) (lf 8121131065))) (node (node (lf 10035389081661512728584) (lf 85771570872336) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 100617327796375) (lf 8043708263219759530048) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 936823496532164616) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8657969217) (lf 9003002007648207601732) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 954855485616750616) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 9298239994716249522262) (lf 12685107357) (lf 12685107357)) (node (lf 893029) (lf 8560199058696801173524) (lf 893029) (lf 893029)) (lf 3473719)) (node (node (lf 1581217) (lf 7822284264148849655836) (lf 1581217) (lf 1581217)) (node (lf 99740291233316286277107722) (lf 111057050353712) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 909828284765110320) (lf 16040911055) (lf 16040911055)) (lf 3211625))) (node (node (node (lf 9740061028098951421958) (lf 107214598504502) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 62125695688721) (lf 105565330604086) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327672045637) (lf 127556167499880) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 7453376419664914595896) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 7895990169053459496976) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 116562057658446) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853205) (lf 828743699055116308) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 8560280156475442823248) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606868) (lf 1080966172666970136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 96716463925156082222497824) (lf 909832137216704520) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257831) (lf 801731996492890150) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 6715398561535624495238) (lf 85769960652828) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625501773) (lf 936846585403932722) (lf 59929625501773) (lf 59929625501773)) (node (lf 1153054011731804368) (lf 909834881834975280) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 864783495485456424) (lf 7046766601) (lf 7046766601)) (node (lf 44535523155985) (lf 103361341546556) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 1098992666072973360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 12482871354) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 8560036922513145774088) (lf 1761367) (lf 1761367)) (node (lf 1153060609606779068) (lf 8560172059089269456956) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 954848892909928580) (lf 131951059927056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 16912449656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 7231952420594004721684) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 221199) (lf 8053686296) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 891794096455729172) (lf 1613893) (lf 1613893)) (node (lf 131957033566376) (lf 8560226090190170095654) (lf 131957033566376) (lf 131957033566376)) (lf 3490127))) (node (node (node (lf 1122437) (lf 89619862323216) (lf 1122437) (lf 1122437)) (node (lf 1342130966965346314) (lf 9298113868637915480104) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 120410953392339) (lf 990900776048754758) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147507) (lf 9002857882564526833714) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 837748699420622864) (lf 11745239183) (lf 11745239183)) (node (lf 11363716799950966112276) (lf 117660629778496) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 189124053745748) (lf 7674674271766769500168) (lf 189124053745748) (lf 189124053745748)) (node (lf 2105535) (lf 7674737355146901635140) (lf 2105535) (lf 2105535))) (node (node (lf 1677910025) (lf 1080943083460100112) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026781) (lf 7896161339924160348238) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 846758101054357524) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 855771900466610318) (lf 7895990175650529263644) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98531217821735768159698950) (lf 860288695306485802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590604) (lf 828760191729549360) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 1044949475577888848) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 7674692312553558081592) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389090458612408328) (lf 702640714760290320) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 9076653869361651925142) (lf 8855401031261475225664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 747678905225494548) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 7674755370644922777670) (lf 2105585) (lf 2105585))) (node (node (lf 14698127515) (lf 95662612267032) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 666607518017028104) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443580645) (lf 936830093601931284) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 160535408869380) (lf 10469605404) (lf 160535408869380) (lf 160535408869380)) (node (lf 1053962173398212802) (lf 120952655151152) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 1044936275599491120) (lf 1974385) (lf 1974385)) (lf 3342697))) (node (node (node (lf 756683911430455428) (lf 12886237248) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446929) (lf 116560447045686) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785989) (lf 134153237332076) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329235005) (lf 909828287046959160) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161191059) (lf 819734302119346192) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 13825409102) (lf 3825541145) (lf 3825541145)) (node (lf 16980353237) (lf 909808493555744788) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 9003056057440805912656) (lf 3375377) (lf 3375377))) (node (node (lf 12684861595) (lf 954868679756480536) (lf 12684861595) (lf 12684861595)) (node (lf 96718788228421268019740704) (lf 945830694914506760) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577781927) (lf 909818389160394790) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 8486322024707295297670) (lf 8855392004271011168284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 1098983324385181746) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804368) (lf 107759387836464) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3408249))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 7084333443002902364200) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300559) (lf 990893079467360312) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 108858899480624) (lf 7718199347) (lf 7718199347))) (node (node (lf 92368641532036) (lf 927847087293972544) (lf 92368641532036) (lf 92368641532036)) (node (lf 3959873587) (lf 954863182198439990) (lf 3959873587) (lf 3959873587)) (node (lf 134704470319253) (lf 6936642379230459625480) (lf 134704470319253) (lf 134704470319253)) (node (lf 114852565098911132447113276) (lf 8560235107285029503032) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161436819) (lf 105562780467216) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 14228062292) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 81371108605972) (lf 778331) (lf 778331)) (node (lf 3522833) (lf 1099005860212736104) (lf 3522833) (lf 3522833))) (node (node (lf 14832378013) (lf 14227767320) (lf 14832378013) (lf 14832378013)) (node (lf 9445602264933595545760) (lf 105012488142856) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807751488355205487820840) (lf 9002812839971183280166) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260743))) (node (node (node (lf 1335435) (lf 819744752043212816) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 119858042454056) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271052884099088) (lf 936856481008582724) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389566549) (lf 1098999263142838320) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537279621) (lf 113260637044812) (lf 10537279621) (lf 10537279621)) (node (lf 417813) (lf 138550948364346) (lf 417813) (lf 417813)) (node (lf 135804116164759) (lf 882780298319101960) (lf 135804116164759) (lf 135804116164759)) (node (lf 1056863) (lf 8560199080687033729084) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 981863889644388368) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 1080980466318344268) (lf 138001394393243) (lf 138001394393243)) (node (lf 13060808272824844976194) (lf 8117396136133673811988) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 1080980466318344216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 1044940126843371540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 828755793683021866) (lf 16040943819) (lf 16040943819)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 107215269134360) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 8043618181331607306286) (lf 15772115115) (lf 15772115115)) (node (lf 120410953375891) (lf 1098987173548294214) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 9002902918560800620594) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 954842291477086224) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 927847081589702720) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 9002839845076273135624) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 8560226106682844512324) (lf 1958079) (lf 1958079))) (node (node (lf 84626873552489231146975240) (lf 85767007469592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362575901) (lf 8855419053356566134862) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 8117450179329202356244) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 4362346521) (lf 819740902141902876) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 1098983323848310826) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 945853783786012720) (lf 7449731119) (lf 7449731119)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 878307492130979886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 1080959575597350958) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1044950569250971730) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 7453367412465659838520) (lf 16980599003) (lf 16980599003))) (node (node (lf 14026940553) (lf 756683907336044560) (lf 14026940553) (lf 14026940553)) (node (lf 3825655849) (lf 13825065036) (lf 3825655849) (lf 3825655849)) (node (lf 68725718556749) (lf 9002758786880050085908) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 1098987168515063878) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 864791188308672536) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 801715506838388744) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 9002956945263654748180) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 10847144912192706764806) (lf 131951865233436) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535388921925) (lf 134148203995184) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 936852081955274800) (lf 62129454063665) (lf 62129454063665)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 100066832859176) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071971074416656582) (lf 101162318291000) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443662547) (lf 990902974870536240) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171595) (lf 107215269593152) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 100063611813942) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 8559955857719852957704) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067049149) (lf 1044936275868319800) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 46731190542357) (lf 8855301925681393827856) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630952) (lf 14362280022) (lf 12416630952) (lf 12416630952)) (node (lf 14832771233) (lf 7231925398996240449556) (lf 14832771233) (lf 14832771233)) (lf 3375385)) (node (node (lf 14832607389) (lf 983064) (lf 14832607389) (lf 14832607389)) (node (lf 581699) (lf 747678908379611156) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 7674692302657953431590) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195211))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 954855485617045544) (lf 127554691580040) (lf 127554691580040)) (node (lf 131955422773392) (lf 1044942872669577284) (lf 131955422773392) (lf 131955422773392)) (node (lf 1135041812513980628) (lf 6936804531906789441586) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85771571773572) (lf 954876381639639118) (lf 85771571773572) (lf 85771571773572)) (node (lf 466965) (lf 1135009369000869946) (lf 466965) (lf 466965)) (node (lf 135254360342678) (lf 1044909887320358920) (lf 135254360342678) (lf 135254360342678)) (node (lf 974959) (lf 8560226102284798001212) (lf 974959) (lf 974959))) (node (node (lf 12282159251) (lf 8043708236831480463376) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 117655797940300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 7231970434992514236436) (lf 1876163) (lf 1876163)) (lf 3162407)) (node (node (lf 1564833) (lf 1135039055815114776) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 1098959680724262932) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 93465736511530) (lf 15772246187) (lf 15772246187)) (lf 3342675))) (node (node (node (lf 4764803079) (lf 13087211544) (lf 4764803079) (lf 4764803079)) (node (lf 1548459) (lf 7896071250339426730030) (lf 1548459) (lf 1548459)) (node (lf 8929206032956583854226) (lf 990902975072010314) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 9002947954557074407474) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175854089) (lf 79172890460176) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669491) (lf 105561169952832) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 8560199052099731406856) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067521) (lf 945863681135755332) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 864783491727163416) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 963886876543598676) (lf 12953559227) (lf 12953559227)) (node (lf 860261) (lf 8117459186528457113620) (lf 860261) (lf 860261)) (lf 3359031)) (node (node (lf 1319069) (lf 9297996768450533867548) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 108864469516336) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 846777889042399280) (lf 16175194287) (lf 16175194287)) (lf 3309923))) (node (node (node (lf 79790579942186610048679940) (lf 878307492667850806) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695688745) (lf 1080959576134516782) (lf 62125695688745) (lf 62125695688745)) (node (lf 7852433477) (lf 1044956066809110620) (lf 7852433477) (lf 7852433477)) (node (lf 16846250203) (lf 8560172056890246201400) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 95667175669776) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 16107044940) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492372788973043788) (lf 8560054943508725055508) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3326211) (lf 1044946171472969802) (lf 3326211) (lf 3326211))) (node (node (lf 10478164982626875818004) (lf 100063611633688) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564855) (lf 882780300131205128) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1044916484659019796) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 100616656707719) (lf 963856087936237596) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625469003) (lf 882803389875388466) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279995991730552880) (lf 103361341259824) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 105564391079976) (lf 7046832169) (lf 7046832169)) (node (lf 1071970524325265550) (lf 936852082962071612) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16846315731) (lf 990906273405468720) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 14228676692) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 864793388137316410) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098995421161226388) (lf 6789149491433807593480) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104664395965) (lf 7453367414664683094076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 117108525670547) (lf 116557896908816) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 138553095848026) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752254009504) (lf 801722104780570644) (lf 140752254009504) (lf 140752254009504)) (lf 3440925)) (node (node (lf 270351) (lf 117653516156952) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 860288693830090772) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 909818391442309158) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375437))) (node (node (node (lf 172037) (lf 954870333050617872) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1134999473396219944) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 909835982755938374) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135041812513980628) (lf 9002839868166017318962) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301985295) (lf 702640708586242064) (lf 5301985295) (lf 5301985295)) (node (lf 958525) (lf 12885524544) (lf 958525) (lf 958525)) (node (lf 5839167513) (lf 9002812823478508863496) (lf 5839167513) (lf 5839167513)) (node (lf 2105595) (lf 8560280145480326545468) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 8855401004873196158992) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 131949449314380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 7748479269057321205780) (lf 1892547) (lf 1892547)) (lf 3424553)) (node (node (lf 1237135) (lf 756690507358601244) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 1044926379995160614) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 8560172049193664806954) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277145))) (node (node (node (lf 10134560903) (lf 878297596123529256) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 113261375242286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933445) (lf 1098989367538212938) (lf 5704933445) (lf 5704933445)) (node (lf 8121032761) (lf 1098976173398786098) (lf 8121032761) (lf 8121032761))) (node (node (lf 10035389090457605750792) (lf 702640711807500304) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135801968418983) (lf 927847084408291392) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241050) (lf 9002947931467330224136) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17249050865) (lf 1044942872938086468) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361555) (lf 819750793317302296) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 1135024762164019286) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 909808495837659156) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 1368227) (lf 8043645193033766928412) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 114355585286192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 936849882931986480) (lf 16040911023) (lf 16040911023)) (lf 3228009))) (node (node (node (lf 9740061028098951421956) (lf 12483584058) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 35737416572945) (lf 864791189114060854) (lf 35737416572945) (lf 35737416572945)) (node (lf 51132995510293) (lf 127550597431391) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 7674755362948341383224) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 8855220860888101011472) (lf 10134659219) (lf 10134659219)) (node (lf 4362543145) (lf 117661569302606) (lf 4362543145) (lf 4362543145)) (node (lf 16980353243) (lf 846758097833033748) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 990906274479308880) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020239958036) (lf 102262634922008) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 96718788228421268288241712) (lf 909801897895477256) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911047) (lf 828753594659766310) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 8486322024707362447522) (lf 1134992876326453276) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59929625468997) (lf 1044940128856637490) (lf 59929625468997) (lf 59929625468997)) (node (lf 140753663541480) (lf 936856480001851440) (lf 140753663541480) (lf 140753663541480)) (lf 3342709)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 11274911784) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434513) (lf 1098981670956818492) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 1044950569250865200) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 1335416) (lf 13624500363) (lf 13624500363)) (node (lf 466995) (lf 116560715481146) (lf 466995) (lf 466995)) (node (lf 5839151175) (lf 6789167505832317108232) (lf 5839151175) (lf 5839151175)) (node (lf 1139548161054572732) (lf 882808888305942588) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 116558702747794) (lf 9664659472) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550600218) (lf 954876376337989708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 7305739396888977145876) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 778267) (lf 138546787221528) (lf 778267) (lf 778267)) (node (lf 11953940565911115702338) (lf 909808494965243924) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925227) (lf 936839989206581286) (lf 1925227) (lf 1925227)) (lf 3178833))) (node (node (node (lf 10000343173) (lf 1134996725959720976) (lf 10000343173) (lf 10000343173)) (node (lf 12550791339) (lf 1080956277599633448) (lf 12550791339) (lf 12550791339)) (node (lf 133605092925651) (lf 1044943978019749958) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147495) (lf 7674728338052042227762) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892722831) (lf 864770297587499024) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (node (lf 189121772027928) (lf 7748461248061741924360) (lf 189121772027928) (lf 189121772027928)) (node (lf 2056439) (lf 7674755369545411149892) (lf 2056439) (lf 2056439))) (node (node (lf 1677893641) (lf 1134986279257047056) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311931) (lf 9298113889528636407886) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 9002857866071852417044) (lf 1925283) (lf 1925283)) (lf 3326251)) (node (node (lf 2214830105) (lf 783712105122873372) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 882798991828877354) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358860) (lf 846774590507466800) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 11274838056) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 131953073193006) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 1044949469739343952) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 8560136028093227171896) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956873) (lf 9297861653864642740240) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 981890279936835648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 6567788569145960087572) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952513) (lf 909835983628353606) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627475) (lf 927837185984806936) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 747672311309844488) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 9002947938064399990804) (lf 15638241477) (lf 15638241477)) (lf 3440955)) (node (node (lf 1368103) (lf 113260167282716) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 127556167467056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 101162317971504) (lf 62129856946281) (lf 62129856946281)) (lf 3178861))) (node (node (node (lf 79174032212100) (lf 12885450816) (lf 79174032212100) (lf 79174032212100)) (node (lf 11216124835161333678120) (lf 119858981978166) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134705007206611) (lf 134148204101727) (lf 134705007206611) (lf 134705007206611)) (node (lf 68726792364093) (lf 8117504242315940200504) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 819734305072136208) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 138552290541646) (lf 8120639529) (lf 8120639529)) (node (lf 14832803997) (lf 936830091722620948) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 1098992666073202768) (lf 3408145) (lf 3408145))) (node (node (lf 14832345243) (lf 1080969471201902616) (lf 14832345243) (lf 14832345243)) (node (lf 106115557171361) (lf 990896930509520904) (lf 106115557171361) (lf 106115557171361)) (node (lf 15503777959) (lf 936839987327270950) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 1384489) (lf 954848890963263516) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 882810542673657912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663492304) (lf 1098986069003108400) (lf 140753663492304) (lf 140753663492304)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 31339370061863) (lf 95668786282536) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967751) (lf 1044940129259290680) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395719213236274) (lf 1098987168514752560) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1138699) (lf 981890282822516800) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 963870381587398710) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206597) (lf 7231790284410349322248) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792886373586534460) (lf 9002956965054864048184) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7748434236364146507923) (lf 864770298393133072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 138552693194836) (lf 105565532897448) (lf 105565532897448)) (node (lf 778327) (lf 1098959680723877908) (lf 778327) (lf 778327)) (lf 3178773)) (node (node (lf 12684861589) (lf 14362001432) (lf 12684861589) (lf 12684861589)) (node (lf 1153027620231151776) (lf 74774039224328) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 6936804525309719674918) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293511))) (node (node (node (lf 1597579) (lf 837759150552727568) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 131952670539816) (lf 128105521160329) (lf 128105521160329)) (node (lf 16174948559) (lf 945863680263340100) (lf 16174948559) (lf 16174948559)) (node (lf 112434676557187077582389332) (lf 127550597431344) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187973) (lf 116559171977292) (lf 1187973) (lf 1187973)) (node (lf 958515) (lf 963872580610654266) (lf 958515) (lf 958515)) (node (lf 135804116066455) (lf 909801896485978120) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007735) (lf 909830486070214716) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 1080943082922934288) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 116556286296140) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 8560117993903508357140) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 1319067) (lf 116556286296088) (lf 1319067) (lf 1319067)) (node (lf 125358554259650) (lf 1044916484390510612) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943787) (lf 891806189405732906) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 1105927) (lf 1335320) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 837765196256067630) (lf 15771984011) (lf 15771984011)) (node (lf 133605092909203) (lf 1098987168514957382) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 8560199075189475590194) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 963849490866044944) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 963875879145537600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 7674692286165279014920) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058960071049406) (lf 936856481880997956) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1269787) (lf 954848888546885656) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 981897976518230094) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 8560172037099036901396) (lf 7315726437) (lf 7315726437)) (lf 3326257)) (node (node (lf 4362346513) (lf 102265050841116) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 105015306240048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 1044932977064558640) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 1122313) (lf 11678277678) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 95665565302830) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 115455969452114) (lf 6241820741) (lf 6241820741)) (node (lf 16980598971) (lf 7674728341350577111096) (lf 16980598971) (lf 16980598971))) (node (node (lf 14027071633) (lf 8855193839290336739344) (lf 14027071633) (lf 14027071633)) (node (lf 3825655833) (lf 14227767372) (lf 3825655833) (lf 3825655833)) (node (lf 51132995575837) (lf 765693303735009300) (lf 51132995575837) (lf 51132995575837)) (node (lf 3285391) (lf 8560226109981379395658) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 12214255640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 860288693024784392) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 8560280123490093989908) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 100617059377319) (lf 10469965852) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162635) (lf 860288695843356722) (lf 59928820162635) (lf 59928820162635)) (node (lf 111225898279995991999184976) (lf 945859281344233520) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3457393)))) (node (node (node (node (lf 9518817189505810874372) (lf 3441021) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 57727112241161) (lf 102265856147496) (lf 57727112241161) (lf 57727112241161)) (node (lf 936862535504150670) (lf 1098979471933562936) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443662515) (lf 1044946171204288560) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 1135012670153392192) (lf 1269899) (lf 1269899)) (node (lf 133603213631667) (lf 1135007169977614390) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653364932) (lf 666607518889443336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719069) (lf 9003056044246666379320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5704458261) (lf 864770301345923088) (lf 5704458261) (lf 5704458261)) (node (lf 105565532897448) (lf 138552827412566) (lf 105565532897448) (lf 105565532897448)) (node (lf 17181671632) (lf 7305712375291212873748) (lf 17181671632) (lf 17181671632)) (lf 3424537)) (node (node (lf 8117414157133615939732) (lf 16912449560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 81370236190740) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 8560136018197622521894) (lf 132506789404841) (lf 132506789404841)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 89619861962768) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 981877083783921704) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728595) (lf 107759388057668) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 7231952437086679138354) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1171471) (lf 1080977171206242382) (lf 1171471) (lf 1171471)) (node (lf 958521) (lf 954865383637680186) (lf 958521) (lf 958521)) (node (lf 135254360244374) (lf 74774038839304) (lf 135254360244374) (lf 135254360244374)) (node (lf 974943) (lf 936852083834486844) (lf 974943) (lf 974943))) (node (node (lf 14429642899) (lf 7896161305839299887120) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 1135024762163740748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 7305757411287486660628) (lf 1876131) (lf 1876131)) (lf 3211559)) (node (node (lf 1269911) (lf 92369446043676) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 860288695038050342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1126030764498567338) (lf 7674647268860702900266) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178841))) (node (node (node (lf 4765048839) (lf 864780749122306076) (lf 4765048839) (lf 4765048839)) (node (lf 1540266) (lf 8855301942174068244526) (lf 1540266) (lf 1540266)) (node (lf 8929206034056095482002) (lf 1044946177043005514) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1112522164304265398) (lf 9002956961756329164850) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44533509398537) (lf 1134986279256260624) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107859607) (lf 1135012667535753280) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 8117504215927661133832) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034801) (lf 9002956971651933814852) (lf 8658034801) (lf 8658034801))) (node (node (lf 3959644179) (lf 11274616856) (lf 3959644179) (lf 3959644179)) (node (lf 106115557187741) (lf 9298239993616737894484) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 8560181044298291658772) (lf 7852630117) (lf 7852630117)) (lf 3408183)) (node (node (lf 12953329809) (lf 105563585773596) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 108858027065392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 882806686598234160) (lf 16040943823) (lf 16040943823)) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 12215148598) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416622097) (lf 1135002771931463726) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704818709) (lf 120953527591004) (lf 5704818709) (lf 5704818709)) (node (lf 16846250171) (lf 882806689282687032) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 783705505100316688) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 983116) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839352759550854397980) (lf 9002776801278559600660) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3350935) (lf 9003056054142271029322) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 12482723864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 891817738707189768) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 9003056024455457079316) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 127005875314855) (lf 981870486714155036) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132727140421) (lf 891817741525762098) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507192074449) (lf 1098981670956531760) (lf 132507192074449) (lf 132507192074449)) (lf 3178869)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 3825541129) (lf 7822284270745919422504) (lf 3825541129) (lf 3825541129)) (node (lf 1712209) (lf 990895278490615868) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 1044949469739221040) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 8855301948771138011194) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002017000365523092) (lf 7231871349203642138632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153060609606975708) (lf 7674728343549600366652) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 117108525670533) (lf 117657408552976) (lf 117108525670533) (lf 117108525670533)) (node (lf 94902964506261946789871642) (lf 16107110512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 17181573280) (lf 9002812830075578630164) (lf 17181573280) (lf 17181573280)) (lf 3473693)) (node (node (lf 778273) (lf 119852807847960) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 828743701672427540) (lf 1663171) (lf 1663171)) (node (lf 128108541542568) (lf 7748569350945473429542) (lf 128108541542568) (lf 128108541542568)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 981874338628845584) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488267) (lf 8855392010868080934952) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 936857580520210502) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554908639444) (lf 7231970451485188653106) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 9731956875) (lf 783705503086870544) (lf 9731956875) (lf 9731956875)) (node (lf 7852236821) (lf 113262583201856) (lf 7852236821) (lf 7852236821)) (node (lf 8120885273) (lf 7231952413996934955016) (lf 8120885273) (lf 8120885273)) (node (lf 2105591) (lf 1044938474891575356) (lf 2105591) (lf 2105591))) (node (node (lf 963870385950048390) (lf 963849493148254224) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548349) (lf 1135039055815114828) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 8117414150532183326740) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 1564823) (lf 95667980976156) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 91266713640998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144652) (lf 909820590465564714) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293529))) (node (node (node (lf 11208302727) (lf 864783498371137576) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 116559910174766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433491) (lf 945870277333106768) (lf 7852433491) (lf 7852433491)) (node (lf 113643749955258445950943288) (lf 7231970454783723536440) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389090458612408334) (lf 7822122127965194256400) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 7010591510958326464662) (lf 8855392024062220468288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820175514) (lf 1044909887589253128) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105597) (lf 9003056050843736145988) (lf 2105597) (lf 2105597))) (node (node (lf 10537361547) (lf 864786790262095896) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 1135039055815180400) (lf 12953559197) (lf 12953559197)) (node (lf 958565) (lf 9002920916466635718676) (lf 958565) (lf 958565)) (lf 3522871)) (node (node (lf 1400995) (lf 864776898415689756) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 115461539381296) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 945857082320945200) (lf 16040714415) (lf 16040714415)) (lf 3260777))) (node (node (node (lf 92918464454791) (lf 13087752250) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446953) (lf 864791192066850870) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045589) (lf 1099005865245966440) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 8117477220718175928376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 783705508053106704) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 119860592590926) (lf 4362543129) (lf 4362543129)) (node (lf 14832853149) (lf 882786895388868628) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 9003002014245277368400) (lf 3293449) (lf 3293449))) (node (node (lf 10537361557) (lf 12885426200) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241696) (lf 936823495659749384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 846767993437683750) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 8486285992611741450374) (lf 7896134290838605381660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124504285802504266) (lf 1044932977064927282) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507124957392) (lf 990899676335603760) (lf 132507124957392) (lf 132507124957392)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 89619861536784) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 113260972589096) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 62127843418129) (lf 891820491177246788) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727597867093) (lf 115455969345584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279627) (lf 1597560) (lf 10537279627) (lf 10537279627)) (node (lf 3825623061) (lf 119859250413626) (lf 3825623061) (lf 3825623061)) (node (lf 5839151127) (lf 801715503818473480) (lf 5839151127) (lf 5839151127)) (node (lf 1153060609204125884) (lf 9002893916859104002108) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 116558232961156) (lf 138548129792016) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 963883575726948428) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 7453313349478921994260) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 188431) (lf 954876376337989656) (lf 188431) (lf 188431)) (node (lf 11953868503918561476612) (lf 936830092729516052) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315742795) (lf 9002947947960004640806) (lf 7315742795) (lf 7315742795)) (lf 3211601))) (node (node (node (lf 13221568645) (lf 100060054863896) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 118211795902611) (lf 1044943972181205062) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147479) (lf 8560172053591711318066) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 9663873040) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 131954281152576) (lf 31339772796967) (lf 31339772796967)) (node (lf 189124053745688) (lf 8117396129536604045320) (lf 189124053745688) (lf 189124053745688)) (node (lf 2056431) (lf 8560199085085080240196) (lf 2056431) (lf 2056431))) (node (node (lf 3825410069) (lf 783712100156669976) (lf 3825410069) (lf 3825410069)) (node (lf 4094124061) (lf 8855401038958056620110) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 7305793440084505690132) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 2214830097) (lf 9297942725255005323292) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 891806191083634730) (lf 118211393151111) (lf 118211393151111)) (node (lf 1957999) (lf 882803388063301680) (lf 1957999) (lf 1957999)) (lf 3178845))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 11677925422) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 1098992666073096272) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 846777892263657528) (lf 8255135803) (lf 8255135803))) (node (node (lf 14026940559) (lf 6420223621556246741008) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 9298140903429819285568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 6789149498030877360148) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105537) (lf 7748569368537659473990) (lf 2105537) (lf 2105537))) (node (node (lf 14698111123) (lf 1080959575597105176) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730652) (lf 860280996443275272) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 8117513229723985657876) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 30239724216359) (lf 116558702215196) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053955576127045770) (lf 127550328922160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 1098979471933243440) (lf 62129722695761) (lf 62129722695761)) (lf 3195245))) (node (node (node (lf 756683911430455428) (lf 13087801408) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124826914795094032) (lf 131953610063926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785941) (lf 666607514862911496) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672658419772) (lf 8560226100085774745656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161207443) (lf 102264245534736) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 117661971955796) (lf 8120639513) (lf 8120639513)) (node (lf 16980353181) (lf 945837291111579668) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 9003002015344788996178) (lf 3440913) (lf 3440913))) (node (node (lf 10805813397) (lf 105561169854488) (lf 10805813397) (lf 10805813397)) (node (lf 141300197728441) (lf 990866691188293640) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 1044926379994775590) (lf 1908841) (lf 1908841)) (lf 3162439)) (node (node (lf 3288670247) (lf 9298113862040845713436) (lf 3288670247) (lf 3288670247)) (node (lf 100949364644900102929432590) (lf 882806688410271800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 909835981346619440) (lf 1990771) (lf 1990771)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 7822203205952626606120) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858267791) (lf 1044936275599810616) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 936859778536783920) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885902347) (lf 1080969474624847936) (lf 2885902347) (lf 2885902347)) (node (lf 7718002739) (lf 981884780365316150) (lf 7718002739) (lf 7718002739)) (node (lf 121510330671253) (lf 7674512142180183867400) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067245789) (lf 990893080339775544) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1220629) (lf 7822284257551779889168) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 119861129461846) (lf 105565532897448) (lf 105565532897448)) (node (lf 778319) (lf 6789203541226405904404) (lf 778319) (lf 778319)) (lf 3195157)) (node (node (lf 14832345237) (lf 14630469656) (lf 14832345237) (lf 14832345237)) (node (lf 1153027620231119008) (lf 1098983321566609416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004648) (lf 7674674288259443916838) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342663))) (node (node (node (lf 1335443) (lf 864780748316999696) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 11275272232) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027448465) (lf 990899676537126980) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 1099005860212703280) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286289) (lf 116561319460940) (lf 1286289) (lf 1286289)) (node (lf 7852154901) (lf 1080966172667117626) (lf 7852154901) (lf 7852154901)) (node (lf 135254360342726) (lf 936823494652854280) (lf 135254360342726) (lf 135254360342726)) (node (lf 1007727) (lf 7748569363040101335100) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 79172890886160) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 1135023662652096588) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 828743702544842772) (lf 1925349) (lf 1925349)) (lf 3309861)) (node (node (lf 1319063) (lf 1135023662652096536) (lf 1319063) (lf 1319063)) (node (lf 116561454579844) (lf 81371108990996) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250187) (lf 936842186350526506) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 1543577607) (lf 1597464) (lf 1543577607) (lf 1543577607)) (node (lf 102816082649227) (lf 105564793733166) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 936859779543466058) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781975) (lf 9002920932959310135346) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 981863889643962384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 981890277923455040) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 8560136001704948105224) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067577) (lf 9002947964452679057476) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378259) (lf 1080949679992307736) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 9298140911126400680014) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852597349) (lf 882786898073387028) (lf 7852597349) (lf 7852597349)) (lf 3375413)) (node (node (lf 10805813393) (lf 837755297698627612) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 105015708942384) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 97863783039024) (lf 16175194343) (lf 16175194343)) (lf 3162467))) (node (node (node (lf 13745036271621) (lf 13087653934) (lf 13745036271621) (lf 13745036271621)) (node (lf 35737416622121) (lf 8855392014166615818286) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852499029) (lf 1098993765584724050) (lf 7852499029) (lf 7852499029)) (node (lf 16846315739) (lf 7748515317645549535288) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155233928) (lf 9297915697060171284496) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8120639543) (lf 14362001484) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556701) (lf 6567806583544469602324) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 936859780415881290) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 100060658843672) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 828737104602660872) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 990873289130475540) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 96218610196615) (lf 138548935098396) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132458688581) (lf 860290894866645042) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279995991999184944) (lf 990895278289027120) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 3825606697) (lf 7822257249148155150376) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074416656526) (lf 882808887433527356) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577880275) (lf 111057922768944) (lf 16577880275) (lf 16577880275))) (node (node (lf 1400971) (lf 1335372) (lf 1400971) (lf 1400971)) (node (lf 133602945163411) (lf 1080963974181027894) (lf 133602945163411) (lf 133602945163411)) (node (lf 990909030104334484) (lf 9002677715489687502856) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224719037) (lf 1098979471933669432) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5704491029) (lf 9664299024) (lf 5704491029) (lf 5704491029)) (node (lf 12886417576) (lf 131956025983066) (lf 12886417576) (lf 12886417576)) (node (lf 14765654176) (lf 7674647256766074994708) (lf 14765654176) (lf 14765654176)) (lf 3375389)) (node (node (lf 270363) (lf 113254932774936) (lf 270363) (lf 270363)) (node (lf 680003) (lf 860285395295158292) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 7674728331454972461094) (lf 132506789388457) (lf 132506789388457)) (lf 3293515))) (node (node (node (lf 73733) (lf 927831143100301328) (lf 73733) (lf 73733)) (node (lf 1044936279962468488) (lf 1080956277062467624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222141603906) (lf 1098986074036666436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908754132) (lf 7305739413381651562546) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 3154255887) (lf 1080983768276009050) (lf 3154255887) (lf 3154255887)) (node (lf 7852204053) (lf 981886981401952314) (lf 7852204053) (lf 7852204053)) (node (lf 1108003719927611542) (lf 1098953083654111240) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 909407) (lf 9002947960054632546364) (lf 909407) (lf 909407))) (node (node (lf 12282159239) (lf 8855391997673941401616) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 1080983764853276748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 7453331363877431509012) (lf 1925351) (lf 1925351)) (lf 3309863)) (node (node (lf 1269903) (lf 756690504405811228) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 882796792805621798) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 9002812842170206535722) (lf 68727060930667) (lf 68727060930667)) (lf 3211609))) (node (node (node (lf 79187223900077411688054791) (lf 10940022812) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1433647) (lf 864786794020339758) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1044946171204460618) (lf 1744981) (lf 1744981)) (node (lf 8121131113) (lf 9003001997752602951730) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035244966473436872712) (lf 7084252365015470014480) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 135802102669479) (lf 7896134310629814681664) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020867820241098) (lf 8560226073697495678984) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8658034753) (lf 8560280149878373056580) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959644171) (lf 92364077334552) (lf 3959644171) (lf 3959644171)) (node (lf 139101174472891) (lf 1080981566367072342) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 9002902902068126203924) (lf 7315693637) (lf 7315693637)) (lf 3424567)) (node (node (lf 1319057) (lf 864776895462899740) (lf 1319057) (lf 1319057)) (node (lf 99740291179273090748661770) (lf 111063492804656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 891813885987192880) (lf 16040943791) (lf 16040943791)) (lf 3178857))) (node (node (node (lf 9740061028098481635332) (lf 13087719478) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446959) (lf 837769591349788726) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 1098999263142862940) (lf 7852433429) (lf 7852433429)) (node (lf 16846119099) (lf 9002893914660080746552) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 7822203192758487072784) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 16912449612) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788973043740) (lf 801722100888240148) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3457287) (lf 1098989367538319434) (lf 3457287) (lf 3457287))) (node (node (lf 10478164998020239958042) (lf 102259682131992) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1581121) (lf 891787499385962504) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 1098959680724369428) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 100617059360903) (lf 1080949679992700956) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928820162629) (lf 891810589130145842) (lf 59928820162629) (lf 59928820162629)) (node (lf 141303419314385) (lf 891820483057057840) (lf 141303419314385) (lf 141303419314385)) (lf 3195253)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 8855301938875533361192) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434573) (lf 1044938474623066172) (lf 62127843434573) (lf 62127843434573)) (node (lf 16309182643) (lf 114356457701424) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476885643) (lf 14362894422) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 864793391090106426) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653250196) (lf 7674593206973476683784) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153060609606975676) (lf 7748515319844572790844) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85771907383428) (lf 119856431841296) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 138554572243056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843877) (lf 6936804515414115024916) (lf 843877) (lf 843877)) (lf 3490077)) (node (node (lf 221207) (lf 131948912148504) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 882786897200971796) (lf 1728707) (lf 1728707)) (node (lf 131957033582760) (lf 8117504232420335550502) (lf 131957033582760) (lf 131957033582760)) (lf 3408207))) (node (node (node (lf 565253) (lf 1080953530431176720) (lf 565253) (lf 565253)) (node (lf 1342130966160039946) (lf 954855488033030184) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 102158438020456222074355730) (lf 945864779774967878) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 7674692309255023198258) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 819734300642705424) (lf 9731956871) (lf 9731956871)) (node (lf 958485) (lf 116561118134336) (lf 958485) (lf 958485)) (node (lf 8120868889) (lf 7453313342881852227592) (lf 8120868889) (lf 8120868889)) (node (lf 2105583) (lf 9003056046445689634876) (lf 2105583) (lf 2105583))) (node (node (lf 13745439023113) (lf 9298122862643030704144) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575931) (lf 138546787582028) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 8560136008302017871892) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 1564815) (lf 783712102170083356) (lf 1564815) (lf 1564815)) (node (lf 12027736550504384708614) (lf 1098969576328912934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408012) (lf 8560226092389193351210) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 878307491728326696) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 117659421818926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933397) (lf 990906273606893648) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 7453331383668640809016) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072136) (lf 7895909104260166680592) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 954868682172563520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 9003056017858387312648) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249050817) (lf 1098986069003436100) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 11677319192) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 107764958093380) (lf 16980123837) (lf 16980123837)) (node (lf 827461) (lf 8560226080294565445652) (lf 827461) (lf 827461)) (lf 3359035)) (node (node (lf 1466531) (lf 9298023790048298139676) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 120959097602096) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 990893079265738800) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309929))) (node (node (node (lf 92918464454789) (lf 1080966176089964602) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695639569) (lf 12214435894) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 1099005860212703327) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 8560199078488010473528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013707411) (lf 100065222246416) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 131955220676686) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766869) (lf 891794094777827348) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326217) (lf 1044949470007853136) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 105558217064472) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288176160) (lf 945860934235734024) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781959) (lf 882796790993518630) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 8486322021408760414342) (lf 8043708243428550230044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 105015306715186) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 1044942872669356080) (lf 140753663541456) (lf 140753663541456)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 734172510832263184) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 116559507521576) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271052884099148) (lf 891820484734795844) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 8389599349) (lf 1098993765584617520) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187979) (lf 16912769148) (lf 1187979) (lf 1187979)) (node (lf 7852204083) (lf 131953878499386) (lf 7852204083) (lf 7852204083)) (node (lf 135804116164807) (lf 828737101985349640) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056891) (lf 7674737350748855124028) (lf 1056891) (lf 1056891))) (node (node (lf 954848892909928580) (lf 927820693310636048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 1135020364117164108) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 7674674278363839266836) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 778263) (lf 963883575726948376) (lf 778263) (lf 778263)) (node (lf 11953940561512599404548) (lf 945837291984273428) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315742763) (lf 9003056034351061729318) (lf 7315742763) (lf 7315742763)) (lf 3244369))) (node (node (node (lf 1220741) (lf 107214597963800) (lf 1220741) (lf 1220741)) (node (lf 15772016811) (lf 819750797746552878) (lf 15772016811) (lf 15772016811)) (node (lf 120410819158163) (lf 108864469827654) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 882803390747803698) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 79169937670160) (lf 13892706443) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 12885884992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 8560117987306438590472) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 909834884116725828) (lf 2023663) (lf 2023663))) (node (node (lf 2214797321) (lf 864776894657298456) (lf 2214797321) (lf 2214797321)) (node (lf 8389107771) (lf 963883578008715342) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 7674728321559367811092) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 4362346525) (lf 100066027552796) (lf 4362346525) (lf 4362346525)) (node (lf 1035945575865442498) (lf 1044940128319766570) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584211023) (lf 909824986230177840) (lf 7584211023) (lf 7584211023)) (lf 3244381))) (node (node (node (lf 13355901063) (lf 1080956280485314600) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 138550143057966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 990907373118521426) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 9002857885863061717048) (lf 16980599027) (lf 16980599027))) (node (node (lf 114908697059465) (lf 7084306408210998558736) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 1080969471739166784) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 6936723450620822208532) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 8117504250012521594950) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 95665565057048) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 74773166424072) (lf 532543) (lf 532543)) (node (lf 134155989721284) (lf 8560235087493820203028) (lf 134155989721284) (lf 134155989721284)) (lf 3522875)) (node (node (lf 10846928735012546469894) (lf 117658213859356) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1053962173196812426) (lf 7248535600) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695729) (lf 882808885621522480) (lf 62129722695729) (lf 62129722695729)) (lf 3244397))) (node (node (node (lf 92368171745412) (lf 105564055633984) (lf 92368171745412) (lf 92368171745412)) (node (lf 11216124835161333628944) (lf 12214796342) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 134704470319301) (lf 6567707497755597504520) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792889672658288700) (lf 936849884811231288) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 837748700628860944) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 119860995244116) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053717661) (lf 990873288056373268) (lf 139103053717661) (lf 139103053717661)) (node (lf 3457297) (lf 9003056058540317540434) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638229) (lf 622616) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 1044940126038065160) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642281) (lf 91266713255974) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 3825541159) (lf 981870488727535644) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300615) (lf 891813887665029176) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679251) (lf 936857579513495600) (lf 7852679251) (lf 7852679251)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p28551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2c7b94f4780823d1a1d4c39107513d061c88f4082430db4090426186da09821d3c391074d0eb61c883ac874b0e441d243e1872a0f821edc39507b50f661ca83d894eb075c53a42d786d60b5a16dc36b05b50b761b582dc888f0e5c223433386d20cca195c369065507de0e981f683e7074c0f941f983a607e2148c1d705210a560eb8294889b0e5c22641f183a607c21e2c39307890b561b582d485b30dac16c429983ae0a62149c1d705250a5e0eb82968493075412443c387260f0a1dfc393077d0f061c983c087bb0e541ee43df872a0f7a225c39708950e061b3838087070d9c1c1437f86ce0dfa78ac3951e293dd60eb8f749e9f0dac7a7502580823caa2ddc1d30b751e3e021878ea0471564316502181ce01640fa470d8ffa1c32131c1f103ee15d4131501f81f2047a80ec0350741406e298862c8e671ff4399474f8ffa1d3a80cc5cb0be5405e0348c9ea02b07241c2501380b240440fa425d8d8a09740dc5011818202f401443a187120e82807c4f90a213fb622a846f08d63502177c2ef1fda25341758a0a9fdb0bfc7f642ef92ea29c41778a12a01b06fc19c900b829205b2764c4631d911c663b78718875700f41d550098ae21652803c5c70b8a15023fdc7fd0ff540162b88592a007352422b8ecc9dfb35a476884611df9400635a86bb0d293ffe36986969ffb34ec75884611d39387e6fd8d0508c2387a7fdc3950b561502197c369065d1cee3b0873a9ff303e42254ff7803601e27fac5790aea1b12196c23b06593fce1388a4e88930e5c07c84489fe319941974fef872e11227f6c96505d225d27f5c5650096161c03787d70deb1f0c37a4fe983a615c40f94fe7815e0952198c36906613f961b4866506613f8e363861f0cfd09961b682649fc30d9c0e4837e9fbf15242c34fdd84c23f6e2e985cf0a810e1e36e83869fb315241d04fd7896a3f5652e8abf04da246a7e9ccf10276327a1e7c38d0b420f3c7e8c08904713f3e317860b091d3f362a783a28ef31f0c3bc47098ef61d843844fcb8a4e14a43384f1d8af63c727e4c10f02d93f1e2138fc58176103a7e1c3670dba07441c14fc18dae1a627dfc6dd03a20e127dec5c106ca09c405782529f771b2432c85b109ba1a042f487e39012202c3f14fb98dae0e127dbc6cb06e93ed60e683848d3b029c050869d00b200a27d9c38907de153c1cf4fb18e6a1c827d7c1cf1f213e9e36e8fa69f5b050409d8d189f57022411b4fa9827633d2474c26b04ea23a27d3c1d10a293b5e2aa85511dad3e961008d769f473e8c76285531df53e8e2a6854f1d8d3e86081844c85870d8c16146f38de61dca7cfc031073d3e761638f1c851f00a4791828f05b13e6e04883da9f3305640aa83da8e7b205c39e4f9784023362388c80b0e213e56330865f0a813e4e0e68f918172039a7c7cd7b0402329a0fac1d303e93e3604883dc9e3b074c78e4e079c2e0fa47034f8b8b4e0f741ec80230cce15027c4c367070d3e1e0cc80d49f0b052c2614f37818a3cda7c1c09107bd3e060e680e69eff00fc79780289efb19740a883189ef70da433685c50d893de627d85108753010c1d44f7783a20e1a7bac61702060a527b9c569009a0eda7b8c2011edf07647b6c06d1ed71c8c379c8050de53da62e585f69ecf00fc08b4f6581c602aa7b1c0f71ec300fc7afc185022d3d763ef87249eb708640ec4f598dc21dc27abc21303b13d562ce85b48fb73ca43ed4f538eea1f7e3fa87de9ea300e47a44f4f8c9604cc16c47898f12200c3b84f4d8032004403d4f4b803200447a4c0e300f53d1e29e852907593d1630a866f052d3d0e325813309553d0602083a89e7f17242fb4f3d8352069c13286bf05b504862e582648237198c26940838242004c08d40818106003c0404f39872a3ce22ddc57104420b3402e81f68b6f16ec28c85b68bf73cbc08b45f58bea1adc2fd4f3b8b3a0fac2dc4f398b56026c1ee4f2f81ea03cc0dc472b8ace3ccc2c38f2f0e553cde2ea840e9e6b0db41314f078baa104a34ec17502fa02840dc80f31e0d1a6e34d86b30d393c1e0e980ab005205d40be8f069e2f017c014473183ae3c5a376c6ed0e611e163e187848efb200c3c446e18dc21df2799c0011e63159c0f04f2f90061f3a3c7c3910f1d1cd640187349e5b0fac6fa47a98f9e1fb479646e58dca1ea23e8c56507691b8e37187d09e5b161c28f86248eff1b8c3bf43cf879e1ba637487388f1f15743c74f2b8722156c1d4478f89160eaa12fc36d04bd1cde1c883a88dd31ba43c7472d8e5a201439b4f2990061caa793c5670b0d1bfe3f386fe9e4b04b409880289e4704bc09580289e4302ec05b8029087e134c26885a707b90e161b383849e3f02bc13680d69e3b01840fb4f1b8eae205c403437786be0dda53ac0f7052918d603a8077005118be31a85290c5d258e78d8a7505fa0b9c4b14a759e3629d4172897c9e370bdc17082f512d53c662f185e11d153c5e07b860d05293c560aa815907bd3c4e0e9801f0a6607e2788c2c706113c2e0e98531051a07e2719ce331e160ab414d8e389c670aa47194f0d85523c32787c6b90d66055c1974f0b9e1638ce15982a11c653c361598ddc9e1738ac1528e5e9d6b3ad42f085dd1bd13ad66f585e31d693c2602c8f0780ba06e247ac26f04f223d2782c03f023d0e761c4846d0739) (ReplayFast.packedGroup 6 0x1c4c38787150e1a1d5c37f831905062a3c1c382df060626a451d810900d2050c0ce8fa7082a0342886c03b00f504ae09582d4a2170a0c7be510985060c62881c1292205441e07b8290a20b04cc25651038a0a0d84320828305861d54358510184ca079c0f7830aa1ff404413250fd8b7a02b287dc0c504c943e60ce80d6a1ef190416150f593f62524041810d1a0a0ae413b8271136626ec871902913860a0c4e450f38036045a878c15d037143be32d8659155d438e1818f890d6a1adc87150ed8e3205ba875c7170eb9204e0a4865b102605ba874c7190cfd439e11e8f34a1cb1b8c29150e183ca098412f86bf21c1438e0f2826521c306cc16d50c388723d0a814c34b21851ce611d86e7818a40a211cc23900921b9c39c50df8dc61dca844c1cb211142b61b490aca1bb00ec7d58028a1b706bc07350d9807a0e9a86bc577078912763b0814b0cb2068c24e8434a1ab03dc08e4e079c0e37ca869c1cf0daa1452868c5270a6e18c285fc241217d425684a83faa19f0ddc866c16f21971c5c3b550c981620352863d07d07413e962df80b11f49426e2d8909a89fb1b5427e50c58db21452861d09104760e140d281a9211d430635e9066a17f0a2c01450378daa40da85ec15b20e142ee119908b8292422a0aac15302aa00a2845c34121153ee60e68fb88ddf1bfc37747978f721e5a85cc1530226063285bc6b50d761a6285ac6d50cca1a62859c6430d8942c61e490af8b860fea856c669065e42ae30886c4a1531b6c1c250a78dc61c8a852cf150825428e02b807aa14316a4124509f8cda0cc284ec66309e61a6284dc0af0b823e9284cc149067205ba84bc3470d960dda84ad02d01a9424e057826d01a9424611d86b30d6e0cc40d79066a11f419c846c6bd0661422e32d831aa1131b6428950878d960ddc842c68121071f343b2504183ca0b6c0d98120815b02b40cc9040a10301041d3503f8da240fa83fc19920d541f6394877aa0f713cc28844c38cba0f242615079847e16b283bcf2305b541d605983fca0e7105428647038e060352838c0a5013e00a281ac5bf206941be13680af20d541b601f80aaa0d70ddc81d80d4a0d302e4833c23b1e6940fe81f90658fd217a2831c5b10d9213a40a5865907921a0482484c2a0c31edc38748138d021c6638c8812a0bf054432e831aa0bb05bc80980d4a0b70544261505980aa07d27c3cf8702dd415e2b881f489fb072c27e8512a0ab072c28a5053882a3e9a828c15909a9413e2df83faa09b15ec1e2504b8296138432c84c2a0931d8440850479eba16e2822c19d0285410e085816ca0830c6c1198f34a07f06fc81ec6d106ed40ee380876aa07302e479a503789fa40ba81ac0b107f51fa63b687e8a067073c2885031839e1452817c1cb0a2140b63ca86f8a057172c79a50298baa3cd212ac5c304a9387e7f68e1ea04f156c1d250138dfe1c52801c6e50eed3f9e32c84349fbb16fc2f24fd986ce0e1a7e6c4d90a213ede39d871c9f57014402981b89f4b03542f487038e061fa27cfc01900f13e2e2e485f09f0b19643f24f778162035a7b8c0bd04bd3d5e2e582609e7b040c30b82969e43003c00d811e9e3f1f34342469d807e1a72474c0b51e4109761b6825c851f0dac147426383a6098a40dc36d1fb920660178f708f53151c3d4481783a6404a40acfed2005202e1088fa4901300c47ec43cf81120f3a402c3651fcd0cb61b6832c900709dc47447fd86be3eda3fac3891f991fc61c48f9e8fd716847d547e78db617da3f2c5031f091f460d58f3c8f8b1b647bb47c387161f423ddc3951f151dbe2a58f5686f30d7c1bc425386ca094a1e9c38d07a50ede0e28f1e87630e2c1d8436387160eda162c363058909561b2825485830d8c16042bf86c60afa18bc361062d095e1b2825686eb0d7c1ba437386be0dca1b8c35f06e10e7e1c4839e873b00d41ce439b87120e6a1d1c389074510ce1c7843287670e2c1d943b587160ed21dcc38b077110be1c7842e886f0e3c21b4431871e10c2261c50309850fee28383fa8edb1dbc3b6475f8ede1d7a3aac76f0ea91c0e3b7870283471f140d147178f8a1c5a3ccc7c50f311d863e287ba8e031f14380400d8ec200323a2c7610e891ca63b087288def1d8437b46e78f861b9a3dac7c30f691e863e187a0809f1f9c02747e18fce1f923a4c7fd0e911f3640588088f73202c3dc475990161d623e3c8170f8d1bae40b86ea8f6f205c3db4795902e1e523abc8170ead1d2e40b874a8f971f843f847c18fc21f023d9c7e10f651efe3fa87be8f3f1fd43cf478d8fea1e323a1c7f50e851ebe40287ae8f3b20143ce4741900a1d0238fc8030e3d1b7e40186de8f4b200c3d246b190361ac23e4c8190d611f1e40a86b08c0b1fac30245238f92148a38fc7c70a451c763e685228e371f2c29141a38e3e068a377c71d03451bae38d81a2809f1bbc027400d8dd60032373c6e700191b7e36f800c8983010c24383ac862b0d8418a431986c20c6218dc361063510d628184c087fb141c1fe43cd871a0f321e8c38d07a10f2e1c683ca87570e3c21a439187220eaa1c3c1d1070d3fee0ea8ffa9fe30da47f84ff9872e3fe27cec57b1f393f462d08fd09f330e547cc4f9b872a3e6a7d0c6171f413e0e1ca8f829ef3072c7bc4f4583ae3d127bec3611ef93e361ca8f8c9ee7)) (q (ReplayFast.packedGroup 6 0xfcc5bd4b6d806e0dac1b68b6d16ee07643938779073e0e841f9844f18c22dea5b6c037187e0dac1b6805503f214bc0ec87270e461de437185850bbe2f541cf83f322c22f5a38dc285006e0e2461f85230e3a1dfc394828703f60762143d17306d60db40f881f3225e011400c852f16da2dc41ee83f70f850a1601b8389187e0fa42ce8285050e1c6a61fd17306d60db42b0856503f201545b642878ef20e7a142c36906d60a1c1428a6e983b0fa47aa4bcb843245cc1448c1d179630fa63cd07d073d2f2e01b917303b21c9c39186f50ef21b8c1d08c790bbe2f2a63cc36b06da16142c5856103f2011425b806e98c31314048844b07be006c5f0c52f03f12f3e01887270ef21fc47d983e9179d0a262b2804b005e0a225e7c56500961c8439387230dc21bd437187c300de01b42c281c10162177c2ed909497870da41b68b878b56026c124476f83b21c8c5e786e30c03177c2c2428983b21c8439387230dc21bd4371836300de12d42c340ed975a3d042a1855b0aba0db41b5852503e607e402a83690a4e0064294801b0532011400783a706d20db412481fb22e603b45c38b8316da2dfc5ae8b610b3e0e2c2b2864f0c0243942c340eda2e61b040da84ad03f6461407682890aca193c63c8be1005e177c3b78bbfa14e1612144cc75046b0a945f940ed86d20db4124836b161629745508a7f09360a246308bbf17e600bc2408235174604ec076428987160da41b682490aca161c3e78feb17f231e45e1828922ff167c38f4feb86d60d9c0178feb02820a948bf518597da0a9462151838c9e2bb28c0c99922f745ec545517f86122f92476c90511da09bc492517d8a5e0f728bdc2eb1ed70bc456548418b363e3241ec6e50f051bc67b581d881db03b41b4836b00de1bc436f883d050621028bcc13b00dd45de09d864f131545d637087c2a2e70dac1b691718af601840fc516f8ab60ea28b6c07b22d700640555169a19605b28b3c55b098145961ff8f38a2c715941d85161898a3e0a8afc05707890f4604485a107a1456e2ae915aa2bb182c315515b890a0e928acc1030c2e0a628abc55b226945563ef85b2a2a715142ef85b4a2a31834149514f8912061c041514d889e409a8a5c60b229315643185147830e3c128a2c36706d60c228a1c56500960d8a8a0c5651fbd44fe2b783c4a27b180c0788432a2770dac1b38962a27300ec89bc48301f204725d6c36b06ce0c244b18baca26b00f439b51338ab60e42898c36b06ce0c12897c36b06da01540f843878b820e1a896c3450ff91f1e1b0865b0f8d44ae19f8345152144a63a58762a0d71b440e2827920d5449e01b839b20fb41f40ec44458a620f0c222512583aa074c1304445888a12ba855c6152155448e31f828305ce0b02890c65b0d01439e014901121cd447e0de816ea23b15747a0511b9e6a099411f81e90a81446635a84aca22f1adc28a50c5839e10a486250af816642ba88ac6b50d7e17ca78bc1b901fa3c5a889c1630cde134a888c0b5016e00a287dd03b06f143e60a490f78cb60c627f2c3531fc943d621585148c830d541c241298c8204a416250ef8e9e1d6a84dce2504223352809c55707413f367e68219042237627e6cc9f042632fa558c34115613ef679284ac9eff023c0ea8f7e9e070bc4092863f05893a3e7478e8b0ca23c0a747c64f0ca63a3a7d2c3610cb616fc3e34f87826612ba07ec10101fa06e256dc125024e2a12556c1c315592b4e0e584fb0a1d2ab61a286cb05ea0dd254bc36b06061f12527c36902ae06e251dc4f50a25286609490f69423441c71949ff8cba416a4fdc60d0c6116660e28fbd0da21cf43b1837889b7052c26d8fc88b2f165c2928598939306f438087171f0d270e06081ef04c91bbe37780d4936710e425540cb82920d840de81690e261c3c38686eb0196050a056c0ad07ea2afa4b9c04903c525262ea90fa902706cc16e47938dba14421fac3551f7d02b60568acb121a2b7c4ea841d0b6213a436481bd10262a5c4b982711292293c11d86e715a602c42df906315b619bc0b183331eea135c1e383f507f61e543c94973921a27540de8adf0d922b2c2d8841d2136293c11d86e71f4a2b4a4a4cacb0b621b2427481bd10262a5c13b82711432293c11d81e521c21b9c130825f05be2b4c35e85cf035e02f44be906306660f740848adb050213540b984f10e262b5c3a48623057102b651d80ad11b2249c4a4910f1201252627485b10d92196c0a4868110221c5c465880d821206ec0b640ada21e02b21c3c2710bd102b651d86dd015a3f3436e851106ce0e1c16f86c90ce625244f889c9138616c432d82830d02203440387490eae3df44ff84f10c5e27ec31190f492931b240de89490b62204c4b9810902e61c5c40886810d0a43bc31184f1155925264cc8a8b15520424141865b02920c6438ad0eb02d902b651d86dd1f9a0d9c1c38303136602b413b8aa9139225cc20e81bd021201a406c901302e502b613b86c90cb61c544f88949083a16c40e080690d022044403880f0e021d5c3f080d70bd202bc2de80ad13751c5613b8367070e0b7c36481bd0292414c38a8ab113311c560de810900d205b438987150e1a1bfc87c814293671b2451889b3142206f4558c5b1102528ee49c8a01166628ec558910f86963efa51dc4e9037a0d9c0a4865b02de) (ReplayFast.packedGroup 6 0x1cbe39787851ee544a6202806107853c0e781912906e9489e3708362a44b03345bb52238312020a910c08f04bd483e90787fea43f1dac084871702e5487627c8694a43707347c4521981fa113290ac0312429485e02b8feaa42b01b4909c6f30fe1484605c825ea41f1f842f2520d8c3e2cca905c25b0bad10062008f8ca413015c1e150c7a18e0e7a903c2710b09446e2948525058e30bc00d82988d3b074c34e48e9835e23a2035c02f00d5439e89290e6a2033f6c88d453d81824402147c53d051d46c62a691b096ff15145bf4bc387d22f0a300c5450c0141be0e2906ea40b11ac8fb52038a9240722ccc2790b3142c605990b0898705442615093838a424a900c5572401475e36d8f88a1f304bc8eb4f5b805e3d6a4b9c20d12e50e462ae8390a12f0d0487c4a3b839628ea807c1bf212d202636a900e87130e2440447c586ce1f12900c037073d47fe6db82511b3147f620c80b1038a1ff481d80d0a3f7083c7e651f988da0e828fbc553074147d626283dea20b192c88251f38ad615b43624641839219028f8c63f058547be1a8912f847644ba8f6c4f5211147ae04791e981163cd28f3c021002603940c180aaa3cb056426951e38396143a30cc6bf0d7a186480351e18a6614ac2c851df80be0f02222c01b025a11128eec2250101476e2b983c2a3b3016c0dc51d783d60b6a8ead1d505460adc72551d59ab60a946874d0d9a1a0a941518d4e9a1b343415b8e42a3a7474c72882b71a21474e15282a31ad901ae10086f100d547468558296a39f02ec0dc49d1837e07140e188b292f32744087810912f1274649f810d13a1473614182b8a3970d5c7dc51c98b9a15028e3c6bd081d0ff6058841b0b7e0ff23c9c1d10f25471635b86bd0d2942660df9098a387126c89e4fdfa1be3f7a8e0c05500f546fe3068c08a37b00041d051bb8aba12141d64fe584763f927e8c7850e4d3ec67d88fd0a37315741d251b78072023c7b251b5830a3c128d9c2c705252dc62a5821316e145fe22a8b4a8b5f15148bf45818b5e16028d8c6750c4946be010811ea35b008408b51ab858e07c240cc049103146a607b8116a34f0fe48ca51a58ace012410681e09eb7152c7ad51a38a960762319c6930c6546862a482190b0d467e02a807ea33b18348cdc0f7052d46661638730987f183461f51978aba44d28cac04d0ad20ed28c9c60d052d4646841867ca31f0b74184518d8c1a18b2384c7090221462e25d91898f5e1dca8c3d0830cfd461615d830aa2e709440f0516d8f961f527d0c3971f41433e02b83c0a0ff13a420e81bd0d920d1c13c907f219d44be337816306612f0e2ce854f178543960e98228a09b0184826439188fe0e42863d0df0b09082e329820b0b0d180610d86009e170b1c7858294a14f01340f050958ae230ba83ec759063131fe15282b718fd3fae2b783c29f0f0c7416382909ebf193c25c4f138c4a16c42c04c718b560f7a5c9c5451726318685381d898b308446804c438e42076261fc31d052d30ee2b2804b076930be16381f692e7159c4b94c298aca161a604c2c7052930062d88b0097f7192c7c34bf78a4e14941ff83c317e700641ee42418482057c1954bed8aae00dc0ec4be983fa07625f3c4c51ff12f9601b9012900306fc86743ab81e2180c1d5476d8eda20025edc6cf06f12f5e1ff8091098a0f6a5eac5270a6e18aa5e7cf2903c12f2e01c916c978b004c01080aa97870e8c7a985b4977303b40ed8226975b3d742da4b938aca2dfe2ee858496e3178c2c24b618aca16124aac27104f22552082c60b1fdd03b65d680ed020a2d845bf836b06da15c40fc801b001e0aa414d8b711ebe2f9a5c7c53704912dfe5b082ab16fd2e0e39386f516bb05045ae4b7f85362dc45c74b7b806e431c0ec4b7780620e84379806c96c30dac1b6857103f20064022800f1fd207ec110822317f62d942ab803703b21c9c37a806d019202ac1b5836d1fd2088401b81fb0aae0764393877907422d840c3846518012d861b5836d1fd208845c982a316e22f92082c0ed020a152c2ab8c28820b03b40828bac949309e41388a4896bb012c037428786d60d9c4b1830917f50a1629b862c846b003c00d811c820b04145b88285046a2dc48b9836b06da0a9401b8bed16c22fda142c2a517d10416082828522e60dac1b6828716ba2dc45fb803716c32d840f881fb03b207ec2b287230dc616142ef8bc496c300dc02a8b6104322f3c0ec4b7186d20dac1b68b6d85260a442988b69803607e2143c36906d60a1a5aec36906d630bc8a88be8850f2fb48a88c42850b0da41b58c7522a22fca082c281050a30a4082828716fd1dbe0478248850f45cc61d804b006e31c41b5836d17b608440ec87210e4e1b8437a877900da1fc406483f307d231a4626809117860a1c0fc800f01561c6e0c5824c850f14bc2b08f8d07ee0ed2082c03718e20dac1b68f1303a606d40d8912f00aa07ec0fc852f03b21c9c3bc839f1f660fcc1f48c5918d2313401c809101c63e0c01480ab098a061c082428597960a145b4912f043e0a6c5fd4285850a2e0c897821f05363022142c2850ede2f0c143859f16ba44bc10f829b17710a1e142876f0e3617f430182868edf00dc61f8b71225e07ec3b74287806e0dac1b68b6d03f607c40f9912f050e00642978b770dc20f7c3b884c5073e))) (q (q (ReplayFast.packedGroup 6 0x5401180aaa2d7003c8b552c794b609b455e488b8d7a1adc963483f90860bb441f471585061c52438c88b05d621c2958d2b113114c8619e8a90a4cb03ec93240df81be40c298fc6d106e94c7616c821f05b94c6e0718fa6a62f075c07f86348a7314e40719116a6271b3c1ba53098542392a71bce37054a3aba15fc125057d4aee9848ab2a4573ab42ef8eaaa20742f4163822a99ab33542f185df19a1335666785e119a910363068294879f02ec206431386260f3a689c2a51a25018e05b8062a17b1af4125832f260d41662b286009403012c2ebc02f1edd14e635b9031218a14e421392fc8a731adc8198a01218a1adc2de86bf014e029404f842720b214e47da921b25760d2c19a82df0bae14ec7de91028a73280486293170a72029c35e835d0496175c11582310a763c44184833303d642f2881d10309e24c2c941922b261f12dc25a8afca617260c4c284b11315440e881930b096a4c3a985cb0715ce2c245868af320c6277a881d10313154c1e2d2824894031adc5009030a603156495e52d38ab64af2500c4270d6e2804819526b8ae60efa097c0b7025e018a500d0c50a724bf493591db239628044b1910509f24c2c98382f5260226a2500d0c525a614e497e926b23b613648e586c30d7e029c06e80e5045608c427984f925ee0b3493c81b9028a4c2c9838a012626433297dc52525f549ae8e580b720b249ac98cc01d0032003c0f58f2300c541662b99058a62f175c2d2824c854f397c68b82a71c554c064be826f12bd4ac64ba826f12ad463e35f92b5095a4ac48ed8061231e089a7ded2b31f79440e4c6898512da440c4b249cb866e0d0c1a289ca8baf175c97e9300a62b1b3c989c6d116294c464f1826f13694c3e9158b14a60f4c1c258930d960209bc52a530b95722afc2588ab6a6132bac1378a50a60f2c241378a56a60b0d0c96b9303a19605ca980c57504554bfe52e826f162928064dd826f14014bf636186bd0d6e47cc95e92fb8a4e175a557c14b02922aba97cc1bf06864b5c8658168a19b06fc1a190cd25ad14e62998538937b0d0c1a289bca5ef1b0c35e86b725cd4bd6199835ca597168c1ee52b7837e4ada117c22f25954bce36192f1811a022c0dc52ef801e004406352ed81fe0c7c14852eb80b60f0a974c0f9236928661418a18a5cf3fd40fc422f8ad615d411750db834a436a972c5a31f1920ae25b8a669053171c2e486bf096e12d4415882912264b3c48a52e3a59e295a877d0ef062905b632c84e1029605b2970c309045d4b7e25b8ab6958f1384563522b96322a8453f922b16154b762748aeca207196c3639102a5b718fc907486b8a0e1f1a421c84305e221aa96cc7990ed5325e1088c96a25315cc89452d7837e0d0c1ba52d583a6089a969c5310a6e175a968c7cd1fc54b3e21d900682db05b438cc7191fc54b261288ce2851b1af435f828d25920b72966c33d01954a7e273929ea59707e4117520f8d9a187c2d8920f0ca914e629c85d69f93052419e8fc8a59306b419952c78c4e1a52962c1d303ae0b5a961c2dd25833cf47a152bf8ad6164a38ad0970682052438a52bd8ad616427b6c02f1eda3d6a95dc303243547262e891c8a5731d9c3a482b89ac335842298d46a56f1394366861d0b620d1c342908306e910ee21d92b58956129c09883c2a5670e5c1c984a6a563075c1cb86170a81438e18190e303ca1f4221ac03900fd054632e815108694abe0ea81d324214ab6349862ea55710ec7a152a9818e06e293cc4ad24f2129a953cb190c422c12952c621166d1e5e3cb90b0a54704344d852a18cb2052c94fc67f253b1c640b6529b87923a8294cc65b062d4a5e3a782c29933084c0fe8c98a52b1b1c55683450c3e3c7a82cd129241208aa760c3e507de3e347605021a0b240828fec34723f94876314921ca527042c0b852918036031a947c13305b94a36084810d13f14a2e0f28228a513015c20652878e5e429a942c1a509a54a0e58a9281896e2c0293fc4f9092d49f63888170a4f70c241145279825a112a93bc3af220949c61099270a4eb06b416e5273824a47c2938c211199d1fe63e687f8a4571b24915526f89e61352936c22b03ca49ae1848230a4d349545b05267864a06e2932c0ff03713c7e78f8764a4c708ac930c1e50611497e2b483b8a4bb0fa43fa525b82c6056c225525981de10ca92bc02f1eb6012c7b652558f9e3ca4853525382660b6a5e7cbcf0e41494600d807a98f300dc63c5155a2aa1c92853c569214d493e0d38514a49b12c47b94cdb99b60a94671522f81fe48ba3a0c7410e460762925c1bf068e1ff23dcc7b90ec931fe63f8c8f054632ca924ce7f01c6330288bc1cf222d05c60b8818f02e5491e01981d8a48b105428a52438786030412f5241a46201842ea91daa47f00041cf4a8f92fe2acc1808aec91f723ec17e82e7116d23ee47d82e5119525a654782fd05ce25a2547ca8f05ca26a291ec05d03ed36266c48cbf0412324a6c4c21b040e362291dc4f10f2548e601e807aa46f014c2575235929a04244d6523382c60cca918c06103e9488605e92209e071b3c0e18f02a43b1af435b921c815b02b45aa522f863e0a5a916c439091948ae32d91029ad7177c7624d599ab2178c2f08d6a9ab335642ef8d56a453004400c807e8f0b0fa43f8472d9012020a0f0c72d03c1) (ReplayFast.packedGroup 6 0x2b7e3688378958f155c63c484385da0c044b3483f907e0c044214a6d8c7e0b022f4c6d10bd1179e36885e694d7040c24949bb8476055c1a883308987137426146818cb60524340487184760d4c1264681a53a1a02425c871109520ae1a289bb25ad1d7e41591f08d630d8431f82e705061ac43aa875f14cf47c4524c197063113de27b869494870d1455684dd13ab4b443b249bd89ea40ba261c6cb0676130c8249120937713a478f49b980f608aa26ac4f109a925ee02681e292c30d14536495b86063f6249ec4e72085231e3ab90ba9173042409282f10506052496692730d5220ae83e874c8a7316c48904173834e1442056c1730d6e3fcc29c882b02e6171405681cb1172231c49dc76f0499231e3618157118e3eac55848d989ea4142466ce551cba0fa472b48c784622b7c0d78a4891731adc0b98641015a299a0b9c82b015a14e40b98a971fad08be01c80aa82db0d240b6417382e625d4056853922d62f2c117882b0b92476c0b988b9157d219e25a8ab882e7219c136895710ce09b441580ad02e614e48b585c91796476c11788c7137612d488289b8918f09b40e285c50b923e3435e86b714ba1b3c17b810910524be426c81450296052434c84d506a6290a414c109260905ce0b9882912e905ce414882b0b92219c29c8173015a45ac5e591db117208ba460c4e9156522e625a9105157120a641585c910ce14e40b9916b015a09b436782f7105222e449e896112b20194274822f219a051453548298b8a17247c686bd136a1b3c0e2810910524be426c81450296135452c4829937a487c96b4173937627544bd8829037a0424274834902e61c443b28aad157d22e6136893d12c225648fe895a916b2b1c566486791b214e45e2916b015a233441585f510ce10542e486bd0d6e2f2c11788c70d321a5419a8353223a464c49d88bb116622d446088bf11721b3c4e8931302921dac86692f90f320a8c85783eb07ce38fa49dd16b23b64414484c4b51229231e8b585c923b617d45e584d909f213cc285910512121b3c49d88b3118e052c866493ba2d6172456a893b028a1b3c86684b711a92b5611882cd045524ee36192f32551236629c891a911713e490e888b200d233629c8867105617242e286bd1f1a236449d88bb1166233445f86cf13a2236c98984e90ed6433438b8145029605cc463810f09aa13c4461493b8a7245ac05686b7127614440d28bcb045e29ae05686bd046208ac5248f1104964bd2524c231049a023c881493b89b214e40568bcb046214e48b580ad179608bc46788d910ce1af4524824b06ba08ac788893b06652926467890d049a440c49dc1451206236c989876b0e2e05bc468490d811e0932117c309045d236646c89271196243449d8907837604241a484e926062ab2415c5390d6e241c320895511ea29ac25b8f79149220ac56a4a6b920e14e435b864112aa29ac47a4ff3831640ba535c4b71ef223ba534c2b11ab5299e1848a6a949729245338ad4919f070c0dd88ce920f14e40568a4b22d63f641818906949729a45254a6784da299a525ca4b0a723f6418180ad1faf45ac483d2f7179608aa38ac1bb02121c52477c8ef120d24be73e864f1d0123be497826f11dd38ae1ab8fbe95c3345c1518e2a95bf028456f815702f24c1c1264adf84560b3405086c3220606e40c0824c952b055c1a8832e94db0cfc54a4a6b846208a402a92f693ab2b2c1368a649377275413689ba905329b41368ae0815b02b47ec8828905709e4136882a92fb2f147b3495d85fa25d2464c103089521e6279869490cf219c48682fd1175219e17a82f7119520a62b5853914d6163c2f6882912ba23244ba85c90d7e3f5c25b886710f12576136897d12ba255a414c91b105222f249cca69127125767eb84b712b92b66026925e956300e403d4a4586ae3f0251ec4fb2111236e1a2834311b525c60d2851290cf219c136887c916f20dc1378826815b1adc05688b70bda415245bc6b7015a190453486b7015a190452540ad815a17b47d388b712e2255c4d5c26d12e925c645b80ad0bda3e9c2e4858f0ad61afc46484b7096a2574136887d10f321e455b92cf157125762e486bf10ce21949718a5491933e9c52e826d157d22de29c88bd015a163c29c88290d6e02b42f68515034e3e9c2e485c50b1e08942b58539231e3f5c49a40ad85be15f429c85bd14d60dbc1818fbf03a21e4c7d3833506960d5c26c8415116e02b44ae88c912e226ac4a389018292196c0de871902dd2326138895912c24b6c4a940ad89b214e40e088c9015a4a0c4f18b1709e204240b68b0e9193070420a82df0afa16f413888c9147a297c96d8a50919326ec5228a6d15b2299245bc4150afa16f4480895d119222fc45b92db1199240648c89010d9a234448e890f11fa06ec558490191b2240449d892703762b663648ab094d7292c534d325258d292e29c89389213241c25889089273240c49c891891e3292c53588f09497292c138826d15b1292e525827914d129ae484826f126525f61368a5c92f725f4136895e927309bc47548f5927223d456f826d14d523d647a8ff292734c9c49c495d9352257c13888ca8de31bc4037495592ba255445d826f116925764bd88c904da2572994c8bd131209c44ab532791ea243285ec24d070a023c0d290bca64b09e41388a46a647)) (q (ReplayFast.packedGroup 6 0x400a620c3b318814e8e23593a2a7430f8c9d053a38192150c9a983ed07de0f8c01b93a120070e84801939ca743149c9cfcc6d18a24584632539d8a0614142ff842ea6a7141c210935307350ad60c3818b172e0ad4607539b807e4e6615b8b96a72b17fc281850527294e5e0488028a72b11542175383a5e20384558537f811e00a29bec5e117912eae281850508be17fc5d587f4a6f319d42754baba00610ba1cec39d17564df46184baba6fe2eac9bc8b89272a319c7a0938307394e56282813b08ae12ec077938d8f4a1eb29c1c52718f60fc41f28c6f22c2314a9bcd135073a149c63d83f107ca31bc6298f8309e24362606c7b30f050e761ce8c0d26fe0aac5d547a381160244207439d8f460e728eec5070a0616741e547dd827612ea1cec39d271a31da3d1c39d18ee1f745c493750f450e769bf8bab0fba2e240168507073a07ec1108be3176e0334024842100da1bdc3d1439d8fba2e24283839d0f021e7c9bc8420873b0e74618855b0a0a4d3c2ca8bb70ade3dcc62247dd873a30c401e87dd1e5631da3eed1dd0f361b849c187a10fae1e743ee839d186200f463d85dd0a8a4e542c281fb00fd4e5663d85450a3a16d28b1c5070a0a458a8eec507084203249c691dd18ed4e4e3d984ba873b4dfc5d585070a0a11b41ce87710eee1dcc37087b30f3a12ec210813b01922e249c18ab0a723113c1d340ef8a0614140778430a71f1df43de538d8a0e107c2f18be2a71703e401453858db214329bfd37f186231ec9c280430a0e105439b855b18ee1774039caeb00e62b8a9c4c04b07654e169c2937f18624e1e2439186a70b31bc1f88c7aa703141c9c053838a0e14140228057076631129c0d20126a610829bfcbe30aae141c9be92011f961dcc3ce842104ee31e29bec3ef18f54dee211879f0e493f2e2838fcaa6f303345f143818dae0e025f4c55717d13dbe01780ab01923dba9bbc7211eb54dd63948f5a8c6f18dc35f82c503b60992638c09b18e14db6030936ca6e71adc20853718db2172428981a908214dbe78481f89a170adc1528d0aa6db15ec1e1536b80d226329b4c64709594d9e29785270b294d968558292a6c703f424950eb8292422c875911ea54f4a9c311861f16054d864d6806912814d7e00c80bd03ee04829aecf3923d20f72307c6130c1e1b12592cb270c3e2c929adc6db203110a636d842920313f2e9009353083d10a636d8f69084a10a40e88fcb0a214d667f5856f25d6018409047418e8209ea9abc57103ed3c6e363865b21163c6c33f4fcb8db63efc7ec85cb06ce062c1ab9029049645ac1308feb044215c40fb82cf220a1b149a78fcb09e22c2a9aac90f143601a44bf53538f3e1dd29a8c6090c0e1b129a7c22120114d367c1934b8cda16ac19842558226045480840b381660952525c1c514954d260e786dd1f114d1e27c850c949743ec06b4a1784f22b7a2fcc42500e7172436c85f880e301cc00080709413156c1d648dd91ba2824472826d142d23be52588eea68b15dc3625341a3e61642501d03b0b2d237e895934091bb237c13c826f11b9237e501827111bd4d0e892802920220154132407d802a007403e4377838a0dda9a0cac1066e2a8a99fd0fb01a91fe63fc867ca077089c2b8859081a30714068903b06e94cf629892eaa5c74b8c6fa8e2308ee33fa99dc07d00a2015c208533980ae01f28c3c043074d1d7e1a286cb230e2ab20c8c5a707b1063e0c8818f0ebd29263b387630e9e1d5c52482c2a66f1af435985f2a66b4b047a753339d6a378a998c58d0b1e3e52832c6d120ca0dca939c03d233d454e2ce9152a41728344d68339142547e601691f88b4b16949054869830e21a2890c6d52241233e0e088cea4df198c937525385e249ca83ac5c320e911163218444a40b00c490252418c96494a918c57b246110062d184009e2f0e4c78b449d8a06127291bc057246d15d62ba9240a65f10148ed532d87ca398a995c1cf0a254c9e32886531c4d4c9607185f4a61f004c00d807ea61713240b24889911211ac2368d04a60b168c1ec4fed802a007403f4815902a3fb423684531ac5487690e930514b6099c55e530584d609d4523530380aa49aa979c1ad09a51efe3df8774a5c74b8c682847119e94b8e23a84731bf516de3ce87dd0b6d4b6e4ed89e3082e27627dbc57503e5179e2f38ade993316847db87ea90c33264430520b8aea482a968cc9f1bb208346b952cfa1361fa610c8cac8bcf1fa42f3503da07a1fa42f452cd83aa093264cc21119314b1e68c8d2908be3482648c21519214a762aa8e28a503152c2a885571da549ae2ba81f4a4bf38a423b8d02a43f487c23b84611d09487e73784631ccd22266fd846f19e921a601f847d203d21864348861195521a610c82011af9218e10b8caa90c308641018c9090af38041fc8e0c90a7214c42b888904d6218a42bc27504ce21a2429c86110a609bc42b406b809201aa90eca05142609bc51251fd9436289420b8a1c9faf0ce47eb518f8b9a3e0c1e7512189f2144a464c6171191440e0198c84a19b2b9485dc97f096e2bb283ecb1525022622828c5dd15d541261f283ef1be1410e58a82ed14f93f5e0a488009e3f105c8584e5d8296052454e4b0ba6164c3c58184b31615395e35f8573256a49aa425c1c3037e250241fc83f109535766ae845f1a85) (ReplayFast.packedGroup 6 0x117c35b86d90daa2cfc5a98b4f165610742d88935039e3f1c28784c509e245fc632445f8a0e141457991af082a1434278850515fa105428a81a9235e1434278905520623e9c0a1839d0a0a1e7c1d2939f1e6e103c2e488f111ae117c5ec8c2091af066c0ca8505158a27ac4c98347201e432c49e479f882a46bc28684f30a0a2c322dbd1af02860e742838505082a1e7c46b861d0b6e143428a84f303522d041e6840e8b6f0e7446b861d0f3e46bc0a185070a0a1b6436a8b41165a16dc7e383cd879a4e7a46bd1af0a0a10545a484f1268e14348f1850f0db2073c573850511ae107458448d78a0a24dc49988d70b6213a46364b498a0a2bf23cfd1af073a141420a86b70a1a40c427984f118f21e7c2e48b490b6f18742db841d16a14e862378ba4879b113c1d6804308ce0f34262846f08aa2e7a0aec15d00514e7e235846708aa309c2628c24a35b00448d6539b8882190c95a52bda392102c20883d503664da42a051c78b924af226bc1ad0366471c26b53958952129c0d986bf082142168428374a71f432c1ba537d8a06141458353478daa4d1a8d7d1af056a050c28385030a0a10549be86b70db21b545838af5161e2c4c57484110b620eec2c88c72a6fb4df48d784151f4e140c286903120aa4d1c26c9381a6f6141c281819b0d462bd455d8b1313c2245c2e48347081e2004638826d0dce29629bec50315fe2c4425b8986a6f72c3c9bd8ae8a35f10540d485150db2141c28191af15ea2ba405d937b883a245a8d7c503161d400e2358c2a8f3f141c282879e92e31b544b84b49925a10745a44c7996562cb430e8b2092e313cc4b8926e97b30f94616445f87da117c1f1847718962e6c5d5c869189119ae57c861d15f5199e333866b0a811f5e05d84108fab010c1d6479f96722cfc30e8b408f3b154c80145b7926e187449a45b3802a009c08c45a1802246ba260c56d0c86150220fc6d30bed0ad61ce82b50f3a177428385050f3e168426085b307e2193c233841f0b6e12e22d0c505184a193c22a85a1097113063cf84c08f6b010404880aa8983050c1ce87b508de11542608b9e8f6b0e740a18bdd0f5a1e949ce84c10f630adc5cf45b398be11542d9479f856a17743cf857d082a01ca3cfc2b50bba067c1ce879d07e21e7c6108c27098a458429b8ff927311e7e0a18f408f3b151c63c40038a0e140c001477388ce309a3a2c3a909211c2e2838505167d16de3cf87b08b6712f462f45a1a71a4e721e6c46f17410ad61ce8505079a31b4233864f09720ad43d687a5273a31940a185a109024e922d0c3ad00864e921e6c2b502860e7428284c1174e193c23784b90f5a1e942db83a4856b0ad41ce83cd08be4e743d387af26f90f362a385a1079a31422d0c54717560f1c632854718da4e7c26285371ff22e9c01a8772897b4e743d387af17b910862838503011216841e942b5873a0a9415982b717d6303c7b18b9684f71b542864257a3ba4e3c9bc419f8a0e0f948ee841f0f3a1e2a0a1c421073a0ad43ea85dd0ab61054039839d0a86149c15a84210faa050c1f883e517a22f647c184f12101050e2ee937b04261abc3568195033e068435185050c9e162c3e787d70fb21f4c79487b50e521d143ef8bdd097a0adc0ec8001055a0acc1528623028616cc385870d0a3a167c39e874b0ece0b0c1ba81e304ae09ea9bdc507019a4dec7ad47d58a862f7c2f182130c9e4df42c587b30fa94df65ee846708aa11bc636918998ca3d7e4348ba697bb14147af40738a0e01ca2dbc44f08f24e746324421856a156c639839d084216dc6398503082a2f742fa85e1165e1e6e27a91e28b6f0fc4635818708470adc5d24421856a01042ad8c730a4e0e7428385030a0a10545ee85f50bc2108405580c908461e6c3d282b7174a16dc1f883e518d6313c243916118c617fc21b80e9023116de5ee85e115d510860488c4f07ca2baa15ac527073a141c21085b7231230b41f28c2122c230949ca87a70f3a0ad49be8422a6a70acc60751898b6e10841ce8507185a46243cd937d083d0ad60648091056a4e6c05551898a4e1df43d291dd184245849ca8c248b6f10841ce8c2d184e0fc433a8bc90a0e17842db841e8f43141c28185e3083e1e6c3d0877d0fae0f2c28e8b7097570fb45d54c7987de2eaa3b9c50508d6193c3b983a0879b0f8c5d540038f021b843c68771079a000c1cf4bab8a0a11ac327839b0ee7462425c452b8afa157a210c39d0a5214ac9d0877126a61df42108b8507de477401b8bab16e62de42628ff9056e2d62210c7730f3a150c283803120064e041f784210a861ddc3d993a300d231e29d1c46b0a0a12ea9d0c543274600c43f890031f664e829d1cb85006e3eca9a9c7770f824d4c5c28b7d07de11c49bc535388d61ddc3e0854327460fbc9bc9353019a2f629d1c5430062400c9c0d3a1270203345ef4c418eee1ecc3ee452b873a14ac1f785290a86141c28293a3008a015c235839b0ee21ddc370877d0f4a1f041d991dd273a4de461b8c3318722f9c6204ff988fa3fe29d1d3a3221a31025f3c47d17cd4de62819378988314ac1f78fcb0bc20adc5c6452b8a8600dc80193a124021dc43be86e118ca310429593a5856e2e9a295c52d0a56141c281803b01f200a404283cd01223142620c5070a0a011402b8c40a7430fb49d0500388be)))) (q (q (q (ReplayFast.packedGroup 6 0x3639d800d046e013c2e183b08c1300cc2f8cbbf03b1110630f865b0d8e0a0c173840b100e19fc26c863f0fee1954524818f0ffa0aec3a782c124a6080c22081db0afa1e4c93d44418f26252a207c6db0be5063e1738283031d102e3a5875714cd0f5691880c526d90f360ac81cb09ea06320b0c0af0ddd050e2b783be80e7050c20a807302c20f3446b855d0a1e0694335860b08fe18aa1e6c0730286058427891b882c301cc0a1915b079901ce03985070a06058457a43cd8a0e01cc28184151f4e2b440a1861b0d520654351850f23c614340e789a113ee1b6436a892b168a2d0c5a3827906020d1c220837882c310547d380730286186c35485070336065435188d702c217c430481a5079a19ac1ea840f0872102a1e6c0730286186c35485070336065435183cc8c1317c40a18161082a235c7d380730c361aa4283819b032a1a8c28783cd89e2102c29380731f1a0f322f8c4150f3601cc28389da82c310543cd80730286141c304853102c2276c20a88d71f4e01cc0a1861b0d52141c0cd81950d46103c21c8af115f62ad42f88980881f105446b8fa700e6050c30d86a90a0e066c0ca86a30a0a2b3c5a0899f068e17c459c84f10a1a1c2c36c8301081e2cf2220c4412321182620a879b11ae3e9c03981430d52141c0cd81950d46141441986090c1623c456789f50eda13c43d0476d96822ce430d876c91e301cc9cd4833882a1414283814300e6058446b883309e210e41ea8b1c91af1b54279850c906718ac0a1476d8be2267a205cac3163e263c2f88b1a82c3102c0d2860702c219ae26986b30a19181e279811a88171454287868d02c313c4315415d82c205721cac039272d0bb61aa90a8856b43b433f4073872a01cc36e86d50db2141417682b508162ca45628b2d0c0e13c43b68b208c0f050c30d86a9032a1a8c282841523c6264c4f58301068e103e22091912625102e1ca80730d66050c20a840b09e2143c0d284d308fe0f52205c0730daa19aa15ac2ed072a01cc36a86d90d6e050c2828415169e2d4c595841d0b6224d40e78fc70a1e131427882b516950bb61ca80730daa1b6420786b50286105446b862b23720bb45818b1515da181c58c42ed8286103c03986d5082a0e5435a88d70c561b648dc86dd0c361aa40cd81950d460bb420591e307aa23c2205c1430ab2186c354819b032a1a8c26c84f511e20f342058b05156e20cc4ee48f193b22acc577897f0be22b92419c34710510bb60a1840f00e61b5420a83950d6a235c31586dd0db2050c2ac91b9151e0f341ea84c51e86102c53c82ed156d0e5603983951066140c36e898706022aea1bfc1cd06fd229e2ac8590872b01cc36e86d51066050c30d86a90a0606543518abb1626229c2ae8ae9068a0e5441444418286186c35681950d4617742f08440914f050c20780730daa18b2419c50316211e7e0e7850e881f1e7c207937c905319fc8419312881f01cc3cf81430c161adc35a8415095606cc20785371f051e7e03984150d66050c305879f0f43134c0d2850e8f3f13c43cf42b5856a31943c78457174d1e7e3cf80728817050c8dc82b52176102c83e479f82861a3431740738f3e032483984d90a06105428a8fa720aa06a403984f1268e4e02039c4150f3e01cc4998ae48f3f41cc28184150f3e13c481889168f3f01cc20a903112251db625b89928cd718bc0a14607879a16c415a416382c619bc197445f85ea20a2039c07308be105451d81430c361aa40cd81950d4614147d3850d09e62ae44ef8985161a17c61a3839c89af15bc8af445fa6fa01ce03981a9248911061bc876d0ca90f561ca8c2707de31b21cec4e721d224f21cac3ed07e230b20cfc5590c5501ce0398503082a40c479f937a80e7113c20a819f081e01cc1d282b5033e10542078073072a050c1f7839c872b105420883bb081e0f541ca81430882223c2a08afd0c0e06d4255439d889e0e945ab9351089e18c2039c44f028610542ae85590be20ad40398c2b0bba41f2039c1430aba0ad42ac841507de01cc2ee850d098a114c63142b5985a114c2328c65098a31b20cfc415073a0ad40cf8441898a1432205c3ef0bba30aa15ac143082a0e7430586bf256617342e882b50a81067e0a1855d0ab20f342058441184230ac2ee819e888311048ee8c4f0bba3f2a220c77d0ee24802205c3cd028615646288c730f422f7a1e6c1430aba23c462883e318590e7635f93950956102426b42b5882a40c482a9322828710541ce8143056a46bc205850d0a2a13c40d4866b08820f341d2840f238e400a220c66b082a102c28a81ab0352069c8d7850d09e240c422f81430f3e24dc45388a508811e7e419883108831e7c57e86bf239211042554afd8cce1b14207864307aa150249bc66b082a102c8d7850d09e224ce20e8f3f160119ae8d7841508161434278850715e20e748d784150816143427985070cd523c61f283ef1841102e20a91af08be1ad446b840b0daa0e74283866b15e1235e27889b3034e143a205c45f235e050c20583a9074a13c421c84908817117c8d7840b09e248b2205c415028646bc22f86b525661e7c36c859108151e7e298853507764af2205c1430db246bc36a8415073a0ad422f86b7081631cc2dbcb0518022b92205c44f079a102c1dd83a50b22400a22fd1af073a141c28284150b6e) (ReplayFast.packedGroup 6 0x14c421d428f8c8a0a3a781c2eb1e0522de43288b704da09c444348b7916e21928d7c069019d46461368378a13b1b5484e517f8ed60dc28b4c6d91ef1304e0398c129e5b0524796472b840232822c3c5870e563182893c44d09211a160588684a0b7236427a86b3205d0dde32d84dd0792416a19dc33b06ed43d620b841d105d219643290eda55e44940e9894903aa3d5c12f81a90d6e43d2874c53f0a5a18b27e7c1d703aa0d447e750bb86ae4b323d0c7a10585399e733845308ae3462733cd2108da399a342c6cf1495023600b836b0266192c98e91cf011a4c5a341c6850d3e1a0a84bcb492421420e1458332a08b1754965500b838241140675003830e3ed6048906c9d97159c2a582030b0d1c2601a87089ae71ff467f4ce79c3227f615b8cfa8e131c241d048dd868a27ca401c80311b9225e1a2834313f9224e4e883708e3b1cec38e487d80623b2a43ac66506a63ffa437ce210f56382a42ec2df1fb1214e59085f290a3339c1528cec908f08cc1409298872f076c05943938602492a012c3412015005e1c98397004a12a40d3801725661d6e35a85108a674a5c3ad438389f602aa00bc017004b211c44b4017802e059c449401f87c6374200bd08325661ad4012801701563ed443e8393072e12a40d38bfb070606cc09186bf10de145486280e32006007c83386370ea61c5c26c8851213221d200fd1e107260e5c5fd801f0a6607e49708393072e2fec00f853303f2478418688531bb2327c6b9820d10b9420e1c983970952069c95986bf0d6a2fec00f80250a66005c055824b207207e428a90c51eca4784115886110b941f65638dcc967f2cfc23584531d0922769c68432908f227425a88469127400c428c851112541ce1a3880d21962ab280ad16906ed12761af849d0ed6403a428c4fb10a13e161e48f8490df0e4c1cb8bfb10dd0e0e16f8382a007211c25b889c8cff1964365867e9f9f055c1954f6583163d9241fc5050a0610da1c1c383107d3f2e2ab9126975b00bc2a88bad03b13ec67d881d8891f124c349848e8f0b153c3c24fc19eb20e82765d21300dd25ee2b4897a930b0d34765494b930a252a7b5c2cf03ed3cb60878623253d3c4e0d681a703193c1e0628f069d973c3c80a411ba3263cf407f811a888f184c22343d587aa3cd275ac37d061d3a0e74082a91d5d364636c90189ad725248ed826488c3349473584611d05358613588ea9a87183c2254d0b942609b45024c918db240ba63cc0570869300636c85f697b34bc49544b7b8aae2dea4a3d28d021e251a5e7c18723c52d464a492cb16a10a16293828496af2c440818f4296a70fa47394b519e7209825a5c3551fc125564aa85e31ad5255676185e11da523be47a8955096e23ba51fc2e5147d2d264a48f38968f3ad49154b45825a12aa5a1c64b06152d0635e8260967f399c22a8e6e967b35242338d4296731b8c2204b2583aa015c1c9803926fd2b46128859f1e62001c11b4a4d87de2932174c0f905d129361f28ebc9217084c0fe8d9091e714dc5684803900623cc1348267121523ce4798273149902d605d80b507b9168605085a09643172c0564b1f8172099258ec6d320310e1e20e83869623192c9474afd9b920a8c6824ad1847e206a105c56704152b3e2b28bbe8997169c26583de8fdb0ffc9b647cb98e21b9c1ed4581a7261e0a04ac09508060f6a291c5310a5216420c8c4cb03210e2e0fb8fe900b23cd21b1c49b0aca0e2c32784550bfe1fb400483630f061b843bf87cb0f9e148c2c0862494cf2fdc1ff8737001e00448be83c28fdb17fc2b2854d0936193c21987a70f4a1b8c3f68f1293ef157439b49f587fe0f0a4efc013074d26861fb8c3a933f13142254985854a0acc15b8d089297252c15182b11c71252e69d82a11a2924de0f28264926706fc50b876b0e0209e40e290c8918f13a4499870f118e0932499c149068205ba495c21924ad23c67e7862c91031e3c143487f8a6214a42ca487b86ae42a218bc233062d20ce0a48314900306cc25442ed83920bb20c9c1330c963d3c16e81e5061d036601d938a81a7034c0c980d88ffb11a42338d048fef1b2c0a584e110011ebe18782da8f570fa479647a18d4a0c623b6c6651f811d561ab83808ea34db488245398d9214e23a3c6db2435003619f800c8e7707fc1008c9e8e3b32446b9470ba43e4b1a383cb250c464a92382c88110fe00a2377cfd12329077613381dc8d6325dc7b58a728d5314d429685908cd7342c72082a31a9118ae2ab854b1cd5164e29785270b25182629a852d0b25181629283c48bb714bc29385908b87441491892408b730db436c85cb0d89158e17b83450c3e0ae228cc3ff242d11062b3858488174c9455842e9807604720f0cd6108da115c76541dd85d207746b9419b8b3e16e20cbc3f909362bca0c7c49b2285053e214842a829b010405541118222146428b81e1046d04460ec804f0e42147439a8236809f2f3c0ec400d85ce0a0c31f865b0d8e187c524840b031e1d1c3fb88070ffa473432a867f0cfa00cc234854509b211043ad90971efa0c6418b8199032e066c0a6814f0b3e47c435887510eaa176c2b186090432080c00681110e0a1c1c3d784bb0c561c7c36f86050936013a006c4b50c5600343c1877f0dca170c291462b8f2621ea006c00d0f561c742e1c4310c09)) (q (ReplayFast.packedGroup 6 0x7f46c3426791d6240c13388e093730adc6984985a1560a5245bc2b105663412458c8b105560a6c68748b19a3e0a8c718415f82be056c01448af8422495a456c7ef0dc61622252c4a521ad22ae287850d034e446223fc47f237122a617583011515229670390491c1e0f8c6fc48a38fae4cea44fc4c11f79091e123815f211d226e18e8f3c8eb713c43ad89b2912b1b5483d449f893e131c26486c523b24cba1cdc557073517360d78f991e2a173420846178206185c604488d8a8e3c9a2bac55320390f562ba83d5246122160ba81b8910712248a3445b807617ea22cc88308b2358c2388d4088b3116422d8d48910735746b44877812e06e2439c3dd07b6169c269486d837205542fd486381c2036c42681b890bf1afc2bb8fc50785216616f821523f6218a42ac1bf06724e3c806484f8c1e4862426c1750bf521168ec83c2907b17843b0483b8072467a41cc0550446415a41bc64f0a8e126c1b18b2a906b3d747aa48318dee43fa2d7c5ff0b5d20be2988630905b0d54187482b84022dea413c20103b1209624392228de700bc80986f310411f669ba87d89047114c5bd4821805e0124100806e903f088484a481d801e43ca3dcc03b2351081e10392248f2f126c321883d22791d861088bac8e0b1c14179c2f905e625d2382c94d05ea284a321c49b1ee51826010844c831f1b840c7453fa00e17da29ac4f3265513f615b8d1286b300447cf434d85ee187c2d8882a80fb2bcc57c84b51301008e321812d095100762ac918c802b074c00a924500fa218442c40158c1221b400e8309113621140118027002a13f41a681170a6a213a1a6d2cd069a0d64439800d113d14d696688af11720d2c43944fd803a008c43281d7004e075400a853f09fa045c40f810910a2094466d44fda59a0d341ac84fc803b007400a85348c13074c0eb8b11108a226c25a88948bd30adc683453fa59a0c0c411853f06ae20ea29fc02303ae009c00a800d0c3e20944c2887689fb20ec006882486b737041528e18867737741528db88047008c1ad85c9084a0cea1adc35b09fa14fc2f4885f104222c442a45e989fa17a229fd0bb21d114d603d92d489fb007429681d30a6a00542c889b8898713843dc435b882a14fc2968631268e18b219dc53f0a5a107c31640238676130c1ad841500463e9c441402380461054013801d002a10647d3870486b7130c304833b09fa4c8c261886504da0cec20a92cd0a7e009c296801506b628f48f6908921d20eb43b0844b0312387a3b0c8a5083222aa27ec8ad083222a2261c4c3103e13f441d88650a7e075c013852d03a6075400a88390c5a207408b861f021222bc964885089871e5c30488370db24c8c7e78825104e13f441d882f0c1220dc19d84150a5a14ec00a8a3d147643a441883ad105a20d43118ec1098513f619d841509fa4c8a304c33b21ea20b420d88a28bd318247f6433b916e21942f480af06763e149668335109a22dc3b0833b0bd2221443280af259a0cd4835888c910b14ec19d802307ba4b3445b88650bd209c42e08335004e007400a88b10e0a3eec82d8884916f4b341aa93228ec34b341ab88650bd202bc19d8f85259a0cd43b0884da0d621322f4cf8506764b3440f85e906b620ea2f4c5d90f2e22dc41388650b823fcc3b487e10bd216c44164ff3955a20727c2c167264522c643280af259a0cd483548af83ae0424443cd05054a33ba43bc11715f91e5e1aa92cc8ec30d6c966433b86764c8a1bbc7971f090cee19d86d91fe64b3219dc53b00464b341ad835507ba0d4441b88ad115221dc45888b7110e0cec3b5876120b60ddc45751d980be4762759cea307d63aca92dc3df0b4e1a62061c0c300513cb632d8f2c9fe302a40508f249fcf1a4c305925b1fe11ee60a58fe70f72492a92bc3ef158d452e241914a8c87129c88286430529491629a852d0b290c8e191835ca45b03d40ba8116a2f313c428881a71365450602180f909020472397c72f12f5162e018914300961e1c37086f70f9e01bc25b91408b13162c28b8588a1ff00b48bc45738ae64d1200bc01721fd23ce00b88f281b3005c06c4395802e0e52333c0170ccd130600b84c082bb005c0ae522b802e4d0a12ac01704a9055600b8154a427005c9985077802e41da445c017111542fe00b90bea3d3005c98c51c9802e472230cc0170c31439e00b90e6a223005c8885101802e44027bfc0171efd3f6e00b8fdaa1bb005c86e5071802e41c240bc017102d401e00b90069037005c40d469d802e1a727cac0171f293c8e00b8f2291d3005c4744f25802e3c9231ac0170c6900a600b80288a83005c2a047a18ece1d8c3a787570f411f2e79c87cb260a47a27f6c1fb03a63fb44304cdb83ae074c66d51e186a2045a8edc1b10d8946460e2919086771b2c19d4f8589ba3e127b2c0391ec91fde1a387f68e7707f439d44f78cc613da5f4c03717d110ee321843a851f14fc147508382b6420a49bc5cb126d473e36d8f68942f071450b51cd884a4dc25cec07317392f4e0398bd2984701cc6114b7580e62dd262dc07318b5315e0398c5697e301cc5f84c4780e6311a62ac07318a931760398c5c986b01cc61a5011802e093c43290108d030d04340482b8d9620aa45cc33d1171471e27092a0a31f463c3eb493d837624f222fc1c308bd3db610c8f6c8877) (ReplayFast.packedGroup 6 0x47d61098b7a933f47d429b899e9c0b33dc15b8e04a57b103430680ff81fe03ec95e8292a7371c145e353979f7e0c3a4b5c5a307bd0b8e171896a9b770ac41518dba9c4f233c713539596f6377a9c9c46508da33fa9b8d3710b2d4e3e4c1810913b936e667882a31b714b2e9c78a148b4f3e9c18745a38b46169a3ddd2cb0f754e3e15582ad1a09471e76590cf8a9631822e8d0cf22be17447e24a6b81ee29aa713c109238d2bf668082b71c4d221e57e8886a71b1a9c843517d87fe45f49045233a4663eda9c5cb5126f91eee3dd86c4a7070c945c7cb8f05314e0679c9038a6ff48a48cf8ad6a6fb31c40b18b869ae700cc5c947fd8ffa35cc2378e22a24b44946fb5327a64e37643278ddc94c709a413b8a62a513286c576857f15d544961018d769fef004c7fb5101892e124c278844c9c8b1afc16e47eb9a020a8c6e246e99c8a0a8c6a843d18fd61ba41e850eb8a96084c3a042078092081a796c33f1e59066e2a8819a9fcf11ec7f34017a24a005a479c52711e540d627490eaa02b43b4880481ba1da206a190c6150641091e05e82468a6b1b5429a4ff5883640d278dc1db1fe924ce0de9014893b138424e4547883624ca1cec1bb07390d8e2a38362993300649c14947889e251a1c6c38d19310d061a08f1aa1d70d0487550bf83ae42fa50accf1056e3772179c2f3142939fe15882b31a512d4e73f83ef16a539fe73c83e31cfd3b462329288967b3b4459e537b99ea0a8c6de528fa18a0054947528988d64a225e1cdcd1bb63744678803708da2f0a9b8d0c501014d8e6fd82b719e9099e133826904e6291a9a2c27315654d0e5778aed13b225fc574816d837605b285dc1491019272e4e590baa58b0fcc709512b85b24b1479150bba2562b02766c9750212273222ec45d21763b32992d3251ba528de1088cb8942b28dc50a830112a14d065bd8e64a677084c73e50779e2208aa414c6c710512b5e9629076891f0d4c79e848e85fb0bf456b49a585ee0bd44d2533185ea262a995d02504614c966ed83ef1b994a7630784aa93334a744cc4e7587d239d2991cacb0c3e2b320adc15b21b94b464d68a29068e284a0eec1dd156536266c492d0a63b2bb454c8aef001a29da98cc15b20e126fe4df89e4a10b0d1484244458522111414950858d96421298bd0cb02e14c16363861f0ca94c0e3149006a5c345c411552c79e4a12aa031c0a5013e3c9486e806309520404838528fa00e4a3a859c0770c6a3c9407e84ae937f27144f3800d137d3bf604b82489d933bf48598ec908b1452607e8d42a11f484c36247518ea249027dbd08f0d8935d60ed80ed00aa436c7844afd820e2bf2649c6d30d311cae3958d74906b0fa441a473b8b963eda38ec71d0e7608441078c9286430c841494a3b9476083c96340a3813a028c0144e97837e0de26c6d3512291361635e869883ff361410b81ff1b19118e23b84631d2d0dce367837292a71aec4a94ff581da3fd272dc52f1f0536166c282031cb53f361b58f23005206e407f82dc9c0f3eac703485990b23f32964c5cb260507765288a1b03ba29da963cd7b03fe374a95ec36903714ace4058ca2a55f3cbc9b14dbf806e159c1018dbe899b024426683daa54b37a410c8ca0a54315b4326529f99e60adc6f6529d933625bc0068966a30315242a28df8a2f7154494e4843a302404c4218976a027404c8bd528d81c24a3294bc13d028231f251fc1b30b7609924afc64905b90b9e17382fd147d0b9e173895ea51f16b42a0527ba4f6089a7aec5711e123d72946c0db1e5e18d2835c5590d124d02334c3330cd241aa316c55926a218b2944ced11ad149ee2b8936ea48b4d44307849284b7096c11350958ade4da27bdc3690d8a3dec84a52338d8206d425649538b5a1302173c2e712a519be3379232a44b1b4c2f9521982b606e407d83329fdb00647f6416d821205b28f6cac10c3e2afa8a3d28d128e268a0b2d0dd25e2059288cc04121eb149c39b50f38d760c8416e50e99fea4dba5b4cb6905294076345901ca1bb039406e81b8a1af1aec19082d883ef01640fb4f2780323c9a863cf2f21b9008e7ba8022a17711cc22c50b388b211dc77e50958cd21502793c00f1e4d423e85986470a8138fe71f82a31a8d42264c6896d001a259283dd0390d6e486a835c66d0a81416e07e8feea03b1a44362501391520bc45394e899d1211cc23a8e6e9d1339a423b8e88a01b11c46914ed188da11bc2348ed09fe715cc1e146498c9219142a045a78b4e1b127f6c02102693f3e10d8dbe9f77484c34c44a580be12927cfc093018d397e72f86530ca23ada72fce5f0c9e396a7b5c5791ed53e6669384691d0d3e160ed80ed03723c8c9b74f5d83ee055479181b89e4f006c9154ec1844620ea73dc1af03520632704c18302f606e2418c77923f11c26236813b23f21c243bd80091061381e09a81b89bfb397c15b8d16937326e47574cc7842608446634dbf8a92431a6c3c2c722e125764ae8abe9af303dc0144d638cea19ec6f642b58296196415a48d580a24a22459c8d5021a043c45948d59186042446a47979c1237f46bc87971b7d35767ca86948e8f1d1c2cb4d4181f604d2689c67b0cf23bea57ec2b715f9343e2a885551add245648a826d1571341e79284a8981b303425c4cdb8f6612e251ece811cf619d473f4a3b9ba6))) (q (q (ReplayFast.packedGroup 6 0x439c0fc53b99bd2193c6f653b781f2341a85fc225003d090685f832f0d760902928c01324a14ed64878ab304f22baa7b8c9491ee1184e30984a6882302fc2084e9d9a560adc74e53b396f637da9d8c09f25194ebe2ff8436a75b0da41484f719ee24112997c057265d0c8e1ae836906452c0e580857f16050e5600a8bc507294eae10f801ea753015c558415b86d2056a819c6d520654e9e8cd8b10a717206c8b8524384424012191c1b906461b1240dc6e710364db429292429f533ea46514d819b02080465748c5939a137c55d48a3896e228a258c4b111890f660be83d8a6ff04243404b879bc60acc70c4b4996922e1a9afc2c710c14d76808825ea5c30c0c970533d95822c5c1378a5ea6632744989531b9a0e2c2a93cc949163e10aa7b8cf391ee144fe93c913f123209d4481530f956e2c0413c8912a4c7498c1875309822a4c3a436c1db01da075412c81e7047a21b2954c27914f94a7605080a9005149e64708a1304f228925b6c2c716d949c67b3926b92fa03cc07a90dca4cf41347a19170a3b711b45bd51919e120b34954513f84ee09cc55e481b8dce4db440d933d04bd09061208f44a15b0794115509f850a257c184509583b603b282ac22b061d40369388e150432329a7ddc5a1023a3c8c07b82dc86530b24165832923b606e2061c64f144d02fe05f80c29ebb273c19e8a92938b0cdc4e2451596f614547ae4e3995660d0c4ec451596f6145271bce391c6d3ede15882b31a913e2e2b3804e9ebb38d41528e9c865306e419482fa9e8b3c8c16e44478cc6111a750c91d162e106c57d4e89923a107458b4c2f803630ba73acf4523c90d964c18a1f00d2244a0b0c36502c138e6159930893731aec35f86c11f6d03fe07f8294926324c44dc4d0992963dd440a45ad8b5a16d2157c3ef07ca3a4a14fce39055e0a7c6844e399a760a7471c4d0ba15a342c73a4e87a2d644fa43bd1d90372211405f80288127024c43b4e75a15a427a5f9c0f723a10f061df83c10a5e2fca734d0c5002a3eea731c90f156609b452845a989e213e49a14327864e16a26f3cded1bd619d46f34d898b463e0a6a0ce951d420fa4756495d92ba0bdc998409b81364e2a5e1c18720d92d167448d19201a34a22d6cf53073d15e66a0926685e30bc42bc83f31ce90f66089817523b200a2178ce6d1d0e0f9c73c42e385c60bc20f8c22707b2445499b85ad218a1b642dc85f303e249ac5858f7922d516b67ec870507b2445499b85b91fb2362436c83d90b59288631386290a810a6614c9159168916b68628a1b144e284c4708a050d9e46443b587012126105420c8f8b143915e673483eb1cc5131e97880aa84cf099c2d643d9a04a0f647ec870487b30f6482a8425218a1494263937f26b217b41b686d9002a2c2c83191050e3a4d5c9af8bc30af2003c00d8059039640bc6a184c91eb9131e36c8f79089e0f642ac905510fe4d9c21285ed1fb24314263935926ba28845e1910513862f1498d9100978745ac9ab4a218e3a3d5c50d823b2416092c46644c78a4a131c38e916b03e9131e2d68b7b1b990f6682a887f26ce17b436c90c5002a16541ec8b0b0ade15b484a9279094e48cc0d384c70a210f6680483d90e3a11f6513894d096a28821ecc6d920aa16542b7856d20124d9c2128fd922f2425425383d9034e06cc288812108fa43142ec871d0b5a2f0a82ac6d90a1a41547b48f3f253a4dfe8318b0b03e21c7294ed34709e24dfc9a144c1a12a1504260929ca74b330c15b8c80a6ff3e6c5a95369848a02aa996ce2d054a39ba685c2430a8116b668588e0848b024412285aca63700fc8f580ab261f044c873530b8ab61f528aad15503b12d4e5a98e6d265a399294bc78f264d48f63828c9e9fa74a5c7e9467187ce383a2d4c5a90ce1418e50f894d096e289a786ca2920c6288a251c4a320b53a06862859685b74db416d4e319d0238c217ccf0d05f20ab46f6522b994e08546e9519fa33e34642378e6ea3bf47cc2a04a0b8ab6401216dd241077e477c2bb82da85e3253450582f1144d427e84f8540871715c41c552298032006c98591d8a33f11ac2368d289e3b26242bf898a99b71ddc3278cda9da33cbc7824e5985663962740c2a51d01170e82685799e863c7425384a90af248f20f8c5c303e248c40f9813126d10bee932829685f33c346e542e385f20bec17148138d7e204a5a7cb4f15820d244e6485190a20a8c15b8dae967b3b4459e4eff957e15fc55e4b4f868a0d0c4f34897912e2ada534c49b0e5d24c61598a68925b24b446184b51261237646e8eff08ae35b246ec45508de357a451c4b3169d218e1528e3a8f5f043c0868942863f0b2418f81b88a2b0acc1508e4083bb07745668349139d07761a188dc803f020400f836d06ce431490e801f06d60d9c0ee82ef178d0776898801f886a014c040803910c6007c98d8080803f007c21a8081218a038c070921d0a2a1adc793401f810210d402980e101c600e48cf801f223a145435a87af061a4b2a00fc08101c210d47d5805701c600e48cf930f24521c1428a850f0d6a1adc451922b099a0c3c6e6937f1ba6007c0ee45b3a59a06142d9501b830205e40dc412b86d649940954ec98a4a406a436d265005111d6797811c88bb074c166886c88b33b2422c847508b94e8e36a862ea73f2bac50d826b14a1) (ReplayFast.packedGroup 6 0x16ba879d2c116213cfe2128f3e9f1f4aac9d342dd949e0b7264bcc971f1d43760c38ed09ed708847b5507d8a1e144436c842a9f9745a42154f0d8446252277ec075003d391672287929db3007c0734e45807e07341b38fbf066a488c0c485fb0176431427884f91e1937160c392708e5b40dc3964d8586ce18bc03142ef86ce0dac1774c9d9f9637325bbc0e3013e007c8628b770d5218d25bbcc9d01b6073c8698b77003e093405382251fb20d749ec921896ef007c1118b77222e2c7a5bbcb77193b1ae48184b77803e036c0e781d5193a455c1258225044604ac7ec90c524ca026c5bb896316a64aea5bbd0c50b2e08947ec915703f62dda64ec08f0c692dde5bb895d26492dde547907c93eb0fbc1f48ed893c31adc6c249d38ade27d24d5cf4309564e0c8b8491589e210e48bc85110d764a1245ac07b246e2c2a378c02f0de1106e575890f08362b8a063c051018d213e922910087770eec256432f9cc60cbc04e8a5f04da24722edc91514ad15e64f3809d13b114564ab89ab1179124e6e2821919390ea64a084e913190cbe4e988b4864b41b45e1902e848306f40b54165a4be37e20a1c18524e104be27c869a816f1b1416792e6813b13a426e89e080c7018c04e80b7014e07ec1268083089e00fc8d490db1f5e40c4359832f0ede149c1d48514813b02dc9668063007e03740729271036206e404e8f231f7e0c2205bc063030a49c405b837d206102de0c28f631ece03d41258083039e40c489086b325e9018e0318fbf039e15e486285db0a46018c9668221014a0934184812f21b6039c7c880b704821dba097c09f014a3c8c9ea81cf01ba43740b2815b064a41c45888143025d059677e82fb1c8a2c7a031c57927aa073c9ee8ed70442092c90880a7013e02940fd90c501921aa429192fd21e60c0c1be91cb06963e9c3c9829302ca140458580631fd6127c022881516ed059606e81cf092613c4957884f1e4a0592879d0c50af2088435481cf014e027c05283091e4643cc1ae90d3101222549e98164a1e74f540e7809f014a3c8c125822121e6420c8389111025e0c7c5888142a7bb40942bc53d5839e02ec21380e68c0b181439b4579814e15e2686c2b3056235522bccd0d0af2434a686cd0d1f7e41dc9ea53db8a4a14a45b44d0da7aa15e41158f11058e07347c98d0ca7ab252c2bc90db04964f54181835d06664f663599030a7ab15e47d3830896ef31fc5bb866a90db0b1c07f457984564f540e6857925c24f641c286b720720734052886d12954f662bc822b27aa0c0c125938a9a1b0df49274579a7aa0c0c11580dd1a1a09340e685791295343606e93d506060734064834b15ba34329e5c809161515e69e58add00463c242bc53d78bbe09f29ead0770456109c9b680c91a1b31fc8e9892b1a190b7617d82dc9ac719e46b18e289bdb388433b8e229bcb37946f58de11bd220dc6f64327a1560c9c36241e38ace078a9e9cb57161502d62d180b4a6671adc35e8696992f07f464b4b47968e4cca990c6650daa1a5a2b9c57307892716990834313894f464d689e50afe278a581cb03143d49ee93d823089fb13f472982a31add3b5e2ab8ed6a79f074c0308028a5f715743ea52bfa5f64afa04cc09907b926e62df903e905f149441744af937212ba9e6c3bd22094c8699089cca7970c9456e53c987e63f2a658ccd3054a32c2553c6891d91050e826814304552a26544800d154d4f1e1638fe89c372894700c5b11451025e0dc9265012d065e70d8e01032e3832786ca1d144a26b47868a1a91cb238c47285b111cd4f16121824ca75b061c4be52b3830a25f264ac3ed1bf1202e959880b03fa3252644c3f319114b1e2ab854b1bed10f6010843d258d008e882802299df0a84677533b83ca2522657cc7d13a30adc65746098c120f7a4c2cdbb19e521ce9d6898489a321cc268411782ee045a49fc9d1127d48ce6f9846d19f5184e4dc8613246548ae9158a37841e28da10bc217041e4cea10bce15042e374a9c1c6bf1e691a062748680a4b740dc04150fb807e0472835c1a91011417678d81f8a02311945bd4fdb9bc60ac467d4fcf92ee265c13c88be819f071487d80ce8227044c34e4f9f84b23e7a7c2cc83043234da72ac29b1ca92136153919b1c6506c60d8884c95a308245684a1194220a9a1cad16b0729025e04b938291e743b44794d7983ae35e2424c015218a212244cc015218a22620b2c0e502c93a0e0de905c92a71afc4a94e7f8d1e41aa15ac4e1056925a60e98f84909b069442648fb86d617ea326c09124b512760df849c889b00c47e7418d854e46a47194159854e29d47194115822a044c0144153831a054c0ac844c85cf0b9c4b4827111f50976326825c9cb307949204ad7a0223f6c79a49c3938607bc35f8ad68d3b076c076869c9bfb2b1c73742a7854e39fc6fe49b98d6a26e2497ce59055a3a0a16bc2d7125d4f0e42c90050e39396672c8e8285af19443298ef8854f0aac15482ad1a750a7e14f82a685ab0b5c16a86b502e52b76932829093af1d3c92948b5916a273a4e9cadd13a6275a9e0c929159a09e459a53bf9d56193c757524f86424bb487444c3885a130a758c45708de3ac256ec4df09d22b72455d24f08f222aa927c4a709521ad492749d389ba274a9dec279139d439e0f390e69e6f4db479b9266a777)) (q (ReplayFast.packedGroup 6 0x4552177cbb905de144c898830d180a03b45b28bc720f22202177c51305dd0c36289836b06ce0c341ac8b770192144c076878f050e0eb41778b6486b3144c35c88b506b20c925dcc513003d22d6289913101da076c1b6836703e2200c9cd45138a2612240d586b90a21144e1b58367061203b40ed8513030e089c08cc03f02322efc9284513807e144c5dc80e300f63c8481b80ed03b61b04114855922ba22d2289c1ab0d72144a5dfcb77177d2f865f08248977f038406d8ed1212a48da4cfc0a51e8921f65588055246d045e05c8ed881eb03d408b481980c608c2194d0ab06511d1607b91e1220d175e08492a28b9b10e42789112865b430419645759eba0d0c19b89c6886f1d1424643ed8b1a08c21cfd2190ae21c72103c4770ae9080610885d6818f165c80481f081370dbc970824f21d500ae1cf8d830136392c1008e510406159c0158cb3005e0fb2015ce53086e00cc68a80371c8200040158207002a0e7c6c182011ca2159c101854b0136392c5fc85dd0b0a1f3c3708f291e66093c8518e43234e0ed472383f701221ed406385cd02fa431a21bc39f1b06080472885670406026c1f68e4a840f10dc1038e40886f0e7c6c182011ca2159c101809b1c9600dc1f64207873e360c1008e510ace080c04d8e4b040e345401983ed9b920f068678b70840f461c04d84870f3d0806103820101920f047958e4087830e7c6c183ed19660eb62ab8818840f00fc1034201873e360c1f68cb300920804103809b1c960f047208557075a48540668dc887db2fec1038b77073e360c1d692010ef61ca45f48dc8875b026c72583ed07c6393c8018e46840f3454103844f075a32cc899846d1c810eb6103844f1a2a21f472384371c82156c1d68011002611a422b8e4f133e393221bc39f1b0601241008d150136392c21b83ef1ca521f61cf8d83009208041038d150136392c1e08e4107c610de2ab810d10f90f068a682079b920f0404d8e4b073e360c21b8e410aae081c65987db96ee4ea221bd157073e360c65980490136392c06681fd1ca615442eb43c18782154472943c18136392c7218dc9073e360c0fe8b7b1c8201341e0915719650f0606685d6813737241cf8d8303fa394c2a887db1c8e026c39087cf17d239048128a671ca2390c2ef8b6081371f6c723809b1ca615441cf8d8303fa1cd479487a5214e390c533916507fe39046d780370b3e08dc003800b1f36013c25f83c10a3e126421b8e4d098a393c23293c88fb7026c729839f1b0607f43ed83e91c8240940208e51177e1c843928f290e863cc48d293d7008a32cc064807a977f394c3ed83e91c820fac7278551073e360c0fe9247270e34523edc09b1ca615441cf8d8303fa2efc5f481d91c8200048128e5122a61f6c7984bbf9ca60e7c6c181fd0e4a1f7c8a98e51204a3d42476c0e32751026e1cf8d8304a236bc4768e470496026a476ce5311da39442ef839f1b06159c1288daf0aa207f441a8e41177e023c0ea8e530aa20e7c6c181fd17f23d6c9238cb31a2a43648db81b1022920d62a8883517d123b61cf8d8304a236bc1278e530aa240947208be90e4a1f7c9038cb301c6092c04d8e47183a0fa42ec827111d9481e1cf8d83204a39045f487270ef209446d78e530f0a4f6497348ed91da092c7df50798ace2fa439186e30e423ca42ab81fd234a481c40c4f51958e39021cfd0791ca237241cf85df1ca50e7e729839f20f2394492c8e4327a632cc01e8f510192470292cc39f1b9241e472882130a9615ec03092f51c8e16741e28499271632cc7ad8bad0e421c8c1f587a50dc64204727844f0b0a4e1c23c851f1a2a4964726538b873e01847a880c924714bd60308f51019237245338e4b019a48e4659439f9ea203246e490791ca2084c2a58e41006e2fb439387250e461de43ef86e3183a2d847238e4323ea0e7c92b83f31c96393c1ff90031f36131440a4f519b9241e472882130a964bd46598e530bbe3d447208bed0e461b8c5b08e43271631e27a8d2f51966015401e807f1ea241e47288dc91ca6177c97a8cb30426074c5fc85f52716390c9d38919276234529c5d2f51966087c02a857b078a3d3c9c5824b1c654bd65fc806525ea41e411880631ca237244958e4326da394c2ef85f912314bd683c8e511b9224ac7218f5b0e4a1d0c1099231049e4f5c7295079a5ea41e49ef8dc8a7b3084401793d8a7bf08440178e5327b315440ec87270ef240947208ac716f64f641f9844f1a2a488c7275079a0f2252a9eec04b21fd4f662ab91f8a5eb3b0465950799ca641e48128e40a0f3372483c822327b141e697a90791b914f666599079842241e456353d38a9608645678f5aa74f152c5679246a707152c10c932580961bc297ac01f19654b9e04d8e46a0f32fe41f783f31c96371472745ad8a9e0fbc2d6444d8bbe1514226851d0b592fee8ab8e4083632074028800f036205f47d544459e7a2fec22248b7916e4a7a4d2c66120f10bf64c189a505f94b069668ff0a5570154114425984b209328efc09b04993ede346868726a2477a74ecfb71d394a1602482010de145562a89154a4bf0c248f4830e8f7f1efc1d152378452007a90cc1fb003e21620b7c19902dd128e25181b8a2e30d9c01f85faa243007c8e08228a22f142c24b4329865203fa617c5290a4a30bc60445af871e) (ReplayFast.packedGroup 6 0x4bfc20f933d026e4aec27480a7262104de8628137155a1d943e687670ff60d1430f83010ebe4a5433f84b7096a1a9432d930d0caa177c2058b0f0b9a2a7a20fc0d1218a4bfc09b832f096e13e4986436989b20cbe81980d084db10b4840881484cf198c43c413792ae09bc4c440d1883e034409b88d1206e0cbc48e413781a2107c13689b5206e0cbc52f40d19272099c59086d90bee1094731841f002a04dc28a826d01a2294c52c8a5f09be0f242e783691482426483089fe8a2b107c0df893904ce2c8436c8137123a00542e7836911fa052419c8fd50d9e0bdc96b85150ed604242edc71702d10da62c7836906a621d473493c51f6d107e523890304ce24e400a8b21083e1b6409b8e63158240dc2e78f3f139a163c2c69213156a1b2c283851512ba3b343f284d9118a139434c897b156e0cd454889150196049c2ed47e5a06e273412087e50e1e2aec3ca8895215e06941e3926e8d9705140a48a9106a6342a20fc93904ce2c8420a841f158204de49c832f026e2aec36c8fd50a2a05b44e68f7925bd0cbe731832f11761b2c13680d114aa296427186590ebe1452365c32f12263f5425b8514865f24e436c83450d963de445d832f04da071406889b5056a296245dc61f1fa90cbe197891a826f24e47ea86d90a2a12d42ed84b7122a2ada068c26d14ba0714136835f04ce24e436c86cf05ee2c8445d8a5f083e40dc84e897b1e7e10544da83351482294c96b81490a0e02c406887630dd64be409b8514917724e413381c504da398c36c861f137a26d427488ba92f70d4c84e4829868e1b3c414924a91770d1c36782f7225a20a641487670d4a1fec45d85ce865f187c1a282f7065e176c25a8514865f19cc49c86d91ef224544688917065e06fc32c8828917715f432a47e58162052c1e482410e1e1e543db83fb0d4e1f92440c03f030a131a420cff710e51b0e36686c9163118160dd81bd037e22ea300c063060914d67e384270a6a31c22bbc303263912a625584a90aee0f0a2dad1ad1af1112e22586d10d962cd2225cac90d922b321c1c91914b609a451242bd857a35b46828d6f013635245d4821323ea495c5638b3d1ab60fa41da8d54857b0af41c18c8e876b113c04a8814870734146b7809b1a922ea445782111ab62b1c5bd83e9089e205459e8d55012b45842628537012a112c8f380fc85cf038c28940cd87fe482204dd0251ada2ea404d8c8f019a0b9c071842b0706353c2b283f71e82149c00a8d6f0a9600f49288ab11796144c05f804500a6406c0e58d6903720ed469d8f150f0219ec6aa87df1e75102e5848ae70b622c321c1c0e305df00f485140cd9ab635bc0668d5507ca35b42ee82e715d503366b68d6f0136323c7a090d90a4e3e0c2ee82e715d60fc42788d688137341420580cd1ab603246b68d6f0bbe010410d806505ce4204215802f27a60bbc6a78a67080a28946aa932b01360fac49c8d6923d60e0a205cd6d1ade177c10d806505ce2ea420584a5944a018c995440b92320b9e17384a51aa90b9e1738d490082102c6478d050422343c01781d90e461b8c39287df1ade431400a85d91eaa0f941f58d5b1ad240946b6911527a61b0c3008d4f01da15848948605074e11e421e8f43277512961738d490816323c2ec90251ada17d49e98a671a9d0b9e6828d6f0816323c4578d5b0bb2343c108802f03b21c943ef8c1d1aaa100404887211e521b848628ba9158e0fcc6b484cb0b6a35b42f786c51082338c02482e71a9e274c252805b1c1245aa173c569232a45cc1734841975217646828d0f1ade102c6478211005e076439287df183a355404888af1ab62b1c1f98d69099610042da8d6d0bde1b1439386f5218a03b44e98f6b1a9e2d7469445b58afa110636c85f28817220415e8d6d0816015467180571a9e01142ec8d6f0406152c22087cf0fa61b843ef87c31eaa16d41fb88411aa9220644091350a4e35bc8628ba908160144029916b1c1235a41f583f11aaa356c2128f8c88170af420548819102353c02b88b5a18a2ac2440cd49057a35b42ec8d050ec300dc2a58213159e468a177d3d30ec20bbc6a7859d1a92299c6aa428984320a22429c141042a1bc228cc1fb003d0b9e1fb82e6857b0af400f42e79e7233b215ecd6f0446455c6a48d0519c62fa43938779006e0af47d98d5a857b0af48ab8d48857b0af45bb937103f6088c1128d0519c634a45f487211e521f6c6a790a712f6093c15d82e6857b2ddc15e822301010af62f785ed1a0a35bc8ab8d490a32353c67182bd1a0a07f45f687210dc2289c9268b7a857b15a402685d9175207ec112858d0b1e34a45f688350e423554794897b22e60af4676802b21563fea28ccd6f1a0a176463c85190446355441a8ce28ddf1bbc5f446c399c635bc1068567005e468c39186e30c023412360c02f041a468c39186e30a96159c5bd91a1096e4a1235cc54b005e08340248f6d23461c8c20e8b388ce30a6c015406d805e01b2312c56f0b21173e36c88528a272ac45e5805100a63822076c1db01da45ac02c805d1c110fb60d982d903ed098e815826307da07e2226cde71ac637b21d6c3f30ce10e2e8b6862486b302848d643238b9e2692177c031089906d61c585cb1fd106ae8a282ef06d20dac50881ab0d7206140da86c3036e1b041b3851106462024911430d8b3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81639a8f2915a107f669c85df0412013443c81b704a21f3c3e98ce90dc21f7c3e186cb07ee1ae2027ccf319be12946418205044a31e46968569009a34e42a7803703fa1bbc0278ac707ee09441f482868d733ce4697420599e6337c2528c831a2e08145f487211e521ae4679883d9f7e034235cccdf049e252485392171a591296679821106ce34e4563882316f60fcc1f483ef1a66113c69a8d2f012a34c214fccf3053e34ac69c84a51906038c00f8d3103f6495a252c24d053e34ac69c854f019222bc1088d31140234b48b28d2f07830fa4563429f853e409469b429f86ce4b3414f8c83013e036c00f80e1223a18d4932894a853f1294698829f19e634e410d883d005e14741e044a5853e032469c80e3190624ac7ad8d2d0e4a299c3ef8d2f22a633ca14fc367218a34e414f8d2f07ca0fac6988d3501c6456c6798c830bbe086c252429f81920a7c53380e31a5a24ac641429f813e029414f90f507b90a7e69c8d3107e202ec35c80bb1a6a027c9ea836722b64b3400f80e10c6a087c932829e8d730d9c04f92cd0d72320c00f80e10c6a49948ef46b98d72337a43cd255036d21b61088b7a906f193c8e347fd808646a2198c23b1e6a097c0f386bd26320cc23fdc16705ea042498b88928fcb138432c89d4865b0d4c990432b84760cac0d7832c8f532434117476d8aa2152c71241c983920c12302c605119e24fa1b6c43d20e10d9e1b6836701a244ec8a28bc68dd31b4474b46339642103a2a1c357061d14ae2f785ed0c590836106888c88c7118c7fe443f837e2f6a1dfd36111a10a1e6978f3919d108de1f4928882e33c9c03f40ff81fe186c29540ff9a06157415e823701fe33fc33a87fd0c9e14b4293817107e20fac67d8cf9008242040488f831f1a2fdc248843f07ee33dc014804522ea1ea211bc1fb0432080c63e927319b105c62ae9183057903fe840855d057a340c2be864f01fe33ec08ec5f50bba2c5207fc55d057a11e467e8d03110e03fc67b8023106d03fe2ae8543057a11e467e85ff0c9e4b2c45b8887071e340c2948a6719f2167407f8cd90ace1c7c3e78eca81ff4db48268c092366101c096831d135501c6306863280d703dc021811c80b701c41f483e500b63b0c14386e90aa201ac76a81ab1a8a00cc15882a305563a6471e8e6b049618346d9817101ca037417d831f01fd05c6306818b178a464c604831102e23ec20d5c18724d6220a035c07107d2016c03582b71a8901ae03883e907ca016c76182870566050c74c405b80e20f94374915b00b63be48408487056e355a02dc6e90aa2016c8ad938700d6026a045d26b1e0901ae8ad81ab19ae04ec1558e8d1e8214a4083915b0356335c04580c901ca037403591d310da367a045c529020e456c63a80410562474c75b818b178a02ac14a82970116142c18f41aba2b631d4173405b856e016a08fc90d0155016e2a886e9023e2e8c0d58f41210214a422784791abe0b9c645805b09323d0c3b685ff0e421e9489e84331a2203a414a405b9e8214945d18041078a0efc00c805b00be38249ea80aa83571ba408f81ab1916038c5d1851283571544374811f1a9a0104038804b0fca08dc22784790356357a3f2c5510042340410887e51edd08de374811f046e1f960c582b31a6d08de37483a50a4a3d1c2a8811f1a9a01048ad80710b3a1f9424c910518b2012c01781d91ede1c840428019011e1cd43708ceb046e3dcc12781f919c11f96025855100e23fbc6af88dd035717fc24d81ab0e421db60178c5903b1047e020811e8dd301c41f583e51de20fa47678c690dd21e3c780814305663aca374c07107d60fa476786e9223a3c02374c07107d60adc6b241ab8dc21e941d983c9085d047e24381ab030e49ac08f40718eda3b943f28ebd07e63ba403887fb178a3af43878d5108da354475e86e9056e2dec77682ab03f6103473b801f26bd1fee3f28ebd0eda3b941f98ee90e1e35440c582b11d4501c63b68ee51c1a038c66587e51d7a0fcc774870f1aa203242a791f902761dec37b821100e11f963b68ee50fca3544840848b0ff63bb243ac0e3101b06c488647fb989a050c1598ea28fcb447415b8eec8edb29343b690808f6f11e4840476d87ca29341f88ee922b63bb424382b71aa11d7e0d5928c822f045c810470f835637120d8c1ab03611b2e2a78c1c836f15245b040b5836e02d221ec0130879198e0d58c988c8f06ac7bf413786de04da133c6d504cd14d636c8f3e869f0d3c3b643bb8c8e0eea28ac0591f3d11760be81ab110910b68c6909e86d70dac22e441f8692389a205c36b23210f660fd93c2878f4b841184369807e0f62197c5b31f7509b68768ad682e3242c892416b835649c20b1c3351b75054620e841915ed034609b8163157605440688975218a2af4523921d014e273495d81bb02962314766816b0e1e1e543db8f1f156a02b40b88fc715820f1c82541718a6a09320b1c0d102a204dc86292bb213a029c7668975139a06ec05290c5157a2b045a785b1118e2a440b191a91a71054606880a7066a04dc4ba89cd02e22b041a98a9102920da4406870f0f6e0cbc34984f909e62adc0418abb04da05421b4c13702e20da45604171826e27344608137156603448628137157a19cc4e683350b623b340b891ed0d0505c6408871702e104de06890c5262a) (ReplayFast.packedGroup 6 0xe411545db828a09a411d865d04be02f483685da8cbb15dc134813324c20e122edc5770bb615dc15e81091f9d176e33993230c3e483413c892687ef15dc1c28269047604cc9308260828b09a40a2887107ee2a620a2c57707ee04cc13481dd15562cdc11d85db278248440a281e51519176e134823b0aee2b340998f5703b607945468f0313350516134823b0aee2b3417081bf218a41a49088b350896266c35e81db263e04243b3874f057e0a04199814525f10fee1a9833087ef1ba40ce831187f629dc2bb8a8f062204cc13481e507a208f48798aed02121b3c25a88551652136413c9033124108f6099826903ca04240dd8577151e43b432e890524222c7c119823d0d7e0fdc19e8149062a176c3ae465d826609a499d8ac30a0e0794084833d0622032c0918127158a192c96143fb8aee25dc2bb8273151e0cf40a4813304d243b44b3898b03ca4c4c3b1875707a23f3c9088b1f046608f435f831507ef0a044cf43d183ca23cc87685cb094a0fdc18cc58f0c9106762bb82bb05ca09cc0ce82e10d6109ce0df8976833b15dc17282c105060cf40a48269049e1bfc1398977124e18fc8f89313224629240ce876b0ec6076c353865d0f321d5c4a48923062a247c11983d107f6098420a8f7112e10b0686286ee84e7052419e857705ca1bfc1418269049e1c1c3b587630f321d5c18a910b063208cc1e886a50dce0b040ed8f5704c2097c7b881af0e1209e41394709a4de2cba383c33d0aee0b94383931313151c1e2bb89768dff0a0c2bb874d0e961d643b183190d3e0dd44bb42e585060cf40a481bb0212049417287a10dfe47c41618acb0d424b5a37fc33d0292176c3a946ef85060cf40a4826912ee265c0df82e1263e1d9c3b1874f0eae0c5418c82330d4a48440ed82c08dd315dc59b8acd037e0c441ae833d026609a436782f706ea1d9c3a786e9151a07944cd86b9021212d40278f8f16591ba618882bb0506494c4cc457784d240a47df8357026609a4871931c866302e487683308a7b08f4876863504b6029400b412b817243b487081e5025608f458f863504b50e167ec93b484e73fd4561426b850219ba12ac9ef277a234a0aec0a702ba2d2c9da415d826609a487685cb02ba09ac12a930903ce0482135c269169640dc09981fb0462089c81381e5108618bc3838dfc82bb09a45a5903702ce04cc8b48231044e409c0f28843026607ec31787071dae0af473787091985005e8738016826709cc0998597003e47ec50d4133861e04cc8e5815c83df073429e81ef0d6e4844125838482bb0d9c1348133039a02e4185857704e643b47df859704120b340f781b9203602940ae9342826709ac2bb8273026622fc71586e907ea1bfa099c2730aee0c2c13b81331c562cd2099c273132e09ac33984b5165204cc1fa81d113de05b435c875b165d1ba64948277166915de187894f04d638ac1fa8a330dde26ba1b1c55b201109ce13490c508520d8c50d4271821205a2135ca3104d63a04134892704ee09cc5998429159509ae1348a3104d6249c13b827316664d6c565426b946209a48628b331316007c13a80a7159627c47c9816b02124a241c1426984d2034471580d104d60bb42bb8271218a24a44f98b371f7e2a5c1a58a8d11722aaa2bbc27101a238ac4cd426984d643144878a1b04d22942138c57704d603441768673218a09c437488bf0dff234c35c816d2476248a374c57704e2034413582ed0ce61bfc3748269136e1ae40b6923b14c11bfe33989af129e1bbe35c816d0ddd15de06886730aee3f62374c26b218a256413488be84e309ac8628927146209a4532426b81a21ba4135892514c628bc1388b351fb23efc599830306962a22138ce2b01a109ae52886e901a209c413588e3107a0d2c1ab88ff12523f641818927001a23e2374c6e9273d1bbe91d8a2c8dd303448e593490aef443c2bb46b982ce020c2c4862f0e0e0af22c4c16702121ebc4c844a5a22a0fde1b386d3211e17ca145c013051644aa120c58f1e81053e1fb8cad048216dc29a8af1218a244c5728b05082a420425280d3194613d437c86ff07d227743ca8769215e403c52a814f156d0fde1fb8ca88483105481b89dd07ee32a42798aff029612949ea842512262c040698e2b0df61bfc55b87110ed21ba4120813d1305129657f8ae515e23e6c1e48ca487ef2b948408ca307e632b21c1c211191503fe68080ff05790a1e0fd828686c74d144874287870609dc6b0420983f6007c43040cd81ee220a027c0cd1a6e013c8128d2a819b0a1c69882091a6a0334641802f0afa3e1469c8551009e34ac8d187210e4a1b843ef8f41223a149c15e86751e7634bc5338f8d134234b2143c0cd19063d6c2be80cd1f0a34e464182091a6a0fc42ee87230dc62dfc28e8bac841334e4104857d019a3e14641804f1a56456c15e864f0fb21622066c04f1a5634e489a90d90aba0af40668d2d0c9e0a1c23c8d3306c62bb2143c2bd1a7234d434d8675163108262ef8cf2819b013c695829f05dd013e1048d371a72013c6988cf30426495a027ccf3041234dc02784a5190634e42ef82130ec22fb469687250af603343ef86cb1a5d082602784a51d82320a0fec3ef0bba36fa027ccdf1a7233cc0278d370bbe159c0fe8d2d17d220d439087231a5e1cd479486e315a22dc467491651a61)) (q (ReplayFast.packedGroup 6 0x3e5405b46ffa2ae4aaa2f4c5e90ddf0af4151802a8bd30a942f443679e4e01ea190c2c7064106ae1b381aa812b0d9c04a42e786ce0b9a300c3670c0114ae1b3852a8dd30d9c440447586ce11d2131c36704c50ed61b383b48d8b0d9c40c451386ce144a358c36721b9128e1b384a28cd30d9c7db42dd86ce0b720a1c3670285018e1b380628cbb0d9c927457386ce15ca194c36706510c7e1b3831e8caf0d9c42740b786ce02da324c36724f518fe1b38adc812f0d9c04b44c786ce131a1b4c36706d118f61b38bf289830d9c260463786ce3622316c3671b19188e1b38e088c1f0d9c43b42fb86ce0bea2fdc3672451176e1b3896a8b7b0d9c95745a586ce49922d1c36720b515de1b3901a8ac70d9c3dd44db86ce168a26ac367229113461b390b289870d9c70344a586ce407224fc3671cfd116e1b3924488970d9c31643f786ce3fca1e8c36721d10e4e1b3849e870b0d9c784436186ce116a1a0c36710890c9e1b391d886370d9c9b2431986ce2f6218bc3671a850c461b391d086030d9c97842eb86ce183a172c36726a10b861b3936e858b0d9c87842c386ce47ca160c3671e2d03f61b380fc857f0d9c7d5428d86ce17ea144c3671e5d09ae1b386c483730d9c0dc4269936610e4979425b80d225d212ac2ad057908f667b8d0118fa1db4144409386ce024c124415d98c2160a099ceff1425022e1b3808a817b08f409985cf06ce09a411e8133017a079449b81b311e6172c876858d0b1e257c2a086d9215502f6134823d0b9602f4172815d1e4e22d211ec577017a029c9da419d8a963e2a0a2c351025308ec126411b86a20caa05ec1450252067405e90c50aee046c2258269047a09541b0825b037605241358a73151a2a2c56d8a850cb60e4c282863d0ed61d8c0d187c70eae43f2135c1450aee02f4862811b033a04a411e825504b606ec225813304d24cec0f28b1f0b7a09ac3ab87590ec60a34565837505be1f44095428d86c209cc5668ac3158a196c283863d0f9109ce180931284d702f4134813303ca484411982550aee431408d819d0252051411e825b21160fda12dc44b026609a44f789cf13e627044f889eb03864cec18093130a0a18f44f48fa50ec5095611e8145017a04cc134825503ca484411d8aa9096a2a9212ac23d028a04a454584b5150908f60a28129023602f42bb813304d209ac11e8255047648440f289c115161ae40b685cd150d095612a813304d2271c5498aa914de492c0f28b110ece0a043a481090ac508f61358577028a0954094819d017a431408d844b026609a411e89cf03860dd44e0876303ca2c443ab8847242108f61358577028a0954094819d017a096c11e426b82360fda11ec145025215dc11e8a7284b70524099826924961dac3b187170eae24f484582330dce40e490886bf0d6e174c0f28a8322f22a1c26192b484ab04cc13482df1cb2404a0a2c129017a43142bb811b089604cc1348943132e25dc4b3899b06be4cec0f2898f2422262c28385bf046608ec4b7865b21161d5c3ac87630f92492c31e82df1cb2264a094c19d017a43142bb811b089609a40a2894312ee266c13982e125ae0b043b3876b12de1d243a78717047641a490886bf03b604a44c98255131618fc3f282c5132a048c4d942558b12264431184db057209ac4ca41458aee2acc0ce814483bb43142ea85a504b62ddc114419d817a15dc0998269066a0cc42ba414585d6070c05e90c50aee046c225826906ea1d8c3ab81451292484458f8233047616f40ce863f15de07744e3886b13d107768458a98833b27c459b908b155105161758269017a02e409290c50aee046c22581c306ea1d9c3a78637026643b40ed81e71e0604a44f88b2b06da1ae208dc11b0aee09a409980bd07f619cc0a282bb0aea4314134894313de273c4e381c31152049498f82830ece1d8c3a78757057e0b0c0ed86a5062e484208dc57704d204cc05e83fb0aea43140ce81e524222c7c84b8a8f04661afc0ee894313de273c4e381c3263e1d8c3ab905f13da49bc13384f3023649d20cec269026602f41fd8a6f0622270205ec577017a09540ce81dd8ce605120cec0bd070a0b942bb80bd04aa04cc13481e51f9e0774084819d04762d04146419d86ba2f147b3804e817b04cc13490ed0b96176c0ce831b267607941e8893711e63d5c0d781b3017a0c641b384d90c92257c79e84d10db20c9a18dc367033a136413485cb026643b436c83190636129490986951b1a4d4483590148637176c98e43198b1e173a172c577061106762bb85db0aea1814099826905ca06741e8834106322acc4ec93130ec61d5c134813303ca3d5c1198937035e2d2425b831b1556187c414431b8292417c18d908b1662195c26a8b26868309a409981e51eae08cc4a1896f1336187c1a0419d8bb619744a1896712de06744cc465d8aee2acc2bb884305ca197421285db0aea18141af93130ed6243c53b8a9913b22b8c09281490a0e02c40d142e58bb615dc55489f11316052433482e5151519a62bb8acb026609a41e89073166d0c662bb813304d243b416f901321c24104945823f0631197613485cb1801176e099826904763d5c0f481e50b96419c0d790ed0db240642c78669178a21ca1fbc14513e50a3613481450ce60fdc2bb83850266176c184823b03ca420c146935d2046) (ReplayFast.packedGroup 6 0x11e421181430f86026c3c587bb17422e9c5cc825714ce2e6a211c143040e4094211809a8843141409d858107950e8e0a18207204a026c211814301362f743d687a5273a1ec20a1c7c3040e409404d83a30566050c60b43a38746081c04d9187089e12f21d1c20707461b848a087c3040e21d4812809b0a0a2de46328c63228630dc5339387230e312462f844f04ad0e8e10387c310ea409439083a316f23d6c63143a3a282081e04d8593040e1dcc3ac8207840e1d3404d845d006211dc21087bf09a231441f383a289a3026c7da818505663062210c59308ba081c018874d08ee026c2688c6c8747026c2a983a30eee1f043b8877d0a061efc2758c510cf2108460c824b178111de2c9845d040e00c404d847701362e843df8ba688bb026c6168593184e095c610874d08ba3ed40c2935288bb4e6404d42078e9a00542c9809b040e30b46138b6b0cea117412b8c21072a174c9cc425787d6095a2e9c50302ce05d40be84ef057e1ef43be87a50e1e4e7406c8c2488bb081c2c987e4840f026c23582068737014c028845c840f1d342c9809b073631b45be8207174200dc268c7c918963ed40c282b31829081e2c98c6d0f86026c01a87c9189602448be8c390ba631ac7608bb10f221b843b882068737026c1cd8b85006e134463990bf055a302a1cdc39b01351d362c9874d0fa21f643e1474d8e9a164c3e187dd172e039406e803f014e0a323f2c77301351f763ee87e48f7f154c3df47dd813611ac018809b240a1f74268877702821f0440c8c030e6a31aa40cc3f326f11f9604d8bdf240a1dec394821117d91f660718b5f0fb202f23dfc3f30f7e4de23a6c1070b261f0c2838b3d092e1d323eccb7d07e62e123e8c7c301c62daa3a6c42715e11c3e048808f0e99164e2c987bb172e1c3c3e1479d96b22e9c5cd83cb07d2000a2c9c7d10f861f6438787e501361d6c2c98b7308ee2e6a3adc031006a2d622c9d0c5013611ac28284d10f3a47dc3bb87b30972194440c84770eb62e7c5ca916100c6164a3ecc7d10fca1f645b9900310332d6404d846b006a13445c087c30a0a081c3ce87710eee2de437087b3098a458425c8f9b0a4e19441ff8b6716de1e449a78b5a8fb31f0c04d8031240a11dc3b8879d0dc20f2c3ec881917362f5c5cf4819a0062eaa3f2c09b08d61f9401884770f921e748c447e5970a0fa405e8b5e8fbb11ac282918b24091f6661990031731175e283850509761eb43d986e10eee175a3e8c2e70f8511de23b8505188248123e4c5690f1249723e1c09b056e2e7415282b317e23d8c609439b87e64de43e0877707351eee15b809a8f23141c2828ad88f1714143278c0d22c51d8685f8c0a8ebb086c5e4475b8a0a2e949d087dc8eb311ac04d474d9776108461045d7a37a0eca268c50509a1174e8fb853d9eb2458a268ccdb23ed026e63d809b17c50f2e28385052711026e62e83cb18621344390877d0ad2314c04d8551042214f462283ff017a3e6c1f98c6f098a208c633456987d24772268c09b005e15445f18435842207621e5c09b005e15448128c770432310c62e902518ee141c28185050dc21df43d28c3b188a299c62990810b3a47741e9844f07d6002c637843108f2319a04dc09b1711080e2b285070a0a080c02681d91fa20ee204dcc5d079630c443a809b0562306c2688c530ad231bc1f584348ad30b9c62e44d198ba038c26883948797317407183cb18a6024421a83f318de3d945e18c1b05620af221ac0bd17c50f2e01c8c5d01c6141c28185050b3a0fa41e587910f161ca43bf8bed03f64ce421a8c45008a01541dc8569176d14f601b85070a0a084402581d91fa20eca26ac5df0ec1134662e902518ee299c622818517c60af42ef8213274d117e180845f062e4a4426a445f89ea13248b5831887fb3ac402743fb80b63bda15aca1725b20ff214fc1c5267d09d62ad823083df06f415a412b964217da03bca5500ee07bc053812b13061b444ee845f09b240ca095d0c5160101de03b801f014e0a7c0f790c51f5e4f5420a812b134627e45a68907164504ae1b7889704ea0fec4d389910b6204aa1fdc36f112e27741fd84d1167613a458d44d184ea16fc2db903e87f71b4422f429f80ee07bc8628a07146a254436880a7136228ac14f8a3909d2117a14fc01f1f5e029c04583fb1362431451a86d112a2175c14f82f525f20d4c0a48a0e87f70d0c4d8412b928a26e44ce407794aa07bc03b836f02550cc619a8331138904ae19a8331014e271203bca55017207bc4328077038e134481b812a80ef21940f78a55010601dc1fd812b8c5e0dbc03b83090172073c17e812b03ce17a40eec5a520e104ae05c8b1f03ba097a03bc1cf0172431409581e5163e488435f85d300ee42b4453806280ef01d403b8fcc87f70dbc05c8ae5039e0fec31f830901060bf404f853d1e6a0934822908105e24ab42f4453d847e14f400983a7049642747c188cc83df07bc52a44d1807e11d20f7cab710ca13440f7907b04960dfa0f7c1cd0172027c05280a72396361418581ef1e4641c416285010f25134655b8fd9156e02e40e68865003e01d49d58b1f244235ac35f84d116151cd686287348e974a9c15e473596ee018c2cb4709867a42ea2fdc0b926da206c58f8d6b047617ec72b462d8da618b2383c551208e07620f5c1ed03d6))) (q (q (ReplayFast.packedGroup 6 0x2f943b887a50efa026c0a18559007e000c28385030a0a005402f8c55186a10c421780f10ade002c07485210bfa2fc49168f6107a615048ce934b188d017e04d81430ab2000c5f287710f4a065461b856f00be16442128fea832b140c2828431085e03a42fe809b1ece40dc8114143808a00fc04d85070a0614146318453229e2f9491687710efa1e94218842f01e2002c074852117ea3d847b383d3233a39d49a68c4e820b01140ca8105028506560ca8b7701c6316a0cad0c50006026c5c08b6f030315643124179a4ce47ac9e74143806e000c0a18b8116ea2dbc2b7805f13a62dcc3e48b8480bf006402f41438006443402b81431869017e00a906d00be006c01f817502fa183a0a1cf4b045e0e6c886410588a6119462a8b7918c6317c5bb8f4b1785022e01b80cd18aa0364227846518be061c04540d98a0a462c5f240cd8a0a114c25d85030a0a1eb43d987a50eee10bc28d83a0808b011401f81b11e9231542298079a3ea2f4a036d1f51799011604d85030a0a01145bc845317ca1dc43d2843101e203a40368b62808b0014022406da1f6467423b840c808b152401883a126ea1dea002c09b08a60412001c505000a01b403c800307461b843b8804516f2318c1c482190b150116036800307461b843b880790136011462d8b7502860e245ce846501f2220c62b40458286011406c80cd00da000c03c8ba50a9206520a1c00300f201b4236842102862e02066c00300f21d6c03683a30dc21dc4066854909d60e82066c00300da033206cc00300f21d6c03683a30dc21dc404d844f08f60e842a480cd974a2e0425e8c6a808b033404d400380da001404d85070a0a00e406c800318c6316c5d280e3090603e400a8179076601142d0802882f301b400180d9174a001463180790dc21dc45f2886908ca31aa001c0d9000a026c0018c5522722e72001c07922c61b843b880d9000a026c0018b9f17ca0416232914f18bd000e03c91630dc21dc412b807922c61b843b880d917ca1194174818100063d7c63640d980f211b40a1806d0aae2f942eb8771027a1b84603879127562eca03cc06d077200146128c231856458c3c0878d0e1e01e44348b9701b22dac7b282b1181d03661dc806d1856458c0028c2500f221a45cb87870dee012c3ae90fe80f30ee404d8005184a309c03c8b6b097a2e5c066c03f226d01e61dc8c2300da30ac8b187810f1a1c3c0028c2501c600541178079172e0e6c06c407987720014612806d1856458c3c187b30f021e343878079175e152c019820280f3308c07180390a0a068402a8b9708d212ec09e8079043e2ff2036c06d077230b4066850502f22e147608bb50f221e0c3d98105174e11b425d813d0ec105e61dc806d185a03340828ba708da1082082d14b01350336036800518c901b62be83b9000a01b40828c2518aa03341f982e718bd04160368b770772026c30581051846000c623839515a62ddc1ca9037033e026a082c06d16ee05e45e58b7701360c9c9288104864f2ddc7a68b77002a00e404d8559075e227c81b8bd483032e6c04a8ba082f301b47608b77000a026c227847b02f2153c0c083f308462ec401a8fc10f2106062be80cc82f3026c23d844f002a00e41dc8503175e309c3c887830f021f043c6870f045e059c7e584ed09de0fac33d8c21181e100c2bb818102f203f47f88f23098501b62be83b9000a026c193806d089e0ec46128b6b090610845cb43b1864e153c1d883f301990ec6227800501360ec43ad83a10ee21b841e58b7908f62df2211c3b101362e7c23d8ba08763026c244848318bd0c9e1dc80050136308c62a8b750a9e000c30583cb188e1b843b887f123f20fcc5ce8be718ad01b62be80050136033403683e907e6153c19383cb0dc21dc41d88c5f23f206ac5cf43b1800a0c9c1e586e10ee2026c8fc819522962e82193cb7916fa02545b94195812a21a43ce406d813615641dc8005184a2dac02583cb0f0e1e0437b878d0e1e065403681a1172e43fc0fd9008834303e434e906c80db026c2ac80c9218a40140fd806c832b0ee45b583b9175e0f2c3c387290aa203be0178826819b01cc3578507032a06843518ae3017a10942138aeb121e1c0c2f540038a0e14142a783e90ad2000c3be83b30ee248fa002c005013603bc227845108ae0c9c1d880f1019a1e3c0d58c2681df001407787a70efe1e441d883b918462e5c5d7842116d600e407191c08773447404d43b18f4e1dfc002809b0f1e458c2118c2a81df001428385030a0a03bc0788431085e0024074851f0bfa0ee43c387830dda1ecc04d850509720ec42668b97172215748128ba5226a194c5ac8b95081a302415d851792e62e2a266c09b09162fac398847723390ec687d8327813646e45cb40058a0e140c2828453076210c42178005064d0ec628385050f4e1b943bf877707620ecc28b91bc819b026c5f880cd18ad0c9e004851b1f820eca0c8c50b0a120ffc2668191064d13ae236846517410fde9d1902f010509a648a86b504d10c9e19383f688ef026c28185050912120c23b42698d6609a2268c5590bde0b0c2ca44bd88d2108223bd1131e862c1a22ec78f183d108e3c883cb175e3b045b543a3a2c60f2c5c040f18c0603c441f4257889e2f92103c5490741050e29e92028137081c0209391040e01041d382070746) (ReplayFast.packedGroup 6 0x2f142c78f41089625f432b412b8b1e3d0429a90c50db2048c7bc916b1fd6058c2788f9b09f2113c0cf812b0b1a07ec00a843b0a82053c4a984a71ff204fa0a7c24b04863efc4e59394827f441486280151ef6129c14c847b110d048e86286d90b1e3d040cf85f70a6a058c28584150256163400a8b0b02f645ac5e28feb15623c1488282550a8208d425492b5024606cc35d9015048a08fc1268953255a3e6c44482951306244c52a814f13ba19bc09f800302922a6a11fd0c5178a3c141258243171e01ca11ad0c5002a15045e28095062e199c264826b251e4da4251823f25dd05ee00a817b03161c6c96080a901420d0431184c11a0e1454479845e82c71b64095858f03f643149c2902f084a3d048b58bcb1fd6058c6fc90111c41058e3d5816307e6382c5bd8fb52725058e6518df11bde15447da804b1f521bc2095c58f1e8204ac1108b21218a00540b1903701520bb405082350036005c068423580520c247918b57085a0654160895e832b29ac585416382c63efc09582211642163c2c690c5002a034451f88f30a820c244af86450c2a16e20b1c12b0442092c7ab80d102c604ac0ca858f1e82092c590858d0db60c0c3f3834b06f621ec2258235164206542c78f4108960c6c0fd8b7b0cd508d68628015089e20541da850105d6199c947419582c643149d6412b832a1b64095419582c6163c7a082e7044e14d40ca4163a04a095c11a82211642163c0b182e504c623c2172c58d218a00549098a21148a0b0647980d084af08d412b8263a18a32444be4257892e2c2c86286d90a6a40bc3c9916b06123fac88242558a6e184a11ad0c50db214d49c2902f032a2f2c0f8419f8d6e17b42e4819e84073ce41264201805e440a0d8ccd30cea33420d1c0510aed06861558254833f04ac2fb92e5114906560cf936d032a163c9a7822303f6068401781a30aa2076439386f503622d741008ac705560fcc6a54201855634f20d8c02f0aa2076439386f5036234649ee8e60836300bc2a881d90e4e1de456391f907e6348a0d1c1a31f322dec73641a383460aac6a341a396f60aac2328d668343068466082ab191906860d08cbd196a320423493c88343068456382ab191106861558c84833f4db4862819f220a17bc59081951616116c7bc84f9178a14ac880419f8b1e4d3c7ec90c501da02f49b685ef16420654111858d03f607e48f5819f12c6068469391db1cd906860d08d19196a398409d8551264906861f48b7b08da34720cfd0c501da4db42c7934f044616347c68f9b1e72158c29b84c504c620049504195832a431483680211ece06560c38c90830300fc88281f923d64edc01441638c5a18ba0b0cf1120a9050e7a9819a82630b2c169822681f303e41a9915081f304c407c8629161503e607c860d0c620d4c8ce848e82633d0c1a98f3c820b12d457340f98c1a0d4c14b801313ed03c678d81f481cb371c1518d028007000c0b040d980061f1a065c0030195033600181a28137000c375408b8d1e1a241354079806e00cc67a4073930a058c677406f80de385c64a8e2080df01bc6f983f11be901be1f792c480db13fc868405f99ea33e41f48d02806b1b9c3e5402d9e7a221a005d03b0461001e0689394800b156417285408007000c01a802d00162e042b7809b0ab20014003846d0b2a01160fd8b7a806b00b4002800708da00d409d91f516bd00d6002800708da00d4282918b040d00b60168005000e11b4022807918b501164768002805b1f6c001c00300162dbc002800708da036409e8bff217e01b461e400b800a001c236813b01b1001e001809b000e447460f40078772308c00388ed16d5001e1dc80071856001409d856f013615640168c23030216542ec85ef0bda30b40fd884905ca15042cd91550ce614aa003c2191eb60ee4002813b005a308c28385030e421c9c3be86f5104201bc5d780070fda30841e9859d1859001604d8005001644745cb400b800a0d6404d800b0f1e05ac611400b8016026c0c28187259a0da41fb400b8006117404d40058006026c002860b001600fc241844900be01141808073094230440c2901e808b00fc04d84830c161124022801501f208d401440738136120c3058449007e000c2838091011e435418084a110d22fbc61c8bbd18660f9c189405f8396407a022c0f9007e407c2d9817502fa028c88881310371002e0028003173a2e6400580dd01ca038c28385030a0a4f545798af51122029404f843905822bc426484ea8017002c5ac804500062e645ce80050a0e140c02f8af508722bc4275850b0a120e4a02fc00317322e741ff8b9b174e1e143c48568808b000c5cc8b9d0a0e141457983ff17362b9c1f48ba68017000c9d48b98800b000c0028b9900164ea40028b9f00062e6404d8045174a15642b7859503f6208a022c00516b21d6c5cf8453019a01140a08b94808b026c281850507121dc479487a5086203c40748b91081a0aec1638516801700145cf845300062e6404d90c5171a06048fa8ba4800b000c04d861b0d5a1a8c28280450aae022c0828141028615640028be50ee21ddc3be87a50f6612e432a87ff00be1f8406490c5032a002c3128c368017000c03986af0a0e140c3518505086210bc00580090a4208041e98bcd17a217ac1ff8af6832b431404d85590006189461a405f800a)) (q (ReplayFast.packedGroup 6 0x121c7088e130bfe46c43f786e3185237fc1368ca700ae1ff47b180a305dd09b601d8e15048a386432780711c2e06d403584871c26120470885ff23624dd43f9406b80d606d2122c78f036b00ec0cd807116f637ca0cdc1fb003e4032038c0711be61194229819a80e301c470c846708aa066e70988691c2101c622792fa8077066c708803b08a611441368df2807700ec70981b51ba60ab414d82a91c3237046f18559091201c20dac03b1c2606d42ac8489105e05c20dad0bf064e37cc653835b170e20ac6bd8221058e091461781b520090c9e01d826da2ce384a01dc03b217e0e0c01d916f1be6155c0cd8e11194e2f943bd872904da378c1508dc1233203bc6bd426d8ee21e942ac83631b82470c1938dfe807745bc6f9803b24562dea01dcdd3070615640cd8e1100760a6c1548dc11bc603dc3068731187e09b415d8f431072135c6bd8a3b14d237fa1c1c35b1c32066c8b782b31bc6136424680f72369066e434914b1c320e0c7098e170cea119c6f9806f17ca1dd43ef82b3054a066c6f18dc11136369a1c1c4812615041e083838319cd0e26331875e85a30b4467d4207840e193c7ef4383820e3f6c1518dc106c703e400e42d18556374a105c20b21be081a14ac083023a0966086938e8307246c58a8279157d05e61528dc681bf073c06f828c820718d406d85a4820321d40bc40c582fe004c795801b26ae07ec062811d056e2dec73740c58ae205c40bf810300364d5c066857103f2047402e855b243e2d14080844f00363f6414a86230316060c06282588207006c9ab857103f2040c2ac80b906c60b4473343638c164052168c44f00262822081c44f023a004c504921f020617a214ac38308de37720d6c0c720ad05fe2ac81358ae205c2079c55b02e101760bf822300ba16ec0d981a7035a15c407982d10b4a3dd414a82910c9204d4308823b0dce4ad20b5cdcd10463752079c5bb02d617a40798362870722cc4bc8279228d05ae0bf85710ab205aa1b1c5e91ec238ca1acc559201105fe02e90570b76031c2cb417782ee05fc0dc426989e209a21a0c52f0a4e05c2161c2c302e10cce2ad83278ade05c218fc64f218a2c5218ccab50832240a189ce1507f602f2188c4cf23ca1ed217dc31f05f509660dc82590631027604e857909c2137c577409d95d2027458942eb85620acc15e42e3a26a14948af42db855a19c20fbc89d097105c62ca816b819a16420a7c041023d0486826822682270b6c8f440c78db203342e580c7022600ec0b84113818e053c8628113018a14540f841139ed2031c090816b007e05f40898474832b02f464f414fa18a40ac12681a903661ba2063c195019a431481280c705a607c42b882e3035e06a4062851503ee0fb48eb8f4f0d760ccc585927f029d0b8e0668f69032a409406385cb20ce0b8c8eb87050bd10b8e06682eb266a0b8c2f442eba22e2c2a169c0cd26e1031e06693710ab203340634195819a172c0ca82d310e6006c9ab81f085a703342e590c510810656066937103e203342e5900906c60b44169855904d6065411d90d70499065699a819506210576109854b02b90b9e05780d7205a42ba0bcc2e7232e05e2173c2b70239063e01e912082f305e4661915701c621f20bcd0251d1a0864032811d027608c44a6411d831e0b9c68c811d22b60af208ec2e71a3240940c7811d1a3e0b9c68c8d250f6e05e2061c23101850b9e69382e719020c4c175886d19e10b9e08e8d1f05ce063e691818f1a32349c1f98312831f348c0c78d1d1a4e0fac189418f831e44647c1418fa04a3494691911d057a349c33a864f04ce2c6208ec18f1a324094692818f1a3210542be811d19e1063e6788d2707de02f20bcc61b1a4e05e464090d905ce12420bccd21057a063c68d937714ce34742ce9081089e34842ff838f008215143d2871f0ace3374894904d093210cc0748178831f063c3e7905919e1047605e8d271a3e34941f88d2322b6047415e4313817a33c208ec57d0c9e047468f42eb85d6113c1898d1907d20fcc1f78d1d1a46347c04a8e66863703342684313a3720af2175c44f0c3642042278d190e162d141f483ef1a3a025468f42e983424e92172c21307050436086810f12810b0608488bc838f3bcc33b8ef48147071c85c92cd01450a6606685f484c703148334257a7aa4b6a12acdf90f5637c2122c0f71f0d090e2bf801f19550906066822a847f034444341a3a0461564369853e812f06b497680970499067e86292d3039e109c35b90c5033e029c0d1936d047e4afc2fd8510847f2ddc11ac063044d068e04f80a501ba067c0e784270d7e2ddc86282350d52165c29192fd1f7a089c12781e703460a248384235833e1cd20d1c1cf034601dc2de91008347113c2d18814833f4314980417ba2d6014c0d1416394520d14509414f849a0d7438d902e827f322c8fa8c848247014420940cd824602f409190cd019a3e9c09f40cd829e0b7c09186d91ef2105406685a90f25033629a86d9218a1814487897f15da2b8c4ec8ab3096a1b3c21f80b106be2b9c525876b122a04e4574814b0199053e091844f03f61f141208a8f193904fe09185350db23de42c790c5002a4d1c28685f709e2401c21d812b817a2acc577890f15ce27645748ae301621272091c58f02c63d040cf812309f204ac86286d91ef2) (ReplayFast.packedGroup 6 0x4df2055d13d0756126425f8e5b22bd023607080e300ea036c5bb80c9012207ec01c90e50052040c3af80fd1b720234458811d0c56491c3928743011e178c735846116f5023e13f827d049e04da046d11d0bd101365e5801f007201d4071808d0ba2217c02683a71e8214b41b6404d81c6007c5bb804d03f6023c6fb8e1501563832047c0e316ee02f40478312811b038c5bb804d003e0f3c0468313011e02f442b8ae2811f016c77583e31da5023607183cf16ee00e41d383130f3e40c47d388ab08f21adc0cb80bd01a2016c58f821f1d1501f61938b7a809b2f2c026807d011a023a055c3e3158d023e071801f03f637e44528ac6811b007c026807d011a023c070807501b602f42f183e3113241c414485a51c7d023e07181fb020e023c9a08e65089e0464193408f81c6087c03880d124220cc41258eac811b01f40718ee700fa007c026808d043e39e2046c01f00ea036c2be81fb045201c470785e301a2093c6b58ebf1b2621e476d407d81c6036c862804d003e01f404685dd15d62d4c1f79049043e01c406892110662092c749408d80ea39cc75d8107043e01c426a80bd01a235ac4fa407d81c2038c00f807501b64314026808d020e02f42ef83e9113226244f190710512042469f404d803e013403e8bcb218a036c03a80e301c244747a0852d011a41c414485a523a902361f2905080fb01f42be801f05de0b8c7a085252412447403280e101560234038830880fb013404790c501c60f3c88e807d1dc2380c77185e30c9e2c5203ec56500720e9c88e80e30a9615f400f81fb00ca02ac10f807100fa00ec77d8d9b01a2193c127858680fb0fe4455807c815743149248ddb1d1e3c6458a408fa2d648e2026c01f03f60cec05580ad045e023c76d8e791b6a087c0a78e0f1b264acc02682511aa600cc0ce40ad81c644747738e0f1dde178c18f40ab80720b8c1d38f410a4a14b490480ab1c1e206c17780e3015a3f1219dc33b05de3d042968039074e0b8c02b80e310be0db2055c057007246dc0478b250156217c21e433b803e00e419d81d5011e02ac125875f007a4474686433b803e07ec01c8bcb01b6038c070809f074e3d04227852d0ebe040c31a80fd067639cc7388d7302390cee10f807104be03443cb432788da0472105c549041506b60d681f086230b6c19d42e1819a08c2168c8030462089c2b881f8859f033421542cd8d76435c31e82d8858b0334040426d85b638c20ffc34b06ae26fa0e6d26d01a103d606685ce81bf01c41bf40b98d6e42f203fca25129a28a44d68a0d246a06ec03f40b59c36286a04cc415218a3b6405d91fc80e3414c038407f8d9216c43404071816a0c0c03f809904da07fc05391cb1f7e443c0388335137e06ec08480b90c3e05b415e862f263a16c42748d67004a13c454e40b994fe2a8496e8714816b01fc13680990d9207fc05391cb1f7e1b748878335016a2bb455089e50b6213a40dd937e816b0c2c00f80b5246a26b45068a1b037613a401240b585be15fc43080b5059e27649a186b922f2041204ccfbf00fe09b48e581cd06fa02e4181801f163228a49ea857f10c22bbc16682cf0132426a05cc0a72396279c8e582c5150101c61be81cd007e45c407a80df017201c2162c34b23962a8c0ff91cb05062c6492987530f261c5c26c870884db09b48e590c5162d09b6053826d066a3efa136d10f04da07fa012c65b0e320092136c2c504da431457542c5a18a278a136d0c509d22a7c08481bb218a196c012871710223f8c58a40b58b621b2430f826d241e179435280b484db187c35586a70ff24c1205ac7e30cf9026602d80b509b602640dc41ffa39643144c4898d12fe1b242d88fbf07ea443c19a8941075225b432d8539100e203c3ab87e101462594181801f129a4f5478e8fdd1301028e0a4910880ff431429187352046127c7dc40718dba3efc0e6830300c608ac1708aa707a101561518c7c807b465c02a880d007a436402a848700e2007c03a80a3090201fc25481b3034e0a3203fd0d900aa121c00f8075014600f4966838901b603843af88fb1fd9015603f805501c624c202ac055275643148ab841520623efc35b8311163e034203fd0d900fe2b4c3d4407fa1b201c47e587a880ab4364136848b22ae397c03f80550dfe07fc513407f84da00f403f910d259a24343af426d807a1cdc2ae82a680e344d429382c504da21d40718ab117963d3403883cd07bd0b1689a85d504da101400f855d015a4a7c2ae855b015a1afc8a084a71bc909b601e911d04da1afc35b86bd0b9217547a0855b058a0b4403f80ad06232d1c9dc8b1485a3006446a85db1dfa144c18842c5a1b244741368f410ab617542e48479003e4ccc0568b47277211345aa426d8f4600f496691350a4e09b402b82e300523c9417780bb1f8a03841628f8284db4b343eb9251082109160d4937283e702f401d41b58ab205c2091c04f05562b82038c057024500ee0388e19020e157401d8cfb054637047ed81a381f24632083c1a30076041c67d41a380760b446f9923303464eac1048b7a834700ec6f99233034640345bd41a3807633ec653813b246637cc0388e190de60a8c6bd8dc105a218340e985590442068c8024071807627f2035c1f3239e0c1a01dc24506b600ec70a82451c32193c70b81b5033601c42a5806b0902)))) (q (q (q (ReplayFast.packedGroup 6 0x218a102cf0d242d038602b82ad05520a6c7638e9506c638ea02bc5f5015a03849d4836d04963a5402b823b1d8600ec4aa820503f63b142a2824f199200bc14587410e461b8c2c2836f03f614744b0915486db02b440d8056840b02b401d8c79144a086c664405780ae3a5410282a91cc9081602b8e95040a0ac469f420580ae2434070801d20d9015e02b8ec506fe00ec1b682df040a087c0e64205849636c4761854503f600ec6c7822b040a1c84923804d030a34fa1b6ce6505560a6c1b68d3e80af02b41bf83c7015a015c0708ab086ff02b401d923104122554512422380763e9c06840ad9f4e02b41bf824f1d7203841c48e65070621f401c925104464d7412582a91d290e0e73281fb007633240178382871307ec75c803b1d8a15441c48cc905161c843918f290dc6429c82c8d8f04423b0a1c4ceb9007642fc9d58ec312aa49a46c7437f803e3324017803b06fe39941078eb907073b142a88b8305150dfe1878eb90076007c6648ec50aa20a2c39186e320b2473c2cb8ec281c30e0c070837f020e00ec1c48063011607321c4c37f199208c41138571036a399476381410ca2262a1c1c07507050e1616f804c870700ec7c8810701a101d605380748703436c7c8864886ff00ec00f8cc9042243145128e8112a90dd610d8a2486db3d8c71d423596ee08d40458226848b106486441d58a1a0914287402983aa00a432380fd1029065e0cb906286d7278c468827913990da608e845708de3a121b3c23b0cdd0c6e00e8f66859f4b2c7b183108587068c1c0918c851b12c4465427d896612dc49a41bf827604720d6c72b272905c64e4917e811715640b8808b1d9206b436a82c2835b0d0404592cd0ab205c42b58ec904fa1b543c990330a1a0b3c187408b8ab2022c0b84177807e0a320b5d18f1f3505660e081be812b11ec04a40ed832a33040ac9025196a0fcc1f48cbd01da32da0acccb919820fc41f78cbd22b632d2076c5590122132c18d8a0280bb15c40b880590442150c0ac405982b20cb42ad85290a4e0d9c0d680cd00b20794149824b062202f43738f8d05e22d4c076819f2071016602e805906ce285202ec15906ae034202cc36700ba056419685290ae2466c0b5900105b201640fc416b82b2156c1b381ad03f621a41ab80d102d5016602c8176835b165c81b8ec1218a45ac0d6436782b20d5c4ae40ed8d221a2c076842b0dce41720acc3670a520884293832d049a1dbc0f2815886cf24341b3903706d20c3c8e5906d12950da67198367865a14a488d884c82df0d4c85a40cf837a0dc43b5871702de033a1b0d28313450d6e05d81cf0d6106fe05791ae8147052417a81bf0686049414187a106ea1a7c3508533014507a60f48948867704343a5415182a2106a197c1d11f1106c60d88ccc864f06bc852412189ae048212ac25510dd0c061938ec100722ddc5588bcb0602014c028817b0396293c12683410edd0c9e5bb86b70a2640bc5e54255875a095218fc0cd272d0b0e126834105864d3c33289490edd0c0658f8366855f3a3c513425384be204c130417782ee207211cc4e91391084e26e867e805717a4156802a840735041578ea507c63a6a0c3c181206e061c2718a28830f287c51484dd032d06064d684e5143e26b426f819682fb201411c825281173b242b6856b011505d610987e8822b018c722830e817f25f400ec03f02fa05d40c38185259a2f3c18f80a7003a087c1c282210a221adc05f8ad503ca07b41b58301081604542038181161502fe18481851f7d00760c28fbf063e2f3c00e902510ea08aa00ec187192205f428880a1014e0c7c0c292cd007e093400e8949101a08ac1a0852304923c3c86a80f71af229d41b480bf23d100760c3817d0a221acc0c2820311b2061c0be85110d6a40dc05080a7063e0614966803f06120cbc7a28369101a008c1158fa1003a123218fc18701b5064e0c983088627293c31f42e3830a09320ebd2cd03ad028e19e80a28547003c4e1429d80e21d1a0bdcefd02f50a2e0178434840300dc100428980420a2a139c1c304e5009e013843c82cf059c20f427f85b64cb213ec5590cd1094601885ac82df06f40b7422f84223e5a015c2bd00560a742f441fd837613a4084802483bb4e3481e41d7a666189c981419d9f7e01fe1aa8357069601fc50d419788fa09a45114119903a00fc2da41078dba01c490d410393b2020c08140ab817a00ec8128106811b02ac05e91350aba0232083c0ab02023f6454740ab817a02ac94b823110b228c2055c0bd0462216405541038b12047206dc793061d02ae7e9894e811b4c9c5764075803e013404682df16ee4394070807501b60772046c09f003e013416f8b7721ca00e40468f2305b21ad405540ad81a200ea055c0e32061023602682df2692258a026c01f00720134048839501b601d407180e1011a087c5a880ad02060d84055410380e203f4838853b0a5a458439b80d100de223a056c0e103ae040a055c04d072a024400f808d043e2d440718b77218a07ec056810700761db43f5811919ca36ac6d08da90066491c2ee8b930e42251c0558da48233046466c82a31ae104663b685670232491c15187211b86371c2d781fd005644746de41199a0607f467a8f41223a03fa083c04d01220e5400f808d043e2d4403880d081571e9405540ad8496) (ReplayFast.packedGroup 6 0x1dac3b187650f321d5c3e680fd017e06640a488d1206e247430f865b2532036433e863b0c7215442f0838d209d03f61408b11121102fe18a8f7d21ee08cc48b891d04c202fc980826681d340dc04480f501a221c416f80e386d6028c02d40e192921b9c0ed823321de29b2051c0a301be025c09292a914e1037e5488279153d028e47b8903014623f206ec0dd044a02fa06ec0dd060208a206ec08901ea40dc1b580d103ca258c08e80c98212016a05fd03722d602ee0448ab1039902ae86c8230811f2a6c0068a788113022406686328113443c4ad80891f7e0d5405580bb154223f4715808f096e05b454d923b153902ee7df8355015606ec7ec82df1c5601dc04b812514fe29f454086cd1e5a05b453c923b14f502ae0ff8fbe81134ca487190290111025e084833d0195023e54088b9154502264c58e2b211101de47b891b11fa003448e405b92ea262413c88bc80af0c04113404988c6013a000c097000e09ac04b8065000e03240558049049600ec00080dd00ae155c500805b00ee02249b680bb1f020342044c235045501de055809700ca001c00080dd00ae03242ab8a011dc20fcc4fa808902d613144118edc80b7001c40d90390dce3b8497289f48003001c000829d012e019401d8faf01a100068628a25012e001c01d80a70002015c9408bed0e4e1de44a689ad00b6113c08580831ab100061cc80011ab204ec4a64049a18a01dc0248a250b2e001c5a3404980ee02ac04f80a5012e019400380c901ba00ec02b855717da280439087251d3e1e943a1808f009208d42b78121049a080c9e784990b560f7c07481b5097e110c75793af1d4d023e5a3808e80ef01dc05f80df014e0cc406840dda23a409436240bf800e025c053807700ca436c06f80d124163f949684097800e025c02b8001223a01d4070409780ea025a055c00703e5025e04b8007015648ac045900c8157001c5f687250e86025c86280c9007602ac0478cd50ab2280a055c08b19aa023a04bc00719a6025c15b8c871ec632c204bccd305663312044c0070192280476f4077800e00ea035c35d1396013a030c2c92579016e01883a08093022c03140439c520adc681403d82ea426a014d0750e5e02ca00bc01b025a12a2003c107000e0c3c0038107218a165c01e80170e0a376200bc1070052005c068403d814a027c0148017000e041c01e80d10e0a376a01ec007218a4a2400b8107084e03441ee85270e6e14ec1ed87051b9a0fcc6eb819109e2131498d4029a18a001c2cb81cf082a00a4840911d015648644048a251c020aba014c007020e1c140718107000e00a48628597007a39e465b8e770436022201ec42701c6041c0038029017a43142cb8415007a4924745821b143a0f240cb403d80b60fa42ef8375196900a686285970e0a37646e68ddb046e374200bc42708024e02003c0e3002e018c045822b084e4db4052801701c6018c0e9911d0116027c05381fb01ba073c08381770612497c9368f2320e203f40ad8f4301a2271411e810d000e4f2c1ae401781c608c401e819f01c64cac06e81cf020e010c024824d068215c4052809f036a1dbc127801703ce16f401480768093029c1ae90330d260172021c0a701ba073c0bb803d0ae2109c0cf80e325aa029404f810720d225a40af8113012e06d411f403d81c6089a000c00100ae1e3c8c384870086113c240803d009245bc34d803b0bea0acc77c8efb0bbe2c5a01ec03d198a3abc7568d8b1d523a9c2a686750bfe018401d83330516066c74f40619d5e33149df8eab07160832024cd13038d010e02485a70085012602193ab0f1e018c05f40438f1e24ba000c05700d6000402180610f1e012416b4061a75601242fa806100fe0c3a030c03b1f4e0732024c55b0269010e021804900c2122c5138115044200ec2fa8fa724c623d2030c0610105010e0248043144e09d43ea40618312478a021ca27025615ec0308481090e122c02480431e6e499c1e283c3131610240ae8b192002009c00b415d8362050451e412b8902121c7d3850d0a1e478c45581d50f3e4e1413d8abf0d6606944f2891b162a2c64269907f025504461188a2680934eac3c7826d030a1ee2000c06b00ae45bc0008d990f1e367432791411b2a115402440898bbe2892024d1411b2a17fc6cd916f1b3220946cb803b2362177c456400180920224327854b008600ec00085df1ec60a9472440018ace160c0ae87cf00023ca40f1917305760a943a2824b1b590226024878f1df645bc01d85f50bbe06140e48a2480931e3c125803b22de36dc17191ff03923be42aa8217003e333c024802f01de044439080891e523b940ef87b50576391430042179df20ab473e41c984520e14115419b8e421b84321406b80ae088c0cd91570392325c10b91410336022c2ad81fb03a615c4505806b058e186475a85f68393088c02b826503f6085c0cd808b008615c42dd81c91c6d09ae108803a839303dc16391a9102e0724189426580ae066c8ab8c96842f00ec10b9157146d03860708c86844707ec00f803b042240349158c870116038615b8cd2815b4284135405781c2015c2cb80ad00ae088c29a9358840b00fc6bc40e180ae03847328221044602b42b7894925d6099440d823b1b1e08146648049049e07ec01d808b1f460a2c3908f2903be0aec7638e5722b2)) (q (ReplayFast.packedGroup 6 0x17c036814f272a113c06f406d80be0334068800d00ee0dbc4ae8dcb053207ec2ec801d009e4e9c6f088ed02c201ca02fc24d019a4cdc03b836f218a01b402f8b4f0152055c54a809302c20b82049c07b03960afa02fc0cd266e0a6403b836f218a003481b8fff244a324c0a781d7080206ac71c825900bd01b603b836f0ede271403688de811f00341b98371038a246a036cc9300da3ffa03bd0c5012601dc481808f012f07044ba408f8126023c3178077156e03342fc8ab523da2b048628903001a2acc27180971576028c4e68b4f01c60912051c4f51c45025e049807715661b6405d8a47019a17e486280971205023e04980770db202ec52380cd0bf22ad455f8ac105321054559808f15760ddc8b489cc811f09a4433897480ef3efc1a583f50f2613647df8335019a17d454b840f0b9210549ad90c5001a01dc4df805b1d06052472e8aa3154225b427884b7011d024e71580a3019a176444c90c5001a291c4819037244a273404985c9156a222c5598ab7048a139437d80970e222aec7e4897b1521038e37d810f24f9038606684150be9037e0418259009d03668629169122503064c4928301c22c5c27c80e1162e1b54575850d01822af406c8b0f01be278c26f8b15001a038458b895d087e1dac3808717029610540038919223e0ce44049093153e06947f28a5a81c3030455e80df13c60364587800d0fed037e57580c1157a262406c8b0f206e2c5c32c8a431629030606080d981b2262206ec4e7252503661348b09096a2c52068c00d1bd1032e0a187f48193431416285f501924094862818e81933f644ae82d3084a10547ec86d90bb217cc99785c5001a373c6e68ddb1bb203240fd81b70fa61f7c7c686cb1ba1032600690c500ca4b241048a27143a284c34288e0808f011c07586de818f15740d140c181be2c3c36e80c10c82278a060cb15020e246436383490c3e07ba05fc62f067502ee06690188147033458e4097956a003418c90b1205a0912049c1bd038a2732044d2c70be24eca035cfd912b9016e05780b114a5015e006803a804b048c15482b102390066045871c801b003400c80d1000e01d47d74019820e003602b8fd900b6003402b86db01ea01ac04485f3266e171401282090e760b1c078801904920d2c05c402580ae00947df4089801a0c7c035805b00ae003407a834b06f602240d993670125022600680f500ae0dec1ab808b01020bb40bb80a3061621fc17d809680d7003407a805701020bb42ec824d06f601ac0bb80890bea1f9c04585c7061621fc07982fb23aa13f44288c7f0cd6167c12840a3801a03d402b82ed145248d415e861f144d022600680f500ae0bb4126837b00d605dc02d80810db60094044808b0bda0ca404bc21118fd022636d9337041245ac0784025801a03d402b835706960cd417688e1145228345139235135a06f40128181017901ae02b824d06f606cc006805b00ae0bb4263853525dd016e006842900af015c00680f5061d015e068800d0db2031c80c4023818e4862006c0c90112015c538818301b2034402d84b7261e0034044805700b6258c068903701f6028c1b5400d8d9a2b048f6800d152208ec40d84b51572173455d802302ce046c4e6405781120324068913f03ca015c05f805b030612d48798ab880af0224068913f03ca0324481836b01762a4402d8057138a3b344ae80cb024e2ae4588811900d6037493640578a4602241b580bb227e03440f2805b00ae02240648a91227e034499d81e512060b7c04b812715722c44222829700363faa05dc08901a244fc0f29221019208ec12f826104a60304438820523da3b3405d9301057902fe11d8b4113750226044819d01123f641858fd901b209dc05f40d981922af40448a25050e40a454f80d901c22c5c58a86c7123209341aa89e3001a06f453e8f2d06c2262425a816d1612430c58740e186ae093206cc0c9157a036406fce2b162d036648c80c9157a0224512828720522a7c11983f513c640d405e40c986de44fc09b80e101b2079406f823b0192097c1308335035e423206fc36f01c204dc89f80d903ca09e40c1805b096a43cc58440d981c209e40e2836f03060bdc89f81fb026e093c53e80e301be0cdc141800d26262c5c3b38763206e03a43a7875706d6448c50c883301b24a1c119881b1c5d038e0708279026e032407d8345162d03861b78183026e038407180fb123a24640a2836b069a02f207dcfe506a619940d281af0656424495e869681c70dbc0c180e105ee01dc81b80e281c30dbc89f813703ca02fc1138301251503661408279208629f498a836f030604dc00a8f7506864b5c064876701be0a4c148874f0292286429885370a52006c07d80e116120f0c25740c986de0364064836a81b309e409b873915ee0d444dd91ef048e19b41f08b0f017a10ac0a8929a81934c541b7818305ee4b5c3b3874904f204dc4388b170c3e07bc58783670502032415c40bf85be0364068913f1206079405f818300b623f44388145123a236c1b593310c3e03f408492b881b302244708287205223f406c833f067a247481b88d081b302244708287205223f448c891b0d9a22f406c8e2b07ea2474468861f0cb605b41ce89172476244a06cc14907ea234205fc91906de04dc368826f066e44fc0f2933b1222060c02d85bf04e6) (ReplayFast.packedGroup 6 0x16c0458209237e1faa02dc05b15fa207c44340018002063a08fc001023d046e000814c823300041684117800223ba08ac001029d044e000913e821b00044064007800e4a72002c0070009041e00381ea820b00043d440fd80020d9207dc0010c0903d6000907c81e7000419240f1800e3572075c00111c903a6000925081cf000475040e380023a22070c00112f903760008fb481b300049aa40538002014a06bc00120050356000906c81a7000444940cf800e0552066c00122d5032e0038fbc8193000455840bf800e472205dc0011e9902ce0008bc48163001c79140a78002238a052c0011225028e0008902813f000448e40978002238203dc001117901d6000890e80e3000449340638002239a00ac0010855001e00a8001a18a030404b8001000e16c44bf8aed096e2b9413481048003027c000807527aa02c2003c0a3012e001c3cf903109e21adc038835b1f8e420403184c503c2260a038c097000e1e7c278879b0002105c038807b05be431457c92db256e2bc2031c071000e025c3cd884b0f3e13c426c800100ea4314031834704ad018e006807b05be2b7c3b287cd0ed61c5c03a90c5210e1a0c353861b0bce018c9e880dd1605028e04b888f12fe073c03a800715da12dc0528ae501ce13c4474409780e2027c00080970162028c000809f012e02c4053807100f60b7c20b898115ea070c26e8659210902c657d841715dd029e03885b10147029c574800d0fee2762038c07b00e2000403a8ab3082e4f5455a409f800e434a040c2cf05f101ee0408fd900f6074c0e78075000e434c81886b504620294053809f0702039c6ba9111051e0a24811835d031902663d78ae4810301ec0e78075000e045c1cf81cf0132000203dc07b039e00040408098812f01d49ea408180ea089a03dc0750e39014e496827d051a230a028c075007201ec02880530102025c10f8793002a0c2404e9037205e072c21686b50a520b7204ec0751795025e03a830110f9024e03a82ee811f00dc33a8471019501de02f80c080db0034650405b9b0232bc15b822e80530034443402380ae1b64212802303a200a457c8981096a12dc5798af11ef2202486189db15f605b457a4029804610a4000805f001a00a44bf935515da243c52881c11eee1be43ca84b520ea49dc573402980460744000805f005222f44c5805b10f642a4176834b131a0cd41df83a9120225b202dc42912ae000402f81d10102015c212800d011e000445e805f129a003443d90a905da263419a8209128208e40ed873f016500a601181d100be000402b8081084a1b64006802900b6023c43d90a905da0d2c48e806d11a223f439f84e90e2e1c2202dc91b03a2017c43d90a905da0d2c48e8335077e07f447e4029804610a402b842500be003415d81c100b6289c502802900be01da014c6f90e7a1e5425a802880b7070402b8425004610a402d805f00020204006806901ae1be439e808f0412076c9b680b314ba12d48828a56811f40941a08cad19460fa47c68ca48047017c000805700460204212800d1426240c4ba8ab3156a025c03480b101ae1bf437c87330e7a023c049809d204a32b465183e905ce32945238f9b1f1a0f5c5a8409d8002008c02b805f084a2ad4509890312ea01a4058800d012e035c37e87330df21cf4047820901270b7c02f8a13001a076c059821d148e15f46c8408f8002008c481800d00be284c4ba8069010248f203bc00d00ee034a011c02306de022602f830e80db017c470800d203208241cb88ea80470dbc02f800101261b3c3828023019240dc036808911c2003490c839f036a377430e80d881131b3c02b805f06de1c14006829f00be003421280b11302023c50e4077801a09144c080691439008e02b84250126017c1b78705001a00043028bdb0ed61c043a8847d00ee008c04440938002246c02f800d00020204513898b011f0bfc80b4077921222f2036c91d163201b44c69169096e2c12036caef038a003402f836f0e0a0de43b58701218a279c1228afb00ee01b426c84e5239a17e458282691d0d01b600689e71fae2a8c02f836f0e0a28a4036833526d6033a036c077038a003402f836f0e0a0de43b58701145244bc0368a5e80ef00340e28aef00be0dbc38283790ed61c044f3824515f6172404e8fd7154601dc1318a5e80ef017c514800d00db05644c6405f80be1b6405d405f81c201b4862807706de257402f8335011e028c05f809314b902fe862807706de257402f8335011e01b405180bf0126255a05fc0cd218a01dc1b7895d00be0cd4047806d0db21d943e680d5096e02fa06ad0c500ee0dbc4ae805f066a023c03680a301262942066d0c500ee0dbc4ae805f066a023c03690370146024c52f40bf8c3e084c4de8f7915fd028e862891b117a12dc06c40938ed61c04849406d819a01b42fa4089801a016c06a406d882a431403b836f12ba017c19a808f0ed61c0438b806d1e8202240e280928113447406690c5001a23444be82c101fd01b6862916b00ee0dbc4ae805f066a023c3b587010e2e03340fd85d9001a013412082e100da25f403c80890ac207e416386050126234445e890f01ca4dec1f987fa8127003484980d5136a255c0cc827080db017c8628bc5049607ec2ec800d089e3c1403c80bf021a19cc681830d19c9017e0fd90c5001a))) (q (q (ReplayFast.packedGroup 6 0x44a02cc0230265012e01180ea808b008c45140438046038a020c023256100fe01189a8802b008c00a403d80462cca01bc69309e631c4126402fa50208240ec87211e522dec11593b31946012c6bb4001805e0002019c02301cd00be02083a70e6e025c00185270a52045427d8e7b1e26072c7bc849101ea06e40a986b7019e0ef4193400180024c9c42c8110804b40dc08d401380260d5c1258023003e0c3c01283d92432016438e40258e0a007c187808f09f219cc00680091b46375c2cf802f030e1c1a009c4f9025e42d40198013007e464c7df830f004900ce81b811e8063008c2cb4009806232b401b8df90012024c7014009806232b401b8df922ae38940198e290c9e010c2b2803d089e120470e85ff093607dc25c8009244e1eb201ec0371bf200c486c8cac806700dc0198df8806f00dc7148031195a010c00f913903f6208c70e4037806e00c4656846b008a35fc01e8ddb003e42fc0fd8e250ace081a01ec0451afe11ac01b8031007a32b2022c031195a4eac1568dda807b082c02f40338f1e010a018c031008a019401e8033008600c40228097011900c60228065007a010c018878f012e08c4157404580de0114018406f80de376c0228215006501be01180451bf248043bd872901163b5c7148bed01de07ec0bc8d7f185e490a022d16f008701bc0228e250116010a025d18512e501160408045195a340c0258f5a8103340c15b82b101ca38a40638dea80df376c1558d02808b340c03780e5275635fc00f81fb008a024c701804301d20e442068e1d057629a2022cd031bf211b4022406f8556376a02fc3011c490116022801e80971c9c3bc8df9230247e2018cdf90aae012c68191f90ef61ca42ab803100ca076415b92cf042a38a40458dda8097017c714804b1c0601bc45281ab04a901be06e80d705c64594037405f855a025c6ed404b9bf2155c025809710a6376a011c02300be007a011c02300063efc0444023801a07c40118571036a0202011c5f5082a07c402f80230e761102034c0691c650256080808f811e32d48128859011e32d402089f7012a32fc0618cc2812b023c8128cb4811f33040668cbd011e01b404a93c9056603246614095819a119465e408f812a033465e824b030a326c0478cc3015a037465b88590781033604a80d7196e0fa40ca4095873232d408e8095197a11cc9e482e9019302b442c4095812a0adc6614095996a02b40ca83e907de32dc65c8095197632d442c88228163007c2cb8fd30162376205cc6d1126502de0578149028e05f200cc019101611ac6c040b19e3a2532047c3f3011d01662ac805880f31acc03c401d803a3c12056c08b01d9025e00e80e0812307940834085998e4a9203cc6bd059901de028823080eb24341024069854e284401f82a31af1015607b831a807326345148069013d00b60168003206e13e405984f30daa0cb49998317000642040598f05102a037c4ee833d153500b681b809d005a1a343439037019a15cc006903701c213e412c808b047900b601686650116000c81b811f019a02cc01c887100aa08ac02d80750daa02da03ac22b10e2278497b8fe71e8501560019396805b000c81b80cd0166464c016805500ea243412682490a5e0c1c0fa8b1080eb00b481b80cd0116000c36a8105121a093411590a1260e02da02ac02d206e02cc8c980cd0116000c36b805506060414486824d17c208aa02acb43121a093405c80ac805b40dc05991931c56064a001c00d00f2000c2fa84150bb2008c03b830a8007015400190370316011c04b8091005a01d4042806f080615dc1aa80a901620c22016c003003a01540c592e3206e032424a8351005903262db92a71c51025e001818b00aa095403ac00300f240dc0c5833523c61e4c06080750d861054559906f24c62942042c2851f1901e603c8003003a01540c5808b25c640dc19a82df092e40bc8f1879306c2165c35b8415044249e452a85c1156e16dc83240798006062c6484055a04a000c0c5801d21024474248804700aa20b400140558456185c443404782f60322001c0b301c2000c006809d008e40947a0822b0a52302488e8886808f0034070805501ca011c04e807880ab000c04e8047001a038403c8054808f0034001808b1dae0884070809d03f6022c4448b7b008d01e6070800303f60034115807926f62dec4448b7b089e2b1c1f991db255a33fa03cc0e1001a000c0fd80b30c2e46fc70f8b7b26c5016e7858b6c80ab07ec05982df1bf22dec0268165237e08aa019cac71bf1000e006801f01c202cc02a805b0006025c3b6807903b21c9c3bc8033010a46fc4d6823d021e2f949bd409780aa016c0708003003e092c1ea80858eda011c8ed8c7d19b21b046804047994635dc7d49284806722249d98be5194633d48bb8dfa8007016c02a80db09b2007c070824b023601048dd808501fe0f54910800318fa0af466c8d01005e20da001c76d066a0b7c019924713a21c840908415012e26b442d8a05037a05c40238003142605241a58a0c824300ec2fa8a250eda04ec02192850bba35f207fc05b003e036c02091bb00aa03847a089ad01fe32bc57e8e0502124e0a02dd02500aa0384045917b00f20764393877911122f949b14055819a02cc070801f00b6022c10491bf0926048402a405b995e086402d41218432) (ReplayFast.packedGroup 6 0x24007800d003a002c01180190025008e0078009002e00740058014803b003c0068009002e007404593c7003e008c1598dfb1b022dea011c01f035900760048097001e00340048017003e080445b802f2356006c8df400f8012005c011844f0016007400f822b0116113c6848029116d002e2278617058e4f6c4fd800b01ee4354007805a803b03dc00e4029860601ba011c00900aa07ec00480170046022c5bd8e9c8047007c10081fb0012005c11592811b0e07643918b7b0dc6008c1588cf5027e34f46a390591a89008e00f806d01a24e5474d90591d21002600b80290046005c00f81fb1fc2089c00480f70d39008e00b80230053003401682f88047005c00f82310052008c2ac82c28053005c00f8231044e15c40fd80290c1a2da409890f900ea0026008807d001100a600b8023854e243406a40179ec6008c014808b002e068c6178014804f0b1c00a4017804600a4045860d003e08ac30b91bf058e46cc18e81a327b61b9c0b08017004d00b600f802c8013007c004804119ea0aac6e64029803e008c014802d80261c741ac88588053008c07c860d003e408c118402786f600ec1be80f91d921834917801f04560c0c190825d0cb9008e001802280133eb4047813d1909001e00f8026800b00340568009000a001a013c211041e023a011c00d2595007e086801f232e008a00fc00d008e00440048027003e40dc0264027808e33d41588dde80470434023800d116d007e28c80ad000e2b1a008c2a9002100561048013802a007c0028063129a004c51380a70096061c94a401f811a25340098005145209e40e180891436061c20e816303b9005603f8fbe800f16c400340138026284c12d80a2802700c400f805900be32aa008c2ab009d002e1758048800b009c002850b0e5a0014016800b00d60472005c00b206e0962002c011216a001436a86990cc224ea002c011213a004434d800b0daa1a6432f86310aba42dc0098fc3000a40dc31b870505e2040a009c011272e001600890371f7e001434d81050116498a002c0350646004401386d5002a07a42ea869b000a01da008c0030022002c014801321b2409411687930e09004e009802900161b5401b802300661e4c17e40238daa00a40089241004500de014801101f21b5419782d512c500460088029801640dc14a40118daa0044011c32f12c5004636a817300460b6407c86d50d2a01e400582671192009c0148fd9107600dc1d28015074e1494007801103ea176c2e18f06806f0b6407c845901fa0bcc047402980460b6407c80290daa07b4078805d0abd00a600590270155008e325800b1615004e92d800b804618a427c86d5206e00a401b800b00720bc404e8013007a4274326403980521d544ae400b804600a43aa84f900a22a3c04780d90c52002a01bc0290eaa008c27c80270daa40dc245847f0a2206940b78607006e25fc54781bf012900de07d8415138a25740068095023a3b3409d894100f6261c26f81708053008c04586270c52009c00a80bf09f21b540288e2b061e0c24048822a804740dc27c80390daa14440d481a70d2a197c330816f238a400427b802300ba00fc02180f10956157c79e91410051008e81b84f900721b5428881a70d2a197c34d835702de400427b8949006e12b487983bd09f21b542888027206e008c079811b222d008e1848963017646b411380810045010e826841307be18248d68490807f14941dd857b086e18242094039802a009a01bc0b301c2449a019c695088e1162013d347006e46e49a39037010609ec26c88d71f4e00e401f89d9017a2acc572802712fe010c990803280870cd426c8c7d02824a4c86580d2807f4d1c01f809300ae1074052403fa68e40dc04188d7007e4ccc02181a100060da2021c8c90106000c015403fa68e00dc36a88d7007e277c18b403fa68e40dc0418fa7007e3d0c4b1830906d100fe9a39037010609ec7d381a106d20c2402982eb07fa129416591d50dde10743108045007d00de81b8fa7268e09ec01b8083005a010c17e8294808725748cf4037806e09ea01ec003001500ee0d98060807340dc04e403395ca25fc4ec810b017a2acc2ba84b7007a01c455780b8804f13e404c4007931a001c058885d000f00ec0198b19061212d458684b7160a09a45898039013e02b401d8ac1142e1d8c3b5870106be07043259105004e0ebc15a8afb26764f3452f80af008604e404d814b000e279a021c09f00860eda01dc0330f26136401d8039807228a4056800d163200c4121403b86060fd45408b1913ce3efc1a58aa30e120a0c4eb871280673f6404f80ad1582285c3b487e10ec61cf4368835f038222840068065011e019c09d8139007600cc4f3854715f61ce452f85c1015e166404d8087016e167c1c38aee8077027c0568ac1142e1dac55188df00760282032c09f015a2b0450b806502120282032c0650ed61c043b3870d001a402a021c04315dd028601989e680771c5c0a48168806740dc58c80b5206e00cc25b84b5160a2c347bc86b5014202a40658027077a001a019d037001a00cc00a803a816b40dc4c640b185ea2b0201bc4f9006e43348dc800d114900d663880348047008c05840ad80460302049c02306c102360118a248017008c0054089804602d203fc02300fd0206011811880df008c08b405f8046)) (q (ReplayFast.packedGroup 3 0x6c00b4015801200b400190250032005200dc02d004e0c1200cd1bf0036008400482c722a204a40fc80251d91005e0049025001a0002008c009204a007c83b8230801f157418189fb231a4544242834e8013007c00b800f0022025c045800903f608240428f9d05620b9411e40098026003c008808b0012005c00f90ad02524542008c00f002e004402a801f05d622dc108806c8023004c007801703f6015476b801f04020bac74e81d900da013c4188726801f002400b800f121a093411d802d00d1003e00b800b0012007c11381e703ca003c398840d00220312007c075054d002e00f88590462004a004c017003e) (q (ReplayFast.packedGroup 2 0xc42004c003001500160fd801f000608c48128009001a0014563400d801a0a8472a400d800238d41548e2c801307ec001801f0462089c812817f00020b6c015827f16f6113c9748b3e8007025c0018001001a01ca000c00f0012409400680150001003e0088009204a007c118800f002d00460088009204a) (ReplayFast.packedGroup 0 0x50026002400180050002007c003871d06b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28551 : (runProg 6 (evenMask 217) (s28551,get4 s28551 0) p28551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z973 18),(R Z5190 u124 124),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2006,Z6478,Z2006,Z2006⟩,⟨(R u49 Z2921 49),(R Z7536 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4520 u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1235,(R (R Z5616 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2171,Z6736,Z2171,Z2171⟩,⟨Z3201,Z7672,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z450 65),(R Z4847 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,(R (R Z5771 u36 36) u100 100),Z1413,Z1413⟩,⟨(R Z2399 u102 102),(R Z7092 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3397,Z7850,Z3397,Z3397⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1654 u88 88),Z6019,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2668 u36 36),(R Z7319 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R (R Z5271 u36 36) u100 100),Z1005,Z1005⟩,⟨(R (R Z2052 u36 36) u48 48),Z6539,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u26 Z2981 26),(R (R Z7562 u88 88) u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R (R Z4587 u36 36) u100 100),(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2230,(R Z6795 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3233 63),Z7705,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4870 u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R Z5796 u102 102),Z1480,Z1480⟩,⟨(R u49 Z2518 49),Z7112,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3488⟩,⟨⟨(R u15 Z739 15),(R Z5031 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1736 u36 36),Z6155,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7398 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4075 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u86 Z1057 86),(R (R Z5444 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2121,(R Z6595 u118 118),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z7596,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4743 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,(R (R Z5716 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2318,(R Z6827 u118 118),Z2318,Z2318⟩,⟨(R u127 Z3259 127),Z7747,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1510,Z5827,Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z7131,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3546⟩,⟨⟨(R u15 Z763 15),(R Z5118 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),(R Z6343 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7494 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4244,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),(R Z5476 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z6662,Z2145,Z2145⟩,⟨(R u127 Z3152 127),Z7643,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4774 u36 36) u100 100),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u26 Z1395 26),(R Z5752 u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2358,Z7065,Z2358,Z2358⟩,⟨Z3318,(R Z7780 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4965 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5978,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z7161 u118 118),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R Z940 u17 17),(R (R Z5152 u36 36) u100 100),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1923,(R Z6398 u88 88),Z1923,Z1923⟩,⟨Z2875,(R Z7513 u88 88),Z2875,Z2875⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z977,Z5219,Z977,Z977⟩,⟨Z2015,(R Z6486 u118 118),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z7540 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4544,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R Z5622 u102 102),Z1248,Z1248⟩,⟨Z2181,Z6744,Z2181,Z2181⟩,⟨Z3210,Z7684,Z3210,Z3210⟩⟩,⟨⟨(R u26 Z471 26),Z4853,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5776 u36 36) u100 100),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u112 Z2494 112),Z7096,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3420⟩,⟨⟨Z716,(R (R (R Z5018 u36 36) u76 76) u100 100),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6027,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),Z7340,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4010 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5276 u36 36) u100 100),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u112 Z2076 112),Z6558,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3008,(R (R Z7566 u88 88) u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R Z4610 u102 102),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5678 u102 102) u124 124),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6802 u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3239 63),Z7714,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4875 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R Z5804 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z7117,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3496⟩,⟨⟨(R u79 Z744 79),(R (R Z5054 u76 76) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6166,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),(R Z7405 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4110 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,Z5457,Z1075,Z1075⟩,⟨Z2133,Z6607,Z2133,Z2133⟩,⟨(R u127 Z3062 127),(R Z7616 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4748 u76 76),Z353,Z353⟩,⟨Z1370,(R Z5722 u102 102),Z1370,Z1370⟩,⟨Z2328,Z6841,Z2328,Z2328⟩,⟨(R u63 Z3266 63),Z7755,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4919 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1519 26),Z5840,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2544 49),Z7136,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3566⟩,⟨⟨(R u79 Z787 79),(R Z5136 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,(R Z6363 u88 88),Z1873,Z1873⟩,⟨(R u127 Z2840 127),(R Z7500 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3767⟩⟩,⟨⟨⟨Z158,Z4360,Z158,Z158⟩,⟨Z1188,Z5496,Z1188,Z1188⟩,⟨(R u44 Z2149 44),Z6690,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3163 127),Z7648,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4802,Z406,Z406⟩,⟨Z1399,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1399,Z1399⟩,⟨Z2368,Z7071,Z2368,Z2368⟩,⟨Z3326,Z7812,Z3326,Z3326⟩⟩,⟨⟨(R Z692 u6 6),(R Z4988 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5990,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z7169,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩,⟨⟨Z950,(R Z5157 u102 102),Z950,Z950⟩,⟨Z1930,Z6410,Z1930,Z1930⟩,⟨Z2883,(R Z7519 u88 88),Z2883,Z2883⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u18 Z982 18),(R Z5256 u124 124),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨(R Z2028 u111 111),Z6499,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u113 Z2953 113),(R Z7546 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4558 u36 36) u100 100),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1282 u90 90),(R (R Z5653 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),(R Z6765 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3219,Z7688,Z3219,Z3219⟩⟩,⟨⟨Z481,(R (R Z4860 u36 36) u100 100),Z481,Z481⟩,⟨Z1447,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1447,Z1447⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z7104,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,Z3452⟩,⟨⟨(R u15 Z727 15),(R (R Z5022 u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6119,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7359,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4022,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5283 u102 102) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2105,Z6567,Z2105,Z2105⟩,⟨(R (R Z3015 u90 90) u124 124),Z7571,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4726,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5705 u124 124),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u44 Z2245 44),Z6811,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3247 63),Z7722,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4887 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,(R Z5810 u102 102),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z7121,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3506⟩,⟨⟨(R u79 Z749 79),Z5066,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z6279,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2767,Z7446,Z2767,Z2767⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4152 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1130,Z1130⟩,⟨(R u44 Z2137 44),(R Z6623 u118 118),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u44 Z3087 44),Z7631,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4758 u36 36) u100 100),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1381,Z5727,Z1381,Z1381⟩,⟨(R Z2343 u111 111),(R Z6867 u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3273 63),Z7765,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4930 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1534 86),Z5861,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7149,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3577⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5141,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1896,(R Z6371 u88 88),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z7504 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4464 u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1192,(R (R Z5598 u36 36) u100 100),Z1192,Z1192⟩,⟨Z2153,(R Z6702 u118 118),Z2153,Z2153⟩,⟨Z3175,Z7652,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),Z4807,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z5761 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u112 Z2375 112),(R Z7083 u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩,⟨⟨(R Z696 u6 6),(R Z4999 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1627,Z5998,Z1627,Z1627⟩,⟨(R u113 Z2624 113),(R Z7307 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨Z964,(R (R Z5163 u102 102) u124 124),Z964,Z964⟩,⟨Z1938,Z6423,Z1938,Z1938⟩,⟨(R Z2906 u118 118),(R Z7523 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z986 18),(R Z5266 u124 124),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2034,(R Z6527 u118 118),Z2034,Z2034⟩,⟨Z2961,(R Z7551 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4578 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1287,Z1287⟩,⟨Z2189,Z6776,Z2189,Z2189⟩,⟨(R Z3227 u118 118),Z7694,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4865 u36 36) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1470,(R (R (R Z5788 u36 36) u100 100) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2510 49),Z7108,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3458⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z6135,Z1712,Z1712⟩,⟨(R (R Z2699 u100 100) u124 124),Z7380,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3686⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4042 u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5297,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2110,Z6587,Z2110,Z2110⟩,⟨(R u63 Z3019 63),Z7587,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4739 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1311 26),(R (R Z5711 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z6822,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R u127 Z3252 127),Z7734,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4901 u124 124),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1503,Z5817,Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z7126 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5096,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1791,Z6302,Z1791,Z1791⟩,⟨(R Z2778 u22 22),(R Z7489 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4214 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5468 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2141,Z6642,Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z7636,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z379 u6 6),(R Z4766 u124 124),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1390,Z5740,Z1390,Z1390⟩,⟨Z2348,(R Z7054 u88 88),Z2348,Z2348⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7769,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4957 u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z5959,Z1542,Z1542⟩,⟨(R u113 Z2569 113),(R Z7156 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3591⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R (R Z5148 u36 36) u100 100) u102 102),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1918 u102 102),(R Z6387 u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z7509 u88 88),Z2859,Z2859⟩,Z3800⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4514 u36 36) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1202,(R (R Z5610 u36 36) u100 100),Z1202,Z1202⟩,⟨Z2167,(R Z6710 u118 118),Z2167,Z2167⟩,⟨Z3196,(R Z7665 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z441 65),(R Z4829 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1408 26),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u112 Z2386 112),(R Z7087 u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,Z7831,Z3392,Z3392⟩⟩,⟨⟨(R u70 Z705 70),(R Z5005 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1631,Z6007,Z1631,Z1631⟩,⟨(R u113 Z2635 113),(R Z7312 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨Z969,Z5175,Z969,Z969⟩,⟨Z1978,Z6446,Z1978,Z1978⟩,⟨(R Z2910 u88 88),(R (R Z7529 u88 88) u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z974 18),Z5211,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2007,Z6479,Z2007,Z2007⟩,⟨(R u49 Z2932 49),(R (R Z7537 u88 88) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4522,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u26 Z1236 26),(R Z5618 u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2172,Z6737,Z2172,Z2172⟩,⟨Z3202,Z7675,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4849 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,(R (R (R Z5772 u36 36) u100 100) u124 124),Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7093 u88 88) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3399,(R Z7852 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u70 Z712 70),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1655,(R Z6022 u118 118),Z1655,Z1655⟩,⟨Z2669,Z7331,Z2669,Z2669⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,(R (R Z5272 u36 36) u100 100),Z1006,Z1006⟩,⟨(R (R Z2055 u36 36) u48 48),Z6543,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u26 Z2984 26),(R Z7563 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4590 u102 102),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R Z5671 u36 36) u100 100),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2231,(R Z6796 u88 88),Z2231,Z2231⟩,⟨(R u63 Z3235 63),Z7709,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,(R Z4871 u102 102),Z512,Z512⟩,⟨Z1483,(R Z5799 u102 102),Z1483,Z1483⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7114,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3489⟩,⟨⟨(R u15 Z741 15),(R Z5039 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,Z6158,Z1737,Z1737⟩,⟨(R u113 Z2738 113),(R Z7399 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1058 86),Z5449,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2122,Z6598,Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z7604,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4744 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R Z5717 u102 102),Z1364,Z1364⟩,⟨Z2319,Z6828,Z2319,Z2319⟩,⟨(R u127 Z3261 127),Z7751,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z586,(R (R Z4912 u76 76) u102 102),Z586,Z586⟩,⟨(R u26 Z1512 26),Z5829,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2541,Z7133,Z2541,Z2541⟩,Z3547⟩,⟨⟨(R u15 Z764 15),(R Z5125 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),Z6346,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R Z7495 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨(R Z1179 u88 88),(R Z5478 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,Z6663,Z2146,Z2146⟩,⟨(R u127 Z3153 127),Z7644,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4775 u102 102),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1396 26),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2365,Z7067,Z2365,Z2365⟩,⟨Z3320,(R Z7796 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R Z4980 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5979,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z7162,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3614⟩,⟨⟨(R Z941 u17 17),(R (R Z5154 u36 36) u100 100),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1925,(R Z6399 u88 88),Z1925,Z1925⟩,⟨Z2878,(R Z7515 u88 88),Z2878,Z2878⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R (R Z5237 u36 36) u100 100),Z979,Z979⟩,⟨(R Z2024 u111 111),(R Z6487 u118 118),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u113 Z2946 113),(R Z7542 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4548 u124 124),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1273,(R (R Z5623 u102 102) u124 124),Z1273,Z1273⟩,⟨Z2182,Z6745,Z2182,Z2182⟩,⟨Z3213,(R Z7685 u118 118),Z3213,Z3213⟩⟩,⟨⟨Z472,Z4856,Z472,Z472⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z5777 u36 36) u100 100) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u112 Z2495 112),Z7097,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3432⟩,⟨⟨(R u70 Z717 70),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6107,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),Z7346,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3663⟩⟩,⟨⟨⟨Z35,(R (R Z4012 u36 36) u100 100),Z35,Z35⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5278 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6559,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z3012 u124 124),Z7567,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4622,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5679 u102 102),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6803 u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3241 63),Z7715,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4878,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,(R (R Z5805 u102 102) u124 124),Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z7118,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3498⟩,⟨⟨(R u79 Z745 79),(R Z5055 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u100 100),Z6167,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4116 u76 76) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 (R u70 Z1110 70) 86),Z5458,(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨Z2134,Z6615,Z2134,Z2134⟩,⟨(R u127 Z3063 127),Z7617,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z359,(R (R Z4749 u76 76) u124 124),Z359,Z359⟩,⟨Z1371,(R (R Z5723 u102 102) u124 124),Z1371,Z1371⟩,⟨Z2329,Z6860,Z2329,Z2329⟩,⟨(R u63 Z3268 63),(R Z7757 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4926 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1528 86),(R Z5841 u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7141,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3572⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5137,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1892,(R Z6366 u88 88),Z1892,Z1892⟩,⟨(R u127 Z2841 127),(R Z7501 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩⟩,⟨⟨⟨Z162,Z4428,Z162,Z162⟩,⟨Z1189,(R Z5506 u124 124),Z1189,Z1189⟩,⟨(R u44 Z2150 44),Z6691,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3164 127),Z7649,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4803 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1400,Z1400⟩,⟨(R Z2369 u48 48),Z7079,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3327,(R Z7815 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4989 u76 76) u124 124),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5991,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z7170 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3618⟩,⟨⟨Z951,(R Z5159 u102 102),Z951,Z951⟩,⟨Z1932,Z6411,Z1932,Z1932⟩,⟨Z2884,(R (R Z7520 u88 88) u118 118),Z2884,Z2884⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z983 18),(R (R Z5258 u36 36) u100 100),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R Z2029 u111 111),Z6507,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2955 113),(R Z7548 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4564 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z5654 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2186 u108 108),Z6767,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3222,Z7689,Z3222,Z3222⟩⟩,⟨⟨Z492,(R (R Z4861 u36 36) u100 100),Z492,Z492⟩,⟨Z1452,(R (R Z5782 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7105 u118 118),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3454⟩,⟨⟨(R u15 Z728 15),(R (R Z5023 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6122,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2695 u124 124),(R Z7375 u118 118),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3671⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4024,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1023,(R Z5284 u102 102),Z1023,Z1023⟩,⟨Z2107,Z6571,Z2107,Z2107⟩,⟨(R Z3016 u90 90),Z7577,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4733 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u44 Z2246 44),Z6817,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3248 127),Z7727,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4891,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,(R (R Z5814 u102 102) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z7122,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3510⟩,⟨⟨(R u79 Z751 79),(R Z5071 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),Z6283,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2775 u22 22),Z7450,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4196,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,(R (R Z5465 u36 36) u100 100),Z1153,Z1153⟩,⟨(R u44 Z2138 44),Z6627,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3091 44),(R Z7632 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z376 u6 6),(R Z4759 u102 102),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1382,(R Z5730 u124 124),Z1382,Z1382⟩,⟨(R Z2344 u111 111),Z6868,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3292 127),(R Z7766 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4953 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1535 86),(R Z5862 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2549 49),(R Z7150 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5143,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,(R Z6375 u88 88),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R Z7505 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3795⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4474 u36 36) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1199,(R Z5599 u102 102),Z1199,Z1199⟩,⟨Z2154,(R Z6703 u118 118),Z2154,Z2154⟩,⟨Z3177,Z7660,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),Z4810,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1405 26),(R (R Z5762 u36 36) u100 100),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 Z2377 112),(R Z7084 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,(R Z7828 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z5000 u76 76) u124 124),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1628,Z5999,Z1628,Z1628⟩,⟨(R u113 Z2632 113),(R Z7308 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨Z965,(R Z5164 u102 102),Z965,Z965⟩,⟨Z1941,Z6438,Z1941,Z1941⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7524 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R (R Z5268 u36 36) u100 100) u102 102),Z989,Z989⟩,⟨Z2040,Z6531,Z2040,Z2040⟩,⟨Z2965,(R Z7554 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5665 u36 36) u100 100),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R u44 Z2191 44),Z6781,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3228 u118 118),(R Z7695 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4866 u36 36) u100 100) u124 124),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1471,(R Z5789 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z7109,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3460⟩,⟨⟨(R u15 Z734 15),(R (R Z5028 u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1733 u36 36),Z6139,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2700,(R Z7381 u118 118),Z2700,Z2700⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4046,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1051 86),(R Z5310 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2112,Z6590,Z2112,Z2112⟩,⟨(R u63 Z3023 63),Z7590,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4740 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z5712 u36 36) u100 100),Z1341,Z1341⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z6823,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨(R u127 Z3253 127),Z7741,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4903 u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1504,Z5822,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z7127,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3525⟩,⟨⟨(R u15 Z759 15),(R Z5100 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,Z6311,Z1808,Z1808⟩,⟨(R Z2779 u22 22),(R Z7490 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4215 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R (R Z5470 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2142,Z6643,Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z7640,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z380 70),Z4767,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1392,(R Z5745 u124 124),Z1392,Z1392⟩,⟨Z2355,Z7055,Z2355,Z2355⟩,⟨(R u127 Z3299 127),(R Z7774 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4958 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1546 86),Z5967,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2570 113),Z7157,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3593⟩,⟨⟨Z917,(R (R Z5149 u36 36) u100 100),Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z6390 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R (R Z7510 u88 88) u118 118),Z2860,Z2860⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4515 u36 36) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1204 u22 22),(R (R Z5612 u36 36) u100 100),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2168,(R Z6711 u118 118),Z2168,Z2168⟩,⟨Z3197,Z7669,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),(R Z4836 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1409 26),(R (R Z5767 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2387 112),(R Z7088 u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,(R Z7832 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u70 Z706 70),(R Z5009 u76 76),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1644,Z6014,Z1644,Z1644⟩,⟨(R u113 Z2636 113),(R Z7313 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨Z970,(R Z5176 u124 124),Z970,Z970⟩,⟨Z2001,Z6454,Z2001,Z2001⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7530 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z975,(R (R Z5212 u36 36) u100 100),Z975,Z975⟩,⟨Z2009,Z6482,Z2009,Z2009⟩,⟨Z2935,(R Z7538 u88 88),Z2935,Z2935⟩⟩,⟨⟨Z194,Z4534,Z194,Z194⟩,⟨(R u26 Z1239 26),(R Z5619 u102 102),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2179,Z6738,Z2179,Z2179⟩,⟨Z3203,Z7677,Z3203,Z3203⟩⟩,⟨⟨Z455,(R Z4850 u102 102),Z455,Z455⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5773 u36 36) u100 100),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7094 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3412⟩,⟨⟨(R u70 Z714 70),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1656 u88 88),(R Z6023 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2670 u36 36),Z7332,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4002,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,(R (R Z5274 u36 36) u100 100),Z1016,Z1016⟩,⟨(R u112 Z2064 112),Z6547,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2986,(R (R Z7564 u88 88) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),(R Z4594 u102 102),(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z5674 u102 102),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2235,(R Z6798 u88 88),Z2235,Z2235⟩,⟨(R u63 Z3237 63),(R Z7710 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4873 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5800 u102 102) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z7115,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R (R Z5040 u76 76) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6159,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R Z7402 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨Z88,(R (R (R Z4082 u36 36) u76 76) u100 100),Z88,Z88⟩,⟨(R u86 Z1059 86),(R Z5452 u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2125,Z6599,Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z7609,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4745 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,(R Z5719 u102 102),Z1366,Z1366⟩,⟨Z2326,Z6832,Z2326,Z2326⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7752 u118 118),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z618,(R Z4914 u76 76),Z618,Z618⟩,⟨(R u26 Z1513 26),(R Z5830 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2542 49),Z7134,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3551⟩,⟨⟨(R u15 Z766 15),(R (R Z5128 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),(R Z6350 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7498 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4330 u36 36) u100 100),Z141,Z141⟩,⟨(R Z1180 u88 88),(R (R Z5479 u102 102) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),(R Z6667 u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3154 127),Z7645,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z394 70),Z4781,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u26 Z1397 26),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2366,(R Z7068 u88 88),Z2366,Z2366⟩,⟨Z3324,Z7800,Z3324,Z3324⟩⟩,⟨⟨Z669,(R (R (R Z4981 u36 36) u76 76) u100 100),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5982,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z7167,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨Z948,(R (R (R Z5155 u36 36) u100 100) u124 124),Z948,Z948⟩,⟨Z1927,Z6402,Z1927,Z1927⟩,⟨Z2880,(R Z7516 u88 88),Z2880,Z2880⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3876,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z980,(R (R Z5248 u36 36) u100 100),Z980,Z980⟩,⟨(R Z2025 u111 111),Z6491,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u113 Z2947 113),(R Z7543 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4550,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1274,(R Z5624 u102 102),Z1274,Z1274⟩,⟨(R Z2183 u108 108),(R Z6746 u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3215,Z7686,Z3215,Z3215⟩⟩,⟨⟨(R u26 Z475 26),(R Z4857 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1445 u76 76) u124 124),(R (R Z5778 u36 36) u100 100),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),Z7098,(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,Z3434⟩,⟨⟨Z720,(R (R (R Z5020 u36 36) u76 76) u100 100),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6115 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z7350,Z2680,Z2680⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1020 u82 82),(R Z5280 u102 102),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2083,(R Z6563 u118 118),Z2083,Z2083⟩,⟨(R (R Z3013 u90 90) u124 124),Z7568,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z300,Z4638,Z300,Z300⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5691 u124 124),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6804 u88 88) u118 118),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3242 63),(R Z7716 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4883,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,(R Z5806 u102 102),Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z7119,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3500⟩,⟨⟨(R u79 Z747 79),(R (R Z5063 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),Z6246,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2750 u118 118),Z7416,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5461,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2135,Z6618,Z2135,Z2135⟩,⟨(R Z3068 u124 124),Z7622,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z372,(R Z4750 u76 76),Z372,Z372⟩,⟨Z1375,(R Z5724 u102 102),Z1375,Z1375⟩,⟨Z2330,Z6865,Z2330,Z2330⟩,⟨(R u63 Z3269 63),Z7758,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1529,Z5851,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z7142,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3574⟩,⟨⟨(R u79 Z792 79),(R (R Z5138 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1893,(R Z6367 u88 88),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z7502 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4430 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1190,(R Z5508 u124 124),Z1190,Z1190⟩,⟨(R u44 Z2151 44),(R Z6695 u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3165 127),(R Z7650 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4804 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124),Z1401,Z1401⟩,⟨(R Z2370 u48 48),Z7081,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3328,Z7816,Z3328,Z3328⟩⟩,⟨⟨Z694,(R (R (R Z4992 u36 36) u76 76) u100 100),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5994,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z7171,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3619⟩,⟨⟨Z952,(R Z5160 u102 102),Z952,Z952⟩,⟨Z1935,Z6414,Z1935,Z1935⟩,⟨Z2891,(R Z7521 u88 88),Z2891,Z2891⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z984 18),Z5261,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2030,Z6519,Z2030,Z2030⟩,⟨(R u113 Z2956 113),(R Z7549 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4566 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),Z5660,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2187,Z6769,Z2187,Z2187⟩,⟨(R Z3224 u118 118),Z7690,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z503,(R (R Z4862 u36 36) u100 100),Z503,Z503⟩,⟨Z1468,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1468,Z1468⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z7106,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,Z3455⟩,⟨⟨(R u15 Z730 15),(R (R Z5024 u76 76) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6123,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u100 100) u124 124),Z7377,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,Z5295,Z1037,Z1037⟩,⟨Z2108,Z6575,Z2108,Z2108⟩,⟨(R (R Z3017 u90 90) u124 124),Z7578,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4736 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1307 26),(R (R Z5709 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 Z2252 44),Z6819,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3249 127),(R Z7730 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4892 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1500,(R Z5815 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z7124,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨(R u79 Z752 79),(R (R Z5092 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R Z6287 u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u22 22),(R Z7466 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4210,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z5466 u36 36) u100 100),Z1154,Z1154⟩,⟨(R u44 Z2139 44),Z6631,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3093,Z7633,Z3093,Z3093⟩⟩,⟨⟨(R Z377 u6 6),Z4761,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1388,Z5735,Z1388,Z1388⟩,⟨(R Z2345 u111 111),(R Z6881 u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7767,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4955 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1540 86),(R Z5872 u124 124),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7151,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5146 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z6378 u88 88),Z1911,Z1911⟩,⟨(R u127 Z2852 127),(R Z7506 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3797⟩⟩,⟨⟨⟨Z173,(R (R Z4476 u36 36) u100 100),Z173,Z173⟩,⟨Z1200,(R Z5606 u124 124),Z1200,Z1200⟩,⟨Z2155,Z6706,Z2155,Z2155⟩,⟨Z3194,Z7663,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),(R Z4811 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1406 26),(R (R Z5763 u36 36) u100 100),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 Z2378 112),(R Z7085 u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z7829,Z3357,Z3357⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1629,Z6003,Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z7309 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨Z966,Z5166,Z966,Z966⟩,⟨(R Z1948 u6 6),Z6439,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7527 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R Z5269 u36 36) u100 100),Z995,Z995⟩,⟨Z2046,Z6534,Z2046,Z2046⟩,⟨Z2977,(R (R Z7555 u88 88) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u70 Z275 70),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u26 Z1291 26),(R (R Z5667 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u44 Z2193 44),(R Z6793 u88 88),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3229 u118 118),Z7696,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4867 u36 36) u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R Z5790 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z7110,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3464⟩,⟨⟨(R u15 Z735 15),(R Z5029 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1734 u36 36),Z6143,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2706 49),Z7382,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4071 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1052 86),(R (R Z5433 u36 36) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2113,Z6591,Z2113,Z2113⟩,⟨(R u63 Z3024 63),Z7594,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R (R Z5714 u36 36) u100 100),Z1343,Z1343⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6825,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨(R u127 Z3254 127),Z7745,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4906 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u26 Z1506 26),Z5825,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2537 113),Z7128,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨(R u15 Z760 15),Z5101,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z6315,Z1809,Z1809⟩,⟨Z2806,(R Z7491 u88 88),Z2806,Z2806⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4216 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R (R (R Z5471 u36 36) u100 100) u124 124),Z1174,Z1174⟩,⟨Z2143,Z6651,Z2143,Z2143⟩,⟨(R u63 Z3140 63),(R Z7641 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z383 70),Z4769,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1393,Z5746,Z1393,Z1393⟩,⟨Z2356,Z7056,Z2356,Z2356⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7776,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4963 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1549 u90 90),Z5970,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2575 113),Z7159,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩,⟨⟨Z922,(R (R Z5150 u36 36) u100 100),Z922,Z922⟩,⟨(R Z1920 u102 102),(R Z6391 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2871,(R Z7511 u88 88),Z2871,Z2871⟩,Z3811⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4516 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1205 u22 22),(R (R Z5614 u36 36) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2169,(R Z6734 u88 88),Z2169,Z2169⟩,⟨Z3199,Z7670,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4839 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1410 26),(R (R Z5768 u36 36) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u112 Z2390 112),(R Z7089 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7839,Z3394,Z3394⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z5010 u76 76) u124 124),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1645,Z6015,Z1645,Z1645⟩,⟨Z2647,(R Z7317 u88 88),Z2647,Z2647⟩,Z3642⟩,⟨⟨(R u18 Z971 18),Z5177,(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z2002,Z6455,Z2002,Z2002⟩,⟨Z2912,(R Z7531 u88 88),Z2912,Z2912⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z976,Z5215,Z976,Z976⟩,⟨Z2010,Z6483,Z2010,Z2010⟩,⟨(R u113 Z2940 113),(R Z7539 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4542,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1242 26),(R Z5620 u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2180,Z6741,Z2180,Z2180⟩,⟨Z3209,(R Z7683 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z459,Z4852,Z459,Z459⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5774 u36 36) u100 100),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7095,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3413⟩,⟨⟨(R u70 Z715 70),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1657 u88 88),Z6026,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2671 u36 36),Z7336,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4006,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5275 u36 36) u100 100) u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u112 Z2065 112),Z6555,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2997,(R Z7565 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R Z4596 u102 102),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨(R u26 Z1298 26),(R Z5677 u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6799 u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3238 63),Z7712,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4874 u102 102) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R Z5801 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z7116 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3495⟩,⟨⟨(R u79 Z743 79),(R Z5041 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6163 u118 118),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R Z7404 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1063,(R (R Z5454 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2130,Z6603,Z2130,Z2130⟩,⟨(R u127 Z3061 127),Z7611,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R Z4746 u76 76),Z349,Z349⟩,⟨Z1369,(R Z5720 u102 102),Z1369,Z1369⟩,⟨Z2327,Z6836,Z2327,Z2327⟩,⟨(R u63 Z3265 63),Z7753,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4918 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,Z5831,Z1516,Z1516⟩,⟨(R u49 Z2543 49),(R Z7135 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3563⟩,⟨⟨(R u79 Z786 79),(R Z5129 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z6354 u88 88),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z7499 u88 88) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3765⟩⟩,⟨⟨⟨Z152,(R (R Z4332 u36 36) u100 100),Z152,Z152⟩,⟨Z1187,Z5491,Z1187,Z1187⟩,⟨(R u44 Z2148 44),Z6671,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3162 127),Z7646,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4783,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1398 26),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2367,Z7069,Z2367,Z2367⟩,⟨Z3325,(R Z7801 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z671,(R (R Z4982 u76 76) u102 102),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5983,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7168 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨Z949,(R (R Z5156 u36 36) u100 100),Z949,Z949⟩,⟨Z1929,Z6406,Z1929,Z1929⟩,⟨Z2881,(R Z7518 u88 88),Z2881,Z2881⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z981 18),Z5251,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z2027 u111 111),Z6495,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u113 Z2952 113),(R (R Z7544 u88 88) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1277,(R Z5650 u124 124),Z1277,Z1277⟩,⟨(R Z2184 u108 108),Z6747,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3216,(R Z7687 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R Z5780 u36 36) u100 100),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u112 (R (R Z2502 u108 108) u111 111) 112),Z7100,(R u112 (R (R Z2502 u108 108) u111 111) 112),(R u112 (R (R Z2502 u108 108) u111 111) 112)⟩,Z3451⟩,⟨⟨(R u15 Z726 15),(R (R Z5021 u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2686,Z7355,Z2686,Z2686⟩,Z3668⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4018,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1021 u88 88),(R Z5282 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2104,Z6566,Z2104,Z2104⟩,⟨(R (R Z3014 u90 90) u124 124),Z7569,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4698,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1304 26),(R Z5700 u124 124),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2241 u111 111),(R Z6805 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3244 63),Z7717,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4886,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,(R Z5808 u102 102),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z7120,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3505⟩,⟨⟨(R u79 Z748 79),(R Z5064 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z6255,Z1765,Z1765⟩,⟨Z2755,Z7422,Z2755,Z2755⟩,Z3726⟩⟩,⟨⟨⟨Z113,(R (R Z4150 u36 36) u100 100),Z113,Z113⟩,⟨Z1129,(R Z5462 u124 124),Z1129,Z1129⟩,⟨Z2136,Z6619,Z2136,Z2136⟩,⟨(R u44 Z3085 44),Z7629,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z374 u6 6),Z4757,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1376,Z5726,Z1376,Z1376⟩,⟨(R Z2342 u111 111),Z6866,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3271 63),Z7763,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4928 u76 76) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1530,(R Z5860 u124 124),Z1530,Z1530⟩,⟨(R u49 Z2547 49),Z7144,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3575⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5139 u102 102),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1894,(R Z6370 u88 88),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z7503 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4432 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1191,(R Z5589 u102 102),Z1191,Z1191⟩,⟨(R u44 Z2152 44),Z6699,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3166 127),Z7651,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4806,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1402,Z1402⟩,⟨(R Z2371 u48 48),(R Z7082 u88 88),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3345,(R Z7817 u118 118),Z3345,Z3345⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4993 u76 76) u102 102),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1606,Z5995,Z1606,Z1606⟩,⟨(R u113 Z2623 113),(R Z7172 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨Z960,(R Z5162 u102 102),Z960,Z960⟩,⟨Z1936,Z6415,Z1936,Z1936⟩,⟨Z2902,(R Z7522 u88 88),Z2902,Z2902⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z985 18),Z5265,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2033,Z6523,Z2033,Z2033⟩,⟨(R u113 Z2958 113),(R (R Z7550 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4568 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z5661 u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2188 u108 108),Z6772,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3225 u118 118),Z7691,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4863 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1469,(R (R Z5787 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u49 Z2509 49),Z7107,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3456⟩,⟨⟨(R u15 Z731 15),(R (R Z5026 u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2698 u100 100) u124 124),Z7379,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4038,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5296 u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2109,Z6579,Z2109,Z2109⟩,⟨Z3018,Z7581,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R Z4738 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R (R Z5710 u36 36) u100 100),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u44 Z2258 44),Z6821,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3250 127),Z7731,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z567,Z4893,Z567,Z567⟩,⟨(R u26 Z1501 26),(R (R Z5816 u102 102) u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2534 113),Z7125,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨(R u79 Z754 79),(R Z5093 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),Z6291,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2777 u22 22),Z7471,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R (R Z5467 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u44 Z2140 44),Z6639,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3124,Z7635,Z3124,Z3124⟩⟩,⟨⟨Z378,Z4762,Z378,Z378⟩,⟨Z1389,(R Z5736 u124 124),Z1389,Z1389⟩,⟨(R Z2347 u111 111),Z6882,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3294 127),(R Z7768 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1541 86),Z5915,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7155,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5147,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,(R Z6386 u88 88),Z1917,Z1917⟩,⟨Z2855,(R Z7508 u88 88),Z2855,Z2855⟩,Z3799⟩⟩,⟨⟨⟨Z179,Z4502,Z179,Z179⟩,⟨Z1201,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1201,Z1201⟩,⟨Z2156,Z6707,Z2156,Z2156⟩,⟨Z3195,Z7664,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4828 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1407 26),(R (R Z5765 u36 36) u100 100),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2380,(R Z7086 u88 88),Z2380,Z2380⟩,⟨Z3359,(R Z7830 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z703,(R (R Z5003 u76 76) u102 102),Z703,Z703⟩,⟨Z1630,Z6006,Z1630,Z1630⟩,⟨(R u113 Z2634 113),(R Z7310 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨Z967,Z5167,Z967,Z967⟩,⟨Z1977,(R Z6442 u118 118),Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7528 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3978,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R (R Z5270 u36 36) u100 100),Z1004,Z1004⟩,⟨(R (R Z2051 u36 36) u48 48),Z6535,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u26 Z2978 26),(R Z7556 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),(R (R Z4586 u36 36) u100 100),(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨(R u26 Z1292 26),(R (R Z5669 u36 36) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2229,(R Z6794 u88 88),Z2229,Z2229⟩,⟨(R u63 Z3232 63),Z7698,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4868 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R Z5795 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z7111,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3465⟩,⟨⟨(R u15 Z737 15),(R Z5030 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1735 u36 36),Z6147,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2707 49),Z7396,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4072 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u86 Z1053 86),(R Z5441 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2116,(R Z6594 u118 118),Z2116,Z2116⟩,⟨(R u63 Z3025 63),(R Z7595 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4742 u76 76) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,(R (R (R Z5715 u36 36) u100 100) u124 124),Z1362,Z1362⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z7746 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4910 u76 76),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u26 Z1507 26),(R Z5826 u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2538 113),Z7130,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3542⟩,⟨⟨(R u15 Z761 15),(R (R Z5117 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1812 u100 100),Z6338,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2814 63),(R Z7493 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4242,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R (R Z5472 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,Z6659,Z2144,Z2144⟩,⟨(R u127 Z3151 127),Z7642,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z386,Z4773,Z386,Z386⟩,⟨Z1394,(R Z5750 u124 124),Z1394,Z1394⟩,⟨Z2357,Z7057,Z2357,Z2357⟩,⟨Z3317,Z7778,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4964 u76 76) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5975 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7160,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3596⟩,⟨⟨(R Z938 u17 17),(R (R Z5151 u36 36) u100 100),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z1922 u102 102),(R (R Z6395 u88 88) u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2872,(R Z7512 u88 88),Z2872,Z2872⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4518 u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1208 u22 22),(R (R (R Z5615 u36 36) u100 100) u124 124),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2170,Z6735,Z2170,Z2170⟩,⟨Z3200,(R Z7671 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),(R Z4840 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R (R Z5769 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2393,(R Z7091 u88 88),Z2393,Z2393⟩,⟨Z3395,Z7841,Z3395,Z3395⟩⟩,⟨⟨Z709,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z709,Z709⟩,⟨(R Z1653 u88 88),Z6018,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2665,(R (R Z7318 u88 88) u118 118),Z2665,Z2665⟩,Z3644⟩,⟨⟨(R u18 Z972 18),(R Z5185 u124 124),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2004,Z6459,Z2004,Z2004⟩,⟨(R u49 Z2920 49),(R Z7532 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28551 ok28551)
