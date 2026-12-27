import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s24125 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113260637192270) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 1135001672419639340) (lf 31339370061833) (lf 31339370061833)) (node (lf 8929188018558074372242) (lf 7305739390291907379208) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1007735) (lf 7248609328) (lf 1007735) (lf 1007735))) (node (node (lf 11611119755) (lf 6862972500923845558288) (lf 11611119755) (lf 11611119755)) (node (lf 3288703017) (lf 860280997248581652) (lf 3288703017) (lf 3288703017)) (node (lf 1826911) (lf 801722104780570644) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 6979928132) (lf 3178801) (lf 3178801))) (node (node (lf 954848892909928580) (lf 981901273039798296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 105015306240048) (lf 3825655849) (lf 3825655849)) (node (lf 68726792478765) (lf 828760191729549348) (lf 68726792478765) (lf 68726792478765)) (lf 3482023)) (node (node (lf 1826977) (lf 9297933724652820332584) (lf 1826977) (lf 1826977)) (node (lf 138551150198940) (lf 1098993770618060882) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121147479) (lf 118758664699946) (lf 8121147479) (lf 8121147479)) (lf 963877533110681628))) (node (node (node (lf 1597587) (lf 138551552344160) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 9298113871936450363438) (lf 102816082665643) (lf 102816082665643)) (node (lf 12544308438262509764628) (lf 74773770567688) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1958079) (lf 118759202029618) (lf 1958079) (lf 1958079))) (node (node (lf 5301723147) (lf 9298140877041540218896) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322978) (lf 105013293449236) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925349) (lf 891794094777991188) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 118760544108614) (lf 3522881) (lf 3522881))) (node (node (lf 10330428900450345598996) (lf 7822176177757792567324) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16644513974) (lf 1004411580500721714) (lf 16644513974) (lf 16644513974)) (node (lf 16040943791) (lf 1098979471933243428) (lf 16040943791) (lf 16040943791)) (lf 3539327)) (node (node (lf 270361) (lf 8855392010868080934952) (lf 270361) (lf 270361)) (node (lf 614467) (lf 666607516205088776) (lf 614467) (lf 614467)) (node (lf 13872528070710259417144) (lf 1098997067743658026) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080956280485314600))) (node (node (node (lf 10134560903) (lf 6346382602065745772560) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1080966172667281466) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311441649815) (lf 828743699055018004) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 891813887463702584) (lf 3187075) (lf 3187075))) (node (node (lf 1225005489071464456) (lf 783718697226534936) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 7852236857) (lf 12818350116) (lf 7852236857) (lf 7852236857)) (node (lf 7852597349) (lf 118757188796436) (lf 7852597349) (lf 7852597349)) (node (lf 3162451) (lf 14496399464) (lf 3162451) (lf 3162451))) (node (node (lf 12550627467) (lf 8043564128240474112028) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 105015709335608) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846332147) (lf 118760543928356) (lf 16846332147) (lf 16846332147)) (lf 963877532305375248)) (node (node (lf 1368103) (lf 8043564137036567134252) (lf 1368103) (lf 1368103)) (node (lf 7047012421) (lf 74772964999176) (lf 7047012421) (lf 7047012421)) (node (lf 8389615707) (lf 101161244229680) (lf 8389615707) (lf 8389615707)) (lf 94568939520044))) (node (node (node (lf 92918464454789) (lf 7895963147455695224848) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 105012487553032) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357961242) (lf 828743699055116308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 972886383780216892) (lf 3522845) (lf 3522845))) (node (node (lf 12013756563) (lf 1116987273641295896) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968597014) (lf 860288695038050342) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16577781959) (lf 118758664650788) (lf 16577781959) (lf 16577781959)) (lf 3473761)) (node (node (lf 10805813397) (lf 9150566931048665137180) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860061) (lf 12818645060) (lf 68723570860061) (lf 68723570860061)) (node (lf 112434676557187077582389332) (lf 828753594659766310) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 107214866432024)) (node (node (lf 1384489) (lf 8855274919476792344620) (lf 1384489) (lf 1384489)) (node (lf 1695889) (lf 74771354484744) (lf 1695889) (lf 1695889)) (node (lf 70926889492573) (lf 118760543928368) (lf 70926889492573) (lf 70926889492573)) (lf 1116988376039227438)))) (node (node (node (node (lf 1106053) (lf 116561319559252) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678565896) (lf 7822239238048180518958) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132995625029) (lf 828737104401334280) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105591) (lf 846774591044419634) (lf 2105591) (lf 2105591))) (node (node (lf 1187973) (lf 783705506442493968) (lf 1187973) (lf 1187973)) (node (lf 3288670225) (lf 860288693830090772) (lf 3288670225) (lf 3288670225)) (node (lf 778319) (lf 828743700263141396) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 1098993765584617540) (lf 3424567) (lf 3424567))) (node (node (lf 3691192343) (lf 981902372551442456) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 122608163455024) (lf 66524279136281) (lf 66524279136281)) (node (lf 13429788193594314407980) (lf 118759201587236) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3252619)) (node (node (lf 1826971) (lf 8043564134837543878696) (lf 1826971) (lf 1826971)) (node (lf 1564847) (lf 134155385634932) (lf 1564847) (lf 1564847)) (node (lf 16712130791) (lf 801734196724121642) (lf 16712130791) (lf 16712130791)) (lf 1116999920441557020))) (node (node (node (lf 4630585349) (lf 702640708586242064) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 1080959575597514798) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704738771093) (lf 891787499184635912) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658067553) (lf 846777889579302968) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745239183) (lf 9150666003643397701648) (lf 11745239183) (lf 11745239183)) (node (lf 4094107699) (lf 122606686879780) (lf 4094107699) (lf 4094107699)) (node (lf 1925351) (lf 81370840334356) (lf 1925351) (lf 1925351)) (node (lf 3260741) (lf 108858899759174) (lf 3260741) (lf 3260741))) (node (node (lf 1269787) (lf 9150341751067296202780) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 105015306682418) (lf 1531963) (lf 1531963)) (node (lf 8855513644349823500462) (lf 118759872757796) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 756683904920084496)) (node (node (lf 794657) (lf 981877084186689576) (lf 794657) (lf 794657)) (node (lf 11953940565910645915652) (lf 666607518889443336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905775325369) (lf 97861098684464) (lf 136905775325369) (lf 136905775325369)) (lf 1134999476013858856))) (node (node (node (lf 13355835527) (lf 7895909104260166680592) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 1080980466318442580) (lf 59927477755949) (lf 59927477755949)) (node (lf 9076798001593970114710) (lf 945837291111481364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326211) (lf 118759604584504) (lf 3326211) (lf 3326211))) (node (node (lf 10805715081) (lf 92365419511832) (lf 10805715081) (lf 10805715081)) (node (lf 4093943829) (lf 115461539381284) (lf 4093943829) (lf 4093943829)) (node (lf 7315693637) (lf 1098959680724336660) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 134148204101736) (lf 3424597) (lf 3424597))) (node (node (lf 1286173) (lf 9297942725255005323292) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029098) (lf 122608163520572) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577880243) (lf 1098987168514752548) (lf 16577880243) (lf 16577880243)) (lf 1080971122617221136)) (node (node (lf 100617059377319) (lf 9297942734051098345516) (lf 100617059377319) (lf 100617059377319)) (node (lf 180326886850568) (lf 747672308155727880) (lf 180326886850568) (lf 180326886850568)) (node (lf 16980599019) (lf 103358656905264) (lf 16980599019) (lf 16980599019)) (lf 1080958476085649452))) (node (node (node (lf 92368171745412) (lf 9150341744470226436112) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 1004403881100640264) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 137453853434010) (lf 81368826904596) (lf 137453853434010) (lf 137453853434010)) (node (lf 3522847) (lf 945859282820808764) (lf 3522847) (lf 3522847))) (node (node (lf 1220629) (lf 95663954444312) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1004411579695415334) (lf 101717107859607) (lf 101717107859607)) (node (lf 8121032807) (lf 97859890708516) (lf 8121032807) (lf 8121032807)) (lf 3162467)) (node (node (lf 846764701413228692) (lf 1134992876326617116) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4094009373) (lf 134153237332036) (lf 4094009373) (lf 4094009373)) (node (lf 139104933028069) (lf 6936777503711955402790) (lf 139104933028069) (lf 139104933028069)) (lf 119859854393368)) (node (node (lf 57727112241189) (lf 8855364991469339918380) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 74773770403848) (lf 1728595) (lf 1728595)) (node (lf 68726792364093) (lf 14496120880) (lf 68726792364093) (lf 68726792364093)) (lf 981884785264377910)))) (node (node (node (node (lf 1597573) (lf 1117010368419266646) (lf 1597573) (lf 1597573)) (node (lf 11342758024) (lf 8855274920576303972398) (lf 11342758024) (lf 11342758024)) (node (lf 46734814781461) (lf 846751501300236296) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 891810587452407858) (lf 2056439) (lf 2056439))) (node (node (lf 11611119749) (lf 7896026197850478526480) (lf 11611119749) (lf 11611119749)) (node (lf 1466419) (lf 105013293121556) (lf 1466419) (lf 1466419)) (node (lf 1585337444088922204) (lf 828743702544842772) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3391803) (lf 134154915053636) (lf 3391803) (lf 3391803))) (node (node (lf 14429642899) (lf 1135026961187029016) (lf 14429642899) (lf 14429642899)) (node (lf 3825541145) (lf 14966128688) (lf 3825541145) (lf 3825541145)) (node (lf 7584211023) (lf 846777889042399268) (lf 7584211023) (lf 7584211023)) (lf 3506553)) (node (node (lf 1564815) (lf 9297942731852075089960) (lf 1564815) (lf 1564815)) (node (lf 1441184869865881632) (lf 134153237332072) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16577880247) (lf 846770195682263082) (lf 16577880247) (lf 16577880247)) (lf 878296496611885096))) (node (node (node (lf 1122437) (lf 819734300642705424) (lf 1122437) (lf 1122437)) (node (lf 8633859947400709554314) (lf 9298239972726016966702) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134154714497172) (lf 118756383358984) (lf 134154714497172) (lf 134154714497172)) (node (lf 1056889) (lf 846777892263657528) (lf 1056889) (lf 1056889))) (node (node (lf 13892706439) (lf 783712100156669976) (lf 13892706439) (lf 13892706439)) (node (lf 4094058533) (lf 105015306240036) (lf 4094058533) (lf 4094058533)) (node (lf 1990891) (lf 891794097059708948) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 118761349414994) (lf 3457353) (lf 3457353))) (node (node (lf 6107144219) (lf 6862963500321660567580) (lf 6107144219) (lf 6107144219)) (node (lf 11585104750433446281242) (lf 1004406083345154104) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 13577380161132323242032) (lf 1098981670956531748) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 878296495001272336)) (node (node (lf 319523) (lf 1116985074618466344) (lf 319523) (lf 319523)) (node (lf 47834057990151) (lf 74770012209160) (lf 47834057990151) (lf 47834057990151)) (node (lf 141303956054201) (lf 97863783039024) (lf 141303956054201) (lf 141303956054201)) (lf 878301994438541356))) (node (node (node (lf 7305658333200028598407) (lf 9150287701274697891856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1117012562409160794) (lf 1433647) (lf 1433647)) (node (lf 136354006221012) (lf 81371108507668) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326229) (lf 1098979471933538360) (lf 3326229) (lf 3326229))) (node (node (lf 5570207763) (lf 783720896249823256) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950966112292) (lf 12818645028) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 6778560549) (lf 846767993437601828) (lf 6778560549) (lf 6778560549)) (lf 3539287)) (node (node (lf 10478164982626875818004) (lf 8855274910680699322396) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1548349) (lf 1099000917242314812) (lf 1548349) (lf 1548349)) (node (lf 9224480056519836713138) (lf 14496366628) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1135014318145765392)) (node (node (lf 127004935774343) (lf 8043600165833586163756) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695823) (lf 747672311913824264) (lf 1695823) (lf 1695823)) (node (lf 16846315707) (lf 1098981670956531760) (lf 16846315707) (lf 16846315707)) (lf 1135001675037114412))) (node (node (node (lf 5033517067) (lf 6862963493724590800912) (lf 5033517067) (lf 5033517067)) (node (lf 3288719405) (lf 122610043125768) (lf 3288719405) (lf 3288719405)) (node (lf 68725718605909) (lf 81370840170516) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309861) (lf 103361341521980) (lf 3309861) (lf 3309861))) (node (node (lf 5704491029) (lf 954863182198259736) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 1099000915765919782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108807751488355205487820840) (lf 108856349163556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211625)) (node (node (lf 221207) (lf 6862963506918730334248) (lf 221207) (lf 221207)) (node (lf 8389107741) (lf 122608834805830) (lf 8389107741) (lf 8389107741)) (node (lf 1135043461982863588) (lf 9002857875967457067046) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 138551552344088)) (node (node (lf 57728185999399) (lf 9298113870836938735660) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 7305712368694143107080) (lf 133605092925651) (lf 133605092925651)) (node (lf 141304224719037) (lf 115455969345584) (lf 141304224719037) (lf 141304224719037)) (lf 1116999922186387510)))) (node (node (node (node (lf 1597575) (lf 131954482479200) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 7896161322331974303790) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045589) (lf 846751503716155400) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023663) (lf 1098976173398458418) (lf 2023663) (lf 2023663))) (node (node (lf 774704907479498884) (lf 8855391997673941401616) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 133603213631667) (lf 118760074805268) (lf 133603213631667) (lf 133603213631667)) (node (lf 876645) (lf 846758099980615700) (lf 876645) (lf 876645)) (node (lf 3408193) (lf 134148204068932) (lf 3408193) (lf 3408193))) (node (node (lf 963870385950048390) (lf 1117024657037197336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639513) (lf 860290894866645042) (lf 8120639513) (lf 8120639513)) (node (lf 16175194343) (lf 118759604289572) (lf 16175194343) (lf 16175194343)) (lf 3416479)) (node (node (lf 2214830097) (lf 8855274917277769089064) (lf 2214830097) (lf 2214830097)) (node (lf 1441222253261226016) (lf 6272559592575707807752) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 2039929) (lf 891806191687614506) (lf 2039929) (lf 2039929)) (lf 927848736896958504))) (node (node (node (lf 2617319431) (lf 1080943082922508304) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 954863183003811894) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 74774039298056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050873) (lf 101162049634360) (lf 17249050873) (lf 17249050873))) (node (node (lf 1224996691971784712) (lf 85768349646872) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7852154917) (lf 122607894986788) (lf 7852154917) (lf 7852154917)) (node (lf 1990819) (lf 945837292588253204) (lf 1990819) (lf 1990819)) (node (lf 3359055) (lf 1098993765584699474) (lf 3359055) (lf 3359055))) (node (node (lf 12550643867) (lf 8855211860285916020764) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 122607895134264) (lf 138001394393267) (lf 138001394393267)) (node (lf 8255348851) (lf 6174572580) (lf 8255348851) (lf 8255348851)) (lf 837759150552727568)) (node (node (lf 1400995) (lf 9298275998224501112872) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 74771354386440) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1121531563521802424) (lf 891813885987192880) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 954870334929666092))) (node (node (node (lf 1677860873) (lf 6715371526736136437776) (lf 1677860873) (lf 1677860873)) (node (lf 11142328842871013457934) (lf 1135039055815114848) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1794139) (lf 6936741465019331723284) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 118759872823356) (lf 3490073) (lf 3490073))) (node (node (lf 12013707411) (lf 963864884028997656) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 134153237332004) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047274535) (lf 91266713174052) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 10478164998020239958036) (lf 8855392004271011168284) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8389107771) (lf 14965882948) (lf 8389107771) (lf 8389107771)) (node (lf 68727597867093) (lf 7248511012) (lf 68727597867093) (lf 68727597867093)) (lf 107213926793240)) (node (node (lf 8486322024707362447522) (lf 9297978762848117375020) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893165199) (lf 765686710691774472) (lf 13893165199) (lf 13893165199)) (node (lf 9298289549712696230074) (lf 6174572592) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 981880387217866798))) (node (node (node (lf 11476787339) (lf 8855211853688846254096) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 122604674187272) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332555767837) (lf 801722102096216084) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162411) (lf 118760543928388) (lf 3162411) (lf 3162411))) (node (node (lf 85771907383428) (lf 954865381221548056) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 122606955561002) (lf 1515577) (lf 1515577)) (node (lf 7181262891) (lf 6174408740) (lf 7181262891) (lf 7181262891)) (lf 3309933)) (node (node (lf 1319067) (lf 8043555127638289121320) (lf 1319067) (lf 1319067)) (node (lf 139100906021021) (lf 1099000917913403462) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135043461982748884) (lf 801734195516145706) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 783715955829489692)) (node (node (lf 57727649128485) (lf 9298122878036193493036) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361377491) (lf 801715507710803976) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754468946108) (lf 14496399408) (lf 140754468946108) (lf 140754468946108)) (lf 107214866743354))))) (node (node (node (node (node (lf 90119) (lf 113262784675918) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 9150666019036560490540) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929206032956583854226) (lf 828737103193374728) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 974959) (lf 134148204068912) (lf 974959) (lf 974959))) (node (node (lf 1286283) (lf 7822203192758487072784) (lf 1286283) (lf 1286283)) (node (lf 26941055115281) (lf 105013292957716) (lf 26941055115281) (lf 26941055115281)) (node (lf 794719) (lf 9002812830075578630164) (lf 794719) (lf 794719)) (node (lf 3277107) (lf 118761349333060) (lf 3277107) (lf 3277107))) (node (node (lf 116558702747780) (lf 116554675683352) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825655833) (lf 122607492284464) (lf 3825655833) (lf 3825655833)) (node (lf 68727060930605) (lf 846774590507466788) (lf 68727060930605) (lf 68727060930605)) (lf 3506545)) (node (node (lf 1269911) (lf 6715398561528040243240) (lf 1269911) (lf 1269911)) (node (lf 138551150084252) (lf 14967046248) (lf 138551150084252) (lf 138551150084252)) (node (lf 8121147447) (lf 93465468076074) (lf 8121147447) (lf 8121147447)) (lf 89620667432988))) (node (node (node (lf 7158066364012550996100) (lf 1117024662070427760) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 8855401021365870575662) (lf 96218878664843) (lf 96218878664843)) (node (lf 134704738771155) (lf 74774039003144) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445859000902036996286) (lf 1098997068280528946) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301985295) (lf 1080943082923098128) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 1098983322371915796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990885) (lf 945837291111743508) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 118760544206918) (lf 3547567) (lf 3547567))) (node (node (lf 10330428896601853558792) (lf 8043537106642709839900) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136351858475176) (lf 118760075051058) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040911055) (lf 103358656905252) (lf 16040911055) (lf 16040911055)) (lf 107212047581200)) (node (node (lf 6509830169) (lf 9150539916047970631720) (lf 6509830169) (lf 6509830169)) (node (lf 680003) (lf 7305577260705321746440) (lf 680003) (lf 680003)) (node (lf 13872528070710125199416) (lf 1098971775352274986) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080971124227833896))) (node (node (node (lf 11208302727) (lf 6420169578360718196752) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 1080977167783559246) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061571270) (lf 846758097832935444) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 891813888269008952) (lf 3219847) (lf 3219847))) (node (node (lf 9731956873) (lf 819747494782369816) (lf 9731956873) (lf 9731956873)) (node (lf 3825508373) (lf 14965833764) (lf 3825508373) (lf 3825508373)) (node (lf 7047258181) (lf 81370840530964) (lf 7047258181) (lf 7047258181)) (node (lf 3227987) (lf 134154915053672) (lf 3227987) (lf 3227987))) (node (node (lf 14698111115) (lf 783712103512260636) (lf 14698111115) (lf 14698111115)) (node (lf 138001260109979) (lf 122607895380024) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443662547) (lf 108857825738788) (lf 16443662547) (lf 16443662547)) (lf 981891930814890000)) (node (node (lf 30239724216359) (lf 783720899605282860) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294601) (lf 74773770305544) (lf 4765294601) (lf 4765294601)) (node (lf 8389615675) (lf 101162049536048) (lf 8389615675) (lf 8389615675)) (lf 107213927219244))) (node (node (node (lf 756683911430455428) (lf 8043537100045640073232) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 122604673597448) (lf 131403384971407) (lf 131403384971407)) (node (lf 137453853434066) (lf 846758097833033748) (lf 137453853434066) (lf 137453853434066)) (node (lf 3359007) (lf 891816087292264508) (lf 3359007) (lf 3359007))) (node (node (lf 14161240211) (lf 1135001672419213336) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1004403883113906214) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577781927) (lf 93464662720548) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 103914654638229) (lf 9298140883638609985564) (lf 103914654638229) (lf 103914654638229)) (node (lf 499757) (lf 14966128708) (lf 499757) (lf 499757)) (node (lf 139104933028083) (lf 846767993437683750) (lf 139104933028083) (lf 139104933028083)) (lf 113262784528408)) (node (node (lf 26940786663461) (lf 9150422824656682041388) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174932113) (lf 891787497708060680) (lf 16174932113) (lf 16174932113)) (node (lf 68727329366109) (lf 108858631045168) (lf 68727329366109) (lf 68727329366109)) (lf 1116999921649516590)))) (node (node (node (node (lf 1138821) (lf 117658683703382) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 8855256906177794457646) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045651) (lf 828737105206640648) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105583) (lf 972880885550907442) (lf 2105583) (lf 2105583))) (node (node (lf 11611119761) (lf 8855220860888101011472) (lf 11611119761) (lf 11611119761)) (node (lf 7583703081) (lf 1004403881905946644) (lf 7583703081) (lf 7583703081)) (node (lf 1827035) (lf 972878684514353172) (lf 1827035) (lf 1827035)) (node (lf 3506487) (lf 14496268356) (lf 3506487) (lf 3506487))) (node (node (lf 5838675991) (lf 117654187327512) (lf 5838675991) (lf 5838675991)) (node (lf 466985) (lf 12818350128) (lf 466985) (lf 466985)) (node (lf 13429788191944845590572) (lf 97863514603556) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375481)) (node (node (lf 1237135) (lf 783718700582027304) (lf 1237135) (lf 1237135)) (node (lf 4094107697) (lf 14966128732) (lf 4094107697) (lf 4094107697)) (node (lf 16712130775) (lf 828755794891046954) (lf 16712130775) (lf 16712130775)) (lf 1134996726765027356))) (node (node (node (lf 2483200005) (lf 756683904919994384) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 1116988373153349678) (lf 129205167055019) (lf 129205167055019)) (node (lf 134154915848402) (lf 891787500258377736) (lf 134154915848402) (lf 134154915848402)) (node (lf 1056893) (lf 7305757431078695960632) (lf 1056893) (lf 1056893))) (node (node (lf 11745222795) (lf 9298239956233342550032) (lf 11745222795) (lf 11745222795)) (node (lf 3825623077) (lf 105014769303588) (lf 3825623077) (lf 3825623077)) (node (lf 1990887) (lf 81371108769812) (lf 1990887) (lf 1990887)) (node (lf 3293509) (lf 1098987168515031110) (lf 3293509) (lf 3293509))) (node (node (lf 1946378259) (lf 9297915703657241051164) (lf 1946378259) (lf 1946378259)) (node (lf 32439015923739) (lf 122607492726834) (lf 32439015923739) (lf 32439015923739)) (node (lf 1974385) (lf 103360267517988) (lf 1974385) (lf 1974385)) (lf 756694357259911184)) (node (node (lf 10805813393) (lf 8855419032465845207080) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 9002677715489687502856) (lf 1630279) (lf 1630279)) (node (lf 141303956283609) (lf 118759201587248) (lf 141303956283609) (lf 141303956283609)) (lf 783720904101576748))) (node (node (node (lf 11208417415) (lf 8043483056850111528976) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 1135023662652194900) (lf 59927477723173) (lf 59927477723173)) (node (lf 136903762043093) (lf 118757188206612) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375377) (lf 118759604682808) (lf 3375377) (lf 3375377))) (node (node (lf 1187977) (lf 1080956277062172696) (lf 1187977) (lf 1187977)) (node (lf 7852236837) (lf 14497079332) (lf 7852236837) (lf 7852236837)) (node (lf 7315693605) (lf 1098959680724369428) (lf 7315693605) (lf 7315693605)) (lf 3359063)) (node (node (lf 51129237069845) (lf 7822239228152575868956) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150620029082) (lf 1004411581171810364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846315731) (lf 6174621732) (lf 16846315731) (lf 16846315731)) (lf 1116982327450206224)) (node (node (lf 96218610196615) (lf 7600878308063751618604) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 6789149491433807593480) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980599003) (lf 118759872757808) (lf 16980599003) (lf 16980599003)) (lf 1080971124496269356))) (node (node (node (lf 92368641532038) (lf 9297915697060171284496) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664227982) (lf 105012487815176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555817045) (lf 945837291111579668) (lf 53332555817045) (lf 53332555817045)) (node (lf 3178789) (lf 118759873118268) (lf 3178789) (lf 3178789))) (node (node (lf 1946361877) (lf 1080959575597105176) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669479) (lf 122610043371558) (lf 135802102669479) (lf 135802102669479)) (node (lf 8121098345) (lf 101158828245028) (lf 8121098345) (lf 8121098345)) (lf 3228003)) (node (node (lf 270363) (lf 9298275991627431346204) (lf 270363) (lf 270363)) (node (lf 8389107757) (lf 134155384815684) (lf 8389107757) (lf 8389107757)) (node (lf 139104933028053) (lf 828753597881057318) (lf 139104933028053) (lf 139104933028053)) (lf 13087014936)) (node (node (lf 26940786663433) (lf 954857685445673004) (lf 26940786663433) (lf 26940786663433)) (node (lf 102157552558725185994768402) (lf 74774038839304) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 114852675792889672658419772) (lf 118761349333040) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 100066497658934)))) (node (node (node (node (lf 1138823) (lf 119857706958938) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 9150422825756193669166) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158293) (lf 7305757404690416893960) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056431) (lf 118759201734706) (lf 2056431) (lf 2056431))) (node (node (lf 1286277) (lf 8855256889685120040976) (lf 1286277) (lf 1286277)) (node (lf 3959873587) (lf 122605479165972) (lf 3959873587) (lf 3959873587)) (node (lf 12987084341976450695200) (lf 846758098370002964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3506491) (lf 6980075588) (lf 3506491) (lf 3506491))) (node (node (lf 12282159239) (lf 131948912312344) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 134153237332016) (lf 8120639513) (lf 8120639513)) (node (lf 7584210991) (lf 101159633616932) (lf 7584210991) (lf 7584210991)) (lf 3539321)) (node (node (lf 1826959) (lf 8855256902879259574312) (lf 1826959) (lf 1826959)) (node (lf 1441222253529727024) (lf 134155384815720) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16577781975) (lf 9002857878166480322602) (lf 16577781975) (lf 16577781975)) (lf 783718705078321192))) (node (node (node (lf 10000343173) (lf 954842291477086224) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 9298276001523035996206) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134154915848340) (lf 118756383457288) (lf 134154915848340) (lf 134154915848340)) (node (lf 8657969249) (lf 891813885987291192) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892968591) (lf 954848888546885656) (lf 13892968591) (lf 13892968591)) (node (lf 4094058517) (lf 122607492284452) (lf 4094058517) (lf 4094058517)) (node (lf 1925315) (lf 9002902902068126203924) (lf 1925315) (lf 1925315)) (node (lf 3162443) (lf 118761349546066) (lf 3162443) (lf 3162443))) (node (node (lf 6107389979) (lf 7822194192156302082076) (lf 6107389979) (lf 6107389979)) (node (lf 11585104750433446215706) (lf 105015709040696) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 13577380161132323209264) (lf 108856349327396) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 878297594512916496)) (node (node (lf 352291) (lf 1134999473396383784) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 801715503818375176) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153058410315284696) (lf 1098976173398310960) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 837764099630121004))) (node (node (node (lf 1122313) (lf 9297861653864642740240) (lf 1122313) (lf 1122313)) (node (lf 26941189349415) (lf 1135026961187078234) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354006221012) (lf 1098959680723779604) (lf 136354006221012) (lf 136354006221012)) (node (lf 3375385) (lf 101162318364728) (lf 3375385) (lf 3375385))) (node (node (lf 5570453523) (lf 819749693805658136) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966112276) (lf 14966128676) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1999077) (lf 118758396182564) (lf 1999077) (lf 1999077)) (lf 3359067)) (node (node (lf 85837127663781805736280084) (lf 9297996768450533867548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499771) (lf 108864469516356) (lf 499771) (lf 499771)) (node (lf 2007157) (lf 14496399396) (lf 2007157) (lf 2007157)) (lf 107212852920344)) (node (node (lf 100617059360903) (lf 819749696624312364) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 9002758780282980319240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250203) (lf 108856349327408) (lf 16846250203) (lf 16846250203)) (lf 1135014320024813612))) (node (node (node (lf 1171595) (lf 7822194185559232315408) (lf 1171595) (lf 1171595)) (node (lf 26941189365777) (lf 122604674056200) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133398294557) (lf 81371108605972) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326245) (lf 1098981670956793916) (lf 3326245) (lf 3326245))) (node (node (lf 83418980732527781374738436) (lf 100062001020952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 860285396771553322) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925227) (lf 4966449188) (lf 1925227) (lf 1925227)) (lf 3178861)) (node (node (lf 221199) (lf 7600833269868454576168) (lf 221199) (lf 221199)) (node (lf 68723570745373) (lf 108864469794886) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135043461982863572) (lf 118758396723238) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 756694358065217564)) (node (node (lf 57727112241161) (lf 963864884700430380) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211795902611) (lf 972875385174114312) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754468946164) (lf 1098993765584617520) (lf 140754468946164) (lf 140754468946164)) (lf 1135007172595253302)))) (node (node (node (node (lf 1204363) (lf 136350381572192) (lf 1204363) (lf 1204363)) (node (lf 25841543503883) (lf 954858784957300782) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135043605) (lf 846751503984590856) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023647) (lf 891810589734125618) (lf 2023647) (lf 2023647))) (node (node (lf 1171471) (lf 9298113855443775946768) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 105013293318164) (lf 133602945163411) (lf 133602945163411)) (node (lf 876647) (lf 846758100785922068) (lf 876647) (lf 876647)) (node (lf 3440961) (lf 134148204101700) (lf 3440961) (lf 3440961))) (node (node (lf 31337759285257) (lf 6346436651858344083484) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 105015306387506) (lf 66524279021593) (lf 66524279021593)) (node (lf 16175194319) (lf 101161244229668) (lf 16175194319) (lf 16175194319)) (lf 3359103)) (node (node (lf 270365) (lf 9150422822457658785832) (lf 270365) (lf 270365)) (node (lf 1597507) (lf 666607514862911496) (lf 1597507) (lf 1597507)) (node (lf 66528440393833) (lf 891806191956049962) (lf 66528440393833) (lf 66528440393833)) (lf 963877533915988008))) (node (node (node (lf 4764803079) (lf 1116971880478343184) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350187) (lf 8855401025763917086774) (lf 33538393350187) (lf 33538393350187)) (node (lf 12618104422856248573974) (lf 1098953083654569992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050865) (lf 101162318069816) (lf 17249050865) (lf 17249050865))) (node (node (lf 1225005488064806920) (lf 1080949679992307736) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 7852154901) (lf 105015977410596) (lf 7852154901) (lf 7852154901)) (node (lf 8929278100447367282850) (lf 9002956945263654748180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440975) (lf 115455969525842) (lf 3440975) (lf 3440975))) (node (node (lf 14698127515) (lf 9150359765465805717532) (lf 14698127515) (lf 14698127515)) (node (lf 103916399583387) (lf 1004418177973239864) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852679251) (lf 6979878948) (lf 7852679251) (lf 7852679251)) (lf 927848735286345744)) (node (node (lf 1466531) (lf 6715398563727063498796) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 891787497707962376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153058410315055288) (lf 101160036270128) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 963864889196724268))) (node (node (node (lf 2751602697) (lf 6862945479326081286160) (lf 2751602697) (lf 2751602697)) (node (lf 11142328842871013425166) (lf 1135043453861691488) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51133398278219) (lf 765693305077186580) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522841) (lf 103361072889916) (lf 3522841) (lf 3522841))) (node (node (lf 14161191059) (lf 981879282806915096) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 134155384815652) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 93461709930532) (lf 6912794663) (lf 6912794663)) (lf 3375457)) (node (node (lf 10537361557) (lf 9298113862040845713436) (lf 10537361557) (lf 10537361557)) (node (lf 4094124077) (lf 122609640030276) (lf 4094124077) (lf 4094124077)) (node (lf 8389599349) (lf 7248609316) (lf 8389599349) (lf 8389599349)) (lf 95668450738200)) (node (node (lf 8486285992611741450374) (lf 7822257251347178405932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714383) (lf 801715503818473480) (lf 16040714383) (lf 16040714383)) (node (lf 2072701) (lf 6979878960) (lf 2072701) (lf 2072701)) (lf 95668451147822))) (node (node (node (lf 11476885643) (lf 9150359758868735950864) (lf 11476885643) (lf 11476885643)) (node (lf 3288719377) (lf 105013292859412) (lf 3288719377) (lf 3288719377)) (node (lf 68725987057693) (lf 7305712375291212873748) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309867) (lf 108857825738820) (lf 3309867) (lf 3309867))) (node (node (lf 954848892909928580) (lf 102261024309272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466999) (lf 891817740988891178) (lf 466999) (lf 466999)) (node (lf 16040943787) (lf 6979715108) (lf 16040943787) (lf 16040943787)) (lf 3342701)) (node (node (lf 1319063) (lf 774711501327269928) (lf 1319063) (lf 1319063)) (node (lf 139100905906333) (lf 14966128714) (lf 139100905906333) (lf 139100905906333)) (node (lf 2023543) (lf 828755793683021866) (lf 2023543) (lf 2023543)) (lf 819744752848519196)) (node (node (lf 31338833158153) (lf 8855419034664868462636) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953375891) (lf 9002812823478508863496) (lf 120410953375891) (lf 120410953375891)) (node (lf 139105000128700) (lf 134154915053616) (lf 139105000128700) (lf 139105000128700)) (lf 1080971125435793466))))) (node (node (node (node (node (lf 155659) (lf 1080977173353726030) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 9298239971626505338924) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206034056095482002) (lf 7748461248061741924360) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14093889000144529899614) (lf 6936804531906789441586) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1417355) (lf 7895990169053459496976) (lf 1417355) (lf 1417355)) (node (lf 3288702993) (lf 860285395295158292) (lf 3288702993) (lf 3288702993)) (node (lf 778331) (lf 6936804515414115024916) (lf 778331) (lf 778331)) (node (lf 3424565) (lf 115454895603780) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 1080980466318344216) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 105015708942384) (lf 8120639543) (lf 8120639543)) (node (lf 110016824881924623630630956) (lf 97861098684452) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539313)) (node (node (lf 1269903) (lf 6862972514117985091624) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 14497079404) (lf 1564859) (lf 1564859)) (node (lf 7986667575) (lf 93465736511530) (lf 7986667575) (lf 7986667575)) (lf 107212853477404))) (node (node (node (lf 1409359877) (lf 1135039060579942512) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 981880382721572910) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311307530389) (lf 1098953083654275080) (lf 119311307530389) (lf 119311307530389)) (node (lf 8658067577) (lf 1098976173398753330) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956875) (lf 1116971880478933008) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376418857106) (lf 1099000914557960212) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876163) (lf 118757188468756) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 118760544239686) (lf 3178821) (lf 3178821))) (node (node (lf 10330428900450345598984) (lf 756690505747988508) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 122610043469874) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040911023) (lf 891816085010481188) (lf 16040911023) (lf 16040911023)) (lf 734172510832263184)) (node (node (lf 270353) (lf 9298113868637915480104) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 972858892499451912) (lf 1630403) (lf 1630403)) (node (lf 136905775554777) (lf 828760191729549360) (lf 136905775554777) (lf 136905775554777)) (lf 1116985077504344104))) (node (node (node (lf 13355786375) (lf 7600761199080276983824) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350181) (lf 981901273442500692) (lf 33538393350181) (lf 33538393350181)) (node (lf 9076798002144061571222) (lf 81368424153108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3285391) (lf 9002902921859335503928) (lf 3285391) (lf 3285391))) (node (node (lf 1187983) (lf 954855485616750616) (lf 1187983) (lf 1187983)) (node (lf 7852204069) (lf 108864469516324) (lf 7852204069) (lf 7852204069)) (node (lf 7047258149) (lf 1098959680724238356) (lf 7047258149) (lf 7047258149)) (node (lf 3277139) (lf 7248609372) (lf 3277139) (lf 3277139))) (node (node (lf 14698373275) (lf 8855220867485170778140) (lf 14698373275) (lf 14698373275)) (node (lf 138001260044443) (lf 1099000916973879352) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443662515) (lf 108858631045156) (lf 16443662515) (lf 16443662515)) (lf 89619862126608)) (node (node (lf 88859811084653856798556166) (lf 8855220876281263800364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047012361) (lf 74774038741000) (lf 7047012361) (lf 7047012361)) (node (lf 8255135803) (lf 101162317971504) (lf 8255135803) (lf 8255135803)) (lf 1080958476085461027))) (node (node (node (lf 79174032212100) (lf 756683908678221840) (lf 79174032212100) (lf 79174032212100)) (node (lf 855780147877691534) (lf 1004393985495842824) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122060489244826) (lf 81368424251412) (lf 122060489244826) (lf 122060489244826)) (node (lf 3473695) (lf 891816087560699964) (lf 3473695) (lf 3473695))) (node (node (lf 14161436819) (lf 927837185984806936) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 860290894061338662) (lf 101717107957911) (lf 101717107957911)) (node (lf 15503777959) (lf 93465468026916) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 12684894365) (lf 1080949679992864796) (lf 12684894365) (lf 12684894365)) (node (lf 499741) (lf 12818677828) (lf 499741) (lf 499741)) (node (lf 136905641320661) (lf 118758396264486) (lf 136905641320661) (lf 136905641320661)) (lf 117658683621400)) (node (node (lf 31338833174565) (lf 9297996777246626889772) (lf 31338833174565) (lf 31338833174565)) (node (lf 1974417) (lf 118756382998536) (lf 1974417) (lf 1974417)) (node (lf 68727329366077) (lf 108858899480624) (lf 68727329366077) (lf 68727329366077)) (lf 1135002774548742190)))) (node (node (node (node (lf 1204357) (lf 117660831187030) (lf 1204357) (lf 1204357)) (node (lf 101166412513416) (lf 9150404811357684154414) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995624981) (lf 828737105475076104) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105567) (lf 846774593460338738) (lf 2105567) (lf 2105567))) (node (node (lf 1286289) (lf 9150368766067990708240) (lf 1286289) (lf 1286289)) (node (lf 7583703057) (lf 860290892853379092) (lf 7583703057) (lf 7583703057)) (node (lf 1827031) (lf 828743701471100948) (lf 1827031) (lf 1827031)) (node (lf 3522871) (lf 14496366660) (lf 3522871) (lf 3522871))) (node (node (lf 5838921751) (lf 119853210615832) (lf 5838921751) (lf 5838921751)) (node (lf 466969) (lf 14965833776) (lf 466969) (lf 466969)) (node (lf 13429788193594314358828) (lf 97863783039012) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424633)) (node (node (lf 1564823) (lf 8855220874082240544808) (lf 1564823) (lf 1564823)) (node (lf 3825606689) (lf 134153237332060) (lf 3825606689) (lf 3825606689)) (node (lf 16712130743) (lf 972878685990748202) (lf 16712130743) (lf 16712130743)) (lf 774711505823563816))) (node (node (node (lf 4630683653) (lf 774698303697911824) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 1135002771931267118) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118761551708308) (lf 9002902895471056437256) (lf 118761551708308) (lf 118761551708308)) (node (lf 8658034801) (lf 972880885953560632) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892706443) (lf 756690501989793816) (lf 13892706443) (lf 13892706443)) (node (lf 3825623061) (lf 12818186276) (lf 3825623061) (lf 3825623061)) (node (lf 1892547) (lf 1098959680724041748) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 6980075594) (lf 3342661) (lf 3342661))) (node (node (lf 1946378251) (lf 6420241642551826022428) (lf 1946378251) (lf 1946378251)) (node (lf 67623924949035) (lf 105015306715186) (lf 67623924949035) (lf 67623924949035)) (node (lf 62129722695729) (lf 103361072824356) (lf 62129722695729) (lf 62129722695729)) (lf 878294295977984016)) (node (node (lf 10805805200) (lf 9150566937645734903848) (lf 10805805200) (lf 10805805200)) (node (lf 5839118407) (lf 747672307484622856) (lf 5839118407) (lf 5839118407)) (node (lf 141303956283577) (lf 97862709297200) (lf 141303956283577) (lf 141303956283577)) (lf 878297596391964716))) (node (node (node (lf 13355901063) (lf 702640713149677584) (lf 13355901063) (lf 13355901063)) (node (lf 12684992683) (lf 9298239993616737894484) (lf 12684992683) (lf 12684992683)) (node (lf 136354006221012) (lf 81370034765844) (lf 136354006221012) (lf 136354006221012)) (node (lf 3457297) (lf 118759604715576) (lf 3457297) (lf 3457297))) (node (node (lf 1319057) (lf 1116985074618007576) (lf 1319057) (lf 1319057)) (node (lf 7852236821) (lf 14967046180) (lf 7852236821) (lf 7852236821)) (node (lf 7852564549) (lf 91262686642212) (lf 7852564549) (lf 7852564549)) (lf 3424599)) (node (node (lf 51129505521685) (lf 7822257242551085383708) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150619963546) (lf 118760075132988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846315699) (lf 6979928100) (lf 16846315699) (lf 16846315699)) (lf 1116999919636250640)) (node (node (lf 127005338443943) (lf 7822239236948668891180) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 6936723444023752441864) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980598971) (lf 103361072824368) (lf 16980598971) (lf 16980598971)) (lf 1116987276527599660))) (node (node (node (lf 92368641532036) (lf 6420241635954756255760) (lf 92368641532036) (lf 92368641532036)) (node (lf 8781505959233624260750) (lf 122604673859592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057755) (lf 118757188304916) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195173) (lf 1098997068951617596) (lf 3195173) (lf 3195173))) (node (node (lf 46731190542357) (lf 1116988373152940056) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 122606687420454) (lf 100617327796375) (lf 100617327796375)) (node (lf 7584161833) (lf 103358119936036) (lf 7584161833) (lf 7584161833)) (lf 3260771)) (node (node (lf 270359) (lf 6420241649148895789096) (lf 270359) (lf 270359)) (node (lf 8389107741) (lf 108864469549126) (lf 8389107741) (lf 8389107741)) (node (lf 136905641205973) (lf 846767996390572070) (lf 136905641205973) (lf 136905641205973)) (lf 131954482479128)) (node (node (lf 57727649128487) (lf 8855392013067104190508) (lf 57727649128487) (lf 57727649128487)) (node (lf 102158438020455122562727954) (lf 1098953083654111240) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 114852675792889672658288700) (lf 115454895603760) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214598307894)))) (node (node (node (node (lf 1204359) (lf 119859854442586) (lf 1204359) (lf 1204359)) (node (lf 101166412513416) (lf 9297996778346138517550) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045637) (lf 846751501702889480) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056415) (lf 97863514751026) (lf 2056415) (lf 2056415))) (node (node (lf 1417349) (lf 8855274904083629555728) (lf 1417349) (lf 1417349)) (node (lf 92487031319406406267060242) (lf 1004411578487455764) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12987084341976450695200) (lf 846758098772656148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 134148203970628) (lf 3350935) (lf 3350935))) (node (node (lf 14429642887) (lf 136347495694360) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 134155384815664) (lf 3825541145) (lf 3825541145)) (node (lf 7449731119) (lf 891813885987192868) (lf 7449731119) (lf 7449731119)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 9150404808059149271080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1441222253529727008) (lf 134155384815724) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16577781943) (lf 93465468239914) (lf 16577781943) (lf 16577781943)) (lf 878297596123529256))) (node (node (node (lf 1220741) (lf 981863889643962384) (lf 1220741) (lf 1220741)) (node (lf 8633913991695749628042) (lf 837769592691966006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1098997065461956616) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 101160036368440) (lf 1056881) (lf 1056881))) (node (node (lf 7600842263877932630150) (lf 963856087935844376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236851) (lf 105015708942372) (lf 7852236851) (lf 7852236851)) (node (lf 1925283) (lf 972892978165727252) (lf 1925283) (lf 1925283)) (node (lf 3244363) (lf 1098997070428012626) (lf 3244363) (lf 3244363))) (node (node (lf 10537361555) (lf 7895981168451274506268) (lf 10537361555) (lf 10537361555)) (node (lf 103916399648939) (lf 122607895085112) (lf 103916399648939) (lf 103916399648939)) (node (lf 17181843694) (lf 115454224400420) (lf 17181843694) (lf 17181843694)) (lf 819744752043212816)) (node (node (lf 417827) (lf 9150666016837537234984) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 828737101985251336) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153058410315284664) (lf 846777889042399280) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 927836092177694764))) (node (node (node (lf 1677795333) (lf 6346436645261274316816) (lf 1677795333) (lf 1677795333)) (node (lf 25841409253391) (lf 9298276025712291807322) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644776150) (lf 6936723450620822208532) (lf 16644776150) (lf 16644776150)) (node (lf 3424537) (lf 1098979471933636664) (lf 3424537) (lf 3424537))) (node (node (lf 10134659219) (lf 927836086473162776) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950965997588) (lf 12818677796) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1892455) (lf 91265639432228) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 10478164998020239958042) (lf 8043735265026314502172) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094124077) (lf 122608834625604) (lf 4094124077) (lf 4094124077)) (node (lf 68727597867123) (lf 134154915053604) (lf 68727597867123) (lf 68727597867123)) (lf 107213658325016)) (node (node (lf 127005875364007) (lf 8855256905078282829868) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 6789167505832317108232) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250171) (lf 115454224400432) (lf 16846250171) (lf 16846250171)) (lf 878301994572759086))) (node (node (node (lf 1269899) (lf 8043555114444149587984) (lf 1269899) (lf 1269899)) (node (lf 3288719401) (lf 105012488110088) (lf 3288719401) (lf 3288719401)) (node (lf 68725718605853) (lf 1098959680723877908) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162407) (lf 103361341620284) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 1080963973643681816) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1004403883382341674) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315742795) (lf 115454224236580) (lf 7315742795) (lf 7315742795)) (lf 3195245)) (node (node (lf 188431) (lf 7822194198753371848744) (lf 188431) (lf 188431)) (node (lf 103916399599773) (lf 122608834904134) (lf 103916399599773) (lf 103916399599773)) (node (lf 1117027414004498644) (lf 1098997067475222566) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 774708756574732316)) (node (node (lf 31339370061861) (lf 8855401020266358947884) (lf 31339370061861) (lf 31339370061861)) (node (lf 133605361361107) (lf 801715506637062152) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153060609606975676) (lf 14496268336) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1135014320695902262)))) (node (node (node (node (lf 1597579) (lf 136352529055840) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 8855392014166615818286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879316) (lf 118756383162376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023615) (lf 9002902918560800620594) (lf 2023615) (lf 2023615))) (node (node (lf 3154255887) (lf 8855401004873196158992) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 105013293416468) (lf 133603213598867) (lf 133603213598867)) (node (lf 106994141370981130044981282) (lf 846758101054357524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473729) (lf 108858631077958) (lf 3473729) (lf 3473729))) (node (node (lf 84626873552489231146975240) (lf 6420223628153316507676) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 122607492431922) (lf 136901614297257) (lf 136901614297257)) (node (lf 16175194287) (lf 101162049536036) (lf 16175194287) (lf 16175194287)) (lf 3383707)) (node (node (lf 6509830173) (lf 7822347321140702724136) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 6567707497755597504520) (lf 565315) (lf 565315)) (node (lf 13872528070710259515448) (lf 93465468289066) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 92369916264488))) (node (node (node (lf 4765048839) (lf 1134986279256260624) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 1080963973644025910) (lf 59926672416811) (lf 59926672416811)) (node (lf 119311441748167) (lf 81367081975828) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018097) (lf 1098979471933341752) (lf 17249018097) (lf 17249018097))) (node (node (lf 1225005489071464462) (lf 1134992876326060056) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 4094107685) (lf 103360468844580) (lf 4094107685) (lf 4094107685)) (node (lf 1876069) (lf 118757188665364) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 14496366684) (lf 3457359) (lf 3457359))) (node (node (lf 12550627475) (lf 9297933718055750565916) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393259) (lf 118760075100216) (lf 138001394393259) (lf 138001394393259)) (node (lf 7718199347) (lf 7248314404) (lf 7718199347) (lf 7718199347)) (lf 954870333050617872)) (node (node (lf 3020234789) (lf 6862972516317008347180) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575395639430) (lf 74771757039624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153058410180837560) (lf 945857082320945200) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 963877534184423468))) (node (node (node (lf 2751668233) (lf 7600815242275805528080) (lf 2751668233) (lf 2751668233)) (node (lf 11142328842320922066958) (lf 860268901815189512) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 67626206978123) (lf 765693307761541140) (lf 67626206978123) (lf 67626206978123)) (node (lf 3391773) (lf 103361341325372) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 94564442800152) (lf 12013723795) (lf 12013723795)) (node (lf 11437233557518980268054) (lf 860285396503117862) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16040911047) (lf 846770192460890148) (lf 16040911047) (lf 16040911047)) (lf 3408225)) (node (node (lf 103914386186389) (lf 963856088607408156) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124061) (lf 14967046212) (lf 4094124061) (lf 4094124061)) (node (lf 8121131093) (lf 134148204068900) (lf 8121131093) (lf 8121131093)) (lf 107214061027352)) (node (node (lf 8486322021408760414342) (lf 8043618180232095678508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998018190) (lf 828737101985349640) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727732084845) (lf 7248314416) (lf 68727732084845) (lf 68727732084845)) (lf 107214061436974))) (node (node (node (lf 10537279627) (lf 9297933711458680799248) (lf 10537279627) (lf 10537279627)) (node (lf 7583703087) (lf 122605478903828) (lf 7583703087) (lf 7583703087)) (node (lf 68725718556701) (lf 972875385979420692) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359023) (lf 108858899480644) (lf 3359023) (lf 3359023))) (node (node (lf 116558702747794) (lf 954876376337989656) (lf 116558702747794) (lf 116558702747794)) (node (lf 3825655833) (lf 118760074985514) (lf 3825655833) (lf 3825655833)) (node (lf 16846250155) (lf 7248150564) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 1319055) (lf 8855211866882985787432) (lf 1319055) (lf 1319055)) (node (lf 103916332482716) (lf 115461539463250) (lf 103916332482716) (lf 103916332482716)) (node (lf 8121147507) (lf 846770192460939306) (lf 8121147507) (lf 8121147507)) (lf 878301993364799516)) (node (node (lf 57728185999397) (lf 1080958476085887020) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206034056162730178) (lf 6936804508817045258248) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754468896956) (lf 6980075568) (lf 140754468896956) (lf 140754468896956)) (lf 1116999922454822970))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117005970372755534) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 9298276000423524368428) (lf 57728185999369) (lf 57728185999369)) (node (lf 1744981) (lf 972878683709046792) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 972878686527619122) (lf 2105595) (lf 2105595))) (node (node (lf 10537279621) (lf 8043564121643404345360) (lf 10537279621) (lf 10537279621)) (node (lf 7583703085) (lf 1004400583371014164) (lf 7583703085) (lf 7583703085)) (node (lf 778327) (lf 828743699860488212) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 115455700910148) (lf 3359031) (lf 3359031))) (node (node (lf 1677910035) (lf 1117009263874179096) (lf 1677910035) (lf 1677910035)) (node (lf 66524279136297) (lf 103360468844592) (lf 66524279136297) (lf 66524279136297)) (node (lf 13429734148749317144620) (lf 891810587452260388) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3277173)) (node (node (lf 1564827) (lf 7822203205952626606120) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 134154915668084) (lf 1564855) (lf 1564855)) (node (lf 16712130803) (lf 6936777505910978658346) (lf 16712130803) (lf 16712130803)) (lf 1080971123422527516))) (node (node (node (lf 2483101701) (lf 1135043458626453624) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 9298140893534214635566) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704470319253) (lf 972886380290555912) (lf 134704470319253) (lf 134704470319253)) (node (lf 8658067569) (lf 1098976173398786098) (lf 8658067569) (lf 8658067569))) (node (node (lf 9731956871) (lf 1134986279256850448) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 105014500835364) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876131) (lf 81370035027988) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 108858631225414) (lf 3227973) (lf 3227973))) (node (node (lf 10330428900450345582600) (lf 8855193845887406506012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16644513960) (lf 105015306584114) (lf 16644513960) (lf 16644513960)) (node (lf 16040714415) (lf 103359059558436) (lf 16040714415) (lf 16040714415)) (lf 878287698908119056)) (node (node (lf 6509830161) (lf 9150548923247225389096) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 666607518621007880) (lf 1728707) (lf 1728707)) (node (lf 136905775554745) (lf 846774590507466800) (lf 136905775554745) (lf 136905775554745)) (lf 1116999921246863400))) (node (node (node (lf 11208351879) (lf 7822122127965194256400) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 9298140914424935563348) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798002144061472918) (lf 891794094777729044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3318163) (lf 118759604437048) (lf 3318163) (lf 3318163))) (node (node (lf 9731956873) (lf 981877083783626776) (lf 9731956873) (lf 9731956873)) (node (lf 7852204053) (lf 122608834625572) (lf 7852204053) (lf 7852204053)) (node (lf 7852630117) (lf 81371109064724) (lf 7852630117) (lf 7852630117)) (node (lf 3391829) (lf 134148204068956) (lf 3391829) (lf 3391829))) (node (node (lf 8043618171440365453450) (lf 9150368772665060474908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 105015977476156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577880275) (lf 108858899480612) (lf 16577880275) (lf 16577880275)) (lf 107212048171024)) (node (node (lf 88859811120682653817520134) (lf 9150368781461153497132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7046995977) (lf 1098953083654012936) (lf 7046995977) (lf 7046995977)) (node (lf 16980599027) (lf 1098979471933243440) (lf 16980599027) (lf 16980599027)) (lf 1080958479508570156))) (node (node (node (lf 756683911430455428) (lf 8855193839290336739344) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 105012487651336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1126021967331868826) (lf 891794094777827348) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490079) (lf 103361072939068) (lf 3490079) (lf 3490079))) (node (node (lf 7748434236364146507923) (lf 954858784151683096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 122606687125542) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108016365720617126) (lf 93465736462372) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539297)) (node (node (lf 12684861589) (lf 1116978477548699676) (lf 12684861589) (lf 12684861589)) (node (lf 1024061) (lf 14966161476) (lf 1024061) (lf 1024061)) (node (lf 139104664576213) (lf 91266444820518) (lf 139104664576213) (lf 139104664576213)) (lf 117660831105048)) (node (node (lf 22542605918217) (lf 927836087681400876) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107815056) (lf 74772965097480) (lf 16107815056) (lf 16107815056)) (node (lf 68727329235005) (lf 1098987168514752560) (lf 68727329235005) (lf 68727329235005)) (lf 927848737836482614)))) (node (node (node (node (lf 1335429) (lf 1080981571400237142) (lf 1335429) (lf 1335429)) (node (lf 12349415590) (lf 837765194645454894) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158341) (lf 9002839845076273135624) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105535) (lf 9002857882564526833714) (lf 2105535) (lf 2105535))) (node (node (lf 1417361) (lf 9297942718657935556624) (lf 1417361) (lf 1417361)) (node (lf 91882494582086001678942224) (lf 1004406080929234964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1827023) (lf 828743702276407316) (lf 1827023) (lf 1827023)) (node (lf 3359035) (lf 14496399428) (lf 3359035) (lf 3359035))) (node (node (lf 12282159251) (lf 1117012562409111576) (lf 12282159251) (lf 12282159251)) (node (lf 991289) (lf 108864469516336) (lf 991289) (lf 991289)) (node (lf 1957999) (lf 1098976173398310948) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 1826967) (lf 9150368779262130241576) (lf 1826967) (lf 1826967)) (node (lf 8657510449) (lf 14966161512) (lf 8657510449) (lf 8657510449)) (node (lf 16577880279) (lf 846770195413827626) (lf 16577880279) (lf 16577880279)) (lf 774711499381112872))) (node (node (node (lf 4630814725) (lf 783705503086870544) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 9150666020136072118318) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1098997070630109332) (lf 74773770616840) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8658034785) (lf 846777891995222072) (lf 8658034785) (lf 8658034785))) (node (node (lf 11745222791) (lf 774704900767711256) (lf 11745222791) (lf 11745222791)) (node (lf 7852204083) (lf 14965669924) (lf 7852204083) (lf 7852204083)) (node (lf 1892515) (lf 972886381095862292) (lf 1892515) (lf 1892515)) (node (lf 3424585) (lf 7248609354) (lf 3424585) (lf 3424585))) (node (node (lf 3959660571) (lf 6715389547731715719196) (lf 3959660571) (lf 3959660571)) (node (lf 11585104750433446281258) (lf 1099000916571226162) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 13577380161132323242088) (lf 103361341259812) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 774708755769425936)) (node (node (lf 303139) (lf 1080956277062631464) (lf 303139) (lf 303139)) (node (lf 6912860231) (lf 765686706262540296) (lf 6912860231) (lf 6912860231)) (node (lf 136905641107641) (lf 97863514603568) (lf 136905641107641) (lf 136905641107641)) (lf 819749701120606252))) (node (node (node (lf 13356032135) (lf 8855139796094808195088) (lf 13356032135) (lf 13356032135)) (node (lf 12617883818) (lf 1080981565830070358) (lf 12617883818) (lf 12617883818)) (node (lf 14564376788) (lf 81370840072212) (lf 14564376788) (lf 14564376788)) (node (lf 3490065) (lf 101162049830968) (lf 3490065) (lf 3490065))) (node (node (lf 10805715081) (lf 1134999473395925016) (lf 10805715081) (lf 10805715081)) (node (lf 7852040213) (lf 12818546724) (lf 7852040213) (lf 7852040213)) (node (lf 7852564517) (lf 828753594659684388) (lf 7852564517) (lf 7852564517)) (lf 3473751)) (node (node (lf 10478020867438799962132) (lf 837755299040804892) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227823600260169882) (lf 122608163815484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16309182643) (lf 115454895603748) (lf 16309182643) (lf 16309182643)) (lf 1134996725959720976)) (node (node (lf 100616656707719) (lf 7896026213243641315372) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519691862294538) (lf 972868788104249352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315739) (lf 103361341259824) (lf 16846315739) (lf 16846315739)) (lf 1116999921515298860))) (node (node (node (lf 1138699) (lf 6715389541134645952528) (lf 1138699) (lf 1138699)) (node (lf 26941189365801) (lf 1004411577682149384) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332555816989) (lf 81370034864148) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227941) (lf 103361073086524) (lf 3227941) (lf 3227941))) (node (node (lf 5704458261) (lf 1135002771930857496) (lf 5704458261) (lf 5704458261)) (node (lf 135801968418983) (lf 1098983323579875366) (lf 135801968418983) (lf 135801968418983)) (node (lf 8121032745) (lf 4563796004) (lf 8121032745) (lf 8121032745)) (lf 3309923)) (node (node (lf 270351) (lf 6715389554328785485864) (lf 270351) (lf 270351)) (node (lf 4094009373) (lf 122610043633734) (lf 4094009373) (lf 4094009373)) (node (lf 139104664461525) (lf 846767996659007526) (lf 139104664461525) (lf 139104664461525)) (lf 136352529055768)) (node (node (lf 31338833174537) (lf 9150539918246993887276) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 801715505026449416) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245757) (lf 115455700910128) (lf 139105067245757) (lf 139105067245757)) (lf 1080971125167358006)))) (node (node (node (node (lf 1335431) (lf 1117012567442522202) (lf 1335431) (lf 1335431)) (node (lf 12349415560) (lf 7822347324439237607470) (lf 12349415560) (lf 12349415560)) (node (lf 51132995510293) (lf 972880882732335112) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056383) (lf 97863783186482) (lf 2056383) (lf 2056383))) (node (node (lf 1417373) (lf 954842292282884112) (lf 1417373) (lf 1417373)) (node (lf 102816619585683) (lf 945860935041040404) (lf 102816619585683) (lf 102816619585683)) (node (lf 1585337444088922144) (lf 972880883537641492) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3375425) (lf 7248609348) (lf 3375425) (lf 3375425))) (node (node (lf 14429905047) (lf 138546787385368) (lf 14429905047) (lf 14429905047)) (node (lf 8120639529) (lf 1004403883919212594) (lf 8120639529) (lf 8120639529)) (node (lf 16175194347) (lf 101160036270116) (lf 16175194347) (lf 16175194347)) (lf 3391869)) (node (node (lf 2214830105) (lf 837761896110571560) (lf 2214830105) (lf 2214830105)) (node (lf 1441222253529661472) (lf 666607514057605128) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16577650871) (lf 93465736675370) (lf 16577650871) (lf 16577650871)) (lf 819747502097350696))) (node (node (node (lf 1105927) (lf 79171279847440) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8043708257722201391158) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 74773770764296) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056865) (lf 118759604387896) (lf 1056865) (lf 1056865))) (node (node (lf 1187857) (lf 981870486713761816) (lf 1187857) (lf 1187857)) (node (lf 3422855189) (lf 101161445556260) (lf 3422855189) (lf 3422855189)) (node (lf 1990851) (lf 945837291782946836) (lf 1990851) (lf 1990851)) (node (lf 3293515) (lf 115455700992082) (lf 3293515) (lf 3293515))) (node (node (lf 10537361547) (lf 774704904257503260) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 1004411580903374904) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990771) (lf 14496071716) (lf 1990771) (lf 1990771)) (lf 878301992559493136)) (node (node (lf 1368227) (lf 9298239969427482083368) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 846751500763168776) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9445854497302812229816) (lf 101159633616944) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 927848737165393964))) (node (node (node (lf 22541666230281) (lf 6420223621556246741008) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 1117024657037197408) (lf 61026049810471) (lf 61026049810471)) (node (lf 16644776148) (lf 765693303735009300) (lf 16644776148) (lf 16644776148)) (node (lf 3473689) (lf 891816085010546748) (lf 3473689) (lf 3473689))) (node (node (lf 10403094675) (lf 954857684640038936) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 14966161444) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274567) (lf 91266444738596) (lf 7047274567) (lf 7047274567)) (lf 3277149)) (node (node (lf 10478164998020038606868) (lf 954848889352650780) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094124061) (lf 12818399300) (lf 4094124061) (lf 4094124061)) (node (lf 68727597867109) (lf 6980075556) (lf 68727597867109) (lf 68727597867109)) (lf 94568939094040)) (node (node (lf 6715398561535624495238) (lf 9150404810258172526636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714439) (lf 765686710423339016) (lf 16040714439) (lf 16040714439)) (node (lf 16846119099) (lf 14496071728) (lf 16846119099) (lf 16846119099)) (lf 837765199141748782))) (node (node (node (lf 1400971) (lf 774698307187736592) (lf 1400971) (lf 1400971)) (node (lf 26941189333009) (lf 122604674154504) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725987057749) (lf 6936777493816350752788) (lf 68725987057749) (lf 68725987057749)) (node (lf 3424553) (lf 1098981670956892220) (lf 3424553) (lf 3424553))) (node (node (lf 117108525670533) (lf 1116992771199516696) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 105014769516586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742763) (lf 14495907876) (lf 7315742763) (lf 7315742763)) (lf 3244397)) (node (node (lf 10551960966120767406094) (lf 7895981175048344272936) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 139100906021037) (lf 108864469827654) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135041812513980628) (lf 1098969576328986662) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 878296495806578716)) (node (node (lf 26940786647049) (lf 9150548925446248644652) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410819158163) (lf 801715507442368520) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153060609606975676) (lf 14496366640) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 102265520914490)))) (node (node (node (node (lf 1335443) (lf 138549404860512) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 9150539919346505515054) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544308434414017740820) (lf 74772965261320) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1958111) (lf 1098976173398507570) (lf 1958111) (lf 1958111))) (node (node (lf 5301739535) (lf 981863890047156240) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 122605479460884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1892581) (lf 9002857866071852417044) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 108858899513414) (lf 3506497) (lf 3506497))) (node (node (lf 10330320810210796666888) (lf 6862945485923151052828) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416630952) (lf 891817741525762098) (lf 12416630952) (lf 12416630952)) (node (lf 16040943823) (lf 101162317971492) (lf 16040943823) (lf 16040943823)) (lf 3506559)) (node (node (lf 2214797329) (lf 954855486422417448) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 6789068426640514777096) (lf 581699) (lf 581699)) (node (lf 13872496543863466164280) (lf 118758665191466) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107213658783784))) (node (node (node (lf 9597689991) (lf 6198808649475800924176) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 9150666024534118629430) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804250415303) (lf 801722100888141844) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 972886383511781432) (lf 3162371) (lf 3162371))) (node (node (lf 10035244966473436872712) (lf 774711497837576216) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4094107669) (lf 122608163455012) (lf 4094107669) (lf 4094107669)) (node (lf 7315726437) (lf 118757188763668) (lf 7315726437) (lf 7315726437)) (node (lf 3490127) (lf 134154915053660) (lf 3490127) (lf 3490127))) (node (node (lf 14698111123) (lf 7822203199355556839452) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 122610043519032) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577896691) (lf 134148203773988) (lf 16577896691) (lf 16577896691)) (lf 963859940119330832)) (node (node (lf 88255274378863047984037892) (lf 7822203208151649861676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 118756382900232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056315) (lf 118759604289584) (lf 2056315) (lf 2056315)) (lf 981879287706239020))) (node (node (node (lf 92918464454791) (lf 7822176171160722800656) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218744414351) (lf 1004384089891045384) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398212635) (lf 801722100888240148) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490077) (lf 1098981670956597308) (lf 3490077) (lf 3490077))) (node (node (lf 14161207443) (lf 1080958476085461016) (lf 14161207443) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 1004400584578973734) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16040911015) (lf 891806189405683748) (lf 16040911015) (lf 16040911015)) (lf 3440993)) (node (node (lf 12684861595) (lf 981870487116922908) (lf 12684861595) (lf 12684861595)) (node (lf 8389107771) (lf 14966030404) (lf 8389107771) (lf 8389107771)) (node (lf 8389566549) (lf 134148204101668) (lf 8389566549) (lf 8389566549)) (lf 107214597963800)) (node (node (lf 8486322024707295297670) (lf 837764095133827116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974479) (lf 846751500763267080) (lf 1974479) (lf 1974479)) (node (lf 68727732019293) (lf 134148203774000) (lf 68727732019293) (lf 68727732019293)) (lf 1080971124630487086))) (node (node (node (lf 1187979) (lf 6715398548333900709904) (lf 1187979) (lf 1187979)) (node (lf 62125695688721) (lf 860278798225293332) (lf 62125695688721) (lf 62125695688721)) (node (lf 12839492374438441861204) (lf 801722104512135188) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3408175) (lf 1098987168514752580) (lf 3408175) (lf 3408175))) (node (node (lf 116558232961156) (lf 981897974504865816) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120639543) (lf 1098983323848310826) (lf 8120639543) (lf 8120639543)) (node (lf 137454927306922) (lf 134148203610148) (lf 137454927306922) (lf 137454927306922)) (lf 3457393)) (node (node (lf 1564833) (lf 9150359772062875484200) (lf 1564833) (lf 1564833)) (node (lf 138551150198956) (lf 122609640210514) (lf 138551150198956) (lf 138551150198956)) (node (lf 8121147495) (lf 93463052156970) (lf 8121147495) (lf 8121147495)) (lf 837759151358033948)) (node (node (lf 57727112224777) (lf 1116987273641721900) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 828737102790721544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056887) (lf 134148203970608) (lf 1056887) (lf 1056887)) (lf 1135009371618508858))))))
set_option maxRecDepth 524288 in
private def p24125 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf438346d78dfa1b5a35ac7090d69199e38a8666890f1c5424346c18e2a1b02302c7210c091bae38f86048dd31c6c302449d8dda1272334c6eb0939199e374849c8ccb1bbc24e41778cce05da331c66502ed192633481768c7f198c0bb40078c92001a243c63f000d118624284608873121c21c443b890e10ea1eac48907a90f3e1d083ce87db0e8c1f644938906124a248c48309213dc60d48f5c9a6b0e1469a41038916040a6a7c3851a9d3c8e2728f229e2f18dc78b421f89f2087a792c54f1e493c061ce8f00991701146454eff83763bfa286c3890a19099e1c4826684db0e2413643dd891e0f72116c1b9045908c60dc8230845f06e411744638916118a76fc1bb1dbd0bc61c382f085eb0e1c17a42f7870e0bda1a7c385069d0d261c28348868f0e141a341dd836e07720ecc1b703b1077e0db81de846706e4119429f83760a7a151c1bb054510161d3840487ff0e9c1ff41d7836e075a1dec3a5077911262468448888f12342234445891a1112179c38705e50a9e0dd82a6854306ec15042a583760a9211ac1b904690efe1d283be87770e941dd43b7874a0eda1dcc3a50771100e1d384028887123422144678916119a232c48b08c911a624584689ec70e947b143fd874e0ff277ec48d1df93c3e0dd8f0e9e130e1c7844f6f82423db636f86558e1e19527b5c0db02013da625585708cef1c3c33b46898e1e1a227b3c04703293d9628e85349ec7013c27283be9ec302bc05580229ebf12b400c81da9ebb120c31b84929eb718dc23c80ed1d723c7c7ab4401874e10027acc389015214327abc19b06ae04bc0a94e8588263a127aac143014a0652330c19d0dce054c35186609ea706a47a34f519ea2215414388669ea30a14146897c9a6b17341a44c49989234d4622840d1a71125e24184969d1b3a3465f84171d793d3e28c851709753d3636f870d8e1e1c3275cc483033a11e42494e95998a3a542088eb89e97182430885f28803153c07284009e9318ec78884e309753d1e241863709263c641cb4057922a26c402b88a486970e141a54f45802200640314f4189c63d027a1c01500c53d0602181dc87fb122c24683fc89c7138c26f86229e7f08841a44f3d874e036c2004d4f8b9a0d2a624cd4f189210246264d4f882e10446a74f118c763c4279dc3a70801096e04e825a869b0e141a64f39870a17341a64f378c4a156c2f6426b871209aa79ac2671d47149429084ba9cf33a8c74683c51cf13a8e1e383c31d453cce30886070b75087e0d98071043d1b6626483a88d571b6435546518d2a1942770c4e51dc13cc607881529e5f18a40d4836b072d3cb63158394892b120c31984949e573c7431c86229e530e94247848d077d3c9e038821c9d373c9c26784cb1d353c9e69e84c71a7d3c9607284049e470b8c770429b80463b9c14d82f29e4312347748023026a065233ec71d0cf93c7e36e865d8e32197278ec5c90b8e12ea0edc1b703b53b860db8ee09e37172c2fc4f198d3e1b8e37286e29e2f06a41cc4f15806a3b740114f138b8a04cc1984f118a2e188a787c54f01ca0a8a786c0cb00cd01be0378e4a9e1700d40b380f88b7b173431145b98b7a18242dc4e49879a19ba716c6cb0e3a194a703c3c71c6d36360fc82391da9322e252849f07751bde24e86f30e2a1ba2359c52d0a0d1a9e27a85068c8f02640ad8161032919061e08e3687a31a9c1e6c7090ded06fe0b280c9013101be0378d191c6e00bc1ce81af1c9a12f425384a50942127c1e083c71c9238fc6038c8b008a0eec1e88e470c8e0f346c68f0b037e08dc12582b7046638b419a8e06879b13d40388241079a3b5435984ed0c821bcc283406f80de38da785c1f91b7d191e3238c8b1c9338dc72584a7094a127c59e8b3f07820f1c71f8c07008a0eec01983d900463b7406780648c8f19c432386ab1a3238dc017839d097a0ea420b8e489e13165c08b82f280df391c037802f1a3101be1ce84bd093e01bc00e80131c9a392c68c84f507823c2471f83bb07a20f3435986410cd61bcc76a84ed0a0d3c2612080771b193c1e009800b00c93c16009800b1e07032c0324f01899a00b420d83a89dff15342eb82a49dfb165c08b84449df706740bb84930cc61c7436d4ef9821616040928ef78b423bd632c86e50e213bce21480fc8a1b147413545098212160c17085a10d0e1c7438541038b96119a07ec103001a03f2036c077013101ae036800900d5126628684990a113bc676e80f89ddf13d42854edd81ae03540ca4269871209a22fec48f0a4e0f722fdc5fb0c0e17f2378c1bb1db919e638a86788d8b026400d80f88c8b191436246438c861bc2341c6450d0509961c482648d6f191c35b46758e2a19d2776c0db084a0402775c6e10c9b1c043264ee9822204540114ee78226043c0114ee58b9604ec2334ee3813a09ec05f4ee1809e077276fc0d9054515e602f8061004515ce2bc84a30ae5277e18782fb0616265247bc30f05f60c3447b49dd86c60d4c4ee89df08d6276a76ec0d90a8a0a8a613c3c1078e309a76dc2e306413b560d781be85833b5416082bd19fd3b4676887df04f61d2276ccced0572369a76bc27d051a220276acceb0596371a769c30d061e1dba768c27d051a1cca767c04700960652766c27d051a223266dc0350201090e12182490496336a765c1a90729) (q (ReplayFast.packedGroup 6 0x424611b823920e62bda847d07d165141ce1c28387071208bc839822ca11b09ec4b6508b81964022844cef50241421e25581d8a10b10a42dd4ad1896215c2562cad107822b12841c54301b6109c79d50818012005407f507f8416416a83ec385070e0e2483dc2a1053e12ac00a81de96d30e141c38b6915c22c6a83cc077046941de1c3838920eb139402781dea0e712a400981dea0e3166422b506f887a41b602283bca0d71aac1d45065808a3c0a345c68b0cb20482830c385070e03942a782a695df0e141c4866c954f0c0c4eb4a7f94fe2a9a572c4bf0d652b862a282a095bb006c07f4a7fa0c22b7415b82b1057229fc5728aef15c2059c82ec38520ba03f2570d06115ba0aac8328ae0a0d30e1c833c5af064141961c383208cdb01dc116449b8cda190c33783cd098a091c2968507093613c279ec43d1e79418e06d80fea0c30e141c382a11ff6151453f82cf15dd417e1c3831ea0bb15ac1c0505b870e0e240ebc04303ad41661b38f2ca0af170c3744f8b8c6a06941468f8aa0ab06e40db8266a0a718f429a45498a9a15227f2c0231ec23f92828c5670ade3a8a827c26904d608940e684ba87a7028c1e946098c12186429a472188da1704314819d0e360dc4390504d828a175c23340a7834601647db40a5814a029c011504b9eea0e62824c12f0b860cc2823c3771e7141162ca82f6a08718dc8204fc7834e3f1a820c1a7092d0b862c2810d05c140fe23d81549bc7378c1e18dda934b11ec4d2503d83f633ea81dd03b207a34740fb8dc2a07b08140ff8ceaa0772f7460581f9176940e624b9031206f1a3437350358846112278ac07703723c52525c47508e6292a349c19d0d25038e18480e2a0672754818c3090212160c170502f89d626ba816c6df092d40ae08b8448917b11b445e502983460492813c5810b39038e084902281bf038c06f8194a04b0fbc22150238c5e3e6e0d18f9aa04306841b3862b061a0e5280fc3850272065280ec13906993ef602c8fbc9fdb04347f64f8586aa08647c2501b866640641cb4f5584320d542e281331eaa0ccc80cc6910d313eee1bc8fba9f9b06a47aa4d4f8272353a798c13108e63cc2234c469028a3f341a64693825e171423783330d2605527e1c1391f85405e05781d304d5198e33180bc9f07069c7c1501580620262809c3ef08893fc62938ff0a0230164092500f89fa08ca806c0eb032e054a805c6590d1540260198064a00f09941148ee6a00b1c740325003852e3d82800c6bd0dc13ffe1498f129ffb0a4c1984ffb81b20a7a7fcc117088d1c8639085ec9fef10142184ff59ec209aa7f9c3a708c93fc6059826a9fdf04940ba80be9fdb161416f4469828611a27f5c03300ca3e8600a80f88d773e8435d4fe9827e06527f0c6090c163f82349c65f0d253f9e01a80989fcb088c1344fe381d604240904fdf8392099c13286191fbd3f860e4826b1fbf062c17a4fdd87de3bf27edc4e5009e0ef277dc0b31df53f6629383e69faf02cc1f34fd580a6070410a4fd386d23f2a7b6c19d01da3db475c4fd181b203fa7e7c4a1096215d27e6cf8704593f2e1cb81551f93197c34f4fc7813e02f27c4c6131f113f160e98297004504de09a81370af13f0e1108f389f83021c7904fbf826a04dc0114fbd82120492331c64d0cc53eee09c8f389f7304d407a81689f6f125c7b6cf6d024d3ed630486110bf13ece31583591f153ec610c8d7c8b1f163c31143d38a2a0f4a2a4c5490c453ebe28a82589f5b18cc7cb4fab825e0d5c0aa4fa986da18ac1cb4fa78c52124a7d2c221049d3e8e37786988d631ac4370450d83920bd40c5850c9f431b3421d4f9f80b202fa7cec1a700b23e6e24b8f6d02493e66132826b0a4208ca7c0c0591f0203027cbcf931ea93e561ca8f3f02493e4e34f86e3092d3e4605183d49f1f0eb42c2810d08753d1e1468f469f1b09ec04e8f8b872e17467ba80bc853b174409e829d069d3e2611082689f0f05142344f85826617141994f83817e3e0632686e1092d3dfe09d84689efb39242854f7b828a175c2344f7983363dde31a83969eeb193c34f4f73815209a27aac637072d3d262b785f29e1b02a47864f418a220eb41ea47058d421c1279fc6590d3d3cd61d683c89e4f00c438e80668e071b8c3814f1181520884786c51d04d13bee29382689dc719143544d8d8b821182390c6ef0db91c7e0f98cfa8ccb1aac332471d807e01040ca46eb82ee1baa031c01300c51c6e314847b09251c6628e82668e2f03942a782a48e2b06dc7a44647806a191a14dc38705351c3e2418efa8e130e2479a4707836e3d02284c3090a111c062458f548dff172478846e587123cfa36cc39d0db113e627c8f26837f00c40df46bf80623c32351c4c51b1908760d9821c852b069477141c78362071a0e2c1b1038906d60da829487530e741d443eb87460faa1e9c48907a5192635186488d431a8c350468d8d461a3232dc6a30cb505de37281768cbf1b9432f46958dca1afa327c6e50c9d19663728658800f1a5400346738d2a19ca37ec7010dfd1af638086bc8d631c0435846c98e1e1b22342c70f0d091b3638786cc8d5f1c3c35746ef8e321c5a36ac7190da91b1e38c86c68d231c6434846e98e3a1ba231fc71d0c7d1b4e38e86d28d971c7436546b98e3a1ae2347c71d0d1d1a1e38e86868ddb) (ReplayFast.packedGroup 6 0x3ce5b18b9301e6101c24040f381e600bc569414b9e9a1682079c14b172603cc29d84cd07521aa43768561029a2e2a079cb93091a122c5bf83a71e4a2cac5c180f3084a0ffa487cf6f092524060d186c382421954816400189ea1b0c32286b50d520f3c00086d891ff011479444818836103c2408a9e91b712342478b1e916b151415248b380260262328c48d089d12061ff8b7e81e70aec54f40a1814203cc5c5848b116e025c24088e281e72e2c24580a1116e120404b80f289032c445c7824715a510de19a837e829b178c5c740f38916236c23688dc81432b4c0a58b8b169e2a7c07982b716562d5c5bf840d122202841bc854505420dec480814d122e0c74483414d97162d3c54f80f3056e2cac5ab8b7f091615ac5b4890e829712342cc8b7681e72d3c0798a9e81432d3c54f80a101e70b3c5c940a1969e2a7c01581af12020be45c588b50902122c2478553171e0adc2658b2b16ae2dfc1d180d1081a22cc2b58b7316ea10dc5b183a90d4a1ab432880f3029a052c5c8890d11fe243c1d8862f0b46121c38880a102ed2e465a78a9f056e2cac5ab8b7f16d22e2a459c48b11652dce247848d0ad611541dc804516592d5e246848b164d2d3e5a78b7316ad2da622d8b7a96af2d3c5698b93006a03e406c82b9165529fe0178a7e969f059c4884917918a06f446b49118c2a18345a785f7122200d456982b11656036407f8429170524465a78a9f05922b4a480cb6917262d5c5a148b7916e2404486847b122124062378475122d22ce480890308de22ca5bbc45517052da65a18b6915a60b0c54f8b739de62e0a5b4cb4316d22d3c15e8ad296d32d0c0b38b69153d2db60518fae96d30b0c5694b57858a2b4a5a9c48d089e2e0a381c7030a65242631a8392916b2b4c588848d1216122c4848b5311b2025c5c5846f11692d4e1238b8e96673e8c2f64b2d970629c41e38b5c9653010c03443ff891a122c1ff43fd8a860ff21ffc0db07fd2c9e1d38f24963f01141dc495b92b611b44aa4b198bae05141a64b0f89ea2a0e2648a8295ff06dc10748bd9e9a167245bc8b7117a22e2579c63d0b7516f631d85bc95b300f40e24ad595aa0ae415d8b9695ab2e741678bb2959f172c2314ac9840a33fa55dc4570b16113a55ac33505492ac617181dc95570b8c1514aa38b2e40aa550c38703c20c7a54dcee307512a460f18ed4951300bc26883a8950b18c41ca8a818c2e167253dc2d7099e29ec58d82b7152129ee53d82d7099e2a045448a85082e2c9a544ca81056e2a6c20a8aa3153241a41558a88951b066c7e54a81953a2a345408a9d056e2bca54ec24d15dd2a36268802f151a0ea43568673153a09045504a8d95560adc59640d381a62a3254ec4d1005e1acc76a81e915392aae12082b709a200bc35983a90d5a19cc76a81e916512a3629e83ec94f70b5c2678a7b16320adc5464a7b85ae133c53d4a97899e0ac458d4a7b85620b24542450b89ee142a53ac5af0ae5185e350871285af133c56082d70c2e2ad45588abb056a29d2506c03120c9185e2678ac105ae2ad41c2861706fa059c5558a7a8c2f0b5c55a8a0d0c2e29ec0168a97159d185e1c2838702ce0e0430b905d06412aae5068ac90df20e145678aef06fe2aac2ed8ad5099213dc285823d15592b3e37c8385046e093456a8aab099213dc04b83810bb6142a564c02d152f1aac36c8ad4941b28342078a75959641a456c42d785ae2ac453a82a9157529d653a8a0d95922b3c20b8a7b159600d45064a7588122b3a506c1671dd91a8e22d83ec85af2ac43518a7b0d660b5c1c2838707120aa41578abb15b2059c1c0837d049a2aac556825314120c3c2b58a0c94bb06947d946a3855a2ac2267c4cf0d462b041c2838707120a7c7fd82a1003629ec2588545046a2b645558a5d0c2e0dfc53a8acf0bc62b5230bc6170c1e17ca53ac23715aa13dc58f86f90a15297656c8a7b059a2aea351c4cf0d46133456046a3899e0e141c38ae115b1133e14886a309a2133c5b446a38d462bfc53a8a5d059e2c3c5c8450789ee141a541c3a907a2141a52ec385070e0a848308a97161e2a8c2078a8309622974540802f0d66078c11c8a7e963f1aac7804a7f94fe3b52587c385070e2b8257fc385070e3fea52ec385071241e2351c385070e3fec53a86a315fe0f1c52e4aff870a0e1c14f8afb802a2b160188f028d4729d40179061070a0e1c1c482cf053e0a8400d84b10a8a08d457f8b81082229fc3518b1294ff41ac3384a7585220e141c38ffb16d20b3c54846b394fe41f43598a7514fe41dc58f83c1163529ae72485068d672ccc5628a75098a29fc57d86b3161e29ac82d81e116163b5433783cd16ad2c3e53a8a7f20ee2d4a359cb7315f62ccc5628a75098a29fc5bb86b31daa07840fc905b14cd1ace5628a75098a29fc83b866f079a0f045878b6d0d652dde53a8a7f20ee0f045bb4afb958a29d453f9077046e41cc83f908f04720f0457d508f94ea29fc83b83c1161d41fe53f8ac521222c2a599cac5004e00bc1558a6b14fe41fc5994b57958a29d42628b650d6613d45ab4b41884616ea53aca7f14ea41fc5a08ac50556423a7aac2711ea929d653a8b7316c12b165628ac0a12b010c8044b53878a2d4a562ca7f20ee2b125b9ca7f20ee0f1c1e18b72a127150c79d4eef8bc63bba5b6c4f516d9))) (q (ReplayFast.packedGroup 6 0x80c1188261041e3d441e380cb176d3ebe2968d4b1a223e1e1b383611409352e18688de9a730a1c4da4d27865234bc1c58d1e99c70f0469e4cd584c214a24f2c36706a62792645c30d11c12f0625184a1093e184c7db82e30546005409e81df04c20d32594c35313c12af613e892c8deb157c2ae8a068de70374151464382163e6a278c04507750d86309860b0bf10ca625083610652190c124823d19ba01dc69182310a4e098427882108c870ca41b084a11a5e08ec69e8ce700ee08c413086428ccf149c5bb432986520d822f0c3e10a510dce1eb8b7686530dcc0f084a10c26182c2fc85e10a5a3ebc50283290bd234e46a584f515ca1bcc33c8675043e0f1c6718bc100ee082c1188cd504a2149c0e28c8b007a350a2f0cd3d0bc2190e10883c11f0e351a2f0c20b1651177e1e28d4689e3322c1e08d2489b30f84128852886e7078417c84bd0c26182c28785f91a5e14b43e487c5140a2af46958d231a4e178c2ef85e109ea2b9437986f50c860f1c5db820b19a21364278866686c30dcc1b04f8787ae322a66cc4a1093e3ef21b9c4a10c26182c2fc8f87049208ec67380770462098466c81ed1f560a1c4db8373124d3e1e309860b0bf234ac697852d047a337403b8ae70462098466881ed1f5626dc49384751f0e26aa6accd3d16530f1c5e243618c26182c2fc836116523564296897d140a07b42f48cd49ab333646ac81ed1f56260448d847b12f53f164c0836d12352ca66978cd10a5a07b44be43618c26182c2fc84a30942127c59483611f6e2c861718b2115610d867d784ed1f5626044b8836112352ca6697852d12fa08145db803116513f0e1b38a0489e313c42be86e90e1616727dec26103b6004c1184fb78c260d241a582611f6701ec1184faf940a0d644f04fab811a3d427d4d0551fc93e36751904e9f03068c7db4f7983763f127a3c19f1f010a6e25b829a893707e424d4f3d833a40fa794c19f1f7911a62eb84689e4b06947c64707a0b61c1a3b3c19d0ecd0556237815489af103426b45bd870a16f2525c46f14953b960d38f46839f044c0e74b498b2e2d22574c36915d13b8e1b090489d97109479e4e1d86ee3f0a38dc19b1f5113e60ce871a836706cc27c4c7d8c6e3b2a576c48b1dc923fe47f8aec8fff31f43ff83570f1531f61ac836d0efd31ee13882750f19312e1bf8bb3870604e41a74b93a07607d41018bc29723165c7fc4b8f8b060b7a5c5c07700e609a25c1c49320020f525bfc2c3058e2f1a5bdc6190c2615447a74b79809a0ee25bbc4dd07752dd60248194839f073c17a4b738402081c81e4b7196e231f41588c4a96e30b241598d0896d3105420d8cc2838b13640e24b6396c60ae415b8cb296c731ec1678e1c96ab2d5471282cf18fd2d5615c82b71991299e35981e703c6299a5a9c54905492d3e0d08120969706dc1d284e51e392d2681581170846111a3b3c46f09251d963b2876709752c760cd81a5034220a2588c47919792c3628f84ba95f3067431b8fd295d30a1c7bc4ae780ee08ca571c60b0c2617ca559c6390b6529be2458fe882ab04c40aa4a65833a054a0aac19d02a928de0cd8faa8d470a1c14688768a7b18bc8134537859e0aec55944d781a21a8a01dc03b15d6133222fc16700ee09347f344058a8610121fec04300c90fae2a28aaa8077135c01d8b66873f15142b8403b89ae2b0c26281af07fa2d6c22f88ff099a0e7c1f58a3701a200ac5328ed50cd614dc57c8b5900e2121c01b803b158a29b229bc02b07fa2d6c5328ed50cd606bc5ac84f50cce14dc29e8b1d14de0b245a44a6f866a0a8417182c3166929961238b0c92b7256c4ab445f89ae117c5614a37922210a432848ff899a0f0457345618442411a26bc3c1099b135c53283c7091a123c266410181b204021fec42307f9135e065848f07ce135630f860d0a6912060b38fe687d7135426c84d70ac2299447f8ae9146e24441f58a6f16960ffc57143eb89aa136426b856114ca23fc51b891116a62b8c5aa8b1107d610a42404a3789b2135c2b08a6509aa2ba451b82b7058629bc5a78ae296970aac51b4b21802a0a8a537c48d091e29ba2b0c3c70ac12c4626b8911146e0aac15e8b2116222d2a5aac2c5146d2d4e46d8ae9169f082c0218ab095bf15ac1c14a6f96423d8c56f4a65891a123c5378f6314c92b8e246848f166e3d8c5714b43891625e44bd846f123528de246848f146d2cae03b823096230364578c16719b52a4e17182a0922300044888a9295d70f045ae4ad3812e336a55ac30d1553048454fcf3f07292a5600d8100922324441e08a9494ef036407c403989b200e40f981c494bf131476a4a3789b2135c5548f63158d245e0d4863707323c647b8491191b60f1c52f46ed813e3e0a2b0c48d091e136426b84cd95ce3d8c5aa445f83f22c3222ec45f08ba1baa240c48d091e2bac7b18b6e87ff00cc1058b2887d712342478af11ec62de20a6c8db16e1034e22d80d281e7151406c82a48143151455a400196a603cc5c1842316fe2e2c0508b69000102860798b53170610a454f80a1091a11542d78b4302362b1453b400181e62d4c5c18429153e028424684550b5e2d0c08d8a770002063c30d848b091e01140218b7505ea0eb417e8a3680032dec5b180f316a62e0c2148a9f1716108c5bf80d1080e116c1f58001171d) (q (ReplayFast.packedGroup 6 0x2a4252807f011205b41418f990f92264c37b416d811201fc25286210c26187c305816d0e0e010c7738023032a29bc09e89ab0d2626620b6c49f19b2055685c813597b204b66cb83c31b3504ae11c8247048a364466c8d6f03c60a1c4d789270c26182c2fc8e7108f626da094cad517560adc5fd4127824e2e9a01bc26f006e07d42ee828b13fa09d44e2812906c20d440968c7d12721a7c0aa86e31ee104a60fb81e303ea2814094835118fa1a7c371808d025504b605484a5093e188430f81ab00fa021c0af8379032a04d40964159811a17720aac6130c1611e42f9856f13d904ae27c8938825309d44e28637035228142528613011a24e41b6847b072a1a6c34f86890cbe28dc79e89e102e204a41a5834d01120a4466c82dd179a275406487c8806f1774137897d0c6a25ec0d480370256246c835816d0dba1b9c32e86a102aa0d440ab82c318f90556309860b0bea15bc1b2897501e2055a095c96d0152129424f86210c3e06ac03e8087026a04ac0af8379032a04b65d78f9882574284309860b0bea15a417d905d0a72428a01bc96d0a4e25cc4bd81a90c6a1e3c0d784a5097a184c2878981011a246c7e2847b09f23bdc36e802b0cba3b540aa8f3d0cd625e40b98129025604b45c18487006e0ec4233897707f601fc864415782ae05ac0ac506b8c26182c23c906aa0b700ac76a416d892605b423c856f12e905b627c8ae3130104d6310861f1dce407c0ca8f99026a074c0114127856e2fda091c12702da048a7e9c17102a5368e789897898bb317416782b71b4643047134c5d9996317415c8ae7066a320277bc47b09f23c7c0ac45dd8bba3f4c4be828910f1199e1dd80af04c90ca6761804f0ccd09be13780cb06523bdc1375033827a15e2168c313105509be137821705a11f1614387c4975f012c0ee499385f6264a168c32905a209bc2ee903319ca1774251861920b6277c5d782f505e243147d7505b9a262ed41e38d1ca067182c30c90070b6934e61408d38a00b416c7294f9583423e52137c26f01964012803c5691f0d341e6a48c470576341a802c26f1dee0ca2801c075217d3bde7838031217e3c1c310861f006206fc8024d4b808211226a3cb4908a9177614385dc99cb0a1c77b426f84de0b446a384a1093e178424f8ce50421351e6a382d11a960ca277bc28104e22632761c04f03b5352e1408d4a9aa72eb40f68bc29a970be41a89073135d351e14382d084df09bc1684ce19aa608f46704cdf8b063bdc794426f850e127c13782112172337c3e24ce5a172337e13085de84df0a1c7ec826e975f127c66c90b90bbf2ebc2ef823d19ca0f1466f4bc5815642725d7cbc5047a2eba690cad5178d28ee0858109147530b661a8c279d860f1c74848bd8ab622f424b4c1d9866309c60e4283830a42b41324273985a30ec1e08c2484df09cc433826f111509ce13982831319347e026844107792ade19b82a48f931f240c590068f93188430f8619032a400c17b4539834614e23e2c28504e2222a29cc583021218bc29c46f7a0c226ba2eec2850502219a29cc4970dbe141632a86890e1a2e3c09082bb0b3913a66548b6919910b461948d47215e0d4486a90a71a96280c029820f0086237c0e086310f8a1f241a884bd093e143c30c81a106320e5468f8ab71a3a1a6c34b84e90caa1a14344867d024a40cc0ba89c503be097483b84f705a234842cd86e90bba14e437b85049a97182c30c85b51a96432a853d0a712f90b4614883510aa60b42853c35111be0c5485350cba196237a86ac21712fa237c18a805d1769434e312855b0b3943462d784d2a19f18bc866c1a3092d22ce00488b2a197154c2b4856d140a27b481080ef0d361a1416a50c98112008a857cd4706520d4417c90a711bd351e6a390aea18b0cd408782a4a1870c3c17d89d6a15f430c85790c5218f032c10b4ce399c6356a862c30d212d430e857830d2145430619a8ae6a17f057c04c46c5806a1b1285ec1091f3542ee1e886d8a0d73d244ba4d47865242d4065906a99c7338c6a3506b893e35642968bc320d6084485c8d459a8a0f0c69d50b987ae013c1dd506b9ab214b45e1835121460be40d0805d20d542de2d783269ab335646ad50b59fb240fa2efcd5b0bbe2f12859c27d11a142c613e89c6a15f347c2968d1ca15742ac4b946b18d62125a012c025177142b619d807b1f3142ae1d68976a15318bc81e50a793fa42960d09060a1470a2c45f50a1851625ba84fc1a92079427603b8264a13703ac3615099875a10ea84bc28d105942460778120a11f125c0778f6e92db09f4145896ca06707040e49032a0ff05c40a7507d89de25f283bc2f3020a0492839c1a920c141ae830897a9cfb0f141e38e7ca0cb3dc478c8c7ca0c318dc7c98c7ca0bb0a2c4bf505b9c760f1c606504f851a21ea824c9f10ab627ba362c1670d89411e00d8098a07f09f4146886c9f0f02341c14d27851a21f2194c3291f0e349a81ec14b092d3ef60e482f49f0f34b41248fbd1f0e34b2815c0ef12653ef68158d2d0492184c30585f91f7940ae69685e91aad3fe62038fe98b5e115a7f2c5830b4119963328f009fa70a3414588549f973d3424b4fbd851a0d9443e808d12793ebe05482649ea30d9c4e44d278652356a297c6e10dfa14ba194c4a10652349c7d78249047a348c6888cdd00ee) (ReplayFast.packedGroup 6 0x8426ccc1c9063a08526b7c5f513b10fc61f88d07888a110c08a83ba954f0e9c1d2844293c70c64553497981d20d441a990e513c606ac09c81688f9f307449a47cd83760e9c2a784ba8f8736647ea80e28f6f1d5c3ac84ba8f231f343e784ba8da71ed43db84ba8bcf1f043e184ba88c3341c09444398a8a16d21fcc3051fc90ca628e80370bba43cc1fc87cb11be3a8c28e897d062a017430c89fd0c6e3e6c0828109021627544fa83290892150c2f343f98516428c28e80370c26182c30c897b0f2210e44bf83f90aca16d417c90a506a20d9c83543f98a3a428c4bd81a11b2e1b6c3698635006e1e442ee897512f242841fc8977021611821fcc521022e0ca455183f90a9e0d4478482f920c10ca629085250a4e186419483bb1f5e0bdc0098299046510e60d08d970dbe1c34309860b0a1e41f418c8d6f21ba167c2f290f6821b161408686130c321b343448438a1ef0d442a9906b8bea26027dbc1a3215a41ac36f4f6f834603b47b78eb89f57392c0fc8d1892f314744be81a10c6a0c0c08486c301da3eac48d4461861a423a1fcc619022e2a8c1f4854f07f20bdc4bc8fb708d625c42e2813308c143d61f88456a0fb13ac83e50f3837206dc7d745a3a056235c07888ae8aa33ba4223443988723fb41f482910aa1167e2d185ff0b3d43c6398872f09751e463c687911d452e4e5c982012075271e43d827b138d42be8578876a1df13c467150ed816a065279bc6df0dba1c34377859d0c023cda875c3790be91af622386bd088543a603c8230a1cf03bc09150e581d624ec29c892ea1c7060c2244d9f81de2482670cd9f19c1438605183d5821a0f5286fc36b20e53f1638686ef1f89437618c90a49f8b156c7e243d5875a16141ea50d588aa435422b4d9f8472091c6cf50db86ce419286cc1f903c62f4286bc36720e538b685c84f1042100de71683e5006d43561f78aa29ea308140f581f719ad3d261a8869b072938b67a480371ea214748658e2d2191432e1388888a19309c44174e2d861a38b27a8c82d10ee0c34309860b214a0d441b385f910f9055e07681569e930a1401b851d215e00dc28e88d10c26182c7a890c51e9209ec4df830d0c6e03bc0534f51806e14742ed827b061a3d4485250c584f6272285fc31306ce4292468c27b11a142be13d89c2a11342242ce4ef781d63bda856c62f092d0b7634382dc865f1b7c364841c85bb1a3c16e8253065d423684690ad050209d443650ada11a21541388856a11b0a24142908ca14f045c17b509d83ee313a77bc3711ded41de07580ef12b140ae075902aa0d7042432a870d024a08147f2503f80a60842330c6610925401e0e4820e9fb3068c0cf88649f3318bc4da4d07840a07dc6834b5596aa341e6838f991ab934864ff89f70c66190a094c1291a413f162f586010b393e6615d82cf1a153d061e08cac9e7b2f0c37bc2b917ed179e18a81a113fa18dc8528c391f0205c4084810b13aa27d45518b910bce112c37b45e787d227f424b86db0da61b7c38683510c26182c501845709de168c1f785f7207a27ec50286010bce118235dc64d01710f5635d83d4947f0c641818a3e9deb0c0c0848c389d5f0c64716c363214932fe0858d9b1c5a0492367c47b06da419235ec111080510ee08483ad0b0a10ec36786d10d7a196c7a0816f024932be6528caf078232fa754cd250782348a752c6a120b1366e0858d9a9d3f060c17b4e9d82122e3a297c4eb035214ba73cc36320e539c63178d989b370eb42c0843a9b33068c81c4d978c66125a683cb55189d2d8e5b18d069a6708440e48321042d31761b2892e983b0d948394993a0e6274a4b6ce791839142627585088f931f1481f84d997b221e20b6c16d19ca25b413a89c484df0f1c1e28d3282ab234413e88de825b0a1c13888ea80c300bc1d4403789b2129c1378037132604b412382391b2e05541058faf00c2017c05484a7094a128431086130c3e032403b8ae71e2a15e409e81950f9203741a58321200e31720aac21104c2127c0aa4d97894e264c86380369b2b02247734d6f89d614ba66cc58306121682297c6330a5e125a61cc6371f352a7e0d080eb06ca2a7c0914c2f81c206525ebcef502492f063198f9a825b264c0658bd7025a129c01b89fd04220be4839835117822ca2096c4a70259309636a821097f7115c1f7845497af129c10b80368bc330941678ba089b3128424f85e1132512f613e89c2886b10d422a412d84de00dc4c984a1093e136410881e10942127c2f0849f217212f4130812d0a5a2f5c0138ed50cd619e45fd8d99078636525fdc1b31d3a0f0c7404bd797ae30bc0d986790cd63b540178c20825b12f40968c2b18720f04611412d804e3b54335867917f606cc0964bfb9d5e0f1474f4bf9824a3bd42ce499387ce149c3e2899310f2149c5ecc27b13892ea608b82f48a1318b42844993932642d25c1c01500c92b6674783c11d492b5661c8e9707863aa2537c6130c1628de1bc85f893273f643e24973834e125c77580b88f1f136c56c46f781de27b236ac1c906411a4e65f82b71c4113e60708ab6890f066c1b68f2c87f71b5434c40df81be100a1d8c30d21490a0e1b2839482db33944b6897c82b30c0c852412b97520adc5fc4037806e09bc0de826f0bba00dc672815902560a1c11c8247048a249c06689af0352)))) (q (q (ReplayFast.packedGroup 6 0xa0a437c9bb04f621ba5ecc47721b5264e0758365032e264c1ca4aa98a32145c01c803721e22aa413d87aa9553146428b8039006e43c47a789c784f61eb2439c9bf04f621ca4ded0c510f9264e34d869f0caa197c4c947c38212160c84445f7851e1f0c2fb83e511bd17de3e1828f0bee0f94501471586ce0ec20a8c637061a05422fbc7c3051e3ecc3e1808d0c5e2f6414780370c26182c1878715137a271c7c783511552159c2fb4aa98eee2aa27c7c62f006e31f434d870d15c6154c2b3859d0b061ec2554c7b11e9e04242978774938f18bc0d186130c1640ac86e835118ba04242c190890aa617da4dec9391f1e275238ac30f0c5e2f641478039006e26f486e893106a2145c3098aa90e2a1dde1b287768e2b1884309861f0c323d3c38a81b90376271a498c36506a624c24dec93906ca14bc832810b08de11e44fa89fb137a27b25ecc7c3051e2f647d9c3e513f93e3e084852e97b30a3c3e183e517b13cd617982f10226076a5ecd0bf14092aa614c83491f660d2a487c629121d1ec63d887af1e9d271e7c782f6937b184c1f784628fa71f443e984ba925b43d422347c3851e00e401b908d215e271c46889bd125a21e45ec87c310dd2a0618c90210ab62a02496c039138e2344857892d13c609ec554492d861e00e449688d191a220b24dec039215e0a3c01b89bd10f20c845eccf3510822f6486e4f3586ca43725ecc35106a63cd443849bd937a0c82554c1a3215a1b7c32a8f29137526f617c892d807242bc554892d00720a3c5ec803721ba26f41a88f34937b00e486e827b06a626f279ac5170c2604e480e834b037208c414c8f34955318bc554492d84f624b208ec05302391f0e31787c29e6b00747a74aa981d6029a3dcc6250f710a3e01c828f216523660c181028f73067446c46818dce1a84810437180a6085a147c371011a0a3a1b8c039097a3f4c01c8abd0c6614ac0b686810c1618641b8856b0f723cd4357c31d0b690dc601c8abd01d618cc357847b06e20c345544fd380722af425e8329061a3dbe31981519d721b7432e847901da068c7b7817102a1243e0d180ef08ee243a7c7c183069d3d362b385f29e6f13ac2d04f3584fa26ea690c03501f11a0601c84bd034600e4858830f0d02068c6908ae28d0300e485886af0ab61a02722c1b703760bc26b7c4fb165534862a986818c5a1a025e0cf4d0b3d2c36309860b0bed23661b888d89553065c24986df0dba195432e89939fa6048246cc47b0ab63cdc24946af84fa2722340c4970dbe1c342f2c4eb0b3d0ca613e89be851f14ac85a420d861214e205bc523161900e601b82510a4e149428e832903c208343e387cb1d46428c05b828f0d0219d4357803907e227d446f89fd0a3a068429389e90c6e125c36f86cd0bca3e3c4ea40398a3a27f428e88df0a3a280c01c89f50346236201cc1a30a3a280c31785270a421494128861900711abe194820d214600dc357851d11be14744fe863713da2aa44fa87c70f963a8c305861902162f044ea830313252f060e4831d05e2151422785b6955314744f6861921ca237c4ea81090606237c4fe863713273dbc4bcc08d12711abe28e820d12f2237c28e8a0313da27d44fe810b0b02068c18786ae92f3147410688df0a3a083419481e104a2428c05b828f0d0219d401b85210a4a149c30c89fd140609440d1862f007343dc4ea903901c60c242c1803920790fc630c83f091b3042c85686df0e1a195418790dd02420b3429e46af8c6210ea351c3f1154e12ea32dc30d0a5f0684835443b81de1574844420d865200dc10686a311ba14bc31a85250a42179c29389e70c321abc4f983b702160eb432d805311b2274c181843a91b3072418e82f10a8a0c3468a8f950596391232dc10b0342149c4f38d9913a60c0c2c290990da21a34350865b1fda0e541598b4e8d5f18d429285270c3243941f889d302120c0c4f581a1011a24dc0768aa88a5f23744ff84eb0a4a18d429385210c32068418c852f21ee3f544f980531df114be18c81a10c6a274c08483f90e221c2c38986590d0e1a845a78b8f05660e52106d0a3065200dc297820d0d5e235604688af0f9f0bec60e46af8a42149430586190f6e234c0e4831d08720bc2106c52f214643cc19485210a4a149c01b86190346365c36f86550d9a083408486af06062d3c04688d520561f3c2b2810c91ab149c04685250c3240ac1f8c44b07e11ee608481a305fa426a357c1090da612ec7c783a7074a1ef4221830308962d3c3dc80ed011a1dda106d0f3041a3a8c2f2808d061a317483945e58a4218640e4831d1f5e0bc414c8ae6841b0e9c1d287b11546072418e87bd02160c341068053178114be31983290a42149429380370c3206a46cb86df0d5e1c3429785e507f223822f2c8d31faa43dc46a88e100a623642758f348a5f06a46cb86df0e1a428c319852f13c6264c83981090d8625e41fcc4eb07f114be01b85270a4a148419486191faa43dc029852f061a3482297c1a91b2e1b7c38686330c26182c28784eb0a5e0c6486e8ef90b3e0d442a985e50bea27e24c9c1a91b2e1b7c38686130c16143c4f189d7132613ac29783510b3e154c2f28d6ea1f30e9c1d287bd15461ec287bc1c91faa045c27882f70f9a2a8a872c1c9063a2ea2851c5270a3a0f9a835c0eb15530d945544fd58392) (q (ReplayFast.packedGroup 6 0x44c1f88b91050620a44228cbf10911eb6108832107fa146c3e986cd8f7625b235dc62f092e408c37081750d750ff60e7886f025a293c1fe8097062618bc36643fd825a025c4378a4f0346073c3178eaf07fa288a366c28d04f61eb44a2452f851a32021fec27d14b2213c34f80eb0a5e0d9432f907e839f21bc0e78bd91075073e0968097039d052e310861f02963d9c0ef43d7842e083c14dc03107f9073e428886f155206b43f08d0d0a363ecc4a38f8f11ee18640e7886f025a184c3058c51010a025414d83d71dce17e43668f089f1f3e3c4284fb390a20be47c7c9470346184c30585f906a241824a3cf8f0c52068c8208ef700b21b844a3864d05292146096809710de21444378eaf06ca42927c7c27b14653d3606c8d2080e318bc03849e982ca06b2366c6210c3e1b3405a89e89e9309f44214f3181b2025c690429b9c8a021404a829a9d9b03942014eaf861a0c3c41d4ea7862630ba71fc049089131460188064912731444494d9b834e42a269cc631213d343613d87e28fc309ec3f04c8184f6282a628c27d10fd01461da8050985f18bc02c8f9d02ea25ca55bc88f04fa22aa51fc6310f59288e44588430c6a1eb6075852f02e21eb244eca23113a2212451ca3f1145288e13d8a22947f0a3455b4a23851a288a451ca3f1145227613e889c982f09ec5154bd984f623b255bc27b14512aa65548ecd04f628ba554cecd1151293e527828d04fa20ba52cc283109d293e41c827b11d528fe13e888887af0f5c28d8873147d290e309860b1e990f5e43783e707ae28fe22a896c922b0c3c48a4a3d860a1d7a320ce3f0c82392a4fcc3030fe127a60ca8ab70c42187c06e8c2e93cf050481949cf8c6a0e52358c45700dd0f2635883c8939718c41ca49c589ba0efa4e1c2e3042126f662882bb1a1926ee2a282a292f30ae464049539c9a14b4725414b8096052a349c6931aa1252e74882b91c2524b647b806e923339ac72c83c7182d08d627d823491eb3b6c108487389ba0eda3dbc49f0f6d21be047812c8fa7013c5bb47c39d423af41e28c308aa32a9c2a847bd86a60d941b389528f7706dc22a82e915460e9c1f84559821614ba1f8c45708aa18641f8855909a63d3a3dbc4a10a511ec62b78ae28f5b066c1b282831f92053a380c36506a62542369c36506ce25220a5c6210c26187c305814a8da33a9c1e18e928d9b188430f807580ea01cc0ca45df81c20cdc14f404980920eea282c4fb046104d62ef8239048e04d2147c07b0329052e27181de825b00e4147814b0a0a04b235bc0f111710a3e01c8271051d1a8e06d80f88ab340d422a44d986261ee2147c4d90a0a052c1478559011a25122fbc35120e51566282828f029628bc01c8a2906320da4839450587ca13660a5803909b20a1486444d980720a1401c814b09b23abc86544d984e20a1444643d58ca63ca21b5c10505ed08be27d822e829714741ea814b051e244a0a5c50521e60dac14783d50a3a14942938039006e186452b88191d460a040d08631063226bc2ac814b161a13647a44559863218c40d08a43149e366c368808d0d4225941b483948a0b0a3c1ea851d00720a14451443b82161604189843a86d70a3c1ea851d007200dc52b8a590c4a0dac1408319034226bc1ca869b09b31b3428e85271486295c29085250c32366c52790f7021a28f2244c0eb01de252a221c5590f850f5628e803907aa110c143891888870f5428e8039051e0a04465844311ea0c1473c43d58a3a00e41ea828f1a72110c51f8e788887401c17c8e7887e324b422443d59d5e00e2147c2870071052e2a1856708ae341a086c1090b061412038d0ad0b02052a01cc5f700e20a3c28c851b0a2e00e401b860b0a1e186426c810d13ce270c2f380a30aca0fc42da89f3063a0f544e9410d806e17dc03884d90a32146c28b80390c16143c30c810d0b7616d422585650ad612243db86d308861f4c0d18629043d0436287803900e2146428d828f0bee136401b82f9063a1a8c1f885650c6e06a435b8ae30c6e06a408690d713f11ade4e589bb043e273a351c5190a36145c305850f0c321b4c22187b121c2122422586a31a0e16cc0dd842716e241ca086c10d2059136603883e509b119ee1b28f3089b3136401c90ae89b301c41f280390bee182c30c88d110e6068c26c867b0b6a158c4de862908ee1a04249467b851e17dc01c831d0cf60424437467b807217dc17c84d9121e26f42b18ae289b32aa4038428f851e0f9403844898f7a1eec7a744438f5a1eac7a7428f80724232038c039051e27142fb88df00e213641f089fd13d2028c24481a10a1e186431b821f092e27d436d844b0d723e441d58447088604141f7863f13f604c44bc44f3a0160b82038c28f11be01c44fe89d5060604244f681a108b318dc8474071851e136401c816d0bee00dc03889fc8873137485c4071863a237c305861900e2113c2dd425d861a2f6210fc3ad1f1e125a038c31d0f961f1c31086130c3e182c30c8ba91e12138c038851f087212ea038c60b0c42187c3098619063a2ea427181c11e12045c31b81cf13da06843e587c7138a143c4f48b770a52028c55184f30962125c07286db080619f435c825d07a601c43808579063a085a038c07108b206ac49c8f5b043e19ec35b83ce89b30a3c01c84d89f1f40047c842838336) (ReplayFast.packedGroup 6 0x2eb65f68e03078e377a472c49f095615da1afc35f11c90a3e1168079051d07960f281e717b92d965d68d6096c334445514b478c32359c17a4b1b9772386415b8cac961713442628e3884db06e41364af79dfa3b82560c58d05e52a5e7a785349417133c58d8b0b152e2bdc5b283850c42183c1c3838916c214d42968a110526282a54bcac1153a2a5c5a34eb393aa0c0c46f4e8f8036002c07c4af78d66094c57b4cc199823a3c2088eb2a1cb06840d28836a1c314548704b5f8862113a539c2fd0a5d05365af814d21b629ca0a6c0010782053286dc3c700013f16315830f1e5a1a6c7e28698a1b315ac55943ed8a760fb286bc8cb01d6249a472c2ff0526160c2e188e50e16434a472c6870d1e2392864cec301662eea78cd02d1e3240ca862cd4f027205a401a8fd08acb15b42b284baa16b0e2429286228287050c85a50b98bae3dfa85ac13f0045337e1848cde8ba73f241ca45cf8b9e174c25d40fb801e007c07d4a9580162a52859c63d0b1616ca7bec4f71ef9427e0b38f4c879f13d41e74a9189a22a4284dc47b06da3b92847c5630ad202da844c3870b1a188a5ddc04f17753b3e2c585b49a8b3b3c0ef4bb9a1120b3c15c8c7884df2ee41378d44977713941dd46f7977207e437b4bb997862ee41e08bbaa01f0cf48075089988a0aec68245418a82099a2a5c5490541151e2a585470c45313620a841b1899150605582328a7f150429f8622a0ff17341a74b3f81ea03dc7b04b3d967e2cf40ca506b8a2a070c12d504b8c6a05ca2c3c5890b0e12ea81ec39902ea1a6c32a9010a06b069481a50398b16112c2d95035a09602fa819c28d17b140460cf90109e7f3cfc5ec502d8c664102811c6390be514ce30185329a0f0c6478b4a9f861a2a7a35ec49f0946341c35e8403002a0eea6fbcbe51bee0f1c6eb43f1a046263413d886686e30fc41b8502b876e21cc813c4e10c45408e146827d10ad406e7ed826b0a4e21ca805d05500463d84021826aa00f21a414689b484db06dc1364405886610142165001834a0e5a743ce93081a3a1a6ecc8a9050a280a4edc36306a6276a024c4ab0091375620b8dd480cf01140334be79bb20f1c5f34fd39bb237b42088c6e9f970dec2fd48a58516144429942df8d361a5c344868f114a0b7a381c62d0e05096630986070a6905ce0d48bd682d709c41aa82190c6a144c0b5825902de05cc80d416b8cfe19f43488697066605ac7bb403b807600027d9c4f5048e2b924d4c9a9136611d4492492388f2248a7aac1a91ea9335627d8cd49b0313446c04f978b1a439274ec3091d393e4628a8f909f2b172c7bf4ba98b2e2ea2761c4e51d85353e1bc8d4e88bb121422e4db99b8636dc1e08db89a9701146a54f8f889211527b3c07b067e03840a34f51801e005c0344ecd808a2dda755c1251d373cfc1c84d678086359a716c6351f29378e13a828b1439333626f81d88e3f333438f4cd589be33526c5c4f509ee362a6e9c8bf063225fa6b5cc33179e07a45df496f92de25ec45f80e312fd14c62988f769aa7370c6db83c717b91c161e383c31d5514c63828530924711ac4914cd78372093a666cf5121b2354a5e8c98704fa26825e4c029161d2eb60fd8bc883fb335c0fe8bc3175a07c45da41fd999a07f40f28bd0999b33346054cd79ad6081c0f781fb19ad35ae6b58ccf03e634726b5c1ff03ce35aa6c0c4c90986356a6b6c4c50996134474b4d6789be076a666c1e917952fa66c082411bf11c7e38f8be91ada2ec238fcd670e3e33326b3c1ff03ce359a6cacbe903fa2ec26b6c1ff03d22f225e6cd6d18322edc0f48bcc9adb35b469681f319a135b60f381ff1ad936166f08be5078a37da6c1c99906ae249a3efcd83051609d43ef4d838f4609f43ca4d7f954611525f0cd7f17d22f8c1e08be09aff378c1e283c71ba534462a78ecc9a1b00ac5d04cbf89923a6a5eacbd504822ed265bcdb71b720f0c5ee49e1847e278251eccfb1b06090470042439afe0904677423f8486361411f8cfc93c335f46e7824119d925464f0893906aa2542381cd9709d61c0a30fc61909ba341c43940df8c42187c06f48f5947a23d2653ccb7081e329a640cde11bee0f046eb4c17826211bc5324bd98c6a0e6251ec319147914c631a853097af3e4c78b4b1181da2c4252cc1a9147f18dc7cb4a239e323f324f0c36906ae278203fc07f1b2927e60d481a1033622e24a3c45707e6115247ac9f90edd22f631788bc85bb1a5c34788a505b914f63178fcb0a7923965c788a582e20cc21fec28d07f9224e2ad90210c2f185c2cf486f80ca0842428c7171545071e01e81c6909309ec516484582162f5c81347e191ea085a297c52f1125073e0968097039d1b363a3827b0fb9073e0e786cd182e09ec31888e912860c6402c8a9e8fa7085c17482108d9b073c4378eaf114a20dc51f884c8d77314410843f1851a0fc21fec27b14610fc613d8a1c86e3226413e8882839f0ff428d83f10d9a069c0e7862f092e1b843268371034e02e435d809f013a0c6447246cd839e0ff428d83f105f2069c31784970dc2193435d805304220c8428c8e2d0d991aee0d380b90d76027c04e88e48f77321470282b71a211eb60d4849687e30fc443783d687e304b404b83210352073c31784970dce1a8417c83fd0a36146443787ad00a631442788019002e))) (q (q (ReplayFast.packedGroup 6 0xfe68678b870e450f561d283a706662a8c00e88f5074a0e9c551862f0f5a1b7c38683d50aa610c407484350ebe0fe43b6443583520e941d38aa30c5e1b0c0828109089244ac2bd8d3887ab16742cf858322550cce89684b3095a10d425284b70eca00741d38053219e1b7c32a8455085a03a41898122803b10d408383a5074e1c3c4068aa30fda1dac18483d5003a445440c851106661e1428086590e223cda280c76b032e0e941d38aa31fc61fb2199c7ed159e2054242870f096e00841518d4f0ff2171414986050d1a3a7200ec1a107c6200c1848109159e205424283330d0e40c40e08f590fba028c31f813102661e1400e87f886671c3c32981210a021fe41a983328a03140407587848a030de428043d58ed60e941d38aa30fda0c240848acf102a1d1c0cf83d50e8e192424286870c7e14e45c781330522353c3fc457d9c1e14d229ec1a9061e14f229cc7850e8e04c4324863e886b10d488645018c7617342fc439b862619543868121059a1672199c1a10c620c4c1d38395156a1a6c074870d05ab16742a98430820f041c413910d0ee2115418983a5074e2a8c3fa853910410b4e6bd8ceb048237120dac367061e31f2083ced3020e1dbc3b5817121a61c4437186250f721d4c73d876908da1242083c1b5020e3b4c25b84a50ae20d9c16982d50f1106d625b84a50ae206d216ace7b102e2074236906485a7189454081b5012e1df2083cf931da60d9c25284b70ae2041c3b790210d3e1b8c0da87891cf6207440b846d1ee106d60108011074e052407c8430820f041c0b890d30e261a8463e876a82e312dc25284b3095a0e941d385810b061d94551875e820f156c315839b074e40840d08a810d361a5c7e286010afa15fc2c186550d0a1a3c2808cbf086203a45a782d505a605c408381af04821274199868303693e4e31584b7094a12cc25687590f2243e45404f2f81522a62408c1a90c523e4c797421f8a2a087a3f8d10f07c61f7a387c3a5074e16042c191168c93027c04e91228927067424986e709060e941d3870f0c92042c40887f0a1f316042c190f8a25b115488f512b89d61fba3bec3a5074e16042c1877ca25318dc3158820a24f18ac81a5125875a3e42288c5110a26448e401910f0fb9305e32f8c169f930db48068fc920412fa66708be919ed2a6e0c4862289a300bc2688a9b01a535066a08d3685e316341784e619cc20f047354d419a820f046a84a7f89a229fa886d11f0196443488f4eff9dfe118a535c027099629ac76a47998f360eb43cc5121854a08847ef511f874a25b288ec4d11da9071e26d81c690232a8c408472788f611b4393401d803a12cc7dd808b0461446e57e8b6307822d52550c1c905452a765508a9ca2330e941d381090216445e3f68aa310191d0e23c846b0e4f1c9c73d8742a22b445440e863310454456316862f10312a9e2258aa68f03115c4b6477d8efa2a8c3c05113874a2f826d6cdad1bfe0ae467c4acf874e2b3a553c58b154d444631e8f649cd339a473784091cb5443e29383a501660f72886c019002201920c1c18302f605a23cac795051209d439947958e5a09ec3ca4eb79d6e10446614ea19d423a2c1e08ebca2170e9428d83dc9d633ac4745840f1d7d3fce31d85f90c2614d273dc13b1fe5271e1e28e7a8e63271c39882710e65271e14289c68bfb02cc2fe4d098596342280cd0191e25442624f84ab152d441e1428864a20b0f7c5dd4c538b96436420149a993520b2c54e49a99352314c15a8c3e93530acc1668d0e9247248c4d451039fe22ddc135510187c22eea87fc30f20e51afe02286bea1fb18cc27583c88cc306742378660a1f713bc1e44bb98c7216d42dd856b089d2bf65dc8afca05304241849028a1db1b3c41f47938e5609ec3c950ad80ea43b26c0c28b1b0122ae14488aa850321a4140887aa14f41dc07888ba907320e44654ad18c7216ea250c4a115a1213e427827b1289413e59180e51df920e614488389b0320ac14688ca822304448534d6d8a86100a69ec6190c1616ea25fcd6d1b0234f425f8d3aa00f158c2b484ba9bb3401c1458289115108766ec8287209d071644c82891341000e11e825309ee0714001821c94e729cc52750a78b1611127bec2750512220a685cc4f0566342a7bac28b04ea0a244454e0f8a3a073a64fc077049d320e10181f51aa131de054826a970f069c8564b85807214d25a6cb4d10aa01744164b4d80b6016445f4b238b2e429a58dcdb3056e31d257ecb1b1a7d2bde57b8f629597033c7834aa185720b2c1678c76953b2a7415b82c91c1d2a7664f82b119052a660e4826a90a33dd405d419190a23c220c6c28b051a21aa0bfca0b170a0e141c38a99170e05fc5708b2282ff2b2c53d8a9d15fa090401784c9031a0e140c8817f030e0ac41558b4d167a059c1c08aa10bb63df476a4a9d953a2d341588aca95d30ab459e4a9995960e141c382cf05722a647fd8b228b1f12342c745ed857617b2556c3ef20990a9e2a482a694c31b9c3508ae88b4314741fbc63b0a6905be08b85971e120bdc0e48326827f04fc1fb846481833b7407f40bb817605bc06045338c5a1a6c34e870d0dfa14cc2d0464982121922363c6b314c207ac55644218926108436386dc951b18ac0988475151943de04f8f8aa1e30c9c17a4d6797762e426b0c2bb19fd) (ReplayFast.packedGroup 6 0xc040e18cd70f1905160dd81b9068e04e40e28145029e1fa43cb877b04ea2a32180c1b719a206ec6b481b9068e04e41a485bf028a335c0a78c7b0f1a1efc3ba830108ea0ae41a741c5837606dc0dc8349068e184474f414f829e06dc0dc8faf029e071425983e685b70cb416c82db0dd512ce0db81b90e3111ce83f837c87e315ec17b43e388f63d4a1aac3590f6509b6136877506ae1eca136c35506d21dfa0e2c0b30a4e09b20a7c75b0fb60f8c852814f06c61eaa0a7c1b9049e0fc43f280970ef211cc3eb812f06a2066c259869f0cbe07140a744b387c60d4463e87da87e3025c2ed87e50ef20e041f881450fb112b632e86990721129634f86e3208111ce0dd81b906ee34d21f8c13108ea3f243ad43e3861a1d6a0e2c0eb0eb505160a281c487ab0f5482143ad8c5e3f921d3c43d1fb50d2e1a5834709fa2caa1d2c1f303fe334a1cbc5a50b56188a1c9d08b01963c14020803f0c8d0e3e28e8b46871b186430585b2869f18ac5998392850f3b646e8420188e611f423c8a52838b06ec0dc85d7069d02fe7ba83f080d30714146828b10bd00866c08838803b007460883c51cb500761e183c1183100660d08f3f169d004600c8201004200640088201003a0e9c31a82871cf20d8c0d0851122322ad429880e901de140c40488210ad610c2010ce790ed5006625b84a5096612b400c85e70ed644640109119002214ac100874707ce192402c819f2022443c32b87dd0c9a09fc05f40218022022c31a865b0f090066008852b00320f9c887839680330804839808f011a1dda008c01100d21fbc25b80210546080440c90730f9e0d9c1a98787104a353c3fd401180320e340088f02871b0e945f0838d07c6146c1f283ad034201a4100801d0a1a1cdc39d8733021243843a08aa7071e1b32286c3ad00d2080413d80590faa042461c86cc87c7414c00e43ad8ed601a43af84b700420a8c10090730f9e0d9c1a987530ee2353c3b043979da208040b94171a06e0b82034c01d074a0e9c5518171063a01a40298201074a0e5c3aa879b0f3e042c1378637214a0b244804397874a014c5f081f704dd01a600e8171063a006400880690a1a1d5400e817103420e9418e8011003201a488f826f17c216bc13983a7154608041cb82cf20e6048c32986550d961a6c1ca85ff075a0f8c401850d0f36042c84c450d874a007488f8be10b5e09cc38f82e30ded0f8e88783e30f290eb600e8171063a004400c8069074a2f841d38aa3101e1f7c0859099221e20121cbc3a504de0b2c13941738c6e05ca0b8c171072e1e8c3b68201003200441d2806900ba14045ff439782e200741d283a715460f9428683971ebe443c1d6450d8316442c1d283a715460eb67a28201074a14341d687550e5a1e642ab43ad84020e9414487410e460eb439d450d9e8a08041d28cb688b3093480743ad80ba0eb20b8c17108b2431c11b8555003a1634286873109261d1c100801d122e1c9c3a187510ad61cf22aac01d0b1a143411b8731040206942aa863717ad155600e858d0a1a1cc41d283a7154615522abc05918011556100801d0ed619245dc8059225240d222cc81902e2080473c417182e21f2c22c88190402022c60e878688b305c43a481710eda0e941d38aa3101e042c10088190c6e3e721d6c3ad180105c600c801102e20e9410084590a7338cc71c83c517fd11661d2820108b2140660083c11815116610083a507930f0c1e38e42871f116439e420397aa3032100c01900223c0c8898201061a080c1c7828d0ed90e3e18687228407080c1c6d1110039080e186875d04020c3413d8722840314043f8838f071a0c3425b84a5096612b41d283a70eaa1d8c3b5820304020c041e4875f075a14e2280c501061a1d6414383e50ed914061c7838d061a12dc25284b3095a0e941d3850105f61d743af827d15461db43b283e30ec6087c3b5453995461d92280c30d05f2007425b802105f61d7c0e4912105e1124e31e85b4886b07945b243f99446410a1eaceeb05290e5e2c682f4803b007422b910c86671b9c35081b4860b155c2aa866485ab160c182859c820f18b42758cde817b1864224409f983e30a41e08c36803b0074199874d0ede041c5678817096e129425984ad072e0d8c1fc8791103a18dc1ea8807013e410416a87e31c3a02f43c443d5803a207431b876f06661d340cf910f0fc6125c16ac01d06661d3413d82d510390e5e00e839710390cce00e881d06660e5e7699072866700741998823103a0f543f184b7094a12cc256836307f23c443c84333803a20741ea87e30ede068c08384b70042129425984ad072e1e44199828b0f4e3b4c830835107f2088469a8aa11f5d0fe600e83530ff90e5e00e881d0c6e1eb437386a10ede068c1438363072d0f5600e833304fa0f9441143338c6e1eb416ac6e70d423b4c78b40bd826211bc249401d803a0ccc1ea80bd07f20f9486786df0e1a0e941d38aa30c5e10d40848309120203a42c182d4886b016439b43f9803a0e941d3833315460f5405e80e307ca0f7c39b862f0fce027c4b9417187ca019205ec01d074a0e9c1998aa307aa0f9439181710ebe0c1c05e8754860f13bc1838d9a817b00741d283a706662a8c1ea83e50032004403283f90dc2193439181a7095a02f488781df042102f639181070c761d8c04f857d0179)) (q (ReplayFast.packedGroup 6 0x123c55782b905960b3c5818b09213e2442247c8ff000207b41fd86150c1a123c2f985d115ae14b42f189b70422032c1f345d191fe00040f6848f07ce023c04680cb04222d0c12385d114f10fee00083fb162a2b6c5b581f90b0a101c03086ad0ce60b6c1238b948ba30f1c5b345c390a6212c236884c8987130c01683a88b0b1944596800115d614de46d8b6e872b0c3446e42df8b0a0bec14982df072913060858900896f2c9415b8acc8907120c5528a7d05722a1a241c537165e0adc56d43fb8982131456d436b8ad63d2a180c31311250a563148f9c84ef26f41678978843309ec144898a838b2c8c19041779b8e33ac15c8da4801f003c1ef811d06a2053c0e284830f4205dc395419988ea0fea0bbc09d1f15005e63a8c5f057230f2007c11d06a2005c0078294828b18a424b400f801e053c08e83510c6e3c92007c017001e04741a881bb036e20043c1819904321fac13b8177028909de0db81bb029e066410c87eb16460c0210cc14f013a04741a882fb0ba20e4200bc017038a09da00bc14f002e06dc13a872b158a0842007c00f023a0d4410c829594b21d1210cc11d029e0a54331881f10020de41bd87f70f8208645b6867f1f2a1a447c28812852b0a54331811d06a2053c0dd81b710021fac3158b2320020c0640582dd8d3e1a548924295823a0d440a78663100218ac800869f0d2e193c33e82950602014c3ce81b70421003e00b81b7001e0b74437827685bb12dc08e814f037606dc3a2872f04ea0dd41bd872b0e721d3c2e182dd0e6a2c8c1b5873f0e9614f62ad853c85bb04741a8814f05f60a4c16e8c7c8cc7047432fc35114b109de0a7825104ee1e4a32cc04d16e9195e69882bb1a05194e0588022890f0fbc46c901287f704c46c683fb090d192e0c88bbb175117062e0846d0dd21b6c7d346498c32182c2da44dd89ba409a008c011200d191e00891088c7f00447fa4565802215922e7c0110b9d18160088a96828700440a146018022402a2ffc011167d17b60088fc08bcf00447df45878022161a2ebc011211d01fe008807e8b8b00444f34137802204da05bc011016d15fe0088b7a8afb0044828457980223ea2052c011014915c60088f8c8ab3004478a455780223a8a2aac0111ef114c60088f4e8a2b0044384451380223caa288c0111e4114360088f1c89a3004477344bb80223ba225cc0110af1008e0088022896b004425d44b38bc61262253cd6119d1120e0f081b71ea21c7a22cc1a11d550fc60c38a9a84a718bc129435588121342183c583060d07961a889a883c7078c0f2434f8b9617ca196c1a91e310cae0178a90860309dc83541c38c62070a16dc02f22390b6631b87ac84ff299c36342718a3a2a62136c1a921c9096e0d2903284af01dc22c4255802209440a78f60821b0bfc086425386123eda0e1c3190ab1065e186899282b3065c77b414b89be052a099c19b0cf504760a781b904aa094c18081c304a609540ac811d029e06ec0db809704da095c7da8485026609c4397809d034e12cc13f87b50a2a3f1c331864b020a19f434782f704b63c4c16c87ae84ff0f7c0e1c2710372093c12a81c306aa094c0a781bb036e06e439787c7013a144c13f81a50c6a3ddc6be8d63160e1a5c195832d0c7e0b6c374810507e21eba180c4b71f61094e0a781bb0372047469a827104a61ce2138c08d02b109560ac808d06a60952136c11d0c76056404b8f1b0f7d095e0ac80970f8109560dd81b9023a34d439c814f04a709ec12989e10f65094e0ac8149037606e408e8d350601071600b81b7001e21ba0bbc3910c620be4178881a82b3335c13881bb0372047469a814f036e05640e287b30eea1f04097819d04a6070c6b1832d04ae095414981770f5d094e0dd81b9023a34d41364177890606ec0db86371f9a1a7c34b8177069e1ba20e2c1c502b309c40ac823b0472094a0acc14f037606e408e8d350f8231ec13684b9094e12d4257875721ba1e441b581590f5d12ce13d814e84e309c4286808f037606e408e8d3504da361c66e801f001e0adc07c84b28a1b06ec0dc811d1a6a053c66b872f04da09ec6be4271846e06ec0dc811d1a6a053c138826d1af912de138814e823b04741aac14f04e207160dc89e0828b3f348008744823b06ec0dc8cd70fa204741aa836d068e04e43ba411d828a335c3e8850d023a12e42538571096e071208ec2f9036e0c743d7875702120d9c81081a10386094c34d82b70caa0474108450d95fe0512129c14f036e06e41298cec838b053c0db81b9038912de0e1814f037606dc0dc8ed90572094e66e825319a112ce0a781b70372318c62c825318a90dae0dd81b7063a0bc20e2cdd11ae2094c6c941c3829e06ec0db81b91b0e369c1298d68828b05140a781c518f61f443c687b30f8218ac1ac848303523f3434f8697029e06ec0db81b91ac635f46d381c304ae095419587af20ae05dc1a7c57b06d507160e2834f012e1e2a1a7c1c5069e051404b814f0efe023c392809d14b90d3e0a7825104ea1e4c04587728603025c3bf41c5828a05243ff81c519ae053c63d87b30f8218ac38d85c3025e11ec34f86970d32197c34786ef14ca17b477141c5828a05243ff819b0f52053c13a8a3f103d05160a287a9038a1fcc0dd81b9068e04e43c5814f038609d40db83651ac505161b3814f028a) (ReplayFast.packedGroup 6 0x1c244f482388e13032c3844453880e114a384c2110396085c0548251029e0e2411c8237026a1bbc1238fdb1716095c69986cb0e0e162c5598383035617b2123c26f048e1a52115c22b0e0e134c11e47078b4e16b40ca46ff9a2634741e08d14826b3bec5dd81348def2efc6a883c71a6d1bbe130852716ee04d2375cafd02520f1c5aa46e99a26346c20b8c408d9b0c84365c5a90b620652361c1090cb51ad630786210a690d3608e85c506991a5656a8e7d18460f046154685928e3e3a00ec01d0d6a395a2f3c64920a50a6e31d8535006e04b429885630c91092620a8e76848b18e42fa4239847209142f3829b0d8609246918ff11a5a1a141e086951a4a3b3413546c3847209142f3829b1ab2338c34a804522050a6e12285e70d86348c14d86848d87092412285e7053635622f3c2450196179c12486c28bcf032c1228d5883bb07742f384d10325180600a86008d8f112c7ed4169830a05f40b445558c22181c2da411981520e2404381391a9e0fec2aa804709760462361c6851a4519160228bbb2205091612382451cea1b1c11c86c31fe209141238e751cba0f041e38e6518363b3432246c3848a091c73a86c30d8f39741e380cb18351b0e12382451cea39741e083c71cca306c0278c508d6b398c1e38c128d3307e40fb8c188d2b02bc628423d8b0e07ca11dcff107cd08e611c823b047a09246ac423d847234b411d8bb7078e348a11dc239047a08ec1248ce7019608dc59584a90f920f7c877423d819608e411b8d2f047a337459584a91a5a1f241ef84f11d5108e612382450472032c348ce7518360f1c72e4239848e08e412282371b2239d459584a91cba08dc3e483c718360f7c2788e5d07823992346c2e320e91a165db83c71a591a0e78390148cff011462844d781b2008a253c4d7094d19f633e80ef01e220a233ec83301d6211a33dc6390cd314342f9466585860b1c67f4467897611220a1c14308cd089e11384fe8cc7173c231464584d600fc628411981ba046229dcdfb19ee0ae46d544db84ea222226bc2cf163512ce72484b2898f30f41628c74800b37846b284db000912762f48498874333dc63682b71b5506c629d84d6800b37e46f58de91aca37d46fd81b1098e13d41d0845b0a7619a424e86b50c8a0012330c2c9059631d232cc6cf13fd195e67582bf1879194615e82ab1b4d05060a0813d00450d265d983488c4740a41e28cd88c3718bc0d3805b21f5185654e86571885152e2a581f703f230ea025c3350e2d011e025804703251836072854f1555174e0ad81928b7b16f42e88cbb082a328a2e8c409081632b22decca7198916167619075063a3c222acc07b0325152e67f8e0303fe2fb2000c0010cb115260008f2689bb000426e439380020e4a1cbc001072d151e000854a8a7f000485640c180020302147c001051d0a9e00082a68a27000485a44e380022d4a03ac00100e913560008546899b000429f44ad800240aa246c0011a89122e0009088890700042de442f800215221fdc001203d0f3e00085588747000438e435780021bfa15dc00109c5086e000870683e7000428941c780023bc20d7c0011db906560008622832700040ca418f85f22dcc5c98d948313066c1ab85d31ead04ce0cd8365095a04ca0c0c00102b63bc20a6c0010cb20eea068c1310cc1018600d8232807b293c0778370807700247d0400785f620c2000c14d031e186c2c283cf0002133400085d1091a11540c040018002120c2174001800e00f417e8585007a000401d81f1000e244408d84070ca2130c3528675038e0b0c56388db14c500f61e78b3500020f1c53483c10325001e1e783fb0b0a101c15d800103e600ec0f4860d056e2c5c07484c5091612345938b3b01a2135430d818f03820bd42a282a1066a2bd41d1802b031229a40d78b3500c2236c35286ad166e19d4339803d0f1e3b5410d80068c1b0fec1e7861b031e07cc01d81c105ea0aec246891121061bc459a8b3b162e0d5459c43fb879e186c0c781f30076070417a82bb0b0a1834488842907f507ce15d81f3058607cc15d8911058a0af41558b2f213e2d420f9c2bb079e2d140f989110c2a0ae458b4615879e2d14165909f166107ce2c283cf01d207cc2188b57162d183616182bb958600040c48a6311b60f0456341f3879e0ab415d8b448327236c59b418983e624442e8848d08aa07cc488860d03030f3c0c9818f0302062459e8acd058a2e22306c3cf0b0a063c30d84cd807610a40e082f5099917461e785850c1a186c84285b483e70f3c2c2860d0c3607cc2e88615168216d230ac1f30ba22d5c0c0818f079e064c246818908aa2ba459245d1a1b62d6a0f9c05301d200041f4842f007607cc2e8845b0c2919461618ac28c2b436c5ac45d1879e00ec0e0848b042a231a217c3cf0b0a1834246861b0b6a115421745378482142a26ac4d50a6e2a2c15e8a8e8a6f0b0c1648b3089ab2ae453e82bf157d13361e78193031e06040c48b3d07f62b3225bc08d012e1f221fdc6f105562c921f6c03301f10f3e1e7858507da0fec1ff848308610fee1e781c1000213341e283c114d90fb60e0803a879f00041e783fb091a0fb42d7845487db03a42c2842d16ae12da1e7c3fb0b0a24442148aeb16ba0f1c29b8a70800b0f3c00283ec89072d5c241448f8ce60b6a1fdc3fb09aa))))) (q (q (q (ReplayFast.packedGroup 6 0x57c0c9412d8c3204b23aac49f1ed118063d48c3c8b7b03743aa44e78a32139a20dc41b0b7a106430047d98516237a3ebc2fb11851f563d085648fa331942048c6a8f97375c63684171be91f1618f87408f833dec38b47ad98ce1eb46f347bf9376151438ec0e101ba1c741504311859e33da17ec31105fa26523dcc2c9056e369a3cfd07311911e5631c85b48e83131c3a044e989d21e7c3ca47b585860ab467447b38bee36fa3d8cceb18c20adc6d247af80723dcc0b6466581d6048a263c665098d1eb61678cf08f5733cc1678c688f530b3467f47a7861a22fa3a0cceb0e82371a253c4a719f517de185830d0bed1e8e2b481f28f4313f427d8706894f31c41678e02802f129c00b479f89d22da420b8ec68f3b378c5e84611808a0dca303c6110c0e16ca331c4091d690fd61fa86628f37320c7d547998aae09aa3cbce2b1c5e0f047144579a02e15e23cace9908323a4a3c9c00d1e851e461f2806a8f1f1e3c16482b118fd1e3e70682b719351e366828c450566348a3c5cc7119f60adc6d7478983464242221c62508851dd62e387748f0f00dc51e4785806e2be23c1c36312611cee1b1873a8eff0c4c8734537899614da16ac63105a918fe82a863e8efb00dc5c247718c6a1dc211fc037047d1dee01b89e08ef300dc57245718eee15c228ac7770a291d1e2a68746865700dc1954777a1e6003a15dc1c10575110e18484428eeb1844629477386f243123b8c4ed114900e601b80388edf0a240b94549806e15246e5476d816a064a39bc7371ba51dae7458e91083232923b4cc6519de0adc6d447639efa1d8a3b2cddf19de0b3c632476390be09ec4c34761825e4032179c2f31c8a1342300c40d0c023a220fac1f517c91d7e22a894715451d761bb871708591d6e187830d120d1d6618682fb11e51d5e1818a388eab03840c9413d827a01fa3a9c2fb061a230a397cb710e5d111625d84448c8f18ec32385350a2e00441c6441b9d2a106c74285bc8ea3162c568474f86ce260235ac30f1915179e57f863b0d6a182432385e706ae00423a6c0cf018e064a2c7c58f03291d2e31e86468c2f156c30b81b4894f03a425341eb86ce3f120f1c1e319d62ed40f58cce8e9318ec2fc443584de1bbc164801c83c710d40f181f703ea2f2a3a3c33905411d1603e808700451d0e08a82968e830b3c630473f8c5e15745e08eb88e7b05cc4ff43a59ad60e946b981e71aa11cee1b38365127911ce23983828e73346472581ff180d1cde18b831511c11cd63d8873483b307040ec82bb8d660aea39aca430a611cc65bc87308e672c8c7618aa28e633b0c82283b68bd718ac2f58fa320411cbe64b8e0b056e34a2396c9a512411cae084890e8e4b11e423b892a831f063c81d43559b6e36ec6e08da51b7a0d54675472399de377c15c8da88e3b0e140c945f5823a00442fa446b88d6258a121c03704851afe27e81948c3b36d4675824b1b8912b631e85b30c3a18f42d990b30c2212b2345cbbb076e2de4822460b9ace2c8a2fbc30f119917b66a88207177d16de1e38bea8b2737345ef83c71b91090e1218ddc8b2333b46e681ff17bd15266fc824b19ed149667d8cf1078233ba288cced1ba20b3c63144d596922b8a121c03704850b4e2188456819300dc16940c38192030a240ca95090112e618d830910b1091e084868b2061018e0188063037e091a14cc4cd09a9030e06181af097104a65b18afd078604a2142cc770c32182c2db423995c607ca096c611050900de0968239046e00dc14c86b50062400c783851087ff2b64760429987ca00da14bc07d0bd90a1627f8590806f04b406580370f89091e01890030a9104b601b812d046e423410b82f9048e17dc11c4247850a432a096c3e5025908ae83b90a71209086e14b80a4826b11545f4412d806e339410887c52202091a03fc0cd018a064a01bc22b00fe04d401b8f0d00d500de11581350d7e01fc128814f047208dc2ee8f731f5e182c3098037025a149429080430436155c14c871d00220ffc558911a826b164c03f822b046e177409a8fae8b2701fc38c813580fe04d214cc37f05320d22254c0130b250c961b590d883bb021c0ee407f80fe1474115833b064a405c11c823707be091c1dd83b9177612a48608b228677032c0354325845601fc7b2863d13be0c9431d83e517261c8c86f910680ff08dc11585dd011a08dc11c837d0e4a08e419d8237045617740548251029e0e2403f80cd03251c9e31c848a8e4b08ac11b85dd01521c9418f871d04d63b84393471d8a4a1c72393c0cb048d1c9611b822b0bba023411c823707051c8e142886a8c03105c2de441b8b7a106c74a4593801218022c7c58f0b2612d22c3ce17056e32aa249c587092512c62588232889b11344b6433d867a0dfa26ac4d508611c76128814f025a148438dc0110c911c4622786391d9d1c3e20d84191d151c2626e83ba8ddf1bbc6548ba7078632c2377c6ef078e0f045d146ef97420f1465045918b2a164425a45138c7209440a785a70a260042115c22b0e121bbc10781cb18a11bbe11b82390e1208ac01890030712082c5e28511837e0e8c628422b8422072c0e481cd042e0e2411c870f1a6608ac09a826104ae1b341238251029e0e240418093077a144412f8ce0845709440a78389047208dc1c1837d0b9a04d4377822a8e1f) (q (ReplayFast.packedGroup 6 0x2e6c40f8bec913f00e43e4838903291ee663187b919d90d6e1b7835b123d224e83989ea8e4b30d45f982b9177d11f6392847d1365212e01a80fe8f8f0aec0ef479984ea22123a5c27b1305188e7458c31078e3af20f6c0ff20c6212a0c3c1f9040a2e5a0c0c1870301000e0f680028b831ddc3cc44fb86c62792257c4af0e95098e27d826289af06ec26b4485801e0f943e341dd8356077208cc07d02310e7624285c0860b0e7418246178c5e188a0c0c17903010b7e1a982de8beb0c3c30b45eb8c7217d2238c3670bd511ae4ad846b08e111762c1845c90e726b423789b085fb0bf44b3896b08da2582437cd27140903de1ae897081eb03dc07a802290a70c5c69042fd85fa11ec2378a54909703542244847926e24e41968840907305cc46e406180c20652419c877051a27f2418c2a30542038479c426384c643a215ac2b519d1209e0e48ba8904b05cc52b482395520c4c5274821993234ac1678e728f4f1e9c38b481f859e2ec20f2cedb03c920765cd8c71078a319a0c6c18d115626da209cded18de104c6ff481b9cc239620b1c4251afd05760b1815d074520660068b82902f0b9c19c8194902b324c1678e5e9027160c0848bf8870b32a415b8e1486230c44636413d870a04f2407c211064d2036024907490170b3c377446588aa2fec23248098b5e25b2403c3c117e11cc659187308dd3216442d835f10d50ff61fe8ab68a2b1ba400e40499df60122057d01b015e02cc1dc429d8a2a0a743ff4805984a0c9a333cbe71bf901260248bbb093e199a401c16f064117b60b085ec88c31c7c17184608a97152c6ae8ac9178d118623080168e4b1c942da47ff84aa099217ec2fd14b51f5e4dc89b108f624a22cec62f0b391e7e5cd82b717b51db67e9840d1ba91cb6014802d172d08f60dc81cd04c208f2048c211063a41d2040c0810122008a38ec2e320f51c1615987b919d11bc61a9891e85d70bac1904653808e0ba43b6448d887a3d8a024cefb177614540248264838b071422843f184220c742464343801603fc26880d905ed07a617282e706860fc40c941e783d20b2c61d81e71aed07a616581ff03d22f4a216c6f11e1e10b2294c529032902b605686528dd309cc165826e8cc70b241658cac8017002c56e4529857614a22a6cffb1dbe153480e434383260d0c2de45bb89a20bda232d0e308c90a9e1538eb08493092472d42a78b76105415345bb8cc63a422dac72d133d04ee09d846488e325a4238895e8ab305cc4cf45399a222c6438b44fd989e0b346ae440b881613f415a8d0889fb388c1588d54881739b470582b91a510d0638e82a2854f102c741427384e61c1473f83c51d31018627e834100c20a9a23ec47d1249140631b80d0829b0f640a6449b8002064c0a680ad00450f2685d849880f301e42ac4317801a411a178c8730a6907be29c83c90a01078e18b87d680ab085402a863d07ca003c3a586090a6a07bc2da85170aca078c2ec8ba9089d078e178821500aa18f47b283e5001e078c3a586090b6a14d428b85650ec61c6c0f785bb006e166480286e906a202c43cf805917fe302c5da849b05b51ba60f18215049e1ffc04b90791de63dec3748923059232322ddc2f100aa18f43be42f180aa200c1788ba90c7a16342da85450b760f9400786050ada113a401c2150bb2354a400c5ef072d1ffe7148bfd078e38ba38dc3e5001e145c28c871a8ff7042414a475386ce26ca3a7c3630e9d0ece1d9844e891f22bc181892e85830d041604051822a014214cc44b05323fda02ac055042a277c5d4845503dd02c6839886480ab08540f181ef08aa2ea41f28d53006e1fec22b84070a5601541269005091e2ffc5da802f0ffd015610a81e303de11545d481ef04b21d2422b840707ca14ac30e87fb1002025c12780b10ea61ef48028221091e1fb45ff8c0300aa2c3a3a9ce31091e2ff2058c86521da21aa028c0b100a1123e2478d130ea638d2247c4c900520ea458786ad091e345a400cdb717ba37145e48dba8d7f2bbc35f8ae680ab00bc02a8bb48fff362c54147fd82e621da3fdcb4d12dd1fe618689148fef17341be45ed81ea056c000802288eb29644bd42fd88ea29420f7c1ef220a25b20f7c60915e617b40f782fd17520bd44b683df16f11fd62b3856f09691fce17885d88fe31fb441547ef981e0b3c5cf4317862a0c5c41d47ed84f6230217fcb9105fd1fae28e863e8967132c2598ed48ea713d453545d986161d4a270c0371bed0b0627e85d883e32eec0f8420785821fac3f68dd083e32ea41db8b7909c20bd20f7c1ef040e2f3a0f7c1f103de30ca103c20703de35ca3ebc82b063221a23d3cf7b1a210bfe5d7844685fb0bf446682ff11850bf618982fc8e7311d444f41f583ea1ce20fdc1fb0f4e1cdc60387390fe11e9e0fd85f70fdd07ee0fd85ed980e381c72541fb831e1e9a0fac5ed03f607d23d3cd3d1e661e9c18688c90fe6233c39387d68fe700dc40847f1969a25fc1f2907d1c950abe1578ce88fdf00dc6df47ed858a33b22dec5bd05491e9e18587a68c3b00dc30e47eb858236d23f4cbd9073218c452b446b840211dc23547e58fca32923f3c2b71c111f9669b82b71c251f8e6528cb5081232f230ad02f136107960f286148fbf1e3c69647dd8a4e271207dc11d02ce03ea3edc3e502da00e463b47a982ca) (ReplayFast.packedGroup 6 0x154109874f0bba164a039c4290d8a17ec2128853027605847dc815b02fe0e4c00780350b5216c403980770046011c05a811384220c7a05ac047022616ec0c98263058101ce2d8832b10a61b140b08fb902b6112c0bf83930852003c01a820d00e6095405680b507ce011c3be81390ef61c7c4054139863a04e2106c32b0852214c362816102b605fc1c9800f006a064c04184d1027304e42fd820c8657214c0bf800f006a020c2f642d7801e19242aa83dd09fe09fe24983e6841b13ec00e4181830a06020bfc4cf02fe0b5c106860f162508360bf832b171a00dc13f8a0b006a0834203840f10550cae505827f05ae05fc359832b0ce21aac01b8035041a256c203841520c62e0213fc1e1067609fa307c2b9160105fe0bf83870bb205fc82f86610c42183c1c48b050a6a02fa330c17f20be0e1c2ec808f0d6607041c48661160905fe35981c102fe41a4107484190322b4a415d06316f9153662880430b3504e609c854d068d1fce06683268f47084c0fd41e9885e07a23c4c0eb1b3d1b967c486e48eff36cc712877f0a5a389a3bfce271a1e36cc71281f9098a00dc70c82db0cde0f343538e1e8ef316343ca476f84160cea3a1c03b007e00240c08161074505360b2814d0f5113de27b87788cc31f6c84646018c761772288c5110cc2180212dc28d10a2096a394cba91d86064235cc30f061a23b211ac5570469114619384508cc7198c35f46af80d60152228c5f708a201ba30bc5630c0916d62e68a368a53070435985ef1f9e14a22cdc20f0675160608e87428a1f078419d818e86831f246fb41e983d20d0226ac4a3093e2c8225cc5fb201e408a248c28d08b9123e01c90530f91120e0e086b3036e1e8a20fc28d0a66096a1cdc8af126e043438a893c852b18a414a81751f05043649b810d12360e6c1f284b910810e6e086891b126e068c49c86331b2e1b9c3508398821b123c49d830d126e18dc0d182d902e641cc36f839b126a043420f85970f06120c4238f2f12210e6e16c86df20e618dc0d1810b0b020e6a247c30d091e18e42b59039126a1244497858d0d5d124649b863705b241cc26086df0d120acc7f6448f891e1244186884689730c543b74491883e1244829893a892324dc16c86e70d42341c31d877c891f24cc49b83e5127218cc86686e70d421b7c32a81a30732246c247830d2095123e49b83e5083e244463b81c9125e123c084878887330a2c18a839888fb042c8084467867607ea22ec19f00b218c418c8459a07a40d220fc41f115d111e07e8c6c883f24dc01c83d3861a05ca1e5c62f0c52281a086c10d125d0ebe02f833a875b0eb43198f98875b26bc31689b0873b109483143058fe617da16ec30d08b10b461f28eb2843f162c233420d941629fc16b41e39b6e33ac6e08dc7082a29fa071c47d0b69028e1f2882b07ca028c434863d095e14d428b825901c6258443540e387ca1c5443240a387ca166405185350c76078c43583670161028e1f288651056433c36d86b90dbe1c3432a8fd90676083442f862f0b32087c43086090e52143c28d851d10ba215c7c880a307a60eac0718617075e21645a484d502c6435443586ef10c609cc236839d0796166c1828e9281c70eac3178861088e2e44812810510b2038c22e8862841b0f94432862f043e218441590cd0dbe1954364870d05ba0b442ae820d0efe03bc2cf88591dfa0fa41e3841e85a30f9416842dd880e41c2071c62f09221b7c38688590972038c1e283ac843f0f9416e886910ca18bc4af886b0c7614d47b2851b10ae06a410f885c92bf0f9443282dd0a7a21a216ec3e512c618f429a851b10ba3d9442b82dd12bd258e31e85350a2e12bc12c83e512c31c6c2f582f906a202c24afc3e510d60f94810882a92b710245444947832a0b9c2a34931880e29fa495cb2317762d2240acdaf17b607fc674480b969a42ac5f147319d861cc22dbcbbb12d90796317880a838f16dc6ee40cd811a079401a80c5019a071a405c633140512f601b84bd13f9121613e84848c07180c85446bf902a348a303c2e3068101ee172807b03250d161378277901609ca0f2c277011e0d140f28607048a02344954345811e08440f2831d0d7e139468f880d08720d1403f46bf811a023c13b85fb0d7d07960f282778422440413b48c38c0e408a13bc08f06a209dc7c3808d118509de1088edb04ee2f82492c9c904fa28120f2c1e5042109de01b892516aa14b413b4911806e2442194c3e506510b0621782c1032924064808c6482ab00dc1f2815492571cec48c435b806e0d6a194c037007227b463b8328924b0f9446f89fd12474374501491f89ba0ef2439cb23208a0efa412c873125118564128614922f0b8c8438aaa8f5f0f943d7491596c23c22488cabd12711afe39d801c86b70ca44f6434595de16a42d886cb068a1afa13bc2771c4e357c15b8cca81ef0d6c07b891a8fef17cc3fb85fa920f29644f544b193fa13ac4ff407b80f60cfc25885bc920331c41e38b9a8fcf15ac2fd47df8fce348a3c2c46f0f091e3e3c78d0b0fbd23fe7278c09078a390247acf3d1875236e15c8e208a6713ac299482589de13b4412461582e6185246ccc3b174e0b3c5e148c78706230e1be85cd2045111600784d10ca60bda1f9c01b07e61112460c2b118bd22ae01c8a990f9122960e48ff0903f))) (q (q (ReplayFast.packedGroup 6 0x58424d4329a012085a18dc23521150c1e1d18064860707e453f42fb806e07dc76a410780020ee2034c79d00d2094402f4071820e1d8c0838037137e01c402f83711266179c18e8a1b012e28243e7893e820f239c1868106837b01640cf86df0dc219543268fee836b05d42e0410782e6286a038ca1f11ce017c4418059033e041c50b8a1b00e206f431784970dda261c3738e0f0d420fdc0da8a20820f0f7c038ca1d143e286c02f8883034e239c22b805921fa0eac038810714322e44504407180be220c27581a7062601c20deca1f1436017c441861b07560c1c50484ef00b6069c31788e708ae0c6c77c8b911431017e047805e8233240c075895680bf017c17d81bd02320da4046892082330f944d088c5133e068408c8fac837b0f9402f8119037a2414524831502e506f6181830b03790c0e0d481a1120506f61f2805f02322f6434e86fd037a0f8418141bd87ca017c08c8bd90d3619dc17d805d09da06f2181c77111f90bee02f897507ca27b431a88d707321a7c37182d913d5046601b89ed051625d202fc3e5126e023c08c805f006e0ca44f681cd03920c0c4e682fb038200dc46b80390a1227bc24185a50b4e254a17dc05f06c60bea02fc05f042e08447f491011b09017e32280a90ede017c8818fe91901191636180a91b720f8432246c385f20a140e488508233023c08c893685f700dc19489eb03920c0c8394285861a0bec47841198232023414280cb01990a161f28285112641cc01b8957120629246df863508ae113c7cb86c314710a163ab882703921d6c22782848eaf1d5c52c80370607273418188d682330d4408c893b06c504664ed893d02320d8e1b1836713e124f61b28363073524ee5868c7690a302a463b885104c91d5e3ab890292731a7c37182d8926f0f94473830d143605cc60e835b012e24fa49ac4571b7d24ce4738a2120421a7c37182d914351d8601a80c0841300dc3a041bd837a08222e8c35d0ec1104e6c18a8513691036209840d0ba231aa134c03904d21f222a0c1cd0a811d1e40782f486633c4c198812f12a910661718746881b104c20684191be524be4ce89a121ee217a207cc4f005a34ea0bfc17f081d18860bf8620827305fc09c47f382fe1fca0aec17f02b905360bf814c80c705fc031458182fe1602066c17f0199247e0bf8946902f05fc48f407b82fe01ea0f4c17f03d10b060bf82c0847305fc11c47d582fe1f52400c17f102d11160bf844480c305fc030438982fe0e220eec17f03b91ea60bf8800893705fc24d45bd82fe16f214bc17f052d1e860bf87a08f0b05fc3d4474d82fe1d322c7c17f0b1d06de0bf81b680ff05fc03f46cd82fe1b32384c17f0e111c1e0bf87068d9705fc365404782fe011a000c17f000113760bf84dc872f05fc1cb454782fe151a29fc17f0a7d03060bf80c0851f05fc14744e382fe138a03ac17f00e913360bf84cc885f05fc21743a382fe0e8a1abc17f06ad07ce0bf81f2835f05fc0d7419582fe06520c9c17f032511ae1468a58826304c43c2420188d6292c1008a4708f6291215fc417057d246e3758b1f223524562ae8254915f238427588de90c70b1412a485d831638fa2e0c19f1f3d15062a085c090a70a24145887d07ca2812381c03719f6092c70040c381860cea301c70309d6180a428c3e50a4e3354107484788962452415c10b0c6e196a405d09d174d1fa60f0833b0e3d1d3e64986759886318c64d8c9d006e14b40fc82db0cde0f341f98c94800719e433a8002857f105412a407982fe01e2154c2bd05520afc61f429d84420a72372c19f1e7e40421a3c221068e0614372474383961ffa265c4cb098a3802239c21704221a34239473981e222b20bfc17f14f51abe1f286ae8e1f150c765470594fe34b2359c3e51195198603487eb0ec5194e3b5870f082e3afa033c06710350dbe00e8273059a1bba103cdb5040e33b432882c301e6318a00cc23706fa23ec00c836f006e0c346da401991f6253c17c83e5148200dc3298997063a28d408480eb0031194e11b837d06de06f401b8cec86df0dbc4a74621863a1d1c3654615806e376a2f6c1111dfa0a8a061c17f018504660d581188957105c261423582fe1d0a0dcc1b904690fce26486a6873306841cc400d801a0fca184c4ab06110f3e0bf83ce892711dc24945d3863a0cea1f8c035013205840bf85d283bb0fc410b41b7836e07721c3c3870ca50fd678b87e8871300d42f6423d871208f21a1c0fb068502460488216852f06ac14b4119836e0462184c4a307e9091e18482468c1f0d4438245678022408a2aac56b2045133e0f88b908927068c7d3407980f208c2212c25907ca003c31d85f30ace1812207c0cd063d0f5630a8dc287272eec5f0432b88ae320216bc2150bed0a6605485c084ff2eec2cd4263859e3a6212ac2550196098c33f8cb284c73d046644255975632b41e38cc8841b078419d41fd85561dfa0b1c9c907aa21f209dc819042104e62b5829880e710a47f4405180a200d400d80f9010601460bf800f1fce03d40ad8161008e00d42f680730726014402a8163064101460078fe701ea05fc0ad8161008e01cc1c9845500a20f9a05ac47b0e7101ce362885302c23ee40ad817f072610a4007803509a617ec19580730c92155405a82d709fe02b413f40b5801e01dc011804703fa) (ReplayFast.packedGroup 6 0x22cc17182ed03b6085c80a8acb00e9060e0968569000a043c1bb83170276336c2a282a3066a17c42f7835103060b8c17785291fbe227c19d81fb031e24bc2e0848d17c1060e2b48377062e336c2a282a3066a17c41a887e90306077c13388010b2e1f241078f3b0b8224ba0c1c3170c321edc3ff82650062062c3a3413b8ade04b62a28005021e0ddc18b82a311660cd42f885ef037604b40ef889f027505ae10782e5026904ee1b98c5117c1043e09d80050a8a0a9418b824d0a8a0a9400a82a10e2e17c42f7879302d6043c173891f06e62a8c0c180bf17c1060e2a281bb06ae14c428c80110ade11320b5c5f1009217f47b283e6821f151415287930542043c00a814f00aa0bd45d480bf0b2a0ef45f0414f8576076a09dc545054a0a8409d82e31032085a09ac1ad0a7d03261f2800f0a6102ae128814f0aad00160558097067603240fd8327000a04d42e6816b0e0d04d60558097067603240fd83270c7204d478d808d000a003c32385dd0ad6128a0b5c361026b02ac0468097067603240fd8327000a003c32385a703be175c1f340c98156025c002808d001e42dc09a835106f205ac06483e70306175c3d441838bee0f52064c33b031e16841fb822f0e3617dc064847482d7003c0b54135800a02ac85b8097011a003c09a816b8536177209ac005015642dc19d8097011a04d42fb861d034904d631c85b50156001485b86391e3615ac04b820713ba33e415e8dc081bf36c467e82b718e502ae0e8816b000a02ac2b5856f01be023400783e70106024c11881830ef604d42f885ef09fe163a118c8a51fe217f419088f7081a18720c1c08d0156074404b80050ad619b46a783791f6a1524028842308aa060c224867f0fc107ce22a859703bf17c42f7819483a307440b58005015615ac046826d012e1ad41fa869f0dc60b6439e853313f9074604b816b011a00dc00280ab0ad6087435a8553038a0b6436f870d0bca21e475388de838b00dc419416b81be0fda055c0df07ee037c04b80050aa602340f980ab03a208c40b5835106f217c40ca82eb0af6077c1ed891f041607141d041df8d6a09b4542821c82d702ac04b81d10d6a00147e781f3011a05a40b588ab04d20c845738d4f0a8a1ac42ba416b83a202ac0f980df012e0f6c0b58169000a3f3c04b8edb04d62cac7dd853903bd08c604b80051f9e02342f785cd02d22b9c134816b0e2e077e2e089db120d07460f980df012e0014046800f0c7215a42b185b503be17bc2e4850d0a821f240e8831d0a8e05aa0e8c00f0ad21434107821703a231420efc639000a037c0ca8707091616242c5820f042e010c0ef808d20da05f2055c08301be001404680ab0ef6057c0b285f10bde065424d82ea815702ac04b8005011a08cc7e787a107ad02ae06f8097000a3eec1bc85b50ee601dc31c8fcf046202ac7f088f70c3907ce1949081012e001406f808d001e01cc80483410ad2169c383821103e62d2c0e6848e868334cc1a044a39bea27746e5448f8f923612194c08d21020ca21edc6b512690bae10b82110e0e0baa0a5ca6f0e2d037e0a584b90946144c1b080df02ce123a06fc36102ca023400780050a46147c3fa83db1f2a037a289c0970a4e35bc7dd82a501ba0d841ed8784891f02340078005012e148c28f87f50bae00e42e0848e897302340078005012e148c28f87f50bae00e405b854306c2059c2e084b8898f166c3d144b98a8a00e4247c75b091e1ec20a5c08d02960f5a247cfe90741052e3098005011a0d840af816502961484289849b1a65052e1b0816502be023425c8211091e052a25cc36102ca02340af849b87463142247c2110fa601d41c3416b8f72183c4608c3c800b3f2c24d816b000a023457183f70f921d020b5c16b011a428a0b5c23902d602342fd800f07ce17f47f88fdb039a05345c58093097510360e68fdb097605320bec5fd07cd02ae0be86d504d5001604682390bf60dec24784b90bf60de42638717091e08e4055849b011a10c41f38717081a02cc1ec871d08ae0012263c49b002e123c2fd837b0472023425ccfd70f91123e2fd837b047202ac24d816b011a1e1419082e51156005a11cc63b15c614d2055cfcb118616a431c84c702d6023400790d10156123c01c86cb03e6171c2e485408157230c86885a902d6023400784b90156073411c44b98c72131c0b5831d011a12e414f871d027512e624d801681572b8c133826b015612e2263c5cd21d507a60209008834b2d345ee416b8936069401b874102d618e4193416b834a00dc30d808d0bf60de40b2816b002e0b8c3a0416b806e0d443f48ae30be614d42df85cb04ae099c00b8741098e0a440f4809b02d626ac4d789991eaa26320b5c03712121a5c347816b1f16216a0b5c16b1e26262230dc1a5006e1f120d2c097011a0694300c5dd0c021df230bc877051225ea0d2c017011a025c2fd835106f20a4438b8aed0c36069431786970d1e185c3a0831f041a1182317c3911f9a0c2c4bd461b90ee21c443a90191f99185e6d189708b831db43e88fd286d70dac2b58794890b053c01b84848937059c2fd43b98ed6194c15f8cbc875700dc4bd828b13f90e6631e856907ca003c30b414d82be053208ac87d00b2238a07dc4271ed5029606d80351ed603ec0ad81610e8a029408a819286c7013400a803502b6)) (q (ReplayFast.packedGroup 6 0xb4015802483a303f43a741bb8c720d3a0dcc371155200f448a41b7832a0ce427141b185920b2c12a41ab858a07f20d2c03717b9061e01b88d082e30db41f1416d992231846208037190e00bc647816d03f2392452f416d806e14b41f98c8882af157c12a4087806e12140c383e50fb61ebc0b681c104be06e41d5815712fa0c54043808d028b2544839408783460f9401b8229183a0e6c00281ab010e0fec50284d1097605144ea817113e9055e0c383e5075606c40dc81a502da094401b828b02ae017c2258977036e20ac1cd41b7811a061a0abc1b9030e0f941d582d90dba197401b808d07363dbc23c838b02ad06c60dc81b1036d06e60c383e5006e1f6445f41b7830e0f941d587db038200dc0db81b91ce242820dcc03720b906de01b897d13aa094c50141b1830e0f940b6803917161f6c3d7825f202e07540db80370736061c1f283ab0e6e30720d2c18706761f6c1f085b6832300143fb41878c02061c01c90530bb9061e01b8737030e21544bf88bf185e185a0c3c187032213bc01b8289060220b20c8c03710a5061e1448280830b169c0ef85630ad2155a0c1c2cb056906060c080c70fdd06065da8b7f172d05e60c3880a829b347c0a6416ba12a083a0b1c20f212a085a0aec21909b621920a5c1df067a1c1a09dc3e104fd04a607e81ab0ec1040652c89fc81e31e2445680f111890136094863d02021df40268be0825304a408083e500d60f9431e8f650732153418e8819025a26ec09d41298202013431e877d07ca003c25786091eca14d42d9851715c62f840188f07025a134c0b187cd027504060428095012e0f7c0268101029618f429a83e5001e134c298838d02ba058c2a7806b0251058e10f8b5e82bb0f940078eed09a629dc2bf414b8c7a14d41f2800f095e44442698531035a052c1a2818103b9052e1f2863d0a6a0e34007881907da052c225830908622c9c48d414b87ca003c227821f0a9e446a080c3e5001e12bc12c863d0a6a145c2b38609010a025404b804d0aca04042d7855112da2064849846304023a82080c101027b0f941eb410187ca003c257863d0a6a145c2b282590ace444404b804d020233343f480e30d5e16bc750410187ca003c257863d0a6a145c2b282590ace021404a8097009a134409e8ac1071e04040c780e304de23fc16186ee827b16bc19d896c827709643be85351ade0d2462584fb0f71044e00a84e2809b0f7c0ae801500260f94007804d10960e2401d404d829601342d783df02ba005400483e50cfe2eec09d843d0896106c08982f907ca0c7438f86610ab104ee1ef863d05e1013609e83df0732052c2d3863d02760574026801507ca003c0b188e50aee0edc35e8f7b116a05ac0a683630e5d05ae1ef816317760e641f2867f074a0844071862282c718f409d83e5001e15b4302415d8c7a2ddc29a414b87be2eec1f2867f00a904f61ef84ac827713342a1851b0c3d04d601f83dc822b04540b1412d9e0e07a4804803f07e1043e00d839e82070afc53f40f7806e29fa079c0271a19039636081b0816b170c05a88a108de229a06ec0332012057407c40c78586218a062cd4b18a102860188f07200606fc24d409d80ee4052044c28d1e9101fe1a8807f00f60a2c380407f8bba3e9405f407b86ca1bc2037c54500de15a4190832700e20b940dd874d018e033c2e285bc80f303ac1b2874e80e33b6c407406f80de05e40bd807e80df151400d806f0f7e16f417285cd03260cfc038834d067501c600d836100de1efc2a285bd0b9a181c393880e80df023c0c2807b000a006c2a2806f10623ce417180f300e215ac18e85a30fd203dc3a7407185c60c9c0c581850e9a0842037c18b0a8a01c403c87a106420224037407b803608dc3bd80c500f61efa038c2990152181a037c2e503760a3c10d807a80970f4429b401b8bde17c4038804b0aaa15a404e848b0036018c5f48005011e01ba00dc545066a028400d81b880df00e42d18446809701c42a2804b00de15d4190892c80df012c038842c809701c406e81df05ce0bbc263854509f2012c072856f0802040c06e81df05de0b9c2bd80710be217bc2a9837b06ee0a9400a8817021e206416b806e821f0f942cd89f9042607d43e185f7104a392c275841281cb03742a2857503be0bbc173807101ca131a06ec0dd00c50396038837701e61d7206ec04b00e217c42a285ef01ca043c06e8377064e00e43d940dd8c320a9400a80dd029e43c2087c545037602ac2be845081cb032c4e18216809701c477e87170a8a03940258f7b0805012e0388efd0e2e0ddc2a285f10bde2e4426e859703be06ec0a5804b09f215bc2be80b709e207c4239832680e317bc2f8809d021e17c404e85ef0a8a06ec03880b7025a15542d7844f03e206447bd8846825b115422b8b4909ba13c40f88bbb101d043e24581f2813b15141518ae10de604f403140718ade15a422b4063800a043c1bb831700e217c41ef8545054622cc27c80631eca0bb409a406380e2043c19a87190be200141bb83df0a8a0c5c15188b309f217bc3be816b0e12018c5f04071800a043c1bb831711660cd409d8cdb025a15a40c18efb1ef61f2468885c100e2069435d87e913460c3c3f489751346268442f82430f0e18b404e83c720690696002810f06ee0c5c19a81831df604b424f85450546) (ReplayFast.packedGroup 6 0x2941908fd7012212dc6c240a582c2056c054804702ce0474041803501ea135c000800500fa0c7405240b382c2056c05480830002082c046804d064234cc1ef8386815302340ad8161006a0c1c1088001864e01f419d896d010601f40b3811d02b6058401a838900023f4442580c120c603541ec8111077e2bdc12140a58ae6102a03ec0a500fa113a052c08d012e014203ec09700fa0234028407d80e6059c08e815b02c200d47e880b302f6029403e80c303260334054873302fd02ce0b380351fa2025c0ad80b3069600140398457009a12dc27d82868167025c09680351fa2059c08e815b02c22aec22b80830976064c059839d03da21745dd82330487411418f4233863a0844048825f101908c601181cb0c7d060e0c18ed880c3007c030422f86ba08c2113c5d5044d061e00f81868377211c5c8418b80121d0a0bdc17b031505562b581ba804f009c17d40f3805e03ca00fc01102a9003600f800c84331114179420788c2063a0fecadf118d067617c83048317062c2c04197806e42ba0c4c2890f3103860708cc31952102465c40e19d0e105c75b40a79362081c0cb8189043225fc1bb80a7136a081c49485f7033a09f44c783470ac207f419380e106ca3484642419d8bee029c1038929033a24e41fa4219814e0eb44da8207125206745308496831306244d1899b040e24a47ad88cc8313266c1038929119a029c1d687a50bee0c9c0fe882b031205b44d3882500760fbc2e580350285029e31b88cd07ca21a410385f703fa029a103c20712fe021c00288111371081e103800504322962103c2070116376210ec36714b108661b389b8840f26c41f28869000a26e431590410dce1a8481088cc832f23344dc89290c561f5c0cb417580b2449c0ba86e483fb2334075892883cb162c24341c586fe00141be41bf85860af433a41ab858a2eb20bbc17703560abc67f41bd99de2ec41e38cfa82d30ba412f8192829701cc4b6413b900e2fda09cc037124904de05e87c8825311540fe4125802600240df83af20060e8a086c639027104160de9040819f041485f80ce820b041406783130ab61894086803710ee067c02c8813108a274c4f98597022e42bc043809b1f7904161f280cf006e041485f89fc820b033c2758300819f04342ed8105006e280c10e80cf2161043638a85db010e00dc18690210d3619540868877215e11f479489f31f2e274a086c3e5019e12f2082c03707ca21ec2ed89ff079602e634090408137026c01b89ff05f241cc0828367140d026e01b810d11ba021c19081051402408434f864f002221dc05e82710136072413680b8821b004413682f9021a04947528712824b00dc17c810d0d9e0e6c01c8087064207241338105002209b405e8271031604a421b812502d104a617b857b11790496043827103921ddc01b85ff045e16742bd834300660842086c0870642041405e827101360724008826d006e238c43e90cf0dc2193405cd03f017104162d080bd802200dc082836506ce0e6c00280bc820b00440e280ed85f241ca030c037212e237a008c0cf010e00e463b81cd1ee61ddc03080ed019a34cc3d0801081db0414030c0cf000a00e463b876f13f2014c01b839b00c207040438f2f01da0dac10c87cf072903b61f28037218603b4084812501d6195412386df05b227fa076c03711c222bc46e85831a71033e043810d025203342a980cf006e03b401c8f2f13c6018463b81cb038202a43bb8233140e27fc16c86cf0dbe0e6c344829705c227da094c0cf006e03b401c80871e5e278c0308c7703960704054877707ca00dc0f98455052e0e6c09b85090cb2281a086c03918ee1dbc04380cf006e03b479789e300c20434029803713c60f9425881e52179043601b82071ca5033e06780ed806e237446a8060819f03b4043803918ee07347b98777019e04343ea80cc821b033c082c217010d033e01c8c770ede021c0768061039a072c7b980a91e5e00dc06783cf025205b40868104825304341ca4105806e0e54082844b027504161ca8109020a014c83686ff059238b2086c0531de9041602983e513fa0b4461c40ed815204a4128805f007200dc065808d073603b463b83e117761bba030c039010e3cbc01b8061061a234a030c039010e3cbc63b80610ede00dc469810513a5018601b8039010e3cbc1f289d504aa275c31a88d31ee631dc0e680a90eee01840a58005021a18e410c80eb05060d942b5834f0d3e274c60b89d0829700dc01c80871e5e276446981a10486094c7964061806e021c1f289d511a600e406687d50aa616b42d38707029604a403084830b7e1e3c4ec852d08e1095601c80871e5e00dc46981a10632090c4e582538d3e1b8c16c89d28487021c01c8f2f006e317401b800506ce2762119d0310d0e1c2c16a40bd806e21ba056c4bb004602b41da80bd07b908c60978ffc845f1bd48244229856e2e6a10dc74f0f760b0c1568d02826b011409a413f827e3bfa10cc5a301fa05b2109c45703e5081e1f2808d07361cec1c18db51c5e14b409bc9fd0d9e2812082c33b15fe014c1868637153e3e6c1cd8105026e1d32100c57302ad07ce68c8e371c9a36fc01b81f2827704ec32041fd9a3238dc7268dbf046e07ce3cd82db0cde0f347258fb31c8d07a671e82cf1a25077633e828d0455076e017872c804b)))) (q (q (ReplayFast.packedGroup 6 0x1bba08ac04d07be168405083e51fe6018c21283230e621e02050c0a107ed041e0988e151c220f145f740a1809a0f7c1f2800f1c1e1cd41958bbb1d9a084204dc3e50072026c0cb83f70229024e18e807508aa0f942a4816502be0284083896c81071cf43fe845d107101d604983e5022e01d42cb800f024a1544882812507ca003c049811700ea165c2a8904f00460ed40414125863a115c04b800101260f9408b807507be04940508a0d10321dbc00287eb1692054c288412587ca04940b2815f0fc2165c4018218824b11541f2845700a201c4108892b17760dba041c3e5001e165c02684cf0aa2182c76d8a0d042101d604181ad00e9046669983210119032e5f0814d1bed02f60928ac4813f10cc21e8430804f0b14701401d9cb6009c6c78e751cde027c3a78d2d005e007473b82490bc6012a04fce6f1b1e373473a802d082e1b6435286791cce00dc58781b304f21c12047c33b002205aa013ce75099239bc6e680271cee092404f83d1011d009e6e680371cde00743a784171a5a29fc0df878f03c21fa434c8e2f0a8a021c09a8221152500766e680111a5a39d42648027003a206c09684291081009e01386710d562a24734870f1cd5009e01b802705b6083460c409f806e39bc7338eef1ce9023e5448d2c8097012c36c408d87ca1532037c09f0da20f1c4e3402987be2c7a00fc21b055205b416482b31a0100662ec86191e6a137c0ce4011811e0064008801f05f205ca00fc01f07c2004406580290bb207c45f0402987c2004406583930429007e00c801102e500661f0801f005201bc0468639017a113c55d80190c9206542e6864b0eb2001407e80c102d90066014806f017a113c04683e1003e0f940028ef3003203040b6875903e2192c5d48f090376335400d8b188183059c08c4019805201bc05e801f011a00147798abb089e18e41f081950f5217340a2874f0c962b842d181670eb2381400c8293147102f600f808d0ea207cc3ac858d177102363fc821280df00a41f0801f0196023422b87f3064201bc30580bc811b00a40468fe90022077a046c01f0c72064400f4029803e00a404683e1003e032c3f9832100de24ac22a80bd8d1625b2014c01f03ca07cc05e80c1080e00442ed80cb1b8237146db8bdd1b7600a436c86a90dae11fc22d8dbd087a32da0f2c36b0ff1068e0fe87e6817b007c046c56b0c720642008c03707ca02f400884bd0c66007c002891100c2068c86686e70d420d9418689ce803f007c065808d07061cec2c941df819637da0ebc4eb09da029a0a3c227028d050e2e78142837314b40974187846a023c628413585c6075a07fc03509ad02961b388ce80fb357409a8d3e803f0f94008801e8017101c01a80fd01fe3f4400280d507fa01f4005889d0216029448788a2814b0be45608a72801701f420380fd000a0ff401a817f00163f44007821f0b0a228c591852f14e61caa03ec26d080e03f400283fd155218940bf80351fa203bc221843b0a5e227477e807d1e1100f6077818707fa00140448b1d007a2aa4411855d11461cfc451863108f202947b6403d880e077c01e81b90835077e0c383fd000a022458888a2837303bc2d7830d02d9061e12e88a2807b228c1f4803d06e2293c0c383fd000a2c74044837108f23d741b88005011211e43e4817f07d200f452786df0dba1b2432e841d0ba2154c08e81b9033717341bb8244830f11dc2af832f092505fe01a906282af03bc0ab417d86160c34462417b800234820bbc741213e05da0b3c0ef0d6d00960128c44811703ac0b6405f80be240c44b830d00b2096a02fc08b00be2412054c44f03e5017e02f8899000a293431590210d3e1b8c8208a4880bf017c045c959120a0c3460e8a4880bf022c04680a912b20da402f825106b62964524416183be0e020a9c197022b00dc0c387150229033e7bd8f7f06f9007e067801e82a3206c2788918828b1e0c2e6873a8277176c100413982ce120209ac3c11a9104c609d83c3078e386a097c131025e2684465825d135d04c64db812f000a232c4d0892702a226ba097c9af025e26dc314814510ce069c1b38131094a3cb2098c30d119504be4d78153025e02a40028927026205544d5412f935e054c2b5863902c20d441bd8377124e2664097834f135611bc09c8f1f026905863f3815382a6232a0adc36521fd054e4d780a7028a3a9c43341458d6626bc1868c1d011a249a09cc9270336435c0a94135833611bc7ae40898112213a08eced7142209ec44a40cf819e04e206ec81901b9040601b80bc80cb019409a83e6819b141409a40c38f121ce2060c45503e502a606080a9000a3f0a060c0bd020102a64fe8637015227d446f810b0cb60e6a054c8df015227f438a80c2815327f40548715140902a61cd89fd015205444f640a993fa0e6c186893d018211bc4fd80a9124502f64fe88df061a030406689ed017a0e6c23789fb02b6004408e8aad0289056e06080bd073611bc4fd87c9003e42941a88469165102f605e808d0f9102f60028a05010e02f40088879023a209c4ea87fb11bd0476057817c819b11e423b80c30735030683280c11f85030e0028a0481834194002893c8167383c1fb40a988960792052c3c70841011e1ef83930421000600080a902c2056c023820b011a01f40b3811d006a020c07a80c10166) (q (ReplayFast.packedGroup 6 0x2a403c839900be08440e680ec816f18e42fc8079073202a402f87cb00ce085c0c280ec815302a405b83970b9616942d785630ad62bec5dc8403018902de2b18569016e032410d40a98152158c2b480c90156017c2b5800501fa03b63e5803d807a094a054c009000a15ac14c80fd00be1c1c57d87750fc60384660822b0a5a1f2a03cc0050ad603f202fc0790c72017c2b5848b050a01e402f870704bd017e2b4856300f218e42fc856b0156032412e865f00bd01e62e6856b000a05ac2b580050bde07442b5800500f21a3c34b80c118fa3f3417c817d0142077203cc5ef0ad6001403c80050ad6172c2e685ef0b7e05ac07680fd0e9e0624198813b01521224478418991f203ac4a640a985220ab478480a880f3255c07e8079120505ae1a98365129904ee1178fff12a902be22580af04a60224124882b04a902be22580af0bfa086a066c4070275004e00980cc82d300540c5416780ce09b20aec1cf00d105261028590827f016414a41298502156c12240ff8f4e106a077c71108ad02fe0d68f670325001e18680068147327c07f407f8f8204fa034c06904f601a413a80a3017d01a6077819d01de02fc034807f1fe606ca03fc06701de059403f84ef0be903be144807f81de01fc100898b00ce029c199904281df262c03380a7000a056c094406980d209d40348289010e03bc034837502ba001403381b30432059429e835f031206ec193872881df01a414480670292059c0b2816901de06ca0b4c009017d059e13a8068829301a413a81d881df059c26c819c80d303bc0438129000a0dd40344129923a09ec0f8406980ce029c03f85f7064e021c034835f02521ca43a5828a81df03bc05f814900ce029c0ae827d0bee136407581f300fe05b4779823881df019c193407f932209ec0a74069930a09ec0f6406781de02fc0338097010d019e077807f00d2021c033824d067601244b6406781de01a40f5803100cd03d601a86a280d3021c0b480ef03860cec2d78021063e01a4041816b04461fa410381d301e901a60108005031a01a4000815682d703bc0b48005031a04bc31381c3067616bc17c844b015e0644109826f04e60b3c26041078572041a0b4c1c30b5203bc0ea812f02d607f401a8f4d01f23a3c18f82970106035c0d6816883fb03bc01081c3067616bc07581fd04b23c8c37541fd86761bba0eac1c3063e03bc0e187e9067643442d885af010e07540418293044207f2109c28d0425097e1cb81f284b303bc11d41fd8f7a0e040f541c381de008428781c283d7081412f41c3861a070a0c8c28d02e505ae14681f081df03bc0f580a281df0a2413a84af0c7a444412c85350c121fa40b3815d0a2e10e418a805d0c6e190c8398f8102d60d441b380ef05fe112c2f5819083d707f41b381ea83fb09ec257863d010e444412c853502ba09f44c88517061a00142f5837700f641ca0f5c1eb061a4444839815c83d718f47b287ec838704bc14681c3000a06341b380b0838707c41b280b082df008409780bf014e0c9c2fb862d051a07ac0c6800503e203ac32d81c302da04241098f4d02de07f20f5c1a1060214b40f5425f825e00742968690840b012c102801c83b700047a640f384be15c2012c1db01e60092152c2b118f10a8e265905a8287178c1e440839df6086a008c0110105003e0078142800f0044003400b8022002a08ec011023900f6008803c8273004409c42a180221a0a02fc01100bd04de008813681bb004406e4231801e08c2032c01100c902b600780ac83bb00440ee40b5802202d204ec011013904b6008812c8537004422f4185801e06120b1c01102c501fe008807e818b00440624081801e02020aec01102b908ee008823a80cf00440334141801e0502044c01101110636008818c80a3004402842998022153214bc00f0b750a4e0078668851f003c33d40f5801e03d20c4c01103110a2e00886e8850300441fe427f80220c5a13ec0110fe102c600880b084f300447f54271802214fa136c0111bb109ae00887c880430044010426980222d32133c01104d902fe00880be84cb0044297425d80220dc212dc0111d5d0956008889c84a7004452742498022228a123c00f0aa109160088aa8816f003c05b424380223f6211ac0110d8908ce0088fe680af004402b4227801e1432036c01100d9087e00784ba8133004404c421b80220f9a0d6c0110359086600888808047003c011421380222182100c01110ad07f6008885883e3004441f41ed8022216a0f2c00f0969077e008888683b3004442141bf802221b20ddc01110fd06ce008888e833b00444444197802220f20cac01111210646008889a82e70044432416b802222120b3c011105d0596008888c82bf004441b4153802220ea0a7c01110d505360088828828b00444264135802222a2098c0111115049600888a6822b004441a41138dde0adc083400f8022003a059c0eb195d02862f380b280d70114845404b98222edc00e8bdf03f200dc60d82db0cde0f347d98c14805f00bc2f184150095018e161874e801308e405083e500d63fcc2f783e500c6044c2d080a10c7601540a781d90012004c30482f28227044c05087908227028402683230c760f7c2d08115093e15bc09283610e9217343c083bb02261cc2092c3df07ca018c191873112da09bc0838073056e) (ReplayFast.packedGroup 6 0xc518403b800200ec56280731bee052c0bd80d5000200d453b803b00ea084403480671fe221cc191407580de109c000803b00e6052c0bd84e5077a044477e832080df000407e4061859e0122013c0271b8501562338279042d014602a843100a210aa02ac5fb00aa036c785405595c60154002843300de09fc3a0810d00c101be0018137009901b6001813680ab17ec001806d026e08d402a406d82aa01b4002817700c3000c01b806107361ad407a808a80db41340e2405580fe005a026c049002e14443b284a70e820f1c1e0881f0f5a0c44308833b0c42115404f84568093380c6ef8bad078228343d640478006086a020c1ad006a00ec07c80d701aa09c40d7842907b2000c1298089049205641408f4b015e1a1201cc003024204240858a3b065a0652019c051006a3f440288139006a0e74017865106a900be039802f041a00cc000803901fa29dc020402f805201cc01a8001007203f453b802f0083101c53f8722805f076c03987231b5a010414d8047057200bc6bc404780e6152a020c183050e00ae158877e805338040158beb005201ac6f283c11bb900e60008035046e08d4036877a805737741e38e00805338040e38df9067607846398cfd00521ab433982a30592373c11b80bc8053000c6ee8c731c020f1c2618beb080e10441e08df11bca41bc1d9821a8047052c21a400d901209ca004c3c70039000e001833b009a000c193804d07be002402a8bbb00060034034851d010e07bc04a89df0ebe15e2006c055220a2f82004c0091bee000c0fd860900aa01a44b68ee11fb6013c02490c91fba3c240068117010202fa004c3df00aa2eec3c04003827a008c0268003012e000422b8047141a02f46578d410592206a001c02301fa011c1508237041612fc011804d001201dc0f0852b141a115c6578c811a823a841ff82c90056416c40d84b30cd609342b98d7500063682011c04d0012182401180350052085c10882f9000244145f08e0f0072021403740298636008e0268609008e00c4014809b1e0a008c0468a0d0086010427380b508aa119422480c50846134c0f280c900ea024404c4075809a01d419040b5941a320204dcafb008d00a602380291e0a01347078609158a023457d8455141a010c6a5803909ce03142118bfb09a6079404b8091835a051c1d14029808e0a640268047012200a401c8afb1c1e101c3048077012e32bc6a084050866030c7bd82c902c23962048c60900623c145068246808f011c1ef8217009a383c004860905f200e404a8097010a0244037c96d00de119422a88b705fa02d410f8c2f04f61a14224823107d2289404d81991285031687a8454813721240924093835a0e8a03bc13d00ee03b46ad80ef03c2024c096809b01ee3802049c3df00ee1a54048cbbb042101de07780ed097e078403b8091003a024c37d867305b600e467d40938a561a9c24e8eac812301dc07780ed03c208d40498a7f080e0244274409381da08d403b80ef189e103c6ab852b082e2c3c6a64077806e33ec076824b003a002404980770f0d024e88883df0706024c08c407784ae01dc076823500122cac282822d066a03145aa40ef8c2a03b469d84bf03c203bc37d867320b632a4078c0011d1e08ca077ce97097e14ac3538e8081db07842958237012e12fc0768e971d0234ec27a86a714d61bec610867304f2416c65440ed812e025411b81e101da356c7628a7f082e10542048cc71d9203ec75d40ed897e08dc29580ed0a0e1a9c24c8ead1b3a17a4126801c81db08dc0f086fb0ce60b6c0769105041609ba076c1e1046e1bec33982db0df21aac04b821104f2026c20786d88137101c7468fe909d100e601c90530135031638384a0818700dc18140c1816e36dc71c8e3b1a2607e401b8b0b011e05b482d866f079a3ecc71a40b797fe30345da80b70096092c06080c2816f03145da8c090536080c05b818f14fe10240f781f3074e3012062c1a5176a2ffc0b68c09082e030e0c78a7e818330242038417081205b40bf8c04816f01546058bdd0fd208540dc40ab863a07242cd8d98814300648114091814215cc53a863d2222414c1ef877d015602446c240a18c760fdc002877d01420064108843908ae3612050cfe9014218ec1fb877d0a3602ae7668c808143239439d838307be054203dc07b0032230a03dc00513f2028405582f900be0d4405b90731226273c34f864f051a18d403d80190c720d3c48681331206112c0d1890b0be60ddc2df88fb05be23cc18e88c900b602ea05bc019047102ae1b580ab003203ba055c0190b71028605b80ab0142001419280c1088d02de05580590342017c1a8807b061a3a6c33240ab801202ac146810081570284124821b00ce00647f88efb044a134c11e40a980ce006418e87788143017c1a883b080f701ec02f835101520fe4002805f06a2028403340a9800a017c1a883b102990286235907305f20c3405088ba80f700144fc805f06a2051445c805900f60a3413d89652222250a03dc8b9061a0b741c8810b12ba1a6c22586550182048a03cc059036a047a02fc5fb003302a405b85af042e063c03c85630ad215ac002863900be17e41cb801b015603c400c816c80bf02a405b85af042e063c03c805f0ad600142f785cd00f6030c3a740b780f2017c05b80670f9502de2b480b7044e))) (q (q (ReplayFast.packedGroup 6 0xe05e802705321dbc00c8321164603741068013005211543f2893101da000a014c013041a1da41d0845314fd009e14c876f004e006406e8afb0b5e00c45628097049a1ffc02283a1011202cc04f402780320374506911a80332bec00c88b5066e009a00cc0dd041a001400c80bd158a093401f804502d201340ae83dd008d006606e80190ba6177c013c0bd158a025c0494019818e0834009805302da030416781031ca1003e15e8062801b003416487de801b0a943a740078fd20016002800700ce014406b4007800a00343a983d3000d003607780070c6a00340588059020100361868006800b001c077800d014e0c9c002849102e5003618680ef0486019c006893917b1003603d8172800b001c186800501de0034075832d03e10036003830d0019001e00380ef001e029c2fb841e801f232400380ef00f60294235400b8032003c017800b004e12440ce400f8032003a013c00b1455003e474800b801e002a00cc02f006606a40148019092a1b9c350836720423b940034019805200cc0098019000a009c23680352172270201ac097003100a600c8033000a03541e988ee803300cc0148035003200dc01c846d08de252201cc02900723dec4a04039806600a401a8019006e00e4017909b1ef6289a01cc1b308f6076201bc033005200d400c802f0352125437386a1006e06cc8108006806f00d4019802f005200643698ee4806b00cc0178013037e0e6c03d909b1391006600c819a805300bc01986350052009c02f8639003201ec1a881d9069e077c068876708de1b6c832868f055a3c4a019c02f033a00d447490210d3e193c34d8655051a00dc0198174806b28b403d819c805f0204017807300f600bc039800f00ed00be03b80910c5602e4040402780520d4c01380d514b1009e0138715000d009e31b802701720242013c02906b211aa005c027001500a603f80291426086450781a701ea0c3c3014029805e00a450a4033823602ea017c07b043100a603f8219141e0d9c235400b801628ca007c029013223b431b800f0d720412014c005001e00a40ad88b0805318dc8678319065a1b9c00286a1050601d2013c00f001600a4039400f82ca0204316830f001e076449c8282801f002c00281b28017002c0b290bf000d002e00588ed011a0c34196400b8016003c0488319027d003e00581a70d72180a005c00f0bb6002c87f400fa05a1b7c38684eb0bb603e435c859e801b07cc000816c80170d9c0394001805e058c17c802f004e03a418d8001063a084413381c1001a002c04f809b017e112c01c84f3015d003618d82110b6216a401a839d007607340e5806f0d8e020c868800f051e003413782610582041a000c321063600bc013800101fa3f54020402f804e019c19380270a1e019c07b4027805e023c0de802f031e085c03080270852199c01e801901c6025c0194061837a00bc0c780130356078a017c061005e06f2030c02f00d61492013c02701f6023a013cdfd002633ec017818f004e376c53f8be108121c3c6f7400b816a002c04f405d836213f202bc05b00ba001a02ac0671bed014619d82670bee0c9c05b90590d361a7c38686e300a2156c00d859e80a30b6402b4049856e2fca01bc19f00f1006e2cc801a80430f1c3f2400782be01240a68021022a001c0cb83650d9e1c841638500800f01240a6836500a200dc8328f530152001a028c0370092053412d836520ca057a01bc021022a01240a6846f02bd00860af8037032e0084024814d013e05c2010c021032e00de0af85cb00920534050815b02a500860af8049029a05c4024814d00421b3c01b825a809301240af8005043a065a024c15f000a065c1b390ff02a6008404f9073006f02ac0034029861e0cb2001c0030169006e277803c802f098c6544013802e1dec00d8031046e3c0c02380130a4e12a200dc017006e00a42c9824b0379005e00b8037046e08d40264017846e02f42708237017a006c2d780170eaa00dc11b80cb0705006e28780370052005c02480ef0a06053c467801b1365012611b80bd042d006e3198f46802f015400d803701d20184024823700a2005c67787ab19f21e9c7808cf501ca1a9200dc0370036001411b80cf19da33bc381823f013a0f1c5d840cf806e015400d8005046e0b243bd809d0b25006e01b805501d2001411b801b01be1e2c0678241056e35e404e8bdb078e1da2067c01b006e0154074878b019e101c3b484c30d4a1b046748cf919e6034c67a842300aa03a401b83a0819f001411b827f006e33e400d8ce900aa03a43c585ef19e61da425584170d4a1b040698cf5019e35b202ac005046e0424086810b00a90436084803702da043461e82ab057a317c00d874e821b0824084c237021200dc0148005187a090462b809d12010426002803b0211042e0028ef30213014407e41018342116207dc02f19f500f60eb80ee8007000c01e40f9800604a207bc00302dd020e00180828017000c00540f580060472077c003025d0196001806481db000c11d40898006022206bc0030319035600182808193000c0b340c5800609aa010c003004102fe0018264816b000c12e40af8006095204fc00304a5026e00182488133000c1224091800623aa046c003145d022e00181348103000c098407f8006284203bc003145101d6001894480e7) (ReplayFast.packedGroup 5 0x33da014c0031879008e0018cec8043000c5d8401f800633aa00cc0031785005e0018bbc802b000c6a1400f8006311a004c2210015001e0018d24800b348c001c009002e00140038003001e00ec00a81f703f223d200ac00f0076001c000853a801f001400781f703f2007a007c0070006003c40a81ff045100160048004801b015c00240098006085c0068015000e1e3c00e803b0011005600a803b0002004c0f0801914fe101c57880db054d006600a803b001a001c70a82b91d310056006801303c2001c0018211070a29fc0148693074e0382007c0070f150036003800f0032001c00683c700290066000803b0815003e01180190076003a00cc0230032001c01040238006000401585af005e008c40280c480470784011402f8002000c0038769078e1e7a011c013000200ac2d78003004a297c33783cd0ce21aac262824d005e0adc01983c70752008c5cc80cd0a1500ce00387690b0e13dc62d402f80060094262800700660f1c0174033800e1da42c384f71b1100be5ce8bf5082e0ea2015c00700061baa014c0070006044a011c007000604aa00fc0070006049a00cc007000601245d24015800e000c02582c905622e72007c00700061c944a583c711b630b2004c007059600aa003c003000e0064004803b001e07843f481491e460b240bc881c801f001400c80090076003c00380031faa2b847d2806d00450026003800300120524165854a8013001400c800f000e000c10881cb0012028c078400f801e0064003802901b200ec48b801f002900a60078069000e008e00185930592240200fc00303ce001200ac003179a0012007c019000e000c108868d00461452004c00303621afc004804a800f427c0078029002a007c003810e803f005400f800300a900560078029003e000c108841900e2000c10883eb002a0b8c30685450b5a1c1c2f687c70fba25b200bc003002d00a6001801f005207d400240298006085a003c4d5000d007e00780190b5e000c03840198006085c00bc18f0009003e00780170026000c02683b914fe030c0fb88d8801f000c026800f03ee07e446c400f8026003c53f840701fd005e0078019184e0b3c652400f801e1d9400b801f0006009c108841905c610e436640278036032200fc00304ed006600185e0801f000c0c080c702da0b3c0f483c71ca9000e18d8003001e0034001800f004e007c009820d00321cba007c029001e00ec14c400f801e00bc5068cae805f000c1648a0d1035003e014800f0b5e2bec56289bb008a351c7f4400f8006003c0b682c9141a1e5a014c0271e6204b2013c0030362083400986630206208200ccff914fd)) (q (ReplayFast.packedGroup 4 0x3400c4009800a009c0058005006600f40eb801b0116016c010800b000a00cc106803c800b003c0048004801f061c002400980020152002c007003a08dc002821100aa00940228037009e3f6c5dd83a70872110421f8035012a025c04280ad001e00240738141002a09343c780530a5a0f1c5878016802b058412740098a8a0b8c0258a9300122032007c05500160b4a002c007003a082c0028a0d00a10016018800b1e0a2bec0028fe90846011c0568454800b283401c823700d20054002805d059a14b4007802e802b2bec018800b049a015c0208064801f01241e0800f002a00b40a1401d80c22834031400b8016019c006833b0041002e00580510016283402a400b800e0c7483384d30b62000400e82110dd601144068439085e012c005401d8002001c18e9067009a134c1058afb141a446c787829f033600c4218803b00bd001e14c8216800b001400e83c1000d00a63da8028807700fc01d815700b1000e0018656801703cc0054069800601f2031c0030a49018600181bc80bf0a74005405984a2035202bc7ff0015015600186f680a7000c3c6405180063502025c2510d1901260018c4c808b000c137404184a2057201fc251016900ee128809e8073000c67140378006356201ac003189100ce0018cfa805f000c622402b8006) (ReplayFast.packedGroup 2 0x8013000a0cec0018020800b00140434003800a09a2000c005000201b400340018056001400182f90026004400180010b5e0132001c02b000a004c00186b5003d000e000820f003e1d0410b8003005216942d5804315f6008c0318373036d001600480050676))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24125 : (runProg 6 (evenMask 217) (s24125,get4 s24125 0) p24125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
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
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h36 h44 h70 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u110 := (R u104 (R u102 (R u70 Z1965 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24125 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4634 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z987,(R Z5414 u112 112),Z987,Z987⟩,⟨Z2133,Z6820,Z2133,Z2133⟩,⟨(R u63 Z3237 63),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z281 70),Z4801,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1193 32),Z6110,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2401,(R Z7105 u118 118),Z2401,Z2401⟩,⟨Z3545,(R (R (R Z7745 u98 98) u101 101) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z510 u90 90),(R Z5037 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1399 32),(R Z6350 u88 88),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2762,(R Z7215 u82 82),Z2762,Z2762⟩,Z3830⟩,⟨⟨(R u79 Z746 79),Z5207,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6670,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u63 Z3024 63),(R (R Z7406 u44 44) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4720 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z5493,Z1051,Z1051⟩,⟨(R Z2162 u44 44),(R (R Z6845 u98 98) u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3261 127),(R (R Z7624 u44 44) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4897,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R Z6162 u118 118),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2526 113),(R Z7128 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3619,(R (R Z7787 u44 44) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R Z588 u44 44),Z5066,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6416,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u127 Z2847 127),(R Z7237 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3886⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5295,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6738 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z3096 u44 44),(R Z7482 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4752,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1083,(R Z5702 u112 112),Z1083,Z1083⟩,⟨Z2224,(R Z7041 u82 82),Z2224,Z2224⟩,⟨Z3318,(R Z7656 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),(R Z4922 u76 76),(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨(R u26 Z1301 26),(R (R Z6194 u82 82) u98 98),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u49 Z2543 49),(R (R Z7165 u44 44) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3697,(R (R (R Z7846 u44 44) u116 116) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z658 79),Z5097,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1491,(R Z6482 u116 116),Z1491,Z1491⟩,⟨(R u113 Z2943 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4028⟩,⟨⟨Z917,Z5322,Z917,Z917⟩,⟨(R u36 Z1821 36),(R (R Z6760 u82 82) u110 110),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z3127 63),(R (R Z7508 u88 88) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4298 u112 112)⟩⟩,⟨⟨⟨Z179,Z4778,Z179,Z179⟩,⟨Z1168,(R Z5962 u82 82),Z1168,Z1168⟩,⟨Z2318,(R Z7083 u88 88),Z2318,Z2318⟩,⟨Z3458,(R Z7700 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z449 65),(R Z4950 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1366 u31 31),Z6246,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2634 113),(R (R Z7197 u44 44) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3761⟩,⟨⟨(R u70 Z708 70),Z5185,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1510,(R (R Z6558 u98 98) u116 116),Z1510,Z1510⟩,⟨Z2986,(R Z7308 u88 88),Z2986,Z2986⟩,(R Z4076 u76 76)⟩,⟨⟨Z970,Z5360,Z970,Z970⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6796 u88 88) u98 98),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3191,(R (R Z7534 u44 44) u88 88),Z3191,Z3191⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4660 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,Z5436,Z996,Z996⟩,⟨Z2141,(R Z6825 u110 110),Z2141,Z2141⟩,⟨(R u127 Z3249 127),(R Z7578 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R Z4809 u112 112),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u32 Z1199 32),Z6122,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7110 u101 101),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3575,(R Z7758 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z518 15),(R Z5042 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1404,(R Z6360 u88 88),Z1404,Z1404⟩,⟨(R Z2777 u38 38),(R (R Z7222 u44 44) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3854⟩,⟨⟨(R u79 Z750 79),Z5217,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6688 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3049 127),(R Z7413 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4733 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R Z5503 u112 112),Z1063,Z1063⟩,⟨Z2178,(R Z6852 u110 110),Z2178,Z2178⟩,⟨(R u63 Z3267 63),(R Z7633 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4901,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1289 26),(R Z6172 u82 82),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2530 113),(R (R Z7134 u98 98) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3637,(R (R Z7794 u116 116) u118 118),Z3637,Z3637⟩⟩,⟨⟨Z618,Z5071,Z618,Z618⟩,⟨Z1447,(R Z6438 u116 116),Z1447,Z1447⟩,⟨Z2855,(R (R Z7243 u44 44) u82 82),Z2855,Z2855⟩,Z3981⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5303 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1737 u38 38),(R Z6746 u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z3107,(R (R Z7491 u88 88) u98 98),Z3107,Z3107⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,(R Z5847 u112 112),Z1091,Z1091⟩,⟨Z2241,(R Z7047 u82 82),Z2241,Z2241⟩,⟨Z3327,(R (R Z7678 u44 44) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u70 Z390 70),(R (R Z4933 u76 76) u112 112),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u26 Z1305 26),(R Z6210 u82 82),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2547 49),(R Z7171 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3710,(R (R Z7852 u116 116) u118 118),Z3710,Z3710⟩⟩,⟨⟨Z671,Z5101,Z671,Z671⟩,⟨Z1495,(R Z6496 u98 98),Z1495,Z1495⟩,⟨(R u113 Z2953 113),(R Z7264 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4040⟩,⟨⟨Z948,Z5326,Z948,Z948⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6765 u88 88),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z7512 u88 88) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4303⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4782,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z5984,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2345 u101 101) u110 110),(R (R Z7087 u88 88) u101 101),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨Z3467,(R Z7720 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z459,(R (R Z4962 u76 76) u112 112),Z459,Z459⟩,⟨Z1375,Z6260,Z1375,Z1375⟩,⟨(R u36 Z2655 36),(R (R Z7202 u82 82) u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3765⟩,⟨⟨(R Z720 u110 110),(R Z5189 u112 112),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u32 Z1514 32),(R Z6566 u98 98),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z3002,Z7321,Z3002,Z3002⟩,(R Z4104 u76 76)⟩,⟨⟨Z974,Z5394,Z974,Z974⟩,⟨Z2083,(R (R Z6803 u88 88) u116 116),Z2083,Z2083⟩,⟨Z3197,(R (R (R Z7541 u44 44) u88 88) u101 101),Z3197,Z3197⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5451,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2145,(R Z6829 u98 98),Z2145,Z2145⟩,⟨(R u127 Z3253 127),(R Z7588 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z290 70),Z4832,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1235,(R Z6130 u98 98),Z1235,Z1235⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7116 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3591,(R (R Z7762 u44 44) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z551 79),(R Z5050 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1408 26),(R (R Z6392 u88 88) u116 116),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u63 Z2814 63),(R Z7227 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3863⟩,⟨⟨(R u79 Z754 79),Z5221,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z6706 u116 116),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u127 Z3057 127),(R Z7442 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4192⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4738 u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1072,Z5507,Z1072,Z1072⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z6874 u44 44) u110 110),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7641 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4906 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1293 26),(R Z6182 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2534 113),(R Z7142 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3656,(R (R Z7833 u44 44) u110 110),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z622 15),Z5076,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1470 u31 31),Z6452,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2883 u40 40),(R Z7247 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3988⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5308 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,(R (R Z6750 u82 82) u88 88),Z1783,Z1783⟩,⟨Z3116,(R (R Z7499 u88 88) u118 118),Z3116,Z3116⟩,Z4264⟩⟩,⟨⟨⟨Z139,Z4766,Z139,Z139⟩,⟨Z1129,(R Z5864 u112 112),Z1129,Z1129⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7051 u82 82) u118 118),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3420,(R Z7684 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z415 1),(R Z4937 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1310 26),(R (R Z6222 u82 82) u116 116),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u49 Z2551 49),(R Z7177 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3724⟩,⟨⟨(R Z693 u6 6),Z5135,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1500,Z6532,Z1500,Z1500⟩,⟨Z2961,(R (R (R Z7284 u44 44) u82 82) u116 116),Z2961,Z2961⟩,Z4048⟩,⟨⟨Z953,Z5347,Z953,Z953⟩,⟨Z1977,(R Z6776 u116 116),Z1977,Z1977⟩,⟨(R u127 Z3163 127),(R Z7521 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4787,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1184 32),(R Z6012 u44 44),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2354,(R (R Z7092 u88 88) u116 116),Z2354,Z2354⟩,⟨Z3495,(R (R Z7728 u110 110) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u26 Z478 26),(R Z4984 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1389,Z6292,Z1389,Z1389⟩,⟨Z2669,(R (R Z7206 u82 82) u88 88),Z2669,Z2669⟩,Z3794⟩,⟨⟨(R u15 Z731 15),Z5196,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1519 26),(R Z6588 u110 110),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z3013 u90 90),Z7352,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4120 u76 76)⟩,⟨⟨Z979,Z5402,Z979,Z979⟩,⟨Z2112,Z6809,Z2112,Z2112⟩,⟨Z3216,(R (R Z7555 u88 88) u118 118),Z3216,Z3216⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4712 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,Z5488,Z1025,Z1025⟩,⟨Z2155,(R Z6836 u116 116),Z2155,Z2155⟩,⟨(R u127 Z3257 127),(R Z7596 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z294 70),Z4886,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1274,(R Z6150 u44 44),Z1274,Z1274⟩,⟨(R u49 Z2510 49),(R Z7124 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3615,(R (R Z7767 u98 98) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z562 u76 76),(R Z5054 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1413 32),Z6406,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 Z2837 127),(R (R Z7233 u44 44) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3875⟩,⟨⟨(R u15 Z760 15),Z5255,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6733,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨Z3071,(R Z7458 u116 116),Z3071,Z3071⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4748 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R Z5634 u112 112),Z1077,Z1077⟩,⟨(R Z2212 u44 44),(R (R Z6881 u116 116) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3291 127),(R (R Z7649 u98 98) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R (R Z4917 u76 76) u112 112),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨(R u26 Z1297 26),(R Z6188 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2538 113),(R Z7160 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3680,(R Z7839 u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z647 79),Z5085,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1480,(R Z6464 u101 101),Z1480,Z1480⟩,⟨(R u49 Z2917 49),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z4002⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5312,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R (R Z6754 u82 82) u98 98),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z3121 u116 116),(R Z7503 u88 88),(R Z3121 u116 116),(R Z3121 u116 116)⟩,Z4288⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4771,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1153 u31 31),(R Z5870 u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2295,Z7071,Z2295,Z2295⟩,⟨Z3437,(R (R Z7692 u44 44) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z440 65),(R Z4946 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z6230 u82 82),Z1355,Z1355⟩,⟨(R u49 Z2598 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3756⟩,⟨⟨(R Z697 u6 6),Z5175,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1504 32),(R (R Z6540 u98 98) u101 101),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2977,(R (R (R Z7288 u82 82) u110 110) u118 118),Z2977,Z2977⟩,(R Z4060 u76 76)⟩,⟨⟨Z965,Z5351,Z965,Z965⟩,⟨(R u104 Z2010 104),(R Z6791 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3175,(R (R (R Z7527 u88 88) u98 98) u110 110),Z3175,Z3175⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4796,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,(R Z6024 u118 118),Z1189,Z1189⟩,⟨Z2361,(R Z7097 u98 98),Z2361,Z2361⟩,⟨Z3517,(R (R Z7736 u44 44) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4995 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R Z6312 u98 98),Z1394,Z1394⟩,⟨(R u49 Z2719 49),(R (R (R Z7211 u82 82) u88 88) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3816⟩,⟨⟨(R u79 Z742 79),Z5203,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1536,Z6600,Z1536,Z1536⟩,⟨(R Z3017 u90 90),(R Z7398 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4130⟩,⟨⟨Z983,Z5407,Z983,Z983⟩,⟨Z2121,(R Z6816 u118 118),Z2121,Z2121⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R (R Z7559 u44 44) u88 88) u118 118),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩,(R Z4500 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4636 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,Z5415,Z988,Z988⟩,⟨Z2134,(R Z6821 u101 101),Z2134,Z2134⟩,⟨(R u63 Z3241 63),(R (R Z7565 u88 88) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z4806,(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1194,(R Z6114 u88 88),Z1194,Z1194⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7106,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3559,(R (R Z7754 u44 44) u98 98),Z3559,Z3559⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5038 u76 76) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1400 32),(R Z6352 u88 88),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2768,(R Z7216 u82 82),Z2768,Z2768⟩,Z3831⟩,⟨⟨(R u79 Z747 79),Z5209,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z6680 u44 44) u116 116),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u63 Z3025 63),(R (R Z7408 u88 88) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1052,Z5496,Z1052,Z1052⟩,⟨Z2165,(R (R Z6846 u98 98) u118 118),Z2165,Z2165⟩,⟨(R u127 Z3263 127),(R Z7626 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4898 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),Z6166,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2527 113),(R Z7131 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3620,(R (R Z7788 u44 44) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z589 u44 44),Z5068,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6430 u44 44),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u127 Z2849 127),(R (R Z7238 u82 82) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z765 15),Z5296,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6739,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z3097 u44 44),(R Z7488 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4753,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1085,(R Z5832 u112 112),Z1085,Z1085⟩,⟨Z2236,(R Z7042 u82 82),Z2236,Z2236⟩,⟨Z3320,(R Z7657 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u70 Z380 70),(R Z4924 u76 76),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1302 26),(R (R Z6196 u82 82) u98 98),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u49 Z2544 49),(R (R Z7167 u110 110) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3701,(R (R Z7847 u44 44) u116 116),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z659 79),(R Z5098 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1492,(R Z6484 u116 116),Z1492,Z1492⟩,⟨(R u113 Z2946 113),(R (R Z7261 u82 82) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4032⟩,⟨⟨Z922,(R Z5323 u112 112),Z922,Z922⟩,⟨(R u36 Z1822 36),(R (R Z6761 u82 82) u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z3128 63),(R (R Z7509 u88 88) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4300 u112 112)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4779,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1171,(R Z5964 u82 82),Z1171,Z1171⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z7084 u88 88),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨Z3460,(R Z7702 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z450 65),(R Z4951 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z6248,Z1369,Z1369⟩,⟨(R u113 Z2635 113),(R (R Z7198 u82 82) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3762⟩,⟨⟨Z709,Z5186,Z709,Z709⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z6560 u98 98) u116 116),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2992,(R Z7309 u88 88),Z2992,Z2992⟩,(R Z4092 u76 76)⟩,⟨⟨Z971,Z5361,Z971,Z971⟩,⟨(R u104 Z2066 104),(R Z6797 u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3194,(R (R Z7536 u88 88) u116 116),Z3194,Z3194⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4678 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,Z5440,Z1004,Z1004⟩,⟨Z2142,(R Z6826 u116 116),Z2142,Z2142⟩,⟨(R u127 Z3250 127),(R Z7583 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z287 70),Z4810,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1200 32),Z6124,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7113 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3578,(R (R (R Z7759 u44 44) u98 98) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5043 u76 76) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z6362 u88 88) u98 98),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R Z2778 u38 38),(R (R Z7224 u82 82) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3858⟩,⟨⟨(R u79 Z751 79),(R Z5218 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1617 32),(R (R Z6692 u110 110) u116 116),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u127 Z3050 127),(R Z7426 u101 101),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4734 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z5504 u112 112),Z1064,Z1064⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6854 u118 118),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7634,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4902,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1290 26),(R Z6174 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2531 113),(R (R Z7135 u98 98) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3639,(R Z7795 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z619 15),Z5072,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1464,(R Z6440 u116 116),Z1464,Z1464⟩,⟨Z2859,(R (R Z7244 u82 82) u110 110),Z2859,Z2859⟩,Z3982⟩,⟨⟨(R u79 Z786 79),Z5304,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,Z6747,Z1765,Z1765⟩,⟨Z3109,(R (R Z7496 u44 44) u88 88),Z3109,Z3109⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,(R Z5849 u112 112),Z1094,Z1094⟩,⟨Z2271,(R (R Z7048 u44 44) u82 82),Z2271,Z2271⟩,⟨Z3392,(R (R Z7679 u44 44) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),(R Z4934 u76 76),(R u104 (R u70 Z392 70) 104),(R u104 (R u70 Z392 70) 104)⟩,⟨(R u26 Z1306 26),(R (R Z6214 u44 44) u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2548 49),(R Z7172 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3716⟩,⟨⟨Z678,Z5120,Z678,Z678⟩,⟨Z1496,Z6500,Z1496,Z1496⟩,⟨(R u113 Z2955 113),(R (R (R Z7268 u82 82) u101 101) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4042⟩,⟨⟨Z949,Z5344,Z949,Z949⟩,⟨Z1885,Z6767,Z1885,Z1885⟩,⟨(R u127 Z3153 127),(R (R Z7517 u44 44) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4304⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4783,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),(R Z5990 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2349,(R Z7089 u88 88),Z2349,Z2349⟩,⟨Z3488,(R (R Z7724 u44 44) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u26 Z471 26),(R Z4963 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1376,(R Z6276 u44 44),Z1376,Z1376⟩,⟨(R u36 Z2664 36),(R (R Z7203 u82 82) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3769⟩,⟨⟨(R u15 Z726 15),Z5192,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1515 32),(R Z6568 u98 98),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z3003,(R Z7340 u116 116),Z3003,Z3003⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z976,(R Z5399 u112 112),Z976,Z976⟩,⟨Z2105,(R (R Z6804 u88 88) u118 118),Z2105,Z2105⟩,⟨Z3199,(R (R Z7552 u44 44) u88 88),Z3199,Z3199⟩,(R Z4454 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4694 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1020 u82 82) u116 116),Z5452,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2146,Z6830,Z2146,Z2146⟩,⟨(R u127 Z3254 127),(R (R Z7592 u44 44) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4835,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u26 Z1236 26),(R Z6132 u98 98),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2477 u44 44),(R Z7118 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3595,(R (R (R Z7763 u98 98) u110 110) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5051 u76 76) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1410 26),(R Z6398 u88 88),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 Z2815 63),(R (R Z7228 u82 82) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3864⟩,⟨⟨(R u79 Z755 79),Z5244,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z6708 u116 116),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u127 Z3061 127),Z7443,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4744 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1074,Z5508,Z1074,Z1074⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z6875 u44 44) u116 116),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u63 Z3272 63),(R Z7643 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4914 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1294 26),(R Z6184 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2535 113),Z7144,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3661,(R (R Z7835 u44 44) u118 118),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z634 15),Z5081,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1471 u31 31),(R Z6454 u98 98),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2884 u40 40),(R (R Z7248 u82 82) u98 98),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3992⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5309 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z6751 u82 82),Z1808,Z1808⟩,⟨(R Z3118 u116 116),(R Z7500 u88 88),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4266⟩⟩,⟨⟨⟨Z141,Z4767,Z141,Z141⟩,⟨Z1130,(R Z5865 u112 112),Z1130,Z1130⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7052 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3432,(R (R Z7685 u116 116) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u1 Z426 1),(R Z4939 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1311 26),(R (R Z6224 u82 82) u116 116),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R (R Z7183 u44 44) u82 82),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118),(R (R (R (R Z2593 u82 82) u98 98) u116 116) u118 118)⟩,Z3733⟩,⟨⟨Z694,Z5137,Z694,Z694⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z6534 u98 98),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2965,(R (R (R Z7285 u44 44) u82 82) u118 118),Z2965,Z2965⟩,(R Z4052 u76 76)⟩,⟨⟨Z960,(R Z5348 u112 112),Z960,Z960⟩,⟨(R Z2001 u40 40),Z6778,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3164 127),(R (R Z7522 u88 88) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4312⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4792,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1185,(R Z6016 u110 110),Z1185,Z1185⟩,⟨Z2355,(R (R Z7093 u88 88) u118 118),Z2355,Z2355⟩,⟨Z3496,(R Z7729 u110 110),Z3496,Z3496⟩⟩,⟨⟨Z481,(R (R Z4987 u76 76) u112 112),Z481,Z481⟩,⟨Z1390,Z6298,Z1390,Z1390⟩,⟨Z2700,(R (R (R Z7207 u82 82) u88 88) u101 101),Z2700,Z2700⟩,Z3810⟩,⟨⟨(R u15 Z732 15),Z5200,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1520,(R Z6590 u116 116),Z1520,Z1520⟩,⟨(R Z3014 u90 90),(R (R Z7389 u44 44) u116 116),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4122⟩,⟨⟨Z980,(R Z5404 u112 112),Z980,Z980⟩,⟨Z2113,(R Z6813 u44 44),Z2113,Z2113⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7556 u88 88),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4714 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1026,(R Z5490 u112 112),Z1026,Z1026⟩,⟨Z2156,(R Z6837 u118 118),Z2156,Z2156⟩,⟨(R u127 Z3258 127),(R Z7602 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z300,Z4888,Z300,Z300⟩,⟨Z1277,(R Z6154 u110 110),Z1277,Z1277⟩,⟨(R u49 Z2514 49),(R Z7125 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3616,(R (R Z7768 u98 98) u118 118),Z3616,Z3616⟩⟩,⟨⟨Z579,Z5057,Z579,Z579⟩,⟨Z1414,(R Z6410 u98 98),Z1414,Z1414⟩,⟨(R u127 Z2840 127),(R (R Z7234 u82 82) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3880⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5256,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1659,(R Z6734 u88 88),Z1659,Z1659⟩,⟨Z3073,(R Z7459 u118 118),Z3073,Z3073⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4749 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1078,Z5640,Z1078,Z1078⟩,⟨(R Z2214 u44 44),(R Z6882 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7650 u98 98) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),(R Z4918 u76 76),(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨(R u26 Z1298 26),(R Z6190 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2540 113),Z7162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3683,(R (R Z7840 u116 116) u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z648 79),Z5086,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1481,Z6472,Z1481,Z1481⟩,⟨(R u49 Z2920 49),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4020⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5314,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),(R Z6755 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z3122 u116 116),(R (R Z7504 u88 88) u101 101),(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4290⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4772,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1154 u31 31),(R Z5871 u112 112),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2300,(R Z7072 u98 98),Z2300,Z2300⟩,⟨Z3439,(R (R Z7694 u98 98) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z441 65),(R Z4947 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z6232 u82 82),Z1356,Z1356⟩,⟨(R u49 Z2610 49),(R (R Z7188 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3758⟩,⟨⟨(R u70 Z702 70),Z5177,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u26 Z1505 26),(R Z6548 u98 98),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u26 Z2978 26),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4062 u76 76)⟩,⟨⟨Z966,Z5356,Z966,Z966⟩,⟨(R u104 Z2013 104),(R Z6793 u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3177,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3177,Z3177⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4797,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1190 32),(R Z6102 u82 82),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2364,Z7098,Z2364,Z2364⟩,⟨Z3524,(R (R Z7737 u98 98) u110 110),Z3524,Z3524⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4998 u76 76) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z6314,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u113 Z2739 113),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3817⟩,⟨⟨(R u79 Z743 79),(R Z5204 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1546,(R (R Z6620 u101 101) u116 116),Z1546,Z1546⟩,⟨Z3018,(R Z7399 u88 88),Z3018,Z3018⟩,Z4138⟩,⟨⟨Z984,Z5409,Z984,Z984⟩,⟨Z2122,Z6817,Z2122,Z2122⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7560 u44 44) u88 88),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4640,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,Z5416,Z989,Z989⟩,⟨Z2135,Z6823,Z2135,Z2135⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7567,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z4807,(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u32 Z1196 32),Z6118,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7107,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3566,(R (R Z7755 u98 98) u110 110),Z3566,Z3566⟩⟩,⟨⟨Z512,(R Z5039 u76 76),Z512,Z512⟩,⟨(R u32 Z1401 32),(R Z6354 u88 88),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2775,(R (R Z7217 u82 82) u98 98),Z2775,Z2775⟩,Z3832⟩,⟨⟨(R u79 Z748 79),Z5210,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6682 u44 44) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z3037 63),(R (R Z7409 u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4728,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,(R Z5499 u112 112),Z1053,Z1053⟩,⟨Z2166,(R Z6847 u98 98),Z2166,Z2166⟩,⟨(R u63 Z3265 63),(R Z7631 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4899 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),Z6168,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z7132 u44 44) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3632,(R (R Z7789 u44 44) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R Z590 u44 44),(R Z5069 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6432 u44 44),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u127 Z2850 127),(R Z7239 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3978⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5297,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6743 u44 44),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3100,(R Z7489 u88 88),Z3100,Z3100⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1087,(R Z5843 u112 112),Z1087,Z1087⟩,⟨Z2238,(R (R Z7043 u82 82) u98 98),Z2238,Z2238⟩,⟨Z3324,Z7659,Z3324,Z3324⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),(R Z4930 u76 76),(R u104 (R u70 Z383 70) 104),(R u104 (R u70 Z383 70) 104)⟩,⟨(R u26 Z1303 26),(R Z6198 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2545 49),(R Z7169 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3703,(R (R (R Z7849 u110 110) u116 116) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z660 79),Z5099,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1493,Z6492,Z1493,Z1493⟩,⟨(R u113 Z2947 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4034 u112 112)⟩,⟨⟨Z940,Z5324,Z940,Z940⟩,⟨(R u36 Z1828 36),(R (R Z6762 u82 82) u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z3140 63),(R (R Z7510 u88 88) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4301⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4780 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),Z5968,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R Z7085 u88 88) u98 98),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨Z3464,(R Z7703 u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z452 65),(R Z4958 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,Z6250,Z1370,Z1370⟩,⟨(R u113 Z2636 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3763⟩,⟨⟨(R u70 Z711 70),(R Z5187 u112 112),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z6562 u98 98) u118 118),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2994,(R (R Z7315 u44 44) u88 88),Z2994,Z2994⟩,(R Z4098 u76 76)⟩,⟨⟨Z972,Z5362,Z972,Z972⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6801 u44 44) u88 88),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3195,(R (R Z7537 u88 88) u118 118),Z3195,Z3195⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4680 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5441,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2143,(R Z6827 u118 118),Z2143,Z2143⟩,⟨(R u127 Z3251 127),(R Z7585 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4811,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u32 Z1202 32),Z6126,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7114 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3579,(R (R (R Z7760 u44 44) u98 98) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5047 u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z6364 u88 88) u98 98),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R Z2779 u38 38),(R (R Z7225 u82 82) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3860⟩,⟨⟨(R u79 Z752 79),Z5219,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1623 32),(R Z6698 u110 110),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u127 Z3051 127),(R Z7429 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4735 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R Z5505 u112 112),Z1070,Z1070⟩,⟨(R (R Z2184 u98 98) u110 110),Z6855,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u63 Z3269 63),(R Z7638 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4904 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1291 26),(R (R Z6178 u82 82) u88 88),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2532 113),(R Z7136 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3641,(R (R (R Z7812 u101 101) u110 110) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z620 15),Z5073,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1465,(R Z6442 u118 118),Z1465,Z1465⟩,⟨Z2872,(R (R Z7245 u82 82) u116 116),Z2872,Z2872⟩,Z3984⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5305,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u36 Z1770 36),(R Z6748 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z3110,(R (R Z7497 u88 88) u110 110),Z3110,Z3110⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4764 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u70 Z1110 70),Z5851,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R Z7049 u82 82) u110 110),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3395,(R (R Z7680 u44 44) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u104 (R u70 Z394 70) 104),(R Z4935 u76 76),(R u104 (R u70 Z394 70) 104),(R u104 (R u70 Z394 70) 104)⟩,⟨(R u26 Z1307 26),(R (R Z6216 u44 44) u82 82),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2549 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3719⟩,⟨⟨Z684,Z5131,Z684,Z684⟩,⟨Z1497,(R Z6514 u44 44),Z1497,Z1497⟩,⟨(R u113 Z2956 113),(R (R (R Z7269 u82 82) u101 101) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4044⟩,⟨⟨Z950,Z5345,Z950,Z950⟩,⟨(R Z1894 u38 38),Z6768,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3154 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4306⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4784,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1181,(R Z5992 u98 98),Z1181,Z1181⟩,⟨Z2351,(R (R Z7090 u44 44) u88 88),Z2351,Z2351⟩,⟨Z3489,(R Z7726 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z472,(R Z4964 u76 76),Z472,Z472⟩,⟨Z1381,(R Z6284 u116 116),Z1381,Z1381⟩,⟨(R u36 Z2666 36),(R (R Z7204 u82 82) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3771⟩,⟨⟨(R u15 Z727 15),Z5193,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1516 32),(R Z6570 u101 101),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z3005,(R Z7350 u116 116),Z3005,Z3005⟩,(R Z4112 u76 76)⟩,⟨⟨Z977,Z5400,Z977,Z977⟩,⟨Z2108,(R Z6805 u88 88),Z2108,Z2108⟩,⟨Z3200,(R (R Z7553 u88 88) u110 110),Z3200,Z3200⟩,(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4696 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5453,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2153,(R Z6831 u101 101),Z2153,Z2153⟩,⟨(R u127 Z3255 127),(R (R Z7594 u98 98) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z4846,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1261,Z6136,Z1261,Z1261⟩,⟨(R Z2478 u40 40),(R Z7120 u101 101),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3613,(R (R Z7765 u98 98) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5052 u76 76) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1411 32),(R Z6400 u88 88),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u63 Z2826 63),(R Z7229 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3866⟩,⟨⟨(R u79 Z757 79),Z5245,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6712 u118 118),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z3062 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4196⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4746 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1075,(R Z5594 u112 112),Z1075,Z1075⟩,⟨Z2189,(R Z6877 u44 44),Z2189,Z2189⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7644 u98 98) u101 101),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z349,(R Z4915 u76 76),Z349,Z349⟩,⟨(R u26 Z1295 26),(R Z6186 u82 82),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2536 113),(R Z7158 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3665,(R Z7836 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z645 79),Z5082,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1478,(R Z6456 u98 98),Z1478,Z1478⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7251 u82 82) u98 98),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3998⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5310,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R Z6752 u82 82),Z1809,Z1809⟩,⟨(R Z3119 u116 116),(R Z7501 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4282⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4768,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1141,Z5868,Z1141,Z1141⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7057,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3434,(R Z7686 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z434 65),(R Z4944 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),(R (R Z6226 u82 82) u118 118),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2594,(R (R Z7184 u82 82) u110 110),Z2594,Z2594⟩,Z3735⟩,⟨⟨(R Z695 u6 6),Z5173,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1502 32),(R Z6536 u98 98),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2966,(R (R Z7286 u44 44) u82 82),Z2966,Z2966⟩,(R Z4056 u76 76)⟩,⟨⟨Z961,Z5349,Z961,Z961⟩,⟨(R Z2002 u40 40),Z6781,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3165 127),(R (R Z7525 u88 88) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4794,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1187 32),(R Z6018 u116 116),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2358,(R Z7094 u88 88),Z2358,Z2358⟩,⟨Z3498,(R (R Z7730 u116 116) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z492,(R Z4988 u76 76),Z492,Z492⟩,⟨Z1392,Z6304,Z1392,Z1392⟩,⟨(R u49 Z2706 49),(R (R Z7209 u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3811⟩,⟨⟨(R u15 Z735 15),Z5201,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1534,(R Z6592 u116 116),Z1534,Z1534⟩,⟨(R Z3015 u90 90),(R Z7391 u44 44),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4126⟩,⟨⟨Z981,Z5405,Z981,Z981⟩,⟨Z2115,(R Z6814 u110 110),Z2115,Z2115⟩,⟨(R Z3225 u118 118),(R (R (R Z7557 u44 44) u88 88) u110 110),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4716 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5491,Z1046,Z1046⟩,⟨(R Z2159 u44 44),(R (R Z6843 u44 44) u98 98),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3259 127),Z7604,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4891,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,(R Z6158 u116 116),Z1280,Z1280⟩,⟨(R u49 Z2524 49),(R Z7126 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3617,(R (R Z7773 u101 101) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z586,Z5058,Z586,Z586⟩,⟨Z1429,(R Z6412 u98 98),Z1429,Z1429⟩,⟨(R u127 Z2841 127),(R (R Z7235 u82 82) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3881⟩,⟨⟨(R u15 Z762 15),Z5285,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6735,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3094 u44 44),(R (R Z7465 u101 101) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4750 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1080,(R Z5647 u112 112),Z1080,Z1080⟩,⟨Z2217,(R (R Z7039 u82 82) u88 88),Z2217,Z2217⟩,⟨(R u127 Z3295 127),(R Z7651 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R Z4920 u76 76),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨(R u26 Z1299 26),(R Z6191 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2541,(R (R Z7163 u44 44) u110 110),Z2541,Z2541⟩,⟨Z3684,(R (R (R Z7843 u44 44) u110 110) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z656 79),Z5087,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1482,(R Z6474 u44 44),Z1482,Z1482⟩,⟨(R u49 Z2932 49),(R (R (R Z7255 u82 82) u98 98) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4024⟩,⟨⟨(R u26 Z875 26),Z5315,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1815 u100 100),(R (R Z6756 u82 82) u101 101),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z3123 u116 116),(R Z7506 u88 88),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4292⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4776,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1155 u31 31),Z5958,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2303,(R Z7080 u118 118),Z2303,Z2303⟩,⟨Z3452,(R (R Z7695 u98 98) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4948 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1362 u31 31),Z6242,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2632 113),(R Z7191 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3759⟩,⟨⟨Z703,(R Z5179 u112 112),Z703,Z703⟩,⟨(R u26 Z1506 26),(R (R Z6552 u44 44) u98 98),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u26 Z2981 26),(R (R Z7291 u82 82) u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4064 u76 76)⟩,⟨⟨Z967,Z5358,Z967,Z967⟩,⟨(R Z2029 u101 101),(R Z6794 u88 88),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3182,(R (R (R Z7529 u88 88) u98 98) u118 118),Z3182,Z3182⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4798,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u32 Z1191 32),(R Z6104 u82 82),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2367,(R Z7102 u44 44),Z2367,Z2367⟩,⟨Z3536,(R (R Z7739 u98 98) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5029 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z6330 u44 44),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2744 113),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3823⟩,⟨⟨(R u79 Z744 79),Z5205,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6658 u110 110),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 Z3019 63),(R Z7400 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4140⟩,⟨⟨Z985,(R Z5412 u112 112),Z985,Z985⟩,⟨Z2130,Z6818,Z2130,Z2130⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R (R Z7561 u88 88) u110 110) u116 116),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,Z5417,Z990,Z990⟩,⟨Z2136,(R Z6824 u44 44),Z2136,Z2136⟩,⟨(R u127 Z3248 127),(R Z7573 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z284 70),Z4808,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u32 Z1197 32),Z6120,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7108 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3572,(R (R Z7756 u98 98) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z513 15),(R Z5040 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1403,(R Z6359 u88 88),Z1403,Z1403⟩,⟨(R Z2776 u38 38),(R Z7218 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3847⟩,⟨⟨(R u79 Z749 79),Z5215,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6686 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z3045 127),Z7412,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4732,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,Z5502,Z1058,Z1058⟩,⟨Z2172,(R Z6851 u44 44),Z2172,Z2172⟩,⟨(R u63 Z3266 63),(R Z7632 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4900 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R Z6170 u82 82),Z1287,Z1287⟩,⟨(R u113 Z2529 113),(R (R Z7133 u98 98) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3635,(R (R Z7791 u110 110) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z591 u44 44),Z5070,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6434 u110 110),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u127 Z2852 127),(R (R Z7240 u82 82) u101 101),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3980⟩,⟨⟨(R u15 Z767 15),Z5301,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6745 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3101,(R Z7490 u88 88),Z3101,Z3101⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1089,Z5846,Z1089,Z1089⟩,⟨Z2240,(R Z7044 u82 82),Z2240,Z2240⟩,⟨Z3326,(R (R Z7662 u44 44) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u104 Z386 104),(R Z4932 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1304 26),(R Z6200 u82 82),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2546 49),(R (R Z7170 u116 116) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3708,(R (R Z7850 u110 110) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z669,Z5100,Z669,Z669⟩,⟨Z1494,(R Z6494 u98 98),Z1494,Z1494⟩,⟨(R u113 Z2952 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4036 u112 112)⟩,⟨⟨Z941,Z5325,Z941,Z941⟩,⟨(R u36 Z1834 36),(R Z6763 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z3151 127),(R Z7511 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4302⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4781,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1177 u88 88),(R Z5974 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2344 u110 110),(R Z7086 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3465,(R (R Z7709 u101 101) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z455,(R Z4959 u76 76),Z455,Z455⟩,⟨Z1371,(R Z6256 u98 98),Z1371,Z1371⟩,⟨(R Z2645 u116 116),(R (R Z7200 u82 82) u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3764⟩,⟨⟨(R u70 Z714 70),(R Z5188 u112 112),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z6564 u98 98) u118 118),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2997,(R (R Z7317 u88 88) u116 116),Z2997,Z2997⟩,(R Z4100 u76 76)⟩,⟨⟨Z973,(R Z5393 u112 112),Z973,Z973⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R Z6802 u88 88) u110 110),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3196,(R Z7538 u88 88),Z3196,Z3196⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5450 u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2144,Z6828,Z2144,Z2144⟩,⟨(R u127 Z3252 127),Z7587,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4812,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1205,Z6128,Z1205,Z1205⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7115 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3589,(R (R (R Z7761 u44 44) u98 98) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z550 79),(R Z5049 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z6366 u88 88),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2806,(R Z7226 u82 82),Z2806,Z2806⟩,Z3861⟩,⟨⟨(R u79 Z753 79),Z5220,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1624 32),(R (R Z6704 u116 116) u118 118),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u127 Z3056 127),(R Z7441 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4191⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4736 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1071,Z5506,Z1071,Z1071⟩,⟨(R Z2185 u110 110),(R (R Z6860 u101 101) u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u63 Z3270 63),(R Z7640 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4905 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1292 26),(R (R Z6180 u82 82) u88 88),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2533 113),(R Z7140 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3654,(R (R (R Z7815 u101 101) u116 116) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z621 15),Z5075,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1469 u31 31),Z6448,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2880 u40 40),(R (R Z7246 u82 82) u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3986⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5307 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1771 36),(R Z6749 u82 82),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z3113,(R (R Z7498 u88 88) u116 116),Z3113,Z3113⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5857 u112 112),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7050 u82 82) u116 116),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3397,(R (R Z7682 u110 110) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u104 Z397 104),(R Z4936 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u26 Z1308 26),(R (R Z6218 u82 82) u110 110),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2550 49),(R Z7176 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3721⟩,⟨⟨(R Z692 u6 6),(R Z5134 u112 112),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1499,(R Z6524 u116 116),Z1499,Z1499⟩,⟨(R u113 Z2958 113),(R (R Z7279 u82 82) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4046⟩,⟨⟨Z951,Z5346,Z951,Z951⟩,⟨(R Z1896 u38 38),(R Z6774 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3162 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4308⟩⟩,⟨⟨⟨Z194,Z4786,Z194,Z194⟩,⟨Z1183,Z5996,Z1183,Z1183⟩,⟨Z2352,(R (R Z7091 u88 88) u110 110),Z2352,Z2352⟩,⟨Z3491,(R (R Z7727 u110 110) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u26 Z475 26),(R Z4965 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1382,Z6290,Z1382,Z1382⟩,⟨(R u36 Z2667 36),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3773⟩,⟨⟨(R u15 Z728 15),Z5195,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1517 26),(R Z6584 u44 44),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z3008,(R Z7351 u118 118),Z3008,Z3008⟩,(R Z4116 u76 76)⟩,⟨⟨Z978,Z5401,Z978,Z978⟩,⟨Z2110,(R Z6808 u98 98),Z2110,Z2110⟩,⟨Z3210,(R (R Z7554 u88 88) u116 116),Z3210,Z3210⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4704,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5481,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2154,(R Z6834 u44 44),Z2154,Z2154⟩,⟨(R u127 Z3256 127),(R (R Z7595 u98 98) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R Z4885 u112 112),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1273,Z6146,Z1273,Z1273⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7123 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3614,(R (R (R Z7766 u98 98) u116 116) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5053 u76 76) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1412 32),Z6404,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 Z2834 127),(R (R Z7230 u82 82) u101 101),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩,⟨⟨(R u15 Z759 15),(R Z5254 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6731 u82 82),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u127 Z3063 127),(R (R Z7451 u98 98) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4202⟩⟩,⟨⟨⟨Z88,(R (R Z4747 u76 76) u112 112),Z88,Z88⟩,⟨Z1076,Z5627,Z1076,Z1076⟩,⟨Z2204,(R (R Z6878 u110 110) u116 116),Z2204,Z2204⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7647 u44 44) u98 98),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z353,(R Z4916 u76 76),Z353,Z353⟩,⟨(R u26 Z1296 26),(R Z6187 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2537 113),(R Z7159 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3668,(R (R Z7837 u110 110) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z646 79),(R Z5084 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1479,Z6460,Z1479,Z1479⟩,⟨Z2912,(R (R (R Z7252 u44 44) u82 82) u98 98),Z2912,Z2912⟩,Z4000⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5311,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),(R Z6753 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z3120,(R (R Z7502 u88 88) u98 98),Z3120,Z3120⟩,Z4284⟩⟩,⟨⟨⟨Z158,Z4769,Z158,Z158⟩,⟨Z1142,(R Z5869 u112 112),Z1142,Z1142⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z7068 u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3436,(R Z7688 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z437 65),(R Z4945 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z6228 u82 82) u118 118),Z1343,Z1343⟩,⟨(R u49 Z2597 49),(R (R Z7185 u82 82) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3746⟩,⟨⟨(R Z696 u6 6),(R Z5174 u112 112),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u32 Z1503 32),(R (R Z6538 u98 98) u101 101),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2976,(R (R (R Z7287 u82 82) u110 110) u116 116),Z2976,Z2976⟩,(R Z4058 u76 76)⟩,⟨⟨Z964,Z5350,Z964,Z964⟩,⟨(R u104 Z2009 104),(R Z6790 u116 116),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3166 127),(R (R (R Z7526 u44 44) u88 88) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4795 u112 112),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1188,(R Z6020 u116 116),Z1188,Z1188⟩,⟨Z2360,Z7096,Z2360,Z2360⟩,⟨Z3510,(R Z7731 u116 116),Z3510,Z3510⟩⟩,⟨⟨Z503,(R Z4989 u76 76),Z503,Z503⟩,⟨Z1393,(R Z6310 u98 98),Z1393,Z1393⟩,⟨(R u49 Z2707 49),(R (R (R Z7210 u44 44) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3813⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5202,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1535,(R Z6594 u118 118),Z1535,Z1535⟩,⟨(R Z3016 u90 90),(R Z7396 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4128⟩,⟨⟨Z982,Z5406,Z982,Z982⟩,⟨Z2116,(R Z6815 u116 116),Z2116,Z2116⟩,⟨(R Z3226 u110 110),(R (R (R Z7558 u44 44) u88 88) u116 116),(R Z3226 u110 110),(R Z3226 u110 110)⟩,(R Z4498 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4718 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,Z5492,Z1048,Z1048⟩,⟨(R Z2160 u44 44),(R (R Z6844 u98 98) u110 110),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 Z3260 127),(R Z7611 u101 101),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4894 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R Z6160 u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2525 113),Z7127,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3618,(R (R Z7774 u101 101) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R Z587 u44 44),Z5061,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6414,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u127 Z2846 127),(R (R Z7236 u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3885⟩,⟨⟨(R u15 Z763 15),(R Z5294 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6736,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3095 u44 44),(R (R Z7481 u44 44) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4751,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1081,Z5650,Z1081,Z1081⟩,⟨Z2223,(R Z7040 u82 82),Z2223,Z2223⟩,⟨Z3317,(R Z7655 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R Z378 u40 40),(R Z4921 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1300 26),(R Z6192 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u49 Z2542 49),(R (R Z7164 u44 44) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3686,(R (R Z7845 u44 44) u110 110),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z657 79),Z5095,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1490,(R Z6476 u44 44),Z1490,Z1490⟩,⟨(R u113 Z2940 113),(R (R Z7256 u82 82) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4026⟩,⟨⟨Z887,Z5320,Z887,Z887⟩,⟨Z1817,(R (R Z6759 u44 44) u82 82),Z1817,Z1817⟩,⟨Z3124,(R (R Z7507 u44 44) u88 88),Z3124,Z3124⟩,Z4294⟩⟩,⟨⟨⟨Z173,Z4777,Z173,Z173⟩,⟨Z1167,Z5960,Z1167,Z1167⟩,⟨Z2304,(R Z7082 u88 88),Z2304,Z2304⟩,⟨Z3456,(R Z7696 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z447 65),(R Z4949 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1364 u31 31),Z6244,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2633 113),(R Z7193 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3760⟩,⟨⟨(R u70 Z705 70),(R Z5183 u112 112),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u26 Z1507 26),(R (R Z6556 u98 98) u110 110),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u26 Z2984 26),(R (R Z7292 u82 82) u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R Z4072 u76 76)⟩,⟨⟨Z969,(R Z5359 u112 112),Z969,Z969⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6795 u88 88),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z3185,(R (R Z7530 u88 88) u98 98),Z3185,Z3185⟩,Z4360⟩⟩,⟨⟨⟨(R u102 (R u70 Z277 70) 102),Z4800,(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1192,Z6106,Z1192,Z1192⟩,⟨(R Z2369 u38 38),(R Z7104 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3538,(R Z7740 u98 98),Z3538,Z3538⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5031 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),Z6346,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2750 u101 101) u118 118),(R (R Z7214 u82 82) u88 88),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,Z3829⟩,⟨⟨(R u79 Z745 79),Z5206,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6664 u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u63 Z3023 63),(R (R Z7401 u88 88) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4142⟩,⟨⟨Z986,(R Z5413 u112 112),Z986,Z986⟩,⟨Z2131,(R Z6819 u98 98),Z2131,Z2131⟩,⟨(R u63 Z3233 63),(R (R Z7563 u88 88) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24125 ok24125)
