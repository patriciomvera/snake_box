import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s27595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 8560181064089500958776) (lf 57349)) (node (lf 1319055) (lf 136347495432208) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 138551887888460) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 1044950575089516626) (lf 2007157) (lf 2007157))) (node (node (lf 13745036271621) (lf 100066497314832) (lf 1062960569982320714) (lf 13745036271621)) (node (lf 12550758539) (lf 963853888912883736) (lf 12550758539) (lf 12550758539)) (node (lf 8929206034056095482002) (lf 1004411577682149384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332443) (lf 8707709954294892953608) (lf 8255332443) (lf 8255332443))) (node (node (lf 3422773267) (lf 102266662314042) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 8043708243428550230044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843423) (lf 1062972117538930708) (lf 1843423) (lf 1843423)) (node (lf 1056889) (lf 8707809035685718540300) (lf 1056889) (lf 1056889))) (node (node (lf 31338296188937) (lf 1117010368419266646) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 9297996782744185028662) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 122607895248952) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 9002857875967457067046) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3260777) (lf 7453367414664683094076) (lf 1335431)) (node (lf 4362346525) (lf 981897974504865808) (lf 4362346525) (lf 4362346525)) (node (lf 5167996997) (lf 1008919572671742028) (lf 5167996997) (lf 5167996997)) (node (lf 16980549813) (lf 134153237332056) (lf 16980549813) (lf 16980549813))) (node (node (lf 5033271307) (lf 136352529055760) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 1116976278525280280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254343) (lf 1099000913752653832) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926889558077) (lf 9003056017858387312648) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1243008891927830546) (lf 138551552802940) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1405158271937331224) (lf 123151745286190) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1925349) (lf 909832139229970470) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 9002776801278559600660) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 963853888912556048) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 9298276005921082507318) (lf 614467) (lf 614467)) (node (lf 8255266859) (lf 1004411581708681284) (lf 8255266859) (lf 8255266859)) (node (lf 3424567) (lf 846770194340085802) (lf 3424567) (lf 3424567)))) (node (node (node (lf 172037) (lf 3252619) (lf 1044938474623008828) (lf 172037)) (node (lf 2392164) (lf 900805697581842456) (lf 2392164) (lf 2392164)) (node (lf 131405532717255) (lf 8265123242996786741326) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 7305541231908302716936) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944059559941) (lf 963859940656201752) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619585683) (lf 1116978477548290076) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769369) (lf 945832893937762316) (lf 66526963769369) (lf 66526963769369)) (node (lf 139104664527037) (lf 8560090967907697573900) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537312389) (lf 927843788759089210) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487963) (lf 1135007173736103990) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852597349) (lf 1004410480452206634) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 7453331363877431509012) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 5100650512) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 9298086856935755857978) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788191944845590604) (lf 1062957277017636932) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3547567) (lf 8560136024794692288562) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 9002956971651933814852) (lf 2617434119)) (node (lf 1368201) (lf 6863008534118911098904) (lf 1368201) (lf 1368201)) (node (lf 794641) (lf 12818571352) (lf 794641) (lf 794641)) (node (lf 113643749955258445950812216) (lf 7231889363602151653384) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301985295) (lf 1008913529384468508) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 85767007764508) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 1004403881905946644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 9002857861673805905932) (lf 2105535) (lf 2105535))) (node (node (lf 14429659287) (lf 136352865214584) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 117659824472140) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 1044940128856637490) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1062930883168370708) (lf 3490077) (lf 3490077))) (node (node (lf 88521223348365) (lf 1008906378532012048) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 981897974504865856) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986913395) (lf 1062972120894373958) (lf 7986913395) (lf 7986913395)) (node (lf 3342667) (lf 9003074055346641010738) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3490139) (lf 8560199078488010473528) (lf 155655)) (node (lf 1269903) (lf 117661166649360) (lf 1269903) (lf 1269903)) (node (lf 99740291179273090748661770) (lf 1117005970708299854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1675407238955417700) (lf 1062972121699680338) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1188963496369373188) (lf 13086752784) (lf 9003074072938827055186) (lf 1188963496369373188)) (node (lf 1548459) (lf 1134990677303099416) (lf 1548459) (lf 1548459)) (node (lf 16443400389) (lf 945830694914506760) (lf 16443400389) (lf 16443400389)) (node (lf 16980599019) (lf 882780299661443080) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659219) (lf 12080144448) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 8265105201110486532124) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 1004396186532397094) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 8707908114877520871436) (lf 8657838145) (lf 8657838145))) (node (node (lf 84628054252200188107210760) (lf 1117015860944044099) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 981884780365217846) (lf 516143) (lf 516143)) (node (lf 16712016103) (lf 1062950674377728056) (lf 16712016103) (lf 16712016103)) (node (lf 3309867) (lf 891803991590617126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3244397) (lf 8707746011679214305340) (lf 1597579)) (node (lf 6509830169) (lf 981902372551442448) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 1008923970718318668) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 1062977062656868447) (lf 8121147479) (lf 8121147479))) (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 8265069170114444247064) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215052822) (lf 860278797688422412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227553852) (lf 7231790286609372577804) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 86321931657363) (lf 109964250497078) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 113254932774958) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 105014501244966) (lf 1925351) (lf 1925351)) (node (lf 3449251) (lf 9002812830075578630164) (lf 3449251) (lf 3449251))) (node (node (lf 3959644171) (lf 1134990677302771728) (lf 3959644171) (lf 3959644171)) (node (lf 1663171) (lf 1008908577555349562) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 945863679390810175) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 8560172049193664806954) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 9003056046445689634876) (lf 10000343173)) (node (lf 1368103) (lf 9150287705672744402968) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 9298167932724164952142) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528440393817) (lf 6272559592575707807752) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9887797105876965343236) (lf 1008913529116033048) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061901273753084066) (lf 98966516105244) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248956297240) (lf 1044940126306500620) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1056891) (lf 7453313345080875483148) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 13423247424) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 122606955724842) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 8707709960891962720276) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 100067638165520) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027664488512300269574) (lf 9298276008120105762874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909391) (lf 1098986069003329604) (lf 909391) (lf 909391)) (node (lf 3260741) (lf 882803389405626418) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 8707908145663846449220) (lf 9597689991)) (node (lf 15637733513) (lf 7896026202248525037592) (lf 15637733513) (lf 15637733513)) (node (lf 50033618214931) (lf 860268901815189512) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956283625) (lf 8707664918298619166728) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9346855575561) (lf 100066497314862) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098979476296319124) (lf 1116978477548437532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794205) (lf 1004411578487455764) (lf 1794205) (lf 1794205)) (node (lf 2056383) (lf 882782498684698636) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 123156241842252) (lf 14429642887) (lf 14429642887)) (node (lf 1423172670715281436) (lf 138550545711180) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7986798631) (lf 860290895269298232) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 9003074038853966594068) (lf 3440927) (lf 3440927))) (node (node (lf 103914386137229) (lf 109963645501456) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 981902372551442496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986896979) (lf 1004418179181199434) (lf 7986896979) (lf 7986896979)) (node (lf 3342673) (lf 846777890921480248) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490145) (lf 8707809059874974351416) (lf 9518817189505810874372)) (node (lf 1564823) (lf 138551887888400) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 1008926176720978010) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980549875) (lf 1099000918718709842) (lf 16980549875) (lf 16980549875))) (node (node (lf 13490004103) (lf 13086851088) (lf 9003074085033454960744) (lf 13490004103)) (node (lf 15906201741) (lf 981894680130830360) (lf 15906201741) (lf 15906201741)) (node (lf 1613973) (lf 122604674023432) (lf 1613973) (lf 1613973)) (node (lf 16846250203) (lf 891787498916200456) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 12080218179) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 100067638165550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 1004403883113906214) (lf 876645) (lf 876645)) (node (lf 141304157634784) (lf 6936723450620822208532) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 101715094446217) (lf 702645106632753168) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568160) (lf 109963377213494) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016073) (lf 882810542942093372) (lf 16712016073) (lf 16712016073)) (node (lf 3440943) (lf 1098969576328855590) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3457393) (lf 891816086218522684) (lf 1089541)) (node (lf 10805813401) (lf 1008926169741606928) (lf 10805813401) (lf 10805813401)) (node (lf 7315496973) (lf 1117012562409111628) (lf 7315496973) (lf 7315496973)) (node (lf 16712130803) (lf 1099005867393450088) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 819744752580083736) (lf 11476787339) (lf 11476787339)) (node (lf 1378164161762451474) (lf 8265123213309972791320) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1108007568553951430) (lf 860288693293219852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599029) (lf 9002677717688710758412) (lf 16980599029) (lf 16980599029))) (node (node (lf 10537312403) (lf 963870386754863158) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297241) (lf 136347495530542) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990891) (lf 1044957720237375526) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 7453313349478921994260) (lf 3227913) (lf 3227913))) (node (node (lf 12550643867) (lf 85766202163216) (lf 12550643867) (lf 12550643867)) (node (lf 1459208065340948484) (lf 1008916280176803898) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16846250187) (lf 107758045659199) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 1062942977796276266) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 8707755023276515573828) (lf 13221666949)) (node (lf 56628540137479) (lf 837768496938434584) (lf 56628540137479) (lf 56628540137479)) (node (lf 647245) (lf 9298140915524447191126) (lf 647245) (lf 647245)) (node (lf 70926621122617) (lf 7305577260705321746440) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85771370446980) (lf 89620667023388) (lf 85771370446980) (lf 85771370446980)) (node (lf 103916265447603) (lf 819740898383806492) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765696389844703002698) (lf 1062926485121916940) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007711) (lf 9002839847275296391180) (lf 1007711) (lf 1007711))) (node (node (lf 3691175955) (lf 13086851136) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 138550545711168) (lf 102816351084699) (lf 102816351084699)) (node (lf 827461) (lf 846774592856358962) (lf 827461) (lf 827461)) (node (lf 3293461) (lf 8560172037099036901396) (lf 3293461) (lf 3293461))) (node (node (lf 10478020867438799962132) (lf 12080218128) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127007486189767) (lf 123158724870208) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 945864779774967878) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 7453376416366379712562) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 10939367491) (lf 945864779305205830) (lf 11208351879)) (node (lf 15637880969) (lf 837753097870065688) (lf 15637880969) (lf 15637880969)) (node (lf 12470512453668770955282) (lf 860280996443275272) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9445854497302812360888) (lf 7748461248061741924360) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140957193) (lf 13086851118) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796967) (lf 1008916278163537948) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980385949) (lf 1004418175557320724) (lf 16980385949) (lf 16980385949)) (node (lf 1958111) (lf 7453376395475658784780) (lf 1958111) (lf 1958111))) (node (node (lf 13745439023113) (lf 138551552344140) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399665309) (lf 1135024765922148438) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638257863) (lf 891813887665029176) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 7231952430489609371686) (lf 3178789) (lf 3178789))) (node (node (lf 6936696433977169445004) (lf 1116994970222805008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595131529) (lf 1117015860944044096) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577896691) (lf 1044957722653294666) (lf 16577896691) (lf 16577896691)) (node (lf 3293523) (lf 7305793459875714990136) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 8707908139066776682552) (lf 1335429)) (node (lf 8191210140627507527822) (lf 123151745384464) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 1135030264822464608) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104933028021) (lf 127558314950744) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 900803497552822404) (lf 117660831105040) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 129754989936780) (lf 927825091357147160) (lf 129754989936780) (lf 129754989936780)) (node (lf 1761367) (lf 1062954524547579912) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 1044909887320686600) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 119859855130714) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 100059853537326) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 882796792805621798) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 6789167512429386874900) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635278484) (lf 83567178874896) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806492703664705568800) (lf 1116992771199696950) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 105015977639996) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 7231952432688632627242) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3195253) (lf 8560199080687033729084) (lf 4630585349)) (node (lf 1368227) (lf 810733705034432536) (lf 1368227) (lf 1368227)) (node (lf 7449731147) (lf 1135043453861691468) (lf 7449731147) (lf 7449731147)) (node (lf 16577880279) (lf 6124949611188743929864) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 109964250251288) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 109961632137244) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 891817738975625228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050869) (lf 8707610877302113878028) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537345173) (lf 1116999922186387510) (lf 10537345173) (lf 10537345173)) (node (lf 16711622809) (lf 109963378065462) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 1098983323579875366) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 8707691946493453205524) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 1116978477548142608) (lf 12550627467) (lf 12550627467)) (node (lf 15369576645) (lf 1116994970222952506) (lf 15369576645) (lf 15369576645)) (node (lf 1941613) (lf 1044942878508122180) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 7305739413381651562546) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 8560199085085080240196) (lf 1543577607)) (node (lf 15503646887) (lf 963869286505037848) (lf 15503646887) (lf 15503646887)) (node (lf 647185) (lf 105014501302310) (lf 647185) (lf 647185)) (node (lf 70926621024345) (lf 9002677715489687502856) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 3154239499) (lf 89620667269148) (lf 3154239499) (lf 3154239499)) (node (lf 134702859460787) (lf 837755297698627612) (lf 134702859460787) (lf 134702859460787)) (node (lf 104576584825607806998102042) (lf 1004393986301149204) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105595) (lf 7748479264659274694668) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 117661167280214) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 119860190675034) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 1004411580500721714) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 9002902902068126203924) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 136351522422800) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007083520135) (lf 119852807848000) (lf 127007083520135) (lf 127007083520135)) (node (lf 893033) (lf 122608834773062) (lf 893033) (lf 893033)) (node (lf 3342663) (lf 1062947375842787378) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13356032135) (lf 89620666875920) (lf 9003056051943247773766) (lf 13356032135)) (node (lf 58827831894059) (lf 9297996766251510611992) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309248211) (lf 882810539452432392) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410180968632) (lf 7231970428395444469768) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1812111379) (lf 136350381572142) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 1008892084881031196) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 1044916484390510612) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 7748542315054057996300) (lf 8658067577) (lf 8658067577))) (node (node (lf 31338296188949) (lf 981902379597906006) (lf 31338296188949) (lf 31338296188949)) (node (lf 12685058205) (lf 1135043457619820664) (lf 12685058205) (lf 12685058205)) (node (lf 16577781959) (lf 1004418177973239864) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 7231970444888118886438) (lf 3309861) (lf 3309861))) (node (node (lf 778267) (lf 113254932676624) (lf 778267) (lf 778267)) (node (lf 127556839325832) (lf 117661166649420) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577880243) (lf 1099000918181838922) (lf 16577880243) (lf 16577880243)) (node (lf 3490135) (lf 8560172056890246201400) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 8707755016679445807160) (lf 90117)) (node (lf 1564833) (lf 138546787123216) (lf 1564833) (lf 1564833)) (node (lf 50033081278475) (lf 963883583377424462) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936103172250681444) (lf 1044950569250971730) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9739988966106397196292) (lf 107214597963792) (lf 9003056054142271029322) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 981868287690801176) (lf 15772115115) (lf 15772115115)) (node (lf 1728709) (lf 909832137216704520) (lf 1728709) (lf 1728709)) (node (lf 8255332411) (lf 9002857859474782650376) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570256915) (lf 102266661527610) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730988573316399126) (lf 8265069172313467502620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 1098959680724262932) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 1044912086343942156) (lf 8658034753) (lf 8658034753))) (node (node (lf 48930482233353) (lf 1135024766928781398) (lf 48930482233353) (lf 48930482233353)) (node (lf 532543) (lf 109963377115190) (lf 532543) (lf 532543)) (node (lf 8121032807) (lf 1044940129259290680) (lf 8121032807) (lf 8121032807)) (node (lf 3326247) (lf 882796792335859750) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3309929) (lf 7748515319844572790844) (lf 1597575)) (node (lf 6509830173) (lf 1008919572671741968) (lf 6509830173) (lf 6509830173)) (node (lf 7315497035) (lf 1117005965339246668) (lf 7315497035) (lf 7315497035)) (node (lf 16443547829) (lf 134148203995224) (lf 16443547829) (lf 16443547829))) (node (node (lf 5033287691) (lf 138549404860432) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 1134990677303197720) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 860268902083624972) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366077) (lf 9003074032256896827400) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243006692703223812) (lf 837769597188259894) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1405189058732695606) (lf 136347495432238) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1990885) (lf 1004413778718703654) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 6789203541226405904404) (lf 3318163) (lf 3318163))) (node (node (lf 3959660571) (lf 981868287690473488) (lf 3959660571) (lf 3959660571)) (node (lf 680003) (lf 109963645550650) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 909834889686761540) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 7305793452179133595690) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 1062952873400926268) (lf 4630683653)) (node (lf 19596607492) (lf 702645109854011416) (lf 19596607492) (lf 19596607492)) (node (lf 113813078204559) (lf 9150566958536455831630) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150697582724241866934) (lf 630578720528236552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 42333143965709) (lf 963877532842246168) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213631667) (lf 837768497206870044) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297302) (lf 105012756414476) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980549821) (lf 9002812825677532119052) (lf 16980549821) (lf 16980549821))) (node (node (lf 12147990677) (lf 963872585778118714) (lf 12147990677) (lf 12147990677)) (node (lf 67624059232307) (lf 102266661503034) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258181) (lf 1004411579963850794) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 7748479269057321205780) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 119852807602192) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834057990151) (lf 8265105217603160948794) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 1062957271447494724) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 8707709977384637136946) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 1044942872669519940) (lf 4764917767)) (node (lf 1908903) (lf 900819991233216536) (lf 1908903) (lf 1908903)) (node (lf 1513262256589733904) (lf 127558314950719) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 113643749955258445145505848) (lf 765686709349597192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 1116999920441557020) (lf 13892706443) (lf 13892706443)) (node (lf 134702859460757) (lf 927827290380304412) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843419) (lf 882810540257738772) (lf 1843419) (lf 1843419)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 113262784528460) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 119858847760460) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 1044957721042681906) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 1098959680724205588) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638229) (lf 1116992771199516688) (lf 103914654638229) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 1008919572671742016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255348851) (lf 1098987173548294214) (lf 8255348851) (lf 8255348851)) (node (lf 3211601) (lf 7231970454783723536440) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 8707773031077955321912) (lf 548871)) (node (lf 1564827) (lf 119860189937680) (lf 1564827) (lf 1564827)) (node (lf 99740291233316286277107722) (lf 1135020369217814606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1675407239156768868) (lf 1098993765584617535) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1188963496839159814) (lf 13423108112) (lf 1062977062656868440) (lf 1188963496839159814)) (node (lf 1400973) (lf 109961363947544) (lf 1400973) (lf 1400973)) (node (lf 14161584277) (lf 1004418174752014344) (lf 14161584277) (lf 14161584277)) (node (lf 16980598971) (lf 8560172030501967134728) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 13423247427) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418967) (lf 9150548916650155622428) (lf 135801968418967) (lf 135801968418967)) (node (lf 12987084341976450662432) (lf 860285396503117862) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050873) (lf 9003056020057410568204) (lf 17249050873) (lf 17249050873))) (node (node (lf 84122774184073) (lf 1117015865977405536) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 1008906378532094006) (lf 1564859) (lf 1564859)) (node (lf 15638257865) (lf 1098983324787834936) (lf 15638257865) (lf 15638257865)) (node (lf 3326251) (lf 8707755006783841157158) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3342701) (lf 9002893916859104002108) (lf 1335443)) (node (lf 4362346513) (lf 1008923970718318608) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 1117010363385823308) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 1062977070374420584) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403029131) (lf 89620398587928) (lf 10403029131) (lf 10403029131)) (node (lf 63225878437907) (lf 9150512885654113337368) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 1004393985764278284) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675347516) (lf 666609716570521612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99516071190675) (lf 100066497495094) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 117653516156974) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 122606687289382) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 6936804515414115024916) (lf 3383707) (lf 3383707))) (node (node (lf 6107389979) (lf 85764994203664) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1116994970222854202) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 945863686705791044) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 8707746001783609655338) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 7453376426261984362564) (lf 13221568645)) (node (lf 30239724199943) (lf 9297861658262689251352) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071978770998018190) (lf 9298276019115222040654) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528440393785) (lf 6789068426640514777096) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9887797112474035109892) (lf 1116982327987077144) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929043885775664726162) (lf 1116991674104348700) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 1044912086343999500) (lf 1794139) (lf 1794139)) (node (lf 1056863) (lf 828739303156154380) (lf 1056863) (lf 1056863))) (node (node (lf 1677910023) (lf 1116994973108994106) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665754) (lf 12080218176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 893029) (lf 1044957720505810986) (lf 893029) (lf 893029)) (node (lf 3195157) (lf 7305793440084505690132) (lf 3195157) (lf 3195157))) (node (node (lf 33537319477261) (lf 102266661453840) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736546106338197510) (lf 13422395456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909359) (lf 1099000917779185732) (lf 909359) (lf 909359)) (node (lf 3293509) (lf 8560172053591711318066) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 9003056050843736145988) (lf 10134560903)) (node (lf 1515657) (lf 8043600154838469885976) (lf 1515657) (lf 1515657)) (node (lf 12470512453668972421186) (lf 1004384089891045384) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905641238713) (lf 9002812823478508863496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1140973581) (lf 102265520603182) (lf 1140973581) (lf 1140973581)) (node (lf 1098981675319574676) (lf 109961632383004) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980336797) (lf 909832138022010900) (lf 16980336797) (lf 16980336797)) (node (lf 2023663) (lf 8560172032700990390284) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 123158389325900) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656265465914) (lf 963883582035247182) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6912794663) (lf 846777891391242296) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 6936777503711955402790) (lf 3473695) (lf 3473695))) (node (node (lf 10537312397) (lf 102259682131984) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147973) (lf 1008923970718318656) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986896947) (lf 122609103208522) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 8560136028093227171896) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1044936275599753272) (lf 1106053)) (node (lf 1826967) (lf 113254932774928) (lf 1826967) (lf 1826967)) (node (lf 129206509461643) (lf 1117012567778066522) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104664576181) (lf 127550328864831) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268778629) (lf 113260637044752) (lf 10268778629) (lf 10268778629)) (node (lf 1548429) (lf 1008916277895102488) (lf 1548429) (lf 1548429)) (node (lf 2007189) (lf 1044940126038065160) (lf 2007189) (lf 2007189)) (node (lf 16846250171) (lf 9002902895471056437256) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013756563) (lf 13087703116) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 102266661453870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 860290894061338662) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349897) (lf 98966247243792) (lf 101715631349897) (lf 101715631349897)) (node (lf 11806492703664705601592) (lf 1008916279908368438) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1117020816129425608) (lf 882808887433527356) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457327) (lf 9003056034351061729318) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3482023) (lf 9002902924058358759484) (lf 872488965)) (node (lf 15100813469) (lf 1135026961187029008) (lf 15100813469) (lf 15100813469)) (node (lf 59928551661581) (lf 1135026961187029068) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130791) (lf 1099008059235991647) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624270987) (lf 878301993096364056) (lf 13624270987) (lf 13624270987)) (node (lf 1378164162030886930) (lf 9150566928849641881624) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 999917328870719638) (lf 882810539720867852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245757) (lf 6936723446222775697420) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12147925139) (lf 1008906383028650038) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 138546787221550) (lf 12416622745) (lf 12416622745)) (node (lf 1925315) (lf 1062954526560845862) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 7748461254658811691028) (lf 3260681) (lf 3260681))) (node (node (lf 14698127515) (lf 109961631989776) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 1117002671233892410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 107764958036036) (lf 16846250155) (lf 16846250155)) (node (lf 3277117) (lf 1098971775352111146) (lf 3277117) (lf 3277117)))) (node (node (node (lf 882786900221427845) (lf 3391869) (lf 9002902928456405270596) (lf 882786900221427845)) (node (lf 1324114368627269638) (lf 98966247571480) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5302231057) (lf 9298167937122211463254) (lf 5302231057) (lf 5302231057)) (node (lf 66528306077785) (lf 666607517547266056) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 98966986522652) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 819740899189112860) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765570287405265141786) (lf 1098983321835044876) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1007679) (lf 7231970430594467725324) (lf 1007679) (lf 1007679))) (node (node (lf 5838659603) (lf 123156241842240) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109995) (lf 13423247436) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 882810542271004722) (lf 15906709733) (lf 15906709733)) (node (lf 3326229) (lf 8707745989688981749780) (lf 3326229) (lf 3326229))) (node (node (lf 10478020867438799962124) (lf 113261777895440) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 113812943986823) (lf 136352864600128) (lf 113812943986823) (lf 113812943986823)) (node (lf 131407344877774) (lf 1004418178912763974) (lf 131407344877774) (lf 131407344877774)) (node (lf 3227975) (lf 8560181060790966075442) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355835527) (lf 123156241842243) (lf 1044943972181147718) (lf 13355835527)) (node (lf 127555698213000) (lf 900822190256504856) (lf 127555698213000) (lf 127555698213000)) (node (lf 14698602707) (lf 860285394489851912) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315284664) (lf 828737104132898824) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10035172900632860393480) (lf 119857706909742) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424767508531) (lf 1117002669220626460) (lf 65424767508531) (lf 65424767508531)) (node (lf 2072733) (lf 105013293285396) (lf 2072733) (lf 2072733)) (node (lf 1958079) (lf 891789697939456012) (lf 1958079) (lf 1958079))) (node (node (lf 48929945346069) (lf 1008919577168183374) (lf 48929945346069) (lf 48929945346069)) (node (lf 139100906021045) (lf 1008926175378800730) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257831) (lf 1004411580903374904) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 828753596807315494) (lf 3195173) (lf 3195173))) (node (node (lf 270363) (lf 1135009369000722448) (lf 270363) (lf 270363)) (node (lf 127556839325892) (lf 1135030259721961536) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846332147) (lf 1062960575552520266) (lf 16846332147) (lf 16846332147)) (node (lf 3342675) (lf 7453367412465659838520) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 9003056044246666379320) (lf 1597573)) (node (lf 1318945) (lf 136347495530512) (lf 1318945) (lf 1318945)) (node (lf 1053955576127045770) (lf 1135043458961997944) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905641205941) (lf 129755190755416) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1138699) (lf 123156241842192) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 963853888912982040) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 1062924286098661384) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084845) (lf 1062924286098604040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944596496389) (lf 123158390014048) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023607) (lf 102258876825646) (lf 66524816023607) (lf 66524816023607)) (node (lf 942147) (lf 1004410480183771174) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 6936741465019331723284) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 109961363521552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 8265069186607118663734) (lf 1597507) (lf 1597507)) (node (lf 7449960523) (lf 1044938474623066172) (lf 7449960523) (lf 7449960523)) (node (lf 3227955) (lf 828755795830571050) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 8707773033276978577468) (lf 1409392645)) (node (lf 1400995) (lf 6715317487938654404632) (lf 1400995) (lf 1400995)) (node (lf 7449731143) (lf 8043744299713359953998) (lf 7449731143) (lf 7449731143)) (node (lf 16577880247) (lf 6789032397843495747592) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 89620398833688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 85767007617052) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526963769431) (lf 1004411577950584844) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719037) (lf 6936777489418304241676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99516071190661) (lf 109963646361658) (lf 99516071190661) (lf 99516071190661)) (node (lf 1116994424628740248) (lf 100067638345782) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8929278100447367282850) (lf 1098969576328912934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 9002839851673342902292) (lf 3195149) (lf 3195149))) (node (node (lf 14698111115) (lf 1134992876326060048) (lf 14698111115) (lf 14698111115)) (node (lf 13490495621) (lf 1135009369000869946) (lf 13490495621) (lf 13490495621)) (node (lf 7315742797) (lf 1044942872669577284) (lf 7315742797) (lf 7315742797)) (node (lf 3440961) (lf 828760193877082162) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 8707773037675025088580) (lf 2617319431)) (node (lf 15503515783) (lf 1008905282778824728) (lf 15503515783) (lf 15503515783)) (node (lf 794701) (lf 122608700391487) (lf 794701) (lf 794701)) (node (lf 66527500640313) (lf 747672310840082440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301723147) (lf 107212853313564) (lf 5301723147) (lf 5301723147)) (node (lf 134702322573461) (lf 8264979100320919928860) (lf 134702322573461) (lf 134702322573461)) (node (lf 14698569931) (lf 1004396185324437524) (lf 14698569931) (lf 14698569931)) (node (lf 2105591) (lf 846753701665669132) (lf 2105591) (lf 2105591))) (node (node (lf 10268893331) (lf 117661167542358) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150619963546) (lf 123158725558368) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 909832140035276850) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 8560199058696801173524) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 138550545711120) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 123151745384512) (lf 127008023109831) (lf 127008023109831)) (node (lf 1056873) (lf 1044943978019749958) (lf 1056873) (lf 1056873)) (node (lf 3162443) (lf 1098976173398622258) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7305658333200028598407) (lf 10939121680) (lf 8560235117180634153034) (lf 7305658333200028598407)) (node (lf 1342104577880973322) (lf 109961363849240) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14698569875) (lf 882780300131205128) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 7748479262460251439112) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 138549404860462) (lf 3422724115) (lf 3422724115)) (node (lf 65424633258023) (lf 1116978477548535836) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 1044957719029415956) (lf 778331) (lf 778331)) (node (lf 1056893) (lf 909804096448970764) (lf 1056893) (lf 1056893))) (node (node (lf 31337759285257) (lf 1008923975214694486) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 837769590544482358) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 101160975851576) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 7305757421183091310630) (lf 3326245) (lf 3326245))) (node (node (lf 86441664369572614215221262) (lf 117653516058640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556839309448) (lf 119860189937740) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846315699) (lf 115461539430482) (lf 16846315699) (lf 16846315699)) (node (lf 3178841) (lf 8707746009480191049784) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 9002902921859335503928) (lf 155653)) (node (lf 1826977) (lf 13422395408) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385855918146) (lf 981897981886939214) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13724936103172250681444) (lf 1044957723190165586) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9739988966106397196292) (lf 102265520603152) (lf 1044950569250914386) (lf 9739988966106397196292)) (node (lf 15771984011) (lf 1008889885857677336) (lf 15771984011) (lf 15771984011)) (node (lf 2007251) (lf 1004413776705437704) (lf 2007251) (lf 2007251)) (node (lf 8255135803) (lf 7305793433487435923464) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 107214867431482) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 9150512887853136592924) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 1099000914557960212) (lf 1827031) (lf 1827031)) (node (lf 1056865) (lf 1062926485121859596) (lf 1056865) (lf 1056865))) (node (node (lf 48932092846089) (lf 1008926176385433690) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 100060658925622) (lf 516155) (lf 516155)) (node (lf 1621361843598311524) (lf 1044936275599810616) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162411) (lf 8707745999584586399782) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3342697) (lf 882808886963765308) (lf 1204363)) (node (lf 2214797329) (lf 1117005965339246608) (lf 2214797329) (lf 2214797329)) (node (lf 5167996941) (lf 1135020364117164108) (lf 5167996941) (lf 5167996941)) (node (lf 9298276040563618513076) (lf 134155384815704) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2885902347) (lf 138551552344080) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 7896134288639582126104) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 666609717040283660) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672658419772) (lf 6789068428839538032652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1243008891726479364) (lf 107214598045750) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1405189058262908952) (lf 138546787123246) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876163) (lf 945860936248999974) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 7231925398996240449556) (lf 3350935) (lf 3350935))) (node (node (lf 6107144219) (lf 1008889885857349648) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 102259682181178) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 909834883244310596) (lf 16040960235) (lf 16040960235)) (node (lf 3211577) (lf 7748515309948968140842) (lf 3211577) (lf 3211577)))) (node (node (node (lf 565253) (lf 3424633) (lf 1098981670956761148) (lf 565253)) (node (lf 19596607492) (lf 7895909108658213191704) (lf 19596607492) (lf 19596607492)) (node (lf 1071978770998051014) (lf 9298140911126400680014) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2039929) (lf 8707493781512778776584) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 981891931351760920) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213598867) (lf 98966516006940) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549291054346977304) (lf 76972190007308) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980484285) (lf 6936804511016068513804) (lf 16980484285) (lf 16980484285))) (node (node (lf 12147925125) (lf 963877535123947578) (lf 12147925125) (lf 12147925125)) (node (lf 33539064422427) (lf 109963646500922) (lf 33539064422427) (lf 33539064422427)) (node (lf 860261) (lf 909832139498405930) (lf 860261) (lf 860261)) (node (lf 3490065) (lf 846758099712180244) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025429) (lf 123151745138704) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630687883271) (lf 9150566947541339553850) (lf 56630687883271) (lf 56630687883271)) (node (lf 16980484325) (lf 1062972120760156228) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 7305793456577180106802) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 1062957271447437380) (lf 4765048839)) (node (lf 12416508041) (lf 819738700165857304) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 860264503768612872) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 6936777487219280986120) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892706439) (lf 12080930862) (lf 13892706439) (lf 13892706439)) (node (lf 846777897163571348) (lf 963856087936139292) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101288605) (lf 882786897200971796) (lf 15101288605) (lf 15101288605)) (node (lf 2056431) (lf 7453367388276404027404) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 117660831105100) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 123157382692940) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1062972119552196658) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 8707908119275567382548) (lf 3359007) (lf 3359007))) (node (node (lf 10805813389) (lf 1135007169977434128) (lf 10805813389) (lf 10805813389)) (node (lf 8486430125394151096454) (lf 1117005965339246656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679251) (lf 1098987168514957382) (lf 7852679251) (lf 7852679251)) (node (lf 3260753) (lf 7453331383668640809016) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 9002920936257845018680) (lf 155659)) (node (lf 1826971) (lf 123158724870160) (lf 1826971) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 1008923977697722454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712114419) (lf 1098993770618060882) (lf 16712114419) (lf 16712114419))) (node (node (lf 1188963496839159812) (lf 13423370256) (lf 1099005860212703320) (lf 1188963496839159812)) (node (lf 1941675) (lf 927851484602286104) (lf 1941675) (lf 1941675)) (node (lf 16443400341) (lf 105012487979016) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 8707745983091911983112) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 13423370420) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 9298167905236374257692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668512) (lf 1004400584578973734) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050849) (lf 9003074034455920082956) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094462601) (lf 1135030264486920288) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564855) (lf 1116992771199598646) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 1098979471933562936) (lf 16712016101) (lf 16712016101)) (node (lf 3359023) (lf 1044926379995103270) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3285391) (lf 7453376421863937851452) (lf 1597587)) (node (lf 6509830161) (lf 1117010363385823248) (lf 6509830161) (lf 6509830161)) (node (lf 7315497029) (lf 1135024762163740748) (lf 7315497029) (lf 7315497029)) (node (lf 7986798647) (lf 1099005865245966440) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476770955) (lf 107212584632344) (lf 11476770955) (lf 11476770955)) (node (lf 1378133375436873746) (lf 8265105198911463276568) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 118211661586583) (lf 860280996711710732) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498824900668) (lf 8559955859918876213260) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10268876947) (lf 107214598144054) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 119852807847982) (lf 12416639129) (lf 12416639129)) (node (lf 1892547) (lf 1044940128051331110) (lf 1892547) (lf 1892547)) (node (lf 3408135) (lf 7231952420594004721684) (lf 3408135) (lf 3408135))) (node (node (lf 10537361555) (lf 98966515712016) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1135009369000771642) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 945863680263340100) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 945849386142416938) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7748524331441874059332) (lf 10000375941)) (node (lf 56628540203047) (lf 83567984361496) (lf 56628540203047) (lf 56628540203047)) (node (lf 8781650092016033906830) (lf 8265123247394833252438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440295513) (lf 6936642379230459625480) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537246859) (lf 1116999920173121560) (lf 10537246859) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 1135006072613863452) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033349713947) (lf 1044957718492545036) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007735) (lf 8560117989505461846028) (lf 1007735) (lf 1007735))) (node (node (lf 3691192343) (lf 1116999922454822970) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 123157382692928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564549) (lf 1062972119015325738) (lf 7852564549) (lf 7852564549)) (node (lf 3227925) (lf 7748515297854340235284) (lf 3227925) (lf 3227925))) (node (node (lf 33537050976269) (lf 12080119824) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504384708614) (lf 113263120072768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 909835989198389318) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 8707746006181656166450) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 10939293712) (lf 9003074065242245660740) (lf 11208302727)) (node (lf 1908921) (lf 8264961083723387158552) (lf 1908921) (lf 1908921)) (node (lf 12470404365078690807826) (lf 860278797419986952) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303956185273) (lf 6936804508817045258248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140973577) (lf 10939269166) (lf 1140973577) (lf 1140973577)) (node (lf 1098981675520925844) (lf 927851484870721564) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 2072801) (lf 1004413777510744084) (lf 2072801) (lf 2072801)) (node (lf 2023647) (lf 8707745985290935238668) (lf 2023647) (lf 2023647))) (node (node (lf 7896026202252887867526) (lf 136352529055820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1423205656064114716) (lf 1008919578309034062) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16040927463) (lf 882810542673657912) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 9002812839971183280166) (lf 3490079) (lf 3490079))) (node (node (lf 12684861589) (lf 963872580610506768) (lf 12684861589) (lf 12684861589)) (node (lf 110514274869385) (lf 1117010363385823296) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255332403) (lf 1044946177043005514) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 8707709980683172020280) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1062950674377670712) (lf 1138821)) (node (lf 1564815) (lf 117653516156944) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 1135026966287581274) (lf 129207314768011) (lf 129207314768011)) (node (lf 16443662517) (lf 127556167467096) (lf 16443662517) (lf 16443662517))) (node (node (lf 13490004101) (lf 113262784528400) (lf 13490004101) (lf 13490004101)) (node (lf 1941693) (lf 1117002668952191000) (lf 1941693) (lf 1941693)) (node (lf 16443285653) (lf 1044909887320743944) (lf 16443285653) (lf 16443285653)) (node (lf 16846119099) (lf 8707773004689676255240) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 117659825102934) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 13423247406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 846767995786592294) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8707610881700160389140) (lf 3187075) (lf 3187075))) (node (node (lf 6789122479188201341064) (lf 819738698689216528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788228421268288241696) (lf 1117002670965456950) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 1004410481660166204) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 9003074048749571244070) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 7748542341442337062972) (lf 1409359877)) (node (lf 15100813465) (lf 1117015860944044048) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 1117015860944044108) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 1099008066416705644) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476885643) (lf 89620398735384) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 9150593950447406153752) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951382) (lf 882782499154460684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599021) (lf 7231871351402665394188) (lf 16980599021) (lf 16980599021))) (node (node (lf 86321931657349) (lf 1008913531129298998) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622837) (lf 837769598329110582) (lf 16711622837) (lf 16711622837)) (node (lf 1925283) (lf 1062940778773078054) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 828743701202665492) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 85767007469584) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 963872580610654266) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 107758515585092) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 6936804531906789441586) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3416479) (lf 7748542345840383574084) (lf 1105927)) (node (lf 1324114369164140550) (lf 109963243618328) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 794703) (lf 9150593986731289870426) (lf 794703) (lf 794703)) (node (lf 66528306077753) (lf 8559955857719852957704) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3154255887) (lf 107214464581660) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 9150404801462079504412) (lf 134702591025331) (lf 134702591025331)) (node (lf 12765696389844703002650) (lf 1098955282677751820) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 974959) (lf 7305757406889440149516) (lf 974959) (lf 974959))) (node (node (lf 3691175943) (lf 136352529055808) (lf 3691175943) (lf 3691175943)) (node (lf 7010609527555859234970) (lf 113263120908366) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 1004410480989077554) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 9002893894868871446548) (lf 3375385) (lf 3375385))) (node (node (lf 10478020865789331144716) (lf 119858847760400) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023060679) (lf 113254932774976) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 108864469663814) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 9002920932959310135346) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 89620398407696) (lf 1062958370959065158) (lf 11208417415)) (node (lf 1400875) (lf 837753098675372056) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 860288693024784392) (lf 16309215443) (lf 16309215443)) (node (lf 1121531563521933496) (lf 8707691939896383438856) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1204243) (lf 123156241842222) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 927827290380402716) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499271324) (lf 122605479329812) (lf 138553499271324) (lf 138553499271324)) (node (lf 9445859000902036996286) (lf 8560181039900245147660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31337759301641) (lf 1008919579315667022) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107357) (lf 1117012566435889242) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 1004413779926663224) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 8560118003799113007142) (lf 3227941) (lf 3227941))) (node (node (lf 778273) (lf 13422297104) (lf 778273) (lf 778273)) (node (lf 110514207752328) (lf 1135043453861691456) (lf 110514207752328) (lf 110514207752328)) (node (lf 16443662547) (lf 1062960569982378058) (lf 16443662547) (lf 16443662547)) (node (lf 3359063) (lf 7748515317645549535288) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 9003074058645175894072) (lf 1138823)) (node (lf 2214830105) (lf 138546787221520) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173196812426) (lf 963883575726948428) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712114357) (lf 129749620613208) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812045835) (lf 123158389325840) (lf 1812045835) (lf 1812045835)) (node (lf 61026049810471) (lf 981868287690899480) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254355) (lf 1098983321566609416) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084797) (lf 1098953083654438920) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182728842672787832836) (lf 138550546030716) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 102259682132014) (lf 66524279136281) (lf 66524279136281)) (node (lf 13060808272824844976194) (lf 891817740720455718) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3252619) (lf 765693306419363860) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635278472) (lf 83567984181264) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 565315) (lf 9150512902146787754038) (lf 565315) (lf 565315)) (node (lf 7449960491) (lf 1044957721713770556) (lf 7449960491) (lf 7449960491)) (node (lf 3277107) (lf 8560118005998136262698) (lf 3277107) (lf 3277107)))) (node (node (node (lf 106501) (lf 3309941) (lf 9002920938456868274236) (lf 106501)) (node (lf 1466531) (lf 6862891440528599253016) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 8265105228598277226574) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 6936606350433440595976) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 107212584878104) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 927827290380156956) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348761) (lf 909832137485139980) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249050861) (lf 7231925394598193938444) (lf 17249050861) (lf 17249050861))) (node (node (lf 10268876933) (lf 102265520750650) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 1008906384169500726) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1099000915765919782) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 7231970434992514236436) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 4295344144) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 8265069188806141919290) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 1044957722250641476) (lf 8389501029) (lf 8389501029)) (node (lf 3506497) (lf 9002839868166017318962) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 945863679793578052) (lf 4764803079)) (node (lf 1035927981061849222) (lf 1116991673835913240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510190609) (lf 107764958093380) (lf 6510190609) (lf 6510190609)) (node (lf 113643749955258445950943320) (lf 9002758780282980319240) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154239495) (lf 963877533110681628) (lf 3154239495) (lf 3154239495)) (node (lf 103916265447573) (lf 9150422815860589019164) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846119115) (lf 1004400583371014164) (lf 16846119115) (lf 16846119115)) (node (lf 2105583) (lf 8560136003903971360780) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 123158725419104) (lf 10268893319) (lf 10268893319)) (node (lf 9224227823600260169882) (lf 138551888347260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 1004418177570586674) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 9002920916466635718676) (lf 3375389) (lf 3375389))) (node (node (lf 10537361549) (lf 100059853537296) (lf 10537361549) (lf 10537361549)) (node (lf 118211393151111) (lf 136347495530560) (lf 118211393151111) (lf 118211393151111)) (node (lf 1657395038999380072) (lf 1044943972181205062) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3195211) (lf 8707908135768241799218) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122313) (lf 12080930832) (lf 8707809069770579001418) (lf 1122313)) (node (lf 1342130966160039946) (lf 83567984508952) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16309182611) (lf 1004410478170505224) (lf 16309182611) (lf 16309182611)) (node (lf 8389615707) (lf 846751502642413576) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570207763) (lf 100067639058486) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 1134992876326453276) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 1062954525352886292) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 8707773006888699510796) (lf 8658067553) (lf 8658067553))) (node (node (lf 48929945329673) (lf 1008923977362178134) (lf 48929945329673) (lf 48929945329673)) (node (lf 16980091037) (lf 837769591349788726) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 105015709204536) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 846767995316830246) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 119852807749648) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 123158724870220) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 115455096979538) (lf 16309182643) (lf 16309182643)) (node (lf 3211609) (lf 9002893914660080746552) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 909828285704781880) (lf 90119)) (node (lf 1269911) (lf 113263120072720) (lf 1269911) (lf 1269911)) (node (lf 99739700883462732043010058) (lf 1008919579651211342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1675405039932162148) (lf 1062964968028889170) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1188959098322862084) (lf 10939269136) (lf 9003056058540317540434) (lf 1188959098322862084)) (node (lf 1053944578863022218) (lf 1116976278525181976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728661) (lf 945860934235734024) (lf 1728661) (lf 1728661)) (node (lf 16980599027) (lf 7453367386077380771848) (lf 16980599027) (lf 16980599027))) (node (node (lf 82814444134824463330082835) (lf 12080930880) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 100617327796375) (lf 8043744272225569259548) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 860280998456541222) (lf 1827023) (lf 1827023)) (node (lf 1056833) (lf 1098955282677694476) (lf 1056833) (lf 1056833))) (node (node (lf 84628054252200188107210772) (lf 1117015863829921888) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516151) (lf 927841584031465526) (lf 516151) (lf 516151)) (node (lf 136904835915977) (lf 1062954527768805432) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244331) (lf 9002893904764476096550) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3178861) (lf 8560172059089269456956) (lf 1335435)) (node (lf 4362346521) (lf 1135020364117164048) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710789) (lf 981902372551442508) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023543) (lf 1062977068226936936) (lf 2023543) (lf 2023543))) (node (node (lf 5033517067) (lf 734172511369134104) (lf 5033517067) (lf 5033517067)) (node (lf 32439284424723) (lf 8043708241229526974488) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151126) (lf 1004384090159480844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619388) (lf 6936642381429482881036) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1243008891927830532) (lf 109963377926198) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1405189058732695576) (lf 13422395438) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1876131) (lf 1004418176765280294) (lf 1876131) (lf 1876131)) (node (lf 3416479) (lf 7305712375291212873748) (lf 3416479) (lf 3416479))) (node (node (lf 3959644179) (lf 1116976278524854288) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 927843783054721082) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 1004413780731969604) (lf 16846266603) (lf 16846266603)) (node (lf 3277113) (lf 882798991359115306) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 8707908141265799938108) (lf 9463472261)) (node (lf 19596607492) (lf 8264843990133075312664) (lf 19596607492) (lf 19596607492)) (node (lf 999912930287337614) (lf 9150593980134220103758) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440393833) (lf 6124985639985762959368) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81000833945388945089052676) (lf 1008895936929988632) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 109963243651100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549304248486510616) (lf 122604942458892) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 9445872513900345131196) (lf 7231952416195958210572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6641530511650192507012) (lf 1008908582051905594) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 1135009372759359546) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852630117) (lf 105014769680426) (lf 7852630117) (lf 7852630117)) (node (lf 3391763) (lf 8560136008302017871892) (lf 3391763) (lf 3391763))) (node (node (lf 33537051025421) (lf 138546786975760) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736550504854511682) (lf 9298167921729048674362) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554371817700) (lf 1098986074036666436) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227973) (lf 7748515314347014651954) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79187223900077411688054791) (lf 3473791) (lf 1098986069003272260) (lf 79187223900077411688054791)) (node (lf 15637880999) (lf 7600878297068635340824) (lf 15637880999) (lf 15637880999)) (node (lf 63228026216531) (lf 630578720997998600) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905775554745) (lf 7231925392399170682888) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 113259295359110) (lf 13087703086) (lf 113259295359110) (lf 113259295359110)) (node (lf 1098981675520925874) (lf 1008892084880932892) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 2072795) (lf 1004410478975811604) (lf 2072795) (lf 2072795)) (node (lf 2056415) (lf 7748515293456293724172) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 119859854393420) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 136351522422860) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 1099000916571226162) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 9003056024455457079316) (lf 3408159) (lf 3408159))) (node (node (lf 12684894365) (lf 102258876825616) (lf 12684894365) (lf 12684894365)) (node (lf 8486466154191170060422) (lf 1135020364117164096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852679219) (lf 1099000917913403462) (lf 7852679219) (lf 7852679219)) (node (lf 3293521) (lf 7748479288848530505784) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 945857082723811384) (lf 548883)) (node (lf 1237135) (lf 136352864600080) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 1117010368754810966) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905641320629) (lf 1098993765584724050) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268778631) (lf 10939367440) (lf 1099008059235991640) (lf 10268778631)) (node (lf 15906349227) (lf 963880281621315608) (lf 15906349227) (lf 15906349227)) (node (lf 2007237) (lf 74773166751752) (lf 2007237) (lf 2007237)) (node (lf 16846315707) (lf 9002893888271801679880) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 12080930892) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 860288695038050342) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 6789149498030877360148) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 1135043458626453624) (lf 88520954912905) (lf 88520954912905)) (node (lf 70922862567481) (lf 1135007169977516086) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638241481) (lf 1099000916973879352) (lf 15638241481) (lf 15638241481)) (node (lf 3408175) (lf 1062940778773020710) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7748524327043827548220) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 1135024762163740688) (lf 6510092321) (lf 6510092321)) (node (lf 5167947789) (lf 1008926169741606988) (lf 5167947789) (lf 5167947789)) (node (lf 7986667575) (lf 1099005860212703327) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 107214464548888) (lf 13624254603) (lf 13624254603)) (node (lf 1378164162030911539) (lf 9150548914451132366872) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 135804116066455) (lf 860285394758287372) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067245805) (lf 8707529812508821061644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339626131) (lf 927841589735833654) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622839) (lf 123151745384494) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 1044926379995160614) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 7305739396888977145876) (lf 3211529) (lf 3211529))) (node (node (lf 10537361547) (lf 837755296490422288) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259950268482) (lf 109963645648954) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040943787) (lf 1004418178778546244) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 1044928579018358826) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 891820484265033796) (lf 13221601413)) (node (lf 56628003266567) (lf 819754098428919832) (lf 56628003266567) (lf 56628003266567)) (node (lf 6510207053) (lf 9150566962934502342742) (lf 6510207053) (lf 6510207053)) (node (lf 70926621122665) (lf 7231790284410349322248) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537246853) (lf 1135014318682636312) (lf 10537246853) (lf 10537246853)) (node (lf 8929061901273685835922) (lf 6863008536317934354460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 1062954524816015372) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007727) (lf 8707691942095406694412) (lf 1007727) (lf 1007727))) (node (node (lf 5838675991) (lf 10939367488) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 136351522422848) (lf 103916399648939) (lf 103916399648939)) (node (lf 958565) (lf 1004403883919212594) (lf 958565) (lf 958565)) (node (lf 3277077) (lf 882786896731209748) (lf 3277077) (lf 3277077))) (node (node (lf 85835946946058649289785356) (lf 13423247376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 119860189937728) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 1004413780866187334) (lf 16040943823) (lf 16040943823)) (node (lf 3162439) (lf 9002893911361545863218) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 10939293742) (lf 8707773038774536716358) (lf 13355786375)) (node (lf 1908873) (lf 9297978751853001097240) (lf 1908873) (lf 1908873)) (node (lf 12470512451469747699730) (lf 1004393985495842824) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315284712) (lf 7231952413996934955016) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143082815497) (lf 10939367470) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 981894680399265820) (lf 1499191) (lf 1499191)) (node (lf 1843357) (lf 945837291984273428) (lf 1843357) (lf 1843357)) (node (lf 2023615) (lf 9002893890470824935436) (lf 2023615) (lf 2023615))) (node (node (lf 1253401) (lf 138549404860492) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 1008923976355545174) (lf 12685107381) (lf 12685107381)) (node (lf 16577798375) (lf 1004410481391730744) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 6936804525309719674918) (lf 3522847) (lf 3522847))) (node (node (lf 12684861581) (lf 981886979388424208) (lf 12684861581) (lf 12684861581)) (node (lf 128106595147913) (lf 1008926169741606976) (lf 128106595147913) (lf 128106595147913)) (node (lf 7718199347) (lf 1044946171204460618) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 9002857885863061717048) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1098979471933505592) (lf 1204357)) (node (lf 1826959) (lf 119852807847952) (lf 1826959) (lf 1826959)) (node (lf 1053962173398212802) (lf 1117015866312949856) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980582645) (lf 127550328922200) (lf 16980582645) (lf 16980582645))) (node (node (lf 13490135177) (lf 117658683621392) (lf 13490135177) (lf 13490135177)) (node (lf 1941645) (lf 1135017067461705752) (lf 1941645) (lf 1941645)) (node (lf 134154513055892) (lf 1044957718224109576) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298289549712696230074) (lf 8560235080896750436360) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 117660831875158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 138550545711150) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 882810541465698342) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9002758786880050085908) (lf 3195139) (lf 3195139))) (node (node (lf 720660063086346376) (lf 837753097467133968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705601568) (lf 963870381587398710) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 891816085010505788) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 6936804527508742930474) (lf 3522863) (lf 3522863)))) (node (node (node (lf 73733) (lf 3178869) (lf 909830484728037436) (lf 73733)) (node (lf 123156108116120) (lf 1135030259721961488) (lf 123156108116120) (lf 123156108116120)) (node (lf 5302214727) (lf 1135030259721961548) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 5460866824533992112136) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624369291) (lf 107212584779800) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 9298275989428408090648) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553853078) (lf 1004410478438940684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719085) (lf 7305658327697637818380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339658901) (lf 1116992774085738550) (lf 99516339658901) (lf 99516339658901)) (node (lf 136901614280857) (lf 100067638247478) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990851) (lf 1062972118746890278) (lf 1990851) (lf 1990851)) (node (lf 3326217) (lf 8560117993903508357140) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 963856087935844368) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 1008908577555447866) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9224444023324234301610) (lf 122608700555332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 7231952437086679138354) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 909834882774548548) (lf 1006706695)) (node (lf 12282290311) (lf 98966247669784) (lf 12282290311) (lf 12282290311)) (node (lf 6510206993) (lf 122606687084582) (lf 6510206993) (lf 6510206993)) (node (lf 66528305946681) (lf 8707529810309797806088) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5301739535) (lf 89620667170844) (lf 5301739535) (lf 5301739535)) (node (lf 103915996995733) (lf 9297978754052024352796) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696389844702937114) (lf 860278798225293332) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 115457138689183988937637950) (lf 7453331359479384997900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838659591) (lf 13422395459) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150620029098) (lf 117661167419478) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241477) (lf 891817741525762098) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 891794095985967124) (lf 3408153) (lf 3408153))) (node (node (lf 10478020867438799912972) (lf 123157382692880) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 118210990497927) (lf 117653516156992) (lf 118210990497927) (lf 118210990497927)) (node (lf 8657936489) (lf 108858027212870) (lf 8657936489) (lf 8657936489)) (node (lf 3293511) (lf 8560235103986494619698) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355901063) (lf 107212584452112) (lf 8707908146763358076998) (lf 13355901063)) (node (lf 32438747488267) (lf 9150422813661565763608) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430134419) (lf 1004403881100640264) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315186360) (lf 9002839845076273135624) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1543675923) (lf 123158389325870) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 963856087936237596) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826911) (lf 1044940126843371540) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 8707754992490189996044) (lf 2105473) (lf 2105473))) (node (node (lf 18143619751945) (lf 1117005970372755534) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980091067) (lf 1117015864970772576) (lf 16980091067) (lf 16980091067)) (node (lf 16040911015) (lf 945860937456959544) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 8707691956389057855526) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 5100797968) (lf 221199) (lf 221199)) (node (lf 1044945627757707400) (lf 113263120072780) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 1098989367538212938) (lf 16443662515) (lf 16443662515)) (node (lf 3424599) (lf 882806687940509752) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 7305793462074738245692) (lf 1204359)) (node (lf 2214830097) (lf 963883575726948368) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 981897974504865868) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549861) (lf 129757338239064) (lf 16980549861) (lf 16980549861))) (node (node (lf 2885787659) (lf 136350381572112) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 1008889885857775640) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106587159) (lf 1098953083654496264) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926889558125) (lf 8707908112678497615880) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182728842672787832836) (lf 138550545711171) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023577) (lf 5100797998) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 1004411579695415334) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 8560054943508725055508) (lf 3285391) (lf 3285391))) (node (node (lf 828750302635262088) (lf 927825091356721168) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 581699) (lf 9150593966940080570422) (lf 581699) (lf 581699)) (node (lf 8255266891) (lf 891820491177246788) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 7231970447087142141994) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3342709) (lf 8560235109484052758588) (lf 4630618117)) (node (lf 2392068) (lf 702645109048705048) (lf 2392068) (lf 2392068)) (node (lf 43435743043599) (lf 9150548944137946316878) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781943) (lf 7231754255613330292744) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559947) (lf 927848735823216664) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602810945683) (lf 963856087935991836) (lf 133602810945683) (lf 133602810945683)) (node (lf 66526426882073) (lf 945860934504169484) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549869) (lf 7305712370893166362636) (lf 16980549869) (lf 16980549869))) (node (node (lf 12147957909) (lf 107214866579514) (lf 12147957909) (lf 12147957909)) (node (lf 33539064487979) (lf 1116992775226589238) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 882810541734133802) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 7305757411287486660628) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 13422149648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 9150512904345811009594) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 1062957271447273535) (lf 8389501005) (lf 8389501005)) (node (lf 3522881) (lf 7231970451485188653106) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 8707809066472044118084) (lf 2617368583)) (node (lf 1515687) (lf 1135006072345427992) (lf 1515687) (lf 1515687)) (node (lf 630801) (lf 122609640030271) (lf 630801) (lf 630801)) (node (lf 113643749955258445950943288) (lf 6789167505832317108232) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301723143) (lf 1008895937198424092) (lf 5301723143) (lf 5301723143)) (node (lf 134702859493557) (lf 109961632284700) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698504347) (lf 860288693830090772) (lf 14698504347) (lf 14698504347)) (node (lf 2105567) (lf 8707709956493916209164) (lf 2105567) (lf 2105567))) (node (node (lf 12282175639) (lf 123158725681248) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 113261777895500) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611204) (lf 105015306551346) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3391773) (lf 1044916484390453268) (lf 3391773) (lf 3391773))) (node (node (lf 12684861595) (lf 109963377033232) (lf 12684861595) (lf 12684861595)) (node (lf 127007486173319) (lf 138546787221568) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990771) (lf 1044957722384859206) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 9003056040948131495986) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13745036271623) (lf 13087703056) (lf 1044946171204403274) (lf 13745036271623)) (node (lf 1342130966965346314) (lf 927825091357048856) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 133605361377491) (lf 891817738707189768) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 8560136001704948105224) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422740499) (lf 100067638272054) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 7896134290838605381660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1062930883168428052) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 8560235083095773691916) (lf 8658067521) (lf 8658067521))) (node (node (lf 48932092846101) (lf 1117010366271782998) (lf 48932092846101) (lf 48932092846101)) (node (lf 1135011022429913244) (lf 9150422830154240180278) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9076870068535266164902) (lf 101161445818424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 8560136018197622521894) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 123151745286160) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 136352864600140) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 122609640079442) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277145) (lf 891813887195267128) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p27595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x404c2ab90e28017002c739803701da401c872853d0a4e148c33a855b202a165c12187710eea1ddc38a871d0e3e1e14414874f029617042158ecb05160a4c7cd8fe9014e09fc19f833d1f7619e40e081eb1e6a0bb486b82cd022a403a33cc00b1ce600dc07690070cea156c80a853d04861dd438e88290b2e052c2e0842b1d96013c39580d08297002c73980370a7a19d42ad901504861ddc38f874f0ee21c543f5871301da401c87290170d463fa40a582931d95052e0508597074235ec6bf86a3090612448078f350bca03f486787db029606942384675801639cc7fb803701da401c1d0853d21f6002c739803721b512b633c86db0ce903b625685250a4203b41d1900f09b61072076c0ed1fee156c87b47198f9e1dd20a9c7f510c21d52076d0e5202e12b40058e7321be1f1438c872f0f861c543f583ad0b0235ec6bf877d0996136c868900f1e6a1794238846b0012054c08183fb01da10bc765804d03d60342076c4e909ce138c5758c0117fa088c37e850b101a203c0768729010a1d640c3477d895a1494290841c895b002c739853d015e3b2c01984ad1fee0e741da800b1ce602bc76580330a7a43a2256c00b1ce602bc7658033013614f42ad901504861dd438e873d036700cc21880f10191002e87290170a4e1494291851f1afa06cc00e80250136002c28b85190bca179c8078fbb12223fdc8759007017202bc7cd8ecb007a436c3b887150efa1e1413f8261067a3dcc16782ef04aa01947ff83ed07ce12b42558312a1d706cc488872b1fed24460d990eb200e02bc765842f122243de2ec9014a1d7002c28d853d21ee109c80a90eb048e43ee3bc87230f960ed287bd0e5202e002c2f2900f0a7a0ebc3e587230ef2121c79a804321a9002e005901521d614f412387790e461f2c87b50f9852e3b2a87bc00b202a156c7fb839d21d6437a488c53d0ab63fdc1d787cb0e461de48758242875f0e741d747ef8d461702005c5b9036643942c0855f0e56401c00582611ee5002e0d980af1d9600f405c8f9b0b3216042dc90e50abe026c012853d0a4e148c2b382430ee21c543be8785102a09fc28e833d00160e8c12a900f05de0b3c245843105d224420d9d0e5202e14f429385250a4206cc8708ff70ab6012c80a802f21ee3cd402090f904c23dcc2b390db0ee21ddc38a871f102a1fbc1d085970a391fbe3f79006a1f317942f3900f022a3eea3f7c7ef083943de87084911fed43d601e8246a1c343d43bc87230f96438287ac04521b50ede1ce83b6a14f08c40cc41b3836600f476590eb202a429c1498fe8a1d7156c0228ff6a14f43ac7cd81b300de3ffc2b2806d1ee6015400f85990006439480b853d0a4e148c12087710e2a1df43c2879904aa09fc85382ef067a0b3c7dd50eb836614f40228ff70ab640548758240836706cc86d50f3876643c62e090ef8f8e1f3e42088288367007c02a806f1ffe43bc7fb855b202a1dc438a88150f0a1df40368f730aca0e7c00990e5202e14f429385250a4614846be825505de1f3c7cd85990a3a179c7dd82cf05960cf413f809f014e3b2c80380d1083a06cc1bc869506b543be3bc87230f960e7c86f47cf80de3ffc2b287710e2a01543bc87230f961f3c1cf853d21d640542ad82911fee3b2c1e583b3086a10a485c9006a1d71484293806f1ffe15940368f730ee21c543be8055050e095417787770e3e20ec87290170b0214f42dc855f21d643b41448fe8a1db1a8c30450eb803e405c29385230bca179c8078fbb069e0b2c24582eca1cb15747fb80450a7a439412150e98f961c8c873c779048543963bc87230f961574871cff721c301141ce90df8a7a0ed23f7c7ef21a1437638f883b0c11436e29e8246a1b319040b583108eaf09bc739472b8e56124479a472b8ab640542cb83a10aba405c29e809b1af635fc020872b1d9602b47cd90d50ee21ddc38a871f0e261e143a7883b04fe120c867900f0346179407e86090d46052a395c55b202a165c04d87da8e4f063c0c58218829704940918011043a052c0e9875d0ebe1cac39387650eae07ec02b8188a1af03f409250d58a9e091a869c64102d612d2406c22303f6142c3b288611019434626584db201e0e8c2f280fd08e1433e241900f01fa4336123812521971ddc864c82d0e9d431e0fd880710aa1d9a3edc54b007a0e8421582470ee21dd438a871d0fb61cf420490c588b20322861c6650cd21bd2860c04f077942fe0a786290312198c85ec75b1026212285dc387029a18ac18086630f3e2184421450d8a02143285cc3a90b6a02e420d50b78d260d5a084c10b0212086284fc31b0b0901d60ec81e1019a0864084823901a200bc0ec81e100e91e0e11e82db213d112628384488e4b1c943c150b58f021f5e40587d6a16721343ed50b18e2a1f3a853c005214d42be42687848fbb1f443ee50ad8e3e1fba855c565079542a62c2881f8e32207a853c33f0bce0aca3cec71f0f391f4638c87d08eff213c3bf479b909a1df23c3c79b10821e1a852c5670b09428e0b28169005d42860b38163005d05760ae815b005d0e5e1c18396a13f04342fb82caa13b2a8461a84bd185506ce0d781b30839426e84d900b08663fca84dc42b08523fea84cc4332041425e37086d905020d6a84acbfd08c2281203ac07504310ec61ce83b0a12700dc020803d1c6d) (q (ReplayFast.packedGroup 6 0xc4a8adc7710481456634a84e0a2af057c1885155809a03428a2c5bf0df6069433e83ff0d52451426b51538d521d8e3b1885ca2a308041078196a29f057c189514d829e06228a5c6ff072d45262be83e6a28f19f426b51458f6a216a8a1c54b228344fc38cc7190b81445e1e7844b0dd612da879c221217f1c1c1cb50bb8e120e5a41ac7bf106942ae3ad87bc9aff42b43e44b3f8cfa1352435c125001a032a434c20f0339219e017812d03312196034806b0431218e0fd881690c30f3c25b477d8cfa1df242fc1150bfa0b3242ac6a70a8e1aa2038c04d00e1214e1ce90f28e2b00dc38a484f897e42fa426c0351afd211e18e90ba9083153c87643b388660eca419c039167d20a61c4911680eb0e0c03a4813873a20a23bec4fb0ef9202e1cf90aa9013010486a45878c66161a1ccc38307310a861c482a0881b0e8420643c7873e0f1a1e6c39f07990c061c3830085470e24151440987421022181c38706050a7e1c4829e872b0e0c1ca439387060e4a1c8c38307211f0602183b088df0e8c23743c9873e0f221e5c39f079511ae1d1846a88db0e8c23644d389f6134a26bc4fb09ad134627d84d08e8f1f043a347bf8f821efa3cbc7c10f2d07ee40981fa8ec3204c3b047b5902620223a2c8130e891d6e409875a8ef71ed43bd47438f6a1d0a39bc7b50e6d004640580109003202c40047e790161f9a3a0c80b0e811fc640587f0906320cc418479390661e4a3fbc8470fed041e42a810690772154429480790aa201a3d5c8550f551dbe430876e8e432184390480590c220123fac8610fe91ea643087a88f3f21843cf482d905a20ea3ffc82d0ffd1ece41687b28f4f20b43d347df90821f7a39ec8410e791ff642787fc8fc7213c3f147a5909e1e923b5c84d0ed51c4e42687128fd721343f546d790ce1b5a40dc86b0dad206643186d6902f21a436b481590ca1b5a3b7c85f0dad147640c851c8edb205c28e476b902a14723b4c81b0a3907ee3b681fa8ecb1dac0fd47478ede07ea396c76903f51c863b281fa820f1d1c08340678e5a019a008c72100211c6e38d80108e2f1c5c00847138e2600421a5c38506950d361c2834c89b313ec26c44d589f61352253c4fd094d12a627e84a8880f0e84203440b8742102a202c3a1080911c61d184708a1713e42855129845e44a2892c38b2249442628291088f1708ec3c5511b8716446a880c5a3220120461d488109af717f46bd475587521d5289fc54b21e91cae1c2872a8f0b0ea43c2471d873e1c72394c3a50e5143061d290c0a16f0e2c85b444d8a0e11321dec3a50779107e1d4841e88330ea420c44178752105a223c507088d111628384448897141c225430f871a0c3a189c38d06250c561c6831486bb0e2c1ae435787160d5a1aac38b06a9097611c825c858f08f416342cb847a0b2a240c3ab09010f9e1d383e68973141425c44b78a0a12da25ac50509690c361c6830c86230e3418842cf847a0b3a164c23d05910b3611e82cc850f08ec14343e9874e0fa21f2c3a707c90f861d383e087c70e9c1f1441b8752106a20ec3a9083912c628284b08967141425944e18a061382895c3a72255434e28290d28e4708f439150d9871a436289ec5550c491d6642387588ecf1d9c0fd513b81fa448289cc52b0c491fe640987f88f43211c3d05137836207c289ac0432267181c898c3b50f9620f2897c0fb224144b63a8883ca25701e42be83e88d0f08f43458687059d0ed61ce83b4a25313e4384850a901f116c40750978372425a893c22106c2068c0e847638f821d8a88ec22f223944963458356a2470e340af830c908b211c4225121873a010c09190eb0769447e1d583a5092d447627c87090a161d3c1cb478b875216d429d435987160d622bdc599013e147413e881b0f6a1e2a2bbc57b0aee1bd288dc68b06b144665ee8afb06c22ee2411c56500ba161404488230e6b202c39a511781aa0a8a392c5690bd60bec28e82550e4a206a1adc38b06b544561c5868b06b5444e24d84c6a223027c13f510f897e12f460b4e5f9cbe06140be8ea49cbf3b2c0bd8eaa967f150c1da4a5d9cbe3c640be8f9a949f293c52e8b37063e2cfa52ec319063a2d3a527ca5d149e0c6c529510d8dc61b6433b510b8df61a9a884c1610969441e1c585f30bee0d721d9c03f076544160fe8207032d440e1c585f30bee0d5a880c0a704fd1f2e40587caa1ff07f4103819ca1fb03f402090d521f7432c091475190161d42122c777048943ae3e687538f6a1d4a34bc5290a561a5a872c5cb0712035415040758dfe0e52038c0cd00ea01c401743b38a920eca871c037048d437e04f81b28fdf151c3f750db8a96166404f90f504fa42bc3b850d18d121c2c37a50cf874e141c28283e89f7706140be8f2c9aff05f40914799909a1e620cfc54f0a9641b20cdc19b03fe067a6bdc11509010bfe1c382fe922303b43e2482980720eca408c0af0831203e2308455142520363db878d90c21e323afc8550ebd1a2634486870a751f6e2d685d28f0b02bc20d477d834a135a3aac0af08391d3e3de872f90262042395c68503560d2a394c0510779161e2c3866e8e4717f408a82ca8e3f1514122471d8ad601941e64715848619e604386758ee603b6427872e801714f400590130aae3fdc02282470ef21c8c3e580ec8297011c06840ed8016) (ReplayFast.packedGroup 6 0x16041c5838d05a20d049178d131a4a435c87e80fd0c12181c23786a106ca12fc4238b7a963318042dd81750082091c3bb882d0232343c1748341245e349487e860902f61a646368d21163232a2917c38b071a48b608a85fd059d34862188d330aa6458468b84291a4248262d485c6a2c30fc45d6c04b07792c662dd860102ea04643cbc29305d90d061c5838d0bbe179416781151a4905d666b817506820a4c654434199ae05d42dd83411a661e5c16b8d0b06be482458c82891a0d2c6689f87790e821dc4857803d21b6444404f9207068e172c064821f105207443b0879486830d042dd817505ae342c1718d390bce153c1238777105a181c0ba85bb05c634e416e8bad1a1d05d62dd838b071a05d468582d305b604346878d39059e153c2ef8b190682091c3bb882d175a181a1a0c031006e011463683411a2d2eb632b8d28963305d4685838b071a043416785df0b760b6c69c854f1a2634cc3518b1921ba1dda58ccd390a9e09023cbc59922c2341a3c3cd331a261ba41c586e11a721b1c3518bac8ecb08fc59c80c882eb09bc0ba43418aa60fc41de429f8006001413f8787056505d663680371a2605d414582971a0e34cc19f854b048e1ddc3d9836b0d46124c69c417598da32a40ba838b195231b407889e682eb00dc689826d047e343c3bb87a702ea191419381851a5105d601b823f0eee1e9c19f8343068231641c08175064e0c843158701030203c44de41818b960a7c3cb881a82eb0e040ba818116320c74591876514012c661c0838d163227743b2c0d521ca1e4c3b2522ba25a048a914c123225a181a912c5f70591484e1b08b46a41310cc2488d16a40f027c0655161871616542cb82870172348268ec59922212ce639e8774959b11241f445bba42609b469685450b76345c02291610e3d16ee2dd8d2d0a8a484c1c68b3919ae481c020871f0ef21dcc3a8881f024605bc19d86450b0a34a42b2817d1a3a0fb46364ac583e20734561cac515860d8c5664b399a5a1b8437784951a7234a4337890b8ca627622ddcd2d0716489463680370e3e1de43a885bb0ab61ca48608cd71952481c09281cd0382344c362837e8b7748946368d2d1a6600dc38f8777105a15145a985bb0c8a16fc3058d390c2e2d722ddc0370e3e1dc42a292091a1627641c5838d0b0616ec4858b39168a0aa43b5522584d6484a865c12321961c7a911c56500ba0f32909d2132442345c911922513b1489e020920aa44b343c10882031a52066432b84951a71488e10886e104061bbc0cc84950ce548862a8921f808a48768b08246a43715c41f352178bde041423752139a1e0e3452792170b22484a90cc17f0245485e1c68d0f149e485637086ef0ced484e1c692119672295418c8b48a41f1b843778672a4130e2c1c682c9058e464c2fb80f519ae34e4020854f048e1de43bb8751105a048c904816f0c8a0cec5278d0ea41b20b43bb520b824609168648244a4130e2c1c682c90bbe17dc3038d38a40f0e2c1c680f501f60b1c68552058a9e179c901c607240320fc8ffc77b048d47f619b813f0331475625f91d4a3f70e1433f876ea3f32d241b18b44a3ef1e7c3db51f58f7e206a8f9d1f3180e116450651f388c2115450351f1808a43a41d751718bf645c28f7c67f0d5147b6020823ea3d7030c10f81d2a3d3157486051e78b56171a8f2c20709c11476856851ca3c700dc2a791e18112477e33a8246a3bb1c2c30b8672a3b71c3c33951d9834619fc1a551d78e1e14328eac14f0c52129a3d6c7a10f59474e3bd8768a3a30a9430082eaa39f15441da4b7786ca2dda8e6d0a1005e0adc18851cb863a47260a6862b0601471e8e390190cae42428e3c6530cb64072887ca93221e30328e2c16b0971470e8e08c0f09822a3a8e0c4bb097a2a528dfc4c1213946f623984b0a37704cc01751b9828607c28dbc14d029e2e5a1b8c1b106e207c28dad1b5146a113c51251b588ba114c62351658dfe19f48b251b3871606c410c51b183620d6a8d7d1af08c2116462351af946a1154512518d82b246328d6c461182d46ae1a691a98f561ee285dc22f2175469e227845d140d46968d28a3508b6286a8d2c46108be30d28d1c22b21ca1c1c3c687b7073146860ac862f03f61e8c17f412d825a04f4017519f88e612d28cec5590c49466e02d8254a33319f43545153a2a607428cbc049013146560b1830ca327043416351918f521caa8c7c16b096d463631782fe90cf219c0ce819b027a0572433c08f01260574433518b803e051a8bdc209089145ce3b181d2a2a71d843d84b798f561e3a5bbc1a30cfe454c0e9476d903e1db25bac20f06252d9e3a88788969f03243a187cc93b327645b3845b09de2dda565c38b22e5276656589d916ce11748bd4acb96f227642308b7715962d3c110914b0f7a1d841b38b670186074c0d284e316e946263da81a50cfa07ec24f84d4a30f057c0cc5185879e0fca8c1c7b509ad46061cb917f83a645f63b087bca2f713b45bb5161a2c20ed22fcc5f90c8545a60d19168a2f306b40d7802ea2d30d948b45177850e0a628bac6390de945ce347835922e317e437a516f8b9a0a828b6c585103e1dca8b5c69306b5452e1b3914aa2d319fc1a651678dfe45961cb91638d5204d641d87b8825304d4094802ea2c31dec3e6515f8d0a0ffc26b515da142))) (q (q (ReplayFast.packedGroup 6 0x32262ccc59243e31ce1308c7898b3342c62c921f1b3d31c6294825c98b3159402e803718b2090c3b887790ee642c439a881f079a02242c284bf1b65316601b839f21d220ca3b6c7710e3d106e1c581838b6a02e4143406d83060ee40ba8d0b030614f42ab855d0ab60e3428f825d00da0e2c290801d050e148c00f82cf18b201543b68e151baa0e2c1438d47006e38842b2839f18e21c7c3b890b10ed6202c2d18599086a106c6f94c718bce357a62ccc9d193231fc6498c7118e616641cf85650bce1dac8ad476d87160a1c6858c59193a326463f8c9318e231cc2cc839f0aca194c2f3876d0b09316668586ef042212dc62c8dcd0dc21bbc3378c0f093631d47008d61006e122c67b817d19d531d62b28585104a31963bd8d2c98b3376c6ab8de3006e179c3298607241a1c7a0c1c1751a160844377818318ca12dc91a8c590e520ef40258c7f190e31a262cd23502ea316404b8cd698b305d491a86ef1a16084463284b703063164370820318ea1914286909da34e30a48df8a9a98eb1bbc6858211096e1b841018c7504ca19dc286909c98eb097c64986e1071a1bbc33b8c750cb648c291ac26302e931960c18c6502e948ce2d1840898cb0984646418398b205d46328182a4632a848b6d16d1731432e0448d2581da1dcc11f4c83806a05f465c4c6580fa342c108838b0de608543708203071a1bbc225850d1a4a1ca486083bd032e004c00a801700620974294852b0ae60a1c20d82cf18ca320c12f8677234e432c6ea4d2580fa34928d3c499213a12ec25f8a9ea2db0c6418e8bdca19703c421b8a12830701f462c81751a160844101838d0dde12dc5eb8b97030615cc133825d033a004c54d83bd044e0c642c88d7d219630aa0c1cc590dde05d46858211096e0e345cb8bd700fa335c54d81830632097c6be418382ea01f40c18cd79a160844101819707f21ca20c1cc590dde05d46858211096e2a6c0c1817d030a1bbc0ba8d0b042212dc66b8a9b219630ac19a8b60a1970e3437781751a16084425b8b9717ae1c0c8e584c10f3e30a43db84ed09de0e54616836715ed335e37086ef0cee337c615849519ad316662c8174a18b13046264caf8a8232ba6e6c25f19ad356e3bd871e9a8b42b43ea4d398aca34ce2a2916d0e3d34b601b871e9a5312f462a4d259a16098c1fc4d218cea022251ac4bf098228aa516ca2d134e12f451a4d178a82194c4114c87990e05fc12f8c74990f324c64682030422065c37086ef091e120c64e866f190e194c24d8aae9a2713fc07081fa99d703ec04487332192048a65ec9950636266265cc0fb219532be2f3875a995b153c7164c6587160a1c6648cb918ca32b402e841b0e3e10d43b890b11015320e6758dcd1a8a320c6ad839f013e017407d8d0f23d932b66648ca3197232bc65e8c65195a0e7c07d805d014e1c7c687c0110ef1316610a86f31a16112c370820318b20eec28691a7180e114c5064c5998b20ef2685c38d1a0f15f403c825c98b3316410886ef091e120c25a912b04c61b84101850d18b21bbc33783f904ca46d466bccd71a0e388432a8e149a0f196c32b8e2c99af35f46c186531b1531b6020817b219531663798215071a112c1e883d304b92e3604c8b25803a0342591c7710ef242cc3a090c508112c668be81d082eb05d466b84912442345a423c18501111e5601b855124391e1e3bc864f8e82032a2ddc545243d0d062b283c68353136c3aa41818b9620520bacc6d23da1dc43cc8777105a01043bc8751024a048c4238175030234e20bac175044216ec1a086090c0e0d9c37f831f1a260e5468787bb05a21e8468591cb056106060208c6d0b7647b43bc8751024604943b8879902ea34a40bf8d0f05be0b546898d0b06c206a20bac1751a5a15140c08041048e1de43e58b19091e193c69c475b8ca6181a327c34102ea34b42a281810082091c3bb882d0c0e194c69441a9856617bc2428d24830305d469685450b76335c0d4831705ba0b841698d131a72342c19982410eee1ecc3ca86530c9e0cfc0c08d068c9f0e2c1c68b7b14e20da48e5814d043a1e8c3ad8186830316ec66b81a905c234e40ba8d2d0f2a193c32382d31a160b746898c590dd21b841c08275051a34cc36387870d462c941a181808f2b16ec0ba8d2d0a8a09043bb882d19ae06a41708d211a710bce3bb882d0c0906a668781751a5a06a432d8d2883530bcc0d48b8d16450bce1c58b8d175506a62dd81a905b6342c68781751a5a151412087770f4e0c8c17982e31a260d0c19f8794971b05d490a47959a0e05d46968c5907020a3469985d7030106a60ba8d2d0a8a343c12087770f4e1de43a08c5907161b841c0838d0dde34e4338865517562c8c5c68327029a09cc03e8a010b96035441482250f2a1d140fd80f3034606a422f803d019534861a08606995343243bb91ec82eb05d4423c54f1a7215442478d1682eb211c69c81750082091c3bc87cb091e2c661da8d16908f0d040ba8041048e1ddc41687790ea22c6442386088683179c1a08d0a908f05d4636838d108e2e12636c0fd01f634949178d0a908f181c0208123108e0c746874b1982ea01041238777105a1de43a887710f322c646548d0b01f6179c1588609108f01042c0860702461be4423827102fa31b2654c5bb02ea01041238777105a1de43a887710fd6) (ReplayFast.packedGroup 6 0x38643378429007e15341db87c31b3a11a4280850313b212ec5b94d9d8a0e141494a849b1bbe44ac69883b31be20e84954871300aa016c1f18097192d1cfe94f8cfb1b3a1cfa94fc3b3084a37c26cec5010a0607040e684f50d8a367239fc03b076637c405080cb0e7e432409343b387663814878c5050a06141c20c8417004a14c424050ef8a06141c40843b38a06141c1d9881119990ece94f8cfb250e0e8c1d981ed1a961a6424890f11b79352e280850309e90ece71592b11a9616646ce92b30922124c6de8e31076643bc3f752b3886612446de52b18a06141c05c85b5083d4abe2fb82cca53f046495492950426081470c81970936377c04b929e887b10fc21e8862a54f1f248e74ab18a02140c95383ff15614a9e2808507254d4ab6248848f090633ec71890fd1c094aae94b84271be14aa628092a908aa114454f52a98a02141c55480df88b62a6206dc0db01be1c4a953caa909762aaa952d2950dbe14043768e190cde469a951c2971c550916122811ca54314142819288a53f1414281850707c20f8c294801d083d2ac655884bb156544b68968608a53b0c4418982b904b214ea933c0fd0f8245be93387cca1e3140c2838811082e10649438ccd0b2a14a400e8e2b219e377c1cf8549252e43c41d940e181c245ba948c5050a0614046268507187a30a44089290a537131494cc7fd0f894a5e281850710224a1c66684331c551c6e064873d0e354a5628085050a0e4a5461e845914554a56282850708aa118450f52938e0e0e4a948c3ff1be14a3e09a86a6a51b477c046528b897e2dba944c3ab1af532ee65d912b19554a1e2818507250b16a420b528380de0f8a940c695037a0d6a91dc36706ca29c28a4c079229128d61b9911a945b150c91d47f1946a28b2127c5410eb5055e3a887f1024612fc23740678ed6027c857911104fa0e8c3f5871308e211bc0ab80dd049e0f1439587ab00cd2c8e93f842b164549fe2a58242a1cf1d048734b238142165c591527d8ae20f9293dd0d708e21fac3a4527988de00241e652778ca6130a93ac1cd21ad49ce0e690cca4e316d420e409d8746040c04e8712a4d302842cb9268a4df159402e83caa4db159c8cd526b8aca1612934c42b08110c1618282caa4cf1d4c0915265a1f644fa8e2c6412389498e1f083e900de0fea930c03d006e38fa92ec28103720d5292cc10505664964123429f853e144c120879d8ee242bc3cc925c853f0abc14f879d0eee08fa92fc513048d1dfe3bf8772a4bb0abc1568519001a09fa92dc3650c1142962a88045048d367e91084d71966367c1498cb29b3f354c0368ce324b60bc46b691ed1aa6338c07d8041071a1dc43bc87770ee61fac3a8882d103e048c0b790a505d6371c19d854f0bce367a852c0fb00da12146d58db30bde11bc0be84bf18f209c468590a51b71496e07d8041052e3704149828b0a96364469f8247067e1dc43cc82aca4b31e643b85257a2961c843db5181844246023b4c4270b2e1702126c06d0716093412587690e26165404d8286a4ab0bc4192525382fa0222928c00d0565493e3df884aa49b1c0c1cc4df387160e345bd8b8106ce2b3a26bc2a509ae15442a78c871b8e0b5416d8d6d19c601046f991ed0ef21d44091817f1b65135e90f84d6a4970de417652478a56148c2c94b8d808e2e32876cd7f08dd37ce07a8df2909f154c2c9484987160e342fb82d50591135e9238cb321da338a051c5e501fa0e8c03683810ee21de43bb87eb0ea220b4237847121ae048c3038609097e18a40a7867d034a087437c8663109e212402d87b503f61c4c05184d6a1db0a5c6e090ed05263642876c041245e36ac1c5838d048e1de43bb8751105a43b46e385f7059e005c01290d703820342924c5990b820d9488050ed8bca43b2923c38b071a1e0c6f691930bbe0b5c90f8cb304821ddc4168d911b8e0a5c4208dc0a48b19543035243802e007c04c5241802e0094068523f8bca21026adcd5b0f9948f62b2805d010e11641e54825904a47fe3bd8240905747fc415523b8cb6161291cc33f053d1f763ee8408a46f19d48f65235808200dc634522581fa048a8adc18523c505d619f8d3e80db05d4131806ca1d32e0c18e8bd29c1b14c41434df381fa0e2c1c6922f059e17dc7064d9f8c8a181a20dc09f014234fc20d8da298b300e41da8911010d01b60368c591a1715142a88db898b301b462c921f1b7133ae3d0872c98e714a42e34c5998b2487c0ba806d19d631cc1234ceb8ee6207c0ba8d0b00da367c2b28ceb0b09360e1768ded05cd33ae675817498b305d40368d8318b2487c0368dc70ab218840ba8d0b00da367c2b2838d04821dc485885c70a5216a412e8da300aa10dc1e54c73806e31ca6f6c38b071a378e08682ce8f0b16a43c24ddb81f6048a6eac05d01113736020817b23c1360e90f8d0b1b3e36e46398565071a00dc02e82470ef21dcc39a881f011216140b78d618c8a293c19d8d6c9aaf14c43124ceb8caa097c6b64cd780ba05ec0444c8787160e346e392251aa5316662c8db91c4e01141308c93190e33242198cd6990f01146438ded084e335e8748812990f342c6ed805d008a0e3466b824300261dc412e90b1190d335e0578d0b1bb60174022825f0486360c3bc8735011205ec06881eb19ed321e29485610f0a10d41e54c7f813e)) (q (ReplayFast.packedGroup 6 0x1de43a88735011200246fc4e058eb615942b38d1e9bf333646f8c041024537a60be8dbd1a3f0f8c1328d1e9bbf325c287921e8eb716043ad87c70a1e487c6acc491192d33ee04b819c8eb7159c2b28d65189e196c37685810dbe19dc1098505040a140c283811902fe0664466875b01fa03ec6e98d7b156335648958d0c8eb7084c1028119033215942b38c4f1aca05fc37685810dbe19dc32d85010a0a2abc281850f0a2e141c8908c97234e2ac467d8811091e32ec61f803b24561d6a6e9c5050a0e349c8958dd29bb7098468f4dbd8a0a141c640912b18dd35ce02291329acb14142838d732256344265dc5050a0e32ea680c0371a011b9e3048045226107a602686e704260834376810d08ce1e0c0178313015a06441ad81e9028d353639b87d89a03016c8f04cdd8a02141466dccdb2516296a66dc4bb0982296266cc4950f8d329e2ad90c08f8f031c6538d4d052e340220fc5030a0e02bc20f476d99e24a2466e44178bca181a063c0c70006336466d8d4d1a021db420b90f11c111db628285070ace15943e344178a06141c2a2876d1aca165420b4d75804a051a6b2c3a3215e1dac88885ef0bca0cf46b284671c6935362ec80029a97016c38a476d807a1db2698d1d30e3d33b60e0869909e9336e06392b119b2336c9588d4d1a6233b401e80030a8a4ac428085030a0e105c27a859509221a644298d409a63070401e8d310ef244fa698c7412562140c28384190136032c676c4910866350266cd287018d1d3e0868146881310dc21c43b38a02140c27a81c107660eda063c0c70e9e1024676849119b2165c01e80030a7e121c12183a10ee21de43e58e311b5e372c64b85e50ed533b624980c6881300f466c84930006121c676871f0ef21f2c248840899db121c6f480030a7e09ac6fc85e5000635d432a920284a7159c02d825299b300f40018d5b000612446e285430769321621b849b15491f1e6f0912b1a6d1da628b86068e9f031c243803d000615143a783b50f9a1dec266474f800615143a784911b4e36bc64b8d55074217bc26687710ed6168c1468d408e9f124400192a109260a342a2803d099a1dc43bc87cb076a369c6e58daf192e35041d085e50b461daa204cde91b4e32141d18832851f08bc38483990e9e44a2063c00319da0284063876919ce150c01f8429076e1f0c859843724d210241478d008ed3000c36f86ed091e341467a866f0ca6120c39f849b19e11d0e2418cf0818f33b41098501040a33a40638ce707c631ac67a819701e210944ce9295097a2862063c00319da10a401f854319b20edc3e2881f018e1a643a18d010d7e34142c2865319e91d0e3e387cf0a861da2063c0bd0a0208141068503018e07c427a428f8b460a3466d40c799da10a401f80030a860edc3e687430f8642cc05085010a060a3c20484f503821164063428f8b2e168c680828f19b5336628285070ace159466c912b19d133ee28285070ace1594691912b1b9d333628c851524f1325e28285070ace1594631cd1b2256368241cd0a91071313e28285071a5644ac6ec4c3f8a0a141c69e912b1bcd1cfe28285030a0e313c61f83ff185513362a290f488cf17dc08682db0599000e6988dbd0aa2000c666803f24390ece3e687430195000e0018e1882e7011c04c40039a6236f42818507102237c4210873f08ce4a442838503102237c42798d311b7a0ecc2498cfb00861214702800318c6141427b8ddb184e30b460e87c3099a05ca233c5070a0620446f880030766124c67d817d192e34c46de8043090a38141ce8501097a126c14b8ddf1c5601bc86785492556165c2b083b5185e1f0c233876a8e7f34c46de83b3000605bc28090c51c56352c30b92ab234e1cfa862c5010a061afc27a4ddb9a6236f46cec045076134c624783b2887301942b583ca82e719f437e84bd04521fac1d180fd02e611bc06d85e90e8e10e440d4d298bca44b486b43b3876636f46989297084237c21d9cd310766333421284311be24a1c71543b39a62000c36f85050dda140c28388111be2120c6948e190cde0ecc7028c9707fe0f8c6ef849b2522358e2608c3e9a63000c0b792a48e7f05bc28085050e7d34a600184911c3205f467d473fa37e30a21d9c0030dbe140428286ed0a06386433783b31a52313a1d9c5010a0a140c25f90c480070ecc6f8873f0142333404d92a9000633ec09c813d01a1000e39f800d000645bc933473fa4ce1f0c859873f076637c49568dbd084e165c2058d9d19f6358c6988e049ac74ab46de804324ce1f343a985050a060eac6bd8ddb1ac536761d98df10e7e165c9568dbd084e499c3e190b3081615241d09295090e381470c846908ce126c6ce8ddf00721dac64b8561253f01bc86752678e7e4ab46de8549076637c421383ae9a631cfc9568dbd0a920ecc6f88427252a11a42338d31192e499c3e183aea4cf1cfc9568dbd0a920ecc6f884270b2e0e848598409086e377c03790cf0ac21daa698c73f255a36f42a483b31be2109c2cb83a10a0a141c01c88130f8642cc20484371bbe44ac698805b0e250f8e282850707c51cfe39f92a319991cfe933873e87c701bc1f683e2a4cf499c2478dbca4cf124c67d803b253e12149338e048e7f1cfc7154e3188520eda39fc73f1c620ecc6f880a125524a5436f86ed027e12442438dbd1c0a) (ReplayFast.packedGroup 6 0xc4293ad1c1092d24960a483148ff31fe43de48b7916e0c744925263a4c60fca939c13f0666066a694c4ff1a521a14403526783fe12d2862d1fb0f6d1cb6862872ca4cb11d425a52618c5247ea92cc04d028d491615a8358a45708e411e830e900f201c40c51539a3e0d940d191528adb15b42c95219806e19e4696520b879e460a3fac5d10fe9477e15e8358908740ec4219028a17b42f446151d9827e27628e9c3ab074e12c28e0c23d075617f429d51bf8b2219da02bc057010d469e85184b6a3430a942ff518f88ea44228c1c4750961039e0738218a2df138410384b8a2c319f40d286a70ec71d8c0e8416b82d60c526a6cd4d010d062616782e882a7054c0c4515f840e0c5262fc14d18bd1c5e0768716895318a4254514d8772452e311855ea26b00dc9465133879e174a84dd09b1d9e3b1c2138ec8a26300dc696805d0cf144b60b58312a25700dc01e8e44a25307fc25b511383fe1432878c22100eb0d9c03a50e7a1163c0c2199062a19f201c3dc50cd807a439c63f41d7834a45cc8cc41d583aa07cc0eb50c58f42317a426c0fb109942a65458bcb063e2ffa76bc1bd06b9377e02d8dde9c6318ac0a688629c571e043eb871c9c3312fc8a64dcf802a373a704c10d0595381608481469bf319548474c5980b631626f4c13f05d9377e01c8dde9bc30fbc037927c9bbf021c48888129bb73b5c2138ed2908710a476f479f8f3e210a6e7c01d013136f62f380fb0565210e421866080e308e40384a8d806e2a32369c6ff0da535ee2f792589ae700f49324d5989fa468269ec541248934de0218e309973010465c4c578ada315a698c03f1c6128b62b38a2c9a5700ec93a4d138712344a694c1ab22bd2ad60b38ab49a4701149304d1f86ca4762419c22122950e761ce88329a23150c4094d0d8aa247c213ec09f0b3209f2684c54d07693366320918e999b15b42b786f49957155c8b04c6f8aae430262fc62b05fd315e2d285530a75300e0398218956b095c1894a8da3be020a461c227030d230646088c30a75261e110822b044e26424acc645234e30a42608a9a90a725fc25e89868feb173c29d47c7816e137c20e473f8e1619ba369c67d2332459442d81f323051a0630e84ac8bd30c6c18c8ab48a7f010469444d38bce0ac2031c48f00c5107e4088dea860b16542cb841f1bd5047e24d921680c71604031851c81b71354369872080c7018c130848501b61d6c1df858107ee14fc2a18043076a1f3439b87c321621404282830502fa322c24d811f18190c1685880430eb648f4648411f8a1e12f422a83c681b704641028213032e1d6c1df858107ee14fc2a18043076a1f3439b87530f86018c36f85010a0a1bb42818507151e2a445468a93090a036c07a80fd01f637fc6ae91c10bee19dc30e830481b70f0c1cf811f01b61c4c11181a50806134c64884570109134e27b84a30936317c86384d28a7f1d6c1df82130a0a08142c08db70a7e04642f48c7d07ee065c0be8a8f093612146d745e98a7e141428185e91b5e17d424080f50a8a010490580630d0236da2f4c53f1b6e018c2f4868182fe33622f4c0410a8a356229fc5810a3b124c3e343b38bee18920f4c0412199031e3fa884280c734ac1d980631ae6346a031c3b30eb6143c2c08543008a018c06387c7195607a42438d2683d30e7c282849b12b2256c1da87c321621fac66683cd0ed6015402e85e50bde31bc69e8d0d05b607a2031c0450a860eb41d9875b18ae0e7c28785010a0a13dc2838119076a1f0c3e687c921621fac3a9882d0ffe14fc28e8d27093611bc2368c03181a0f342f785e90d02036c0318d0d0e7e125c0bf8d1105aa2d5a39fc11f222619640d2822303f610ec40b451d8a0a140c1d58d7b090a147229fc5050a0603f407d8d27251234321d9c75b077e16041d983f28a3b34346578d3c87670ecc691875b0dbe1bb42c0848f0cde347c2418d310e7d0ece3ad839f0a1e16049588d0921de32ac06392871a6e14fc2cc83b3091e120c69e8d2701fa126c2f2851d08dd0ece9588d09250e34dc2cc90ef1956027c063803b1a3610cc4298699076535ce3ad86df0a0a1bb42c0848f0cde347c60784831a63126c6934d1f9a7a194c6954cd984ca35ba66bc7d70ef132ee01a8cd68eb715142c0875b0f8e32ec6e9848b243e318a65dc5810eb6031c65d8d1f1b7a00dc2a2850f074635cc61f85e51bb634c42ca841f19b2373a6edc75b0b02031c65d85050a0e44ac14b8d73187e17941d185810eb6031c65d8d1f1b7a00dc2a2850f1a6e34c42ca8597083e348a6b9c3a30eb616043e38d73092a318a6b9cd1f1b7a00dc6ad883298c714142838c628eb7313c68f8dbd006e15140be8cb90eb64a846e98d5981fa482a636c54518da00246e64d1f9a3e376a6a1c04124e5347e283850522560f8c2dd8d1a99b3168c2cb8d430522378264bc041048d2ac607e92188eb714142838ab08a1f15942b38c4f0aca159c66c8c3f0a1e347c64b450f8b02143c24887c68a1f120c3ad85650ace336461f86530a1e145c303883d0ea2374c07e8df08eb71d6c2b385650b02336461f87c71ab2347e329850f0a2e35ca3adc5650ace336461f875b02fa36f46ef8d1f192d377e329850f0a2e44d266cc75b0aca159c2c08ddf1bf237a466c4df99bbe38142b385651b7a143c2c08037048e)))) (q (q (q (ReplayFast.packedGroup 6 0x340c3f187e50ffe4a6a3e0c0a9015e112239bc7370f81101627f84fb0b2e101294dc4fd09f2388c0be84c48f8309b471787c1193e1f8e27f84f908c617643f147378e6e097c69d47378fd21cdc0878d030f82327c01a805b011205f4711434189fe13f41a047c1878e09c471743c789fe1f046e4804b021e340c27e85d91c664c641f68de50aca0f1c3ec877b0a8a325a3e0c10f1a0613f427c929b1b1a388c3e087c90ffe13140be9326a537043c6818e2309fa13e43e0817f25354c9e1358c9e98b313ec27e80fd08d91f8e71980f1052e33523e2c26f193d043e08784911b91043e27f84fd0aa24cac64f810f1bca01741e490b10f864c9c409410fa64e4cac64f8c591a7601e41d3823909fe13ec27c8d9d0f861f1485987eb0fc6118c0788cd5009a043c017809b015e101c6fb410f89f613f407a810f08da383a993c42f085a4c9c66a532ba65a10bc9958cd4a65b36743e2881f04de09841358e2f1a7636345168e22a65701242108df7265307ac8f8c0af01a131662a88c5901e233548f8842d264f0a5c7194c598aa23162992c05b01114c8e85780a504fe069c3894083a6220e5c1138082a64300cc043479d85e21e7411f472d81f203dc07d872ca63f0e3431b86f4a4e302e4938531d8c7a12da98dd1710591480e2a79202a633156c1de45f38be617c437a4d818eaa1a4c2da835a9afb36046be82188c6318cc318853aa58b170c96246638c5212fc3315317879e2184855c20f089512a60a784bf095117361e783f8899f42ac97244a78b9a0e2427d87bb0f7a1edc3fb8d130ede133c253408d8c6a12da045c08d0002022a98ac5790de94c4e6668592a62308ac1cb530f82be0652122c04104894c36137826d03294c1e9838444a61715c42c953098bee0b3a983c3e700e61122982c4b70fe14c0e30b873e80c7018c0014127846a475a090c127000a048277ec05b1a1f343c11f4be781fa03ec7e34ba78ab6171a573c3a71df92b8e5718ba706ca2f9a56dcadb15cd14fe2a7853ea5f70a0497d43738d160dca965c2252595499631c926498bf0c7462f51838c72460a684c0391a11463e31c918ea25b1904896518989f646220abc0fd02ad4c0631082eca5ff1b1435f82eca5fb10c42118ec89dfb15d429d4ee59dfa10b421884231dc9416e82d842d08623b1a82dcffb085e3b3a463c4231fe5214e46388531195231e82d88c7097e25ea82dc4c10976230277ecefd084a10bc82d4efd9dda108477e520d9a1a4092305d20d0c154bee0dc92c6a5f32bb42288aeaa5ef0d845db4835906a4b925f5cbeb17e14bd60a28052a5c310c42118efa906b20d49705233814e48ca979c54521213a56210842d1d294bc62a2854b0aa241a2977c5671a654bb62f28608a5d704fc0cb4b9f86c22e7a533c31b14cd4ba602d854b0e294b6622087da9f173d3c0bd8ff69d6f017402d8eb69d03017402d8f8a8ecb027c3b24d5b8082393a688d05108723e12523ce81208e40a401c8d5b1a2128ee5238a3aa5530c7c54f529197962f4622d8bd0973f068c8c04b87863a2e1a536cecf084a402a1b9c37306b524e649c92d894774aa49484939863e28ea2f4c5e9173e0c7c53648b3916624e2973c545219924d649a897512d625244c2862b1a514b96383839897d72fac25f8a84a5c712dc88748b786360c7c53248b391660c7c45b483190621772970c7070bb94b7e0be8f2aa5bb1864338529d8e0e177441a90bea31b0ca4915929c95ab2b548c68b0a978f0e9c1d283f6961b0e9c1d283f4948f4aa41138221148d2b6e586836306ce2b6a586cbc706c22c3296dc115092d1d8e3b186a8a5b32b5418c8a48a5af089c1108a4897930b3c1754b9f8bd22e7a587ca7706322dfa23dc1b708f524e649c88cc95bb2c3c1b1836715b92c3e5878361179106260c482eca5ab2adc18c8ba0a5a708d428652d18ab20eca899c5752265280e4d78a02a52f081c10780bb02b91bc637986f10b5e0a1c94b80b104314b3e03282548a17130428549af935e26c41b289e6a59b3f8c7f684271fc926be1b18367135d4b2e113821d13614b262d285c6a58f0dbc1ad52c58b8a14ea961c45b13ed264e4ec89cd063e264a960c9cd13b20c6c4e4418986de062209bc379026e0bb232ec76f0d361972894d17d17e50c4637286eb06de0ad41888358997b44a428649e393c632f418f831d13b9278e50089a70632278a95fc9db06ce26b295ec3dd00f54aee119850ca4171bac90587f48fe305bc3f852b98032009c06852b787a601ea592c013164949f61bc812f03e145be37286eb22dd29861c3927c947728fc18d8a3a92ab29c418d8a60916722dc18d88b29273255418c8938a56b0dbc15a925c8c27184c15c82e6a52f02d494b52b3808a01047a74bf38e060e52573cae717520d945f94ad986c62b625e0c36117814ab676d90370852409223dc47b09c14aae2fb82ca8cf300dc33c823ea55308bc1118229147d4a9655a91cca54713d424184e0a4c313f493052978b5e0a1a2e9c51f0ba5470e010801d0026095c850807aa21f470c88751a7a3a6469a7c4c5671f114a46542821d15cd295618f8a54a4eb17dc93a528d92c2257c25d895aa517154c2b645d38a42174a5e2c1a503462f1223ec6e50dd614dc2ff847d005d49f60d18d58a4f302ac0548218a4e7025c9394311840e) (ReplayFast.packedGroup 6 0x1f443fe871d098634bc32b82651b09110627e84f9113628ac1e7847f0885105620a84af09fe13e44ba897309fa30f4018808d008606a423983bb08820fac275ce17192a380c3e284ea8c7306dc0174415895e13f427c84ff187a00c404681a907f60fd42b883d7082911ee19b8672882b13e427f897312ea1a3427e8c3d08e6125c20a84e108f606ec336802e882b13fc27c84e71892105431c866d828a2db231cc4ff09f225d44b9802f02662db220ac4f909fe25cc4ba868d09fa30f42748b03023211cc0fa8015004a105429d8341231e17fc0a382a5057a454c5de44af89fe13e44ba897309fa30f4018808d008606a42578473092e0124610844107de36ec401842d085e38a43c28cca895f13fc27c897512e613f461e83ed009611062399183237a12cc371863d040e428c29d841509c100c627f84f9180e023401884730881110e3fa84450896103c107931d0a75110627e84f9181900c627e84f9181a023451880310dd60f1e372844123ca12d2018c08d078e083c22484dd011a0f1c10784490822059451883dd074e010c0d4810f0886380c3f190ad0f9218e4021810f09f236ec4ae854d076a00c4017444394620f1c25784f704221bd4107844902c20f6c1d390d3035213e42218a9317262ff42c990d10cda2f4460c920906322f3a31cc4f917fa0584549872921822eb42748af1141a030c6628ca502fa319a221c4f912b90f1e51883db074e02340d484f9096a1b8c31c83af0892103c4ae853a875f082422184e0811b13fc27d84fd09f202341d78c4d18820f1c518c4b30962083c514c6eb08950ebe1d7875f89fa13ec613845f14511cde8eb863524cd0ebe276808d0da213fc27d81f50d960ebc25a910903fe475c277873717c22c045538c43188a307c18f83670b7e458c1ca4737875e023425884fb0e6d0ebe04686db0a1a07fc2598235257618d427684fb075e1cde1e78c32875f13fc27d81f903ea1b2c5f08b011442307c5538c43188a0c7c1b391eb22fa0e52046c4fb09fa28c404683af09da31421d7c4fd011a13ec5188be909fa13ec2778a29160e0d9c1d7875f0f7220ca1d7c4fb09fa07e48f58c26811b3164518808d09fe0f3c27d84ef16022f8436881f509da31141d785bf0e6d023627f84fb011a143436d86dd096e083c2258a2108be307a046c4ef09fe13ec0fc81f503fe080411a84b7011a1bac276844b188a307c5f08c43154e2c045108367063e44a48f54bcf8b7e3622577c4fb03f21b2c5e78c1517f62bbc50583670186460262cc4fb18672fec22f8a0a946313e427d8a3108be30ba413c1bd22b120862708209088d200e6f784211b751a468b784448d1b1a34348853a8ff7117c515453d80ba1f8c6a283c8878f208460843418ade18e429d40438bb2010c1e381a9021e2eb41f6848306821fec6c68dd70a7a37f21a0d0b10fd60d043f18dd0878f010c08783c7100636342418d2d1afe37f2401cc6510050f1e6478d8d09061fec1e38c888e6f0d9c8b344cd8b5214ea1d7c4ff09f60f3c2398c1e80871cdc1d7810f0a82209c7038541090e33fc0218d3b1c390ebe08783af085e0a5c2a084cd1982209e0228cd4899b15046628d3b0086340a1d7c045021e15041d783b70f9a1dec14b84cd1989208627f84fb09fa13e462683cf18811cde39b8c7b1a5a36d43bc88011b1a043a39bc10f0a8236d432988210ee6207c2c285670e6d2086087854104811cde1308d188a7b0d043ea90ad0fc513960578405809e03420d4c1a9021e10142ec855b0a7a38743298d8d10061ffc3bd882121c6326c13085850ace34d20d4c4050aae06a42728cca89d7124467c44e58aae156c714843109f613e41dc8bfd09c62fea0f7c4e9083906a620285570ab638a4290810f0e6e06a427d84f903de13ac6cd86a31866139461b41a98382108c6f781a903d607bc7018cf91b361a8c29f4737880a013c2ab855b1c52043c27f84fb01a2026c0578def0b2e108c20690b3104e1fbc1498d9a880b148408790e1080a1cdc6e18431084632d46d280af035236b43f187f30fd61dec41b8c59101245546724d7f878e1dc2202d0e1021e101439bcd7f0aa636ec2668779100236346da4405a1c2043c6e18737080a20dc41387711b9236942cb82930fde364a6e4c5210a7a02bc0d48dad18b203440188242880b148485987eb080a36940d48dc88e6f438439b8cb48fd3195c9014737a1c2370c27f84f90e6e118c3f4877b227d37263f18dac9b1b13f427c92768e6f43842af80f10e6d35fe14b8cb49a7713f427c86531a760ed21d7c4fd09f2194c1d78d3ba532130a275c4fb09f213ac2788c2e9a07121c6524cd5876a35fc3f14c9f808e47c262cc1ef247e364a3f1c5e509f613f4235473784de31ea1e3c5e509f613f43f5846a821f0f1c0878d0309f613f439b8dc9008610bc216842119aa38cc6fb85a90352383c07e846d215a4a9a39bc10f1a061cdc65587e28e6f043c68187370fc7327c71187c50fc51f9607893208f8b13f427c817d098a31643f587fa8e6f38bc0878d030f8a2eb439b87e38906383a3e2c04b078e14842ad8e330862108c66a8df7015e1d5427480d08e6f0fb46f283411a8a31621e3c737078e38ba39bc7370f890f1e39b83c7193d1cde39b8d8d021e340c3f18e2f246e05ec01a808900b6098c69d47e3821e)) (q (ReplayFast.packedGroup 6 0x371c08e81cb03f6205c1c786a106d504761b680c506d21a8411588628203135c01e805f00da35b411f87710f360e2c370838d0dde466c63c826f1b72040416d85dc820302f41af838b0406082c1c68ce303e20734567400d80da00340808d6d05e20904288829e8203003411f80370555003603687710f3204040068d6c82030bc43ce8005055900363b8800d0a220402006c799215e017c888827f1b3e003417084db056504063b88799215e017c03685190b3a16842cc82b3055e00340a880fb02020bec13d8ce305360b846e38dc1052e32cc3bb87b300be3174036838b07020ccc19a826b18f204741b4836b175629c40e586a11c610476383881703f6089c680405f80da31741c58381071a17cc02f8b13166a2d0c48182f105f60be41258d6d04da09ac6858c791396090401b822b01aa4b942e591a30e0e1dc43de87b703f61dbc2d09322810734748578771227d017e2f98083196600f402f408385160a4c0ba405f8be60e2c02f833f1a7e060c146828b1b46370465985970856152c89f841b22821de41b2864e80bf017c1c6838100da31742f9811d1ada36441448293052a34fc6598dc10692106c89f90db0ee21de414e873506860bec1258713121209b41358db918f2175c8fa808286870a4c659841b00da0e3447f8efd055709ac63c405f871a0e040368c5d0be604746b6805f001e0a9c1558b11068636441448293052a34fc6598dc104f2152c89f87710ed6159c1368db8868717cc0828dab071a0a9c59b86e90dc20d7c19f83631a7e2d04146848d0d8d0476178823f16222cdc3b8879b0f32272411580d50b961c1c08e82b10012069c07f825503f61d1c2b487bd10360d0c988411d81aa08ac28b86830bd6095436b876f103601841a2405f8be601b462e8381071a338c6cf80fb083604746e385f51ada0bc48f68b11166e23fc3b887130f32018402f89c9056208ac2e587070d0617ac3b786d710360d163db87930e8e4c441a282a08beb17cc67185f50c0a19ac65c8db88c0b17cc67180fb0422080c1c6833b261a342c913411d8be6338c07d8d9f18ba01b41c583810a9e179c40487710ef21ddc85787990ea220b415882f105f60be46b685f5023a07040e681c903863644144829506fe34fc6e08699069209f4302829d05361c0443145f580da0e340b7833b04da19149778db88be70e2c1c68d53190e48b426b9193059236ac01e8ce30bbe43f40b78d6124050b1e07a838b071a48b416382d71b5603f467145dd9b8e19c432a8b7e82eb05d46c845c18076073406544ff86ca2e92275c38b071a0b1c16d8ded1b8e177c3f444db8bce371a23ec2f11aa511ce113822b1349110e2cc85c08087141428383eb008511065a7881287c3179423843af8ab648220fac54518e906de11a8198821f1a9436785dc808715c41f040318062123c22180430062180436884ff09f607e40fa86cb09fa11cc61d8be1021e311423e850d23ae1b6c6218be10c0213bc24290d3160244240db83ae821f010c01884ff09f61afc60f810f1022110223ec233160228841b382650186307a239c4e308851106220847d1b85110e02184ff09f2288c22f8c20837706ec31c4441886210b465a4265a2e61a9a021c0430886023413284f90881110e27e84f904ca30a413284fd09f21fea132c4e304c90ebe1b381a884cb09943af42bf84d60fea132c04309f6023461941b7836e0c7c18d8a6a836f2a0c18e8b8883531a9c09a8bf2808700c402184eb09f613e42f98031008617d40db84f703520afa021c1b709d600c427c80430aba15541d78265230a2ff21d7c66d036e13ac27c84db14620f3c2204043836e19b41d784eb09ee13e4021847314620f3c4ae43af87560ea41d3869080871fd402184430d1a14ec2078449042a0ebc37a466d836e13ac01884fb09f2121451883cf182117ce30a8b728be315642e3453da3da010407d90fa836f13ac27e84f9036d13ae27584e30ebd13ae28692bb03fe080488b84e309da2bba266c1bd0d2a0d62262c85d0f7e0e5a257d28f072911fe31a886088fb10bc6684479a49e197a220cbfd082b117c50643af8dc612ac1d743c78752156426642bf8be617d42f882110969099601885590aba043e0878df50842370a0d4c6eb078e28c2087c423085a3692046c6dd0db64c5a021c52b0a5e0f6c22140318062138c046403180861054018808d035213f427c810f04ca0e9c1e783d307a225ec3468497075e139c274811918a62c2415f841116de05148dd42bf89fa13e44bd81f5104e11245e186eb0fea46848a94265821e105427c84fd146206de3fd8c28821f105404681a909fa13e41d5810f08e625ec23c87f509b61112087c3ab082a00c404681a909fa13e41e7844108be30a2021c4830062010c08784ff09fa099427583eb036e323c6fe853d1bad06de27e84f90062010c087826509d60fac27f81b70fda1f8c6448dd100ba0f243ea87ff098a05f42488cee836f13f427c8415006206a4021808d021e099427583eb146230a43e887fd098613143228657036e17442b7844b041e117c98241b789fa13e44bd83eb074a1a3441083bb09fa13e44bd83eb074a13fc20784110a7606dc02a83c904da35c20dbc4fd09f225ec1d2802f036e12445b782bf08fa42ac08b426589fa13e41f683f11c2e377470187e30fda) (ReplayFast.packedGroup 6 0x3e0c2b2854504821dc43b9879b103e427c45e41f5a44207d21f0c2b5061e0c3437184da83eb0e9474483a7209e01741d5905d1b6236d44848b0d03ea3fdc1948335066609b412f892912c2218445c90631f0600dc0a6862b0e06089c898871f07321dc43dd90b10f361fac3ac88451016488c12988c30cc2035c253872d07c107d64308317074a3a241d3904f00ba2c3401b8679047e1de439a8cbb1baa3d3c18c831f125225840fa863720c61184131895f061e0b6c8ed4909961a2432481c5cb11e123fe37186d90ce522f62b592ce911319c440bc6e30d8d129640b849d094a431c26a486192a2117c44448498b222f1a423c7010e0a262a09bc0c3026d20fe31a91d290430ad41734813874e0eac0b084b290070d948f747fd8662461a3fdc36715851fb69098ac28fd31af435a86f48fc7186c25647c586ea44da3cec5a50b4e1bd2073d27901cd14862908d56822b045486947858e1e4aea3b3c1650da11d7e37586dd0ced104e07184128e8f37e4845472582ca12d2374c4311d690c8619086e91e111b5e21686d68dd30c842168eea8daf108c82c46d18c6a12d2365c0a101911a862169014838b10bc7664125884210bc77d40f9838a03e40924691867e494413f441388261122341c6bf0be1054e25f814f02a612a20b5c64102d519b60c28dd48c9f016c42346478afa097c86c825c8c7316c426e841c820f041c3b346058bca480a090c0c3024117ce11a815f065a33ea1c5c14d19d6317a126c36121e504de0d1836503a5028e05185f31b31028e2fa838119e6028c1c5838d1c4201042a78137048e1dc43bb877b105a181470d86a3247e2d1c48f8b41162e37ec9178d5f01f6179c19f824c8c0b04dc14b8604826f0e046798e212442003434c8137090637ea302c38119e60d7c051838b0406082c5628cc287034884248800c849b09346a34181a3fe20fa051c6051abe48bc6fd8211042a080c10585f51c4217940518d9905ae0b446798d7d0a9e010407e8247244e1ddc0bd882d191a34f41378e14826f179431c40a38bea4884006813706be18146af922f1bf638842f28c6107160e042488cf301fa0bb42a780410c72435418b86a10d3a1de43bb80a3240643f43a8882d0c8e317c092925b0f420d9c0c08b1a826f4884006848f026e38843028d5f245e37ec910800d092233cc2f286990c73153c02092010c1104de3028d5f245e37ec1d19221001a01b46308211042a080c10581370c7235f442482d31c4233cc2f286a30a9e010470d82470ee2028c2b3876b0b2a2e9a31cc35f2442003418b848f0a7f12441764137a4420034108838b042a080c105838d171e2e041b08ad70a7e35f4247838d171e1b843778673026e2e8418f8a6e8a7f18146af922f1bf621241698e210a7e33ca302c5f3054a488400685f509220baa2fad221091e00322f9c2951c360a246a38293198644fc3bc87410be6176470a45f3a442003465590df191917ae2a985c689a71e642f380fb0ed61c4c12884d28bbb013499445d7886634322e0c50522e916868b882ce8b3b148c2e345978bca03f4914451581fa350c289927a81bf037c54f84511551037e22a80de89d7080c108819689b7081c1ac44d78dfe06948c0447d86c243cc0d191aa88cf1a3c8ef441b8c6e19da191c3231e1a10b4777438f92a2253c017436d917a22ec017436984c244b21a2c9d9063e295a1a1c54504810c8e217843120d90c86217843120d10b1e78486551e190ac62d4841c855f16242c6853a855b1b8c1ac42ab85563b1c2108ec8855710bc2128ff2853f14bc293859284f715442a28ff8818b00f41238b390189072e218842d1dd105e601e8b2282eb4b8478284252101047629a85270b8d040629985250b8d03fe28f83e6819714a42908592813b0adc18640678e06053c85e866280bf45e40f8400f812e066a006c38d070201b462e805f001a36441448293052a0de41bd8d3f1966370420d913f0eee20b40658dc700ce003c6b6826d1b7232bc6d9400f8b3244fc3b890af04fe1ddc3d387790e821e6486d829b053a152c01e800e80cf032c6e3800d1b220a4c65982951b8244fc3b8854b051234fc2cc803d083601b41c5838d1aa648b41638dab0746179477e8066801f16641a383490bce0bc4158800f001203fc392809d0202088410e8320820303141158ad0819700346c882891a7e0a546e08599052632cc20d805f227e1dc4857827f0eee1e9c3cc806d21b60a6c14e854b007a0dec62e8381071a0b6417182df1aa6338c6b68347069203ec17882b10a3617ac3898061013a07240bc8244813b07ec3de8817013a42fc5c7409d8dfe1be4191400d80be01b41c5800d1a7e060c146828b1b46370465985970856152c89f841b007a45043bc86990d461d046e385c10196338c0e0836505c20b6c6f9847d1ad900361c5838d001a0cfc6a9922d09ae36ac01e809d1b8e21242338d6d19c608fc3bc8751156236ca04ec00d067e354c26b803d071a0e2c9168dab00be43543bc87511a56338c169810d1ada13ac6d9400d80be0e2c1c6800d1aa648b426b8dab007a0274169823f19c61de43a88d2a813b0e341c5800d1aa648b46d583a309ae00f420d806d18ba0e046b6823f0ee21de43bb90af0e821ecc13d827f053a0a6c28a85a10202092c17b82f50022027407a82cf0bee))) (q (q (ReplayFast.packedGroup 6 0x2532288c471066200fc19b849d0762129c4578921027208c40f8886103620d8c48244d59316246c253c1430c3a447a251c4bf097623244c68139046207c40d88949093f0d8c4304471807e0cdc1e1c4f30763238425d84bd11c6040c454439b874e0ea41d5839a866f13bc2768336873741f424d906e866f129c46d4103874a0eac46a80db8c3a243201fc4a301b60f0c198849f066e00fc24e83b10f9a1d4c23884bf09da138c4b889670df2069408184930735128e23884a309da129e1d283a902023b92251c4ed094e25c2238c0db078612ec23881070186227224ec8b3093e10a419b4471897625aa21fc13f1235040e33e911f02061804353885b02461ed407e84d487870bfc1e1440b8816259221ec64503820e941d587fd0a6e1494206d2730c49102e4be845d1131036e17f80db0787259422f889881b70f0c06d84ed10c20d9c4b88107018622921e1c0db066222cc24f8337085225b41e184078c3a244a081c3a70756040a1e1c4e309da0e6e43081c112a1040e79f849b1e85036e17f83a90756036c081897d12f2088c41384e7128a260c33f8d1f0dfa0d948a987a90232214488f86010d4d040e06d83311142040c083c3a50756041c24d92211dcd041e1d283a724423b8a081c3a5074e0ea41d58103020e48840e3d0550936412a083c1cd074a0e9c083849b038e124c9108f4a838f126c1d283a7038e181482941c7814200fc21483b10f8642cc2058511243d041e1d283a7075611c424988e7039a071c11184fd0942128c08386fd244202841d283ab1b52418401e869d21aa480c3b88519216610f42064107874a0eac0839061007a153c30590d4820f028427e839b075600fc21483b10f861f24859882d0816101c2888519078610fc30187131c16041a238c1cd074a0eac9108f4c82070e9c1d588b301420cdc01f842907621f0c3e490b30fd620b420584070a2214642cd859f020610dc8174103844613f424d849d08e2365c07e810303a23cfc3ae84930ede40cc37e8602866f0e941d383ab066d22861d283a707520eac4c2882709ce25244b5898d06ca22cc24f8429066f408c24d901e81b7036c19b4895919e257a19bc96b08be227206dc2ff01b6118444c40db866222b443088a1097a0e941d5846101b60cdc30b849710ff21dc09f887e81b70e9c1d480db01a6111c44a449f874e0eac76a849b1db1036e3848383044606941cb84fb074e0eac3de87b703f6036c24f902e91ef2c6498848a1914211744b648c58706462446248cf874a0e9c2c883f2866f0d9c4c788cf1242187409f833705d923163de8832915b132c0e082ff09ea22b4228896a91670e9c1d483ab205a126c81a48ad874a0eac45688b3089e25b430b8497027e244a3fec497027e1ff2459c02d004600a400d844f06d922b625e844f12c90bfe17f883f074e0eac259820f0752474c375844d12ee07fc36d87a30a1a262a3d1c44f12d90bfe19883a70756471441f8813096607fc459820711ee130417f88a9237222ba17fc81309820e9c1d584b3041e0ea48e986eb089a22fc10386e309c22314313814911060bfc3d18223034a344c45648f7866224648e98627074e0eac8e2883f102612cc0ff88b30292220c17f87a3041e0ea4375844d040e1b8c27088c9130a25d44ae88e1043a069468988f692bb46e448d492d89de236a48cd1d30db60e9c1d591130965220e1d383ab238a220c22f892c900b0e941d58625092d1d8e1d483ab224e136c4a2882712f1136e11081a503a112be33e86ff0d4d0cc61d283a9066212bc0f684db0ffa0b5c3b18fd51d863f3c2148d0c8ec712bc0f684db0ffa0b74402835f023214cc296813f0a4a14dc46088dd0ec60b5c1d283ab24423af47e38605807a18123b1c21d074a0ea4260897d09c613b44b289791306069433e86f90ec645842dc86572135201625781ed09b61ff409f82dd05ae488441f83a7075647141d288b31f6d1ff6016801b028e204c48b44db86be14dc01683a907561ff416b88d5059a209c48c8805034a13f408c83a5074e0eac43f821f09b607443ae80db0e42127c473d221209920161c488e681b7201427e849b0946036a3fed221074a0e9c1d58fc709363f12257c331223d0d3e8d48d1e86630d7c29b802d0a4a0ea41d586010d86124c4bd86251242257416582cd104e0d3c48c867d0ffa0c5c19888af10c21bfc11384ae8ffb0eac1d4882712320cf441f89170ffa126c2349221074a0e9c1d48ff11dc63e8c8258f4b02fe00f40918b6722011ff649083ab0752209c48c867d067a0d7c1d2922120aa3e947738ff51e9a05fc88088af215e1ff44308771043644fc8b3495d92e625724bdc2df05b225724b9c5370a4a0e941d582df0c4a20fc335891712e6126c7e385bb1fad25ce33583a5074e3f142dd8fd292bb0e941d5895d12e6126c9108ebd1e4a3edc01e8be715621d2486487eb0eee497c2374973874a0e9c1d48fd11f8a3c9c75f8fb9008a154469b90eb156125761d283ab24423f1a4a8c3a50756236c4b38971092e08840d2883302322c62494c20d0de9247e31b830e921b04fc24b490983620d523fdc5511a61136e26d88e6824b049482b84251dd11fb6014801b01a11a863508ff68e5b1fec3f644db81aa21fa253c36710c107d691083a5074e413c0fa886104de09ac13090631fee) (ReplayFast.packedGroup 6 0x4403a88eb005a23b4383823d044223941b0837b05d60b9c08c8317087a0e5203ac23d04760ddc892401191ca23ec476840b11a20d9c110802d047a103403a87bd0ec200441758119023623ac1cd84db11e5046e89388ec802323ec20588d1081a00b41b788eb0866004419988aa8023004419488e8802323b411080750f6e1ea48b48d1f0cfe068c3dc883b0f7a1d843dd87a106ce1c1c43782a70552053421f811b03a61aa442a809f04fa15ec3c4862d00220944180443f91da088403a843d8f7a1d84893443391da088403a87bd0ec208f41748119224d103601688ed047a08e418b82e9027e22ac18f8319086623e2205c87b09de118447a402d91da103447d802d06ce0d8c468837511d500b620688e511f618044768707005a23441ba837911d6102c33f86a510ba1efc949823d062e050c1724433923e23a2016c40d11f61804476802d11e610cc257402d91da103447d86010e0e0e6c475867f005910ce42e87bf1065109e197891e86eb08f411d83751211103631088e4881716fc477440798be1eb468f440382860baa1cdc1bd07350f0e35686c90d55061e315814d0eb21e84422818718be198408c91d0876f153401c805b05e222f43c087d70e6a1f2c21c808708a60eda063c663018e12a21d8c0af22a90eae2b385450b090ea637f928f07250e9e1b28b50874b088c110821f13fd0e6e11e823b0d2a0d721c8c1cd0a290db64c38390866f117c198c451133d07d611384cf1185006e00d81f485ff09bc34042658e164b72118c7a50ee507b62c8868083af1c3c8df41c78706069492b41b18c6e0c4a06dc3850e02036a081c7170111040611392e481b71724694403f8dd612e2016d28f106500a61b782b505c9008e20187128037006c01184611119008e06d895f0037008c016803f0052006c0689273020100b6081802d036212f423088768363040c01680db004600a400d88c9097e135406840db89de036a083c36709ad040e06d84ef02060e9c1d283f304de0fd2081c813107e0bfc45c402d90c200b419b80db8fda008a016c5330a5a149429b80db11822604260897d09da13bc016898281b7036c48b41018a6e14940f584f31009036e01180bd020204fc06d84ed09c6447c2778981130625e430088dd0e06069433e822106ce0992080c0db24e64a3201fc097109100b629b85250a6614b446088dd04622602011c03f020e0eac1d2802d092e008c080898b097e10fc4644101820e00fc44a402d8046040c01686bf0201036e1d283ab01b5041e0118103005a00fc29285330b8e0f0c0818023005a149429985c70d7e12f41d283ab092e21fc0618106820700fc4b58461112100fe01184ed020200b401f84ed0046040401689711122240c37d84e312ce19f408184fd09de236c10f81a523121292081c0d511e100b61d283a70756040c01681b10856071c7734103874e0eac081839b08523c0424d8ef6838f126c77141b1874a0e9c1d483ab038d00b621984270059040e1d283a70756417c24d9050807f0e24478402d874e0ea41d58ef109363be2011c103107e204c01f81d7125a00b40118029003606c41b641d783ae07b217fc95f098225820f6c813005a008c014801b06da220c10e83a723a61bac1d483ab0966083c22682070dc613841c3883f12da259c4b1897109f6069437c867d1122240c06b8e3083af13b4409802d004600a400d836d107e06c64b584c112d900fe1d3810323a61bac1d483ab0966083c22682070dc613844418387102620fc8e2803f03da211c0d881d7038213d417f845b13150bfe1d483ab09c20a9426089750b9224d451a891a83db246408141b1874e474c37583a9075612cc107844d102606c40ebc8c9089e22fa0d8c3a7075612cc0d884c111c2246c0ff820706f246e20d8c3a723a61bac1d483ab0966083c226883f13161e8c4bb41038a6e1494299852d020606c417f898103ae25f494684c1118210f446e81ed081a447a0ebc9830df20d7c1d283a9075613bc27188dd12ca25e433e81a51132087c06181d704ca16e43008657092e426c16e891685ff040c1d283ab122e187424b82dd095a16444ad41b1874a0ea43628ee512c9040e0818860835310a481e4103820623740d489810362260c118803f05fe25e4271840a85ff0d9c1108703054a0bfc87883170cae458448b811905c90bfe0d2836704421ef43dc876110761d8c0e9919901f635ca118c36704421c0c260831f12fa43c427187bd0f7225944bc87610f6a20ec0d281d30efa10ac8cc41a98206237401f88610352260c0d8c4ed081506a6152891706ce0e941d5861d092e0b9c08c83170ec645f4878410389e613bc274898312f219f419b898312fa1bf429b85250a6614b40d4403f8a6e1494299852d06620bfc01f810311ba13cc4c184ef09d225f44bc86fd0cfa0cdc0d4c98109822304118813903e2447c10381b10c0206644a2831711322184116836303510cde2538916820700fc1d8810311b613cc4b84103807e0cdc1d8849d080e238408184bb11c5101e198803f066e0ec424e84710d3204e4251911f080e25b224ec02d004600a400d896b097a0db2238c8db046213a409c896b12ce447c0f886fd0cfa18040d886a7127e464442843b1866200fc19b849d076211c425184d5097a1444466898f027208c40f881b1093e)) (q (ReplayFast.packedGroup 6 0x8843dd87bd0f6e1ee433f81a30f421d843d4883b08fa0d2c13b8279100616fc2de910b173e0744300811900760ba463f833506660ca439c889f10ea220426991ca8033004406a80a506be00ac01080270032117c487837906de172c37d88d9071e24f410f90f303461ef43db87bf0f1a20a4018867f00220e2411e823923f607ec253849d1035133e3878449097308042864137843e04da253c627124a24aa252c0c3020d128e03b8c02837b06f434a836f2489127e072802e88ff0cac8c34473819e033413e443d834a2cfc86790f0884f155c02783eb077906062a781811a79000600080090245104e0228d212149102e29785730ae201ec01744039c5622f201ac03524a50e962ba93148037006c96242af80360aba1cdc01b0d190d0600d83408377006c0dd405f8036017a1cac01b0c610df600d915c86eb006c94b434d80364632197c01b24150c5600d91c285f3006c95242f780361fd217ac01b18ad0bc600d91cc8253006c094412d803604b2154c01b10cd01c600d8070854f006c34442a1803642820aec01b02b909f600d90a2805f006c017424d803614ea09ac36721e204d41e1424b841624a20d6c523035908ee1158398845f0d9c257422380f2191a0fcc22f08e502760b1809c83e7173c20941cf870e38c20d6c52b24e9069e01e876482ab0e1c6ac414d835a49f206ec0e5256d029605284f3014a13b406e815512a5037606e823d04760294892814c82ab08f411d80a5224a0374154814d88c209f206ec1f902aa037422d892a81bb055406e823d0476029489281a681bb00442e580dd0542055206ec23d047205347b582a703e6004413b81550476073c06a80dd073608e414b8eb3007a116c438871a839f42ec40682a2829b07cc008827702aa073c14d822305420bc485d87bd047a004412581cf09f20e240fd814d02a20bd47da824d052e3aec136826b007a3f0473285451a5a2a343b8845d10e21c4a126c23b0735088e008829b053a13e41c483470e0a0c020e7c22f0446235a0aac1f9126607cc008823d04760294892894704ee237c17b81a310e600441c4895311360e9412680d50f7a00c43b0874503f6073c079814d02aa054401a810285ef25a4061889a83f307e444d81f908be25a2178c23d0476029489282f1127a068c46c42f188ba0bc40d1887885e308f411d80a5224a22120fcc2a1084e08f411c816b223a116c1be832d213907ce0f981f912a6237c008889b21ca203412641f983e607e4150c461110d07e60fc846110f107e60088361034642ec3db878d0f520d3436782a101aa116c44741f3847a08ec0529125128e069e2308884814b0294451811b88be25ba052c1f305e20294115822710ea0ccc43e40a5847a08ec052867b0cfe0d5c442845f1279029617886ff03e60c5c1cc826d04d602941968333067223f408d887d0f6e1bfc008838900621dbc24f862b0c5e0be44bf40a585e21bfc0f9831707321edc136826b002202940d381f90b96004406a831707321ef41c482f70062116419781fb1162249c4978149029e11fc49842f7802203543db87bd071208f411c803108b21dbc0fd862702920c5449b8927125e18a42e6893083f3004411e82391102172c0b5840b084e225c4429261113d069e17886ff03e60c5c1cc80a50f761ef4136826b0022046c0d38875029a344c449887d066a227c0c3888b097e173444b41a787321edc00883890062127c3b7411b8b960042052c0110b9608f411d81a106aa07e40fb87b70f1a0bc437f81f304da09ac008838905460a843b78569014a069c317862902360dd41a38e6523361dfc17b43759246109c4a5411b86c6046c194892285ef00dc11f41a78f6e1e340fb8011054208f411d81a106aa225c17b8942814b1edc3c681f700220a8405282a3047a08ec0d0835505f221b44428363034e0d1c2198e64869300dc69942f98f6e1e340fb8011054208f411d81a106aa116417b893b0b9a250217bc363068e39947e080f10bb23aec14b8fc285e310f444341f38806241c17881f30806004411e823904761bfc08d887d122a08ac98884fd0b961ef43db878d05f2068417b8355061e0d2448042f9802221f406a8389047a08e417c839503f50bc6201891c83e7100c48e823d080608e40b584a305e20dd40f986ff02360e5c3db82f78f1a08f411d81a106aa00441c4887d11fa240487285cb0cfe0d1c3b7882905ee3ed2178c23d0472247408d8d511a2a35ac17888fc86eb100c48e84a3047a08e40b5840302360dd411088330f7a1edc3c682f980220e2411e887d11fa03542e581fb05460be417a8fb486eb100c251811b0dfe08f411c816b002221f447e88d32622172c1ba87b7093e47ec48044a38806241a24fc7b70f1a1ef41c480d5045620a424ec2fd03f511c637f9311106621e221fcd0d1fc510f622f894e880708f41728143080510ce01b8efc8237046c1ba836711a5109e11e8239084d10362f792391af5102e11e823904760d5c1aa86e322bd100e29385350476171c1cdd2b905310e560a4830c86fb08f411c816b0a72149c29a852f2246247c42943498c4e47ea180c34905f20bec43142a991be0d844a3427d910e22141b0887884a308ac972411b920e24741b1890080eb1c1c5cf402d86c619fc8b34011847a00b4008807511a20df420188e480eb) (ReplayFast.packedGroup 6 0x2141828de1041a368424d843704f230f2182c5050a02123c1828db70926339c02084851b5e03f4001850f0a8a1284123922719b61dc425f82d50fd6485c6aa4085891e0c142498ce70cd60212182c5c9091e35bc2498ce702fe0834001850f093908362478063196e43bc6d384851b5e010c28285071bc232146d04063890a123c6d780430a0a141c24985c919ce0c1403180850c3a37843358da11ade126c0bf8a5880c70c142e48493090a123c6d780430a0e0f146f08da10936018c10682df19ba2762106cce7017a14042828205041a07c46ca81cd148a2c2c2608b0880c71724242848f1b5e141c02183c51bc2368424d85050a020c142498ce70076018c6b7817f15622ab4552874d089e115c39e80c8878b1724247849319ce000c28783c51ade127632d84a0878b000c2878305090a123c6d7849319ce03f42e485010a0a15142508d4319b60b7c6ca4305890a123c6d7849319ce03f401d80630746084c102816f0332048c3a490c90eee1c4c10b82918e3e000a10bc48f0086141c6f08da100ca1822042c0030a1e191425040638142027c29240438086488463e848f0086324427e8ca080871bb403183170dbe02143398213040a067428085050a0e085c0c2909d2442010c6e584910c0a2ab42278aa4808748842a791e31a02002424e805d244e000c6318043092233a210bc08500c600dc18b8e250a9e48841238db70ef212443a884f919ea00048f1411b8bca046a042c48f244236dc2428063006e124c24792211b5e0214673873321922ac2042c64f0cda318a031c21700c613640428db7192200dc2818507078a0a4466380f1060a37ac94384191c3e026c0648b39227d0c1607883c50a0e123c5098e25086e153c6a58c4e852313640428db7192200dc877848f252a120c6f584911c4a37fc1d08cf50a9e179407e82911c3e0c1428e8dd90086091c00187710a1e1daa28ec4d9077e129e13683f88523153c1d0803705210f1601b9295091e120c7128dff0a9e0e8c2f2841f198e43bc6f58491084633d470f80fd05230a446a485a3014e43543b884330ed61c4c1e28c4e883f140c2838431084a387c9428dea810b32441d6855107ea0efc6278d4b1a1a03c466385030a0e108420f406380c6129c04284fd8a9e12442418c6b191601042f280fd09fa11bc24d8c810086182a27ec5010a061fcc3f58753106e435c67692ec894f32842478085a44231f2031c217010a129c2e784fd0ae602142e7860f0a0a018c557817d0a39018e302859700c51816241848f1c22341407e849b006e05f431644fd842e021425385cf09fa12fc302861b0906123c7088d0501fa126c01b862d824630fc3a580ed0b79186e10b84a7010a173c27e84bf00c6181624382e10922384424d860489fb02142e7860f0a02141427e8aad02fa14742b9c2e10ae51476682848f0a3913f604285cf0c1e1404282850709822a94227909c80c713f4136806289fb372c68284970aa2448495084fc8c1f084c10292ea8b9f084c2808505040a276466d8197092615ce2488572894f085c04282130a02141410284a713b2336c0cb8491042e021425389d90ca6000c282850119b6153c0b78d0104ce173a253c4a7042d182e001850f0ca634ca2e7d2211a35129e25380370a9e091c3bb882d0a5a181a2cbd22102fa339a28ed22119cd144e07d9226894f141428185130bbe179c2f284a70a3a05f468085970902120c07a912108f9165e253851d02fa00dc6938dd304ce345c0014085866a021228ec5050a061db2253c48705a63572042c6450a3a19ac01b80850ae6488423e9202810b010c0428491094e3412042c0850bca124424184a719e102162a78037042608143038837107a42c43a88735100212440cb85970e8614040be800114b6118404245978b9e05f42cb45cf99d2017424d83c908aa130a28ec6df0dda19bc28e817d00c51366280850723e5085e2e78c770c1613641068217042608146be460b806e182c6b7860f0e66432424192251af1183e01b85bd1baa3592305c551227635e424292a11b1e182c6a745cf8c1e3382031c00300c6173c696460f892248846b7460b8a9a44ba27cc18509f118261338d1a8a5b194c29646059b9632842f78c3e8c07194c1d545ef806e473c48885bc8b9f19d42de45c9891e36da2dec0372649167e4d289a10976269a2cdc013231515ee02480970e9d15ce9108dca8ad31d4c3f0453b995237c229cc5050a0e14de2b883e88a6b126c2938d45242d13e610b8213040a083427c45338092051a206c33f081914b613680028a4f126c38e444181e21102292cda72562350228ac2410eee1dd441687cf0a23182428c87ee89fb03ec6b344f99afa32440bd8cf489b305f40bf8c7689af016c01a410380b2040a250c0411a6510ee24d8437094210ec40384d8868b0d145a544d58e562eda269c7350069129e1098501040a141c08c817d032e037a24ec05b00ba1d6a23ec5e50bce11c66d792a11aa90e3e91d8a3d06c628fa1a5c61b0c1e093213cc4bd1ac509de2f385470d4616643048837215e1e6434841d181c60394096411b8aa21b9a010c2cf05960b4494040198b964a72008c0a500220064451837b10f9006600880a500320dec08d401988be243a008c0a506be004411e801910da21f437d888706f20dbc43c8471110a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f365998abb06ca2c723e4cecb084a401a0e2c1c51ff1072e0e59065085e3c123e1c42d0842402a0c9c1b503250df6915837c8f5b48847fb45e9863e0c6c53745a18bd216823d2cfed085a3f8a0c9c0a503260d6a3d1c11301891e7615e83568f173fdc3948f348f1306d41aa478785760d523c0d0411cfa44c481841938506064c1ac43a7874e2d0a3bfc18308ce1e2a3b7c27d09691db65d28ae106ca2f7a3b5cac716920d9c5ae45c18b8208123b2c39526051d8e1ca866f0d5e081205bc0b708311d762118e868eb708841cc43939a1a39e21a0c703072504ee3718340825704ec095802e8ea710b42188ed2842701b4109474d8a520f9a3a4c20701760a823a3c48f07e51d0e212903886e30bac1b882ce8d230ad4348416182c2156c39481968e7300741f446b38c7a15fa0b2c1650d6519d631e86748e570b641d947278aa2377a2d1c3d7005d029e2d180a7086e1f74204415d82ba00bc08481988e37017402d8f7a8e2f4bf453647138e26376a2aec55d07791c4e21590988e1315bc3214705871e292a37ec6fd152a298c18d8a7a8dfb43a418c831f17291bd654b8a7b1482041c548447ba46211ec45b8a7c88f711ec8b6463f82fe0614724463b8c7e18ea376c20304220652359c477096519ae2aa86b307810d761ae868f0cd51b9e37586dd0ce51b7e3478693055d045608a90d8868316dc1a04133826600ba365c68f06b91ab637186ac8cdf0e5433746c58dde084497180a28d5b16dc31746958d2a3b5a355c63304b905b600e816c8d4f3c0c32a8f068d3b000c1f343058e160c12348c32b22ad1a3608b802e8d13169c347824c8b83170431e824c8b9f173c5fa467587aa15fa2d0cb8b0b422fc2338cb8317a6472453d422984522662335c6930499198624c90ec8b93172472b817f1d35191e8e387468c7f397c71b817f1c8518ee72f8e3a8c633b2c3298ecc88f711ec18e8b848c5f18fc31d824c8b3f1fc42cf462d8c5629a22d8c5b10409186e24784ac8c1f20b469e416d804a05b20aac1a502a9168618e8a848b2f16840c285968c13182430790490cae4102307c6550cb64112305c3950ce118267f78feb0ca63fa2302c5c9202914e685c8ee484cb14e437182648b9f2e3c18e8a888a3b147476e45c9830a05ec7b045a19c9a05fc73e459782f63d122c3ce6d25be3fa22bbce6302f63c72138c24900da09c41848401049915ce2418e7a8a73186438586c68a5b07940ee80c48a4b0aec01742c58ab62eb20c9c2c5049906360c9818d0189147632a8ee08a1f4abc164816309f9141e0ae90a68a0b277c507831b13e9122624484b2807700ec3a8874110d5140e3c3823e8a032f9418c8b9c89fb06c4189856f0b2513e624884831e6513de2a5854f1ed1136613e84b2898700f436544a3816e02cc148418f88b22f320c5c1b9025306d401740d1809a062c0c7839f025203440ec8216893b02dc20e447d8aa6482223dc319063e2e62238c38d02be0312236c341234d04a6008839f009a04a4068444f846a05840cc4441807210bc220443b816a031217cc32905f1000e00184a2874b000c1d2441f80064c6a073c00301cd1006001879c87c7000c3f443c5800616821e0c00326250e7e0019278860b000c98f429180061c9a13cc003199909c6001917084d3000c8d9421980062b2a10bc00310c9084e001857680e3000c038420d8006430a084c0030211081600186f4818b000c10c40638006076470240438a8220e4303402389822fb2001d221018a1b7c01186ed00c6010c655866f000614042839295041a018c021848307c6008c1028de6818b084c14b80c48427018c02180c519560f8c6ec85070a064a146f584370006008c71286df0dda19bc2808cc7083e30846118655051e2f52062c0c500c6010c65586df00461bb433780030a02141c2ec8e35041b194c8d7420589363842062c063008632ac00185d91c3d018e0318db6810b073406240638046010c36f85010a0a1bb40318085221e19cc138866e810b008c6e580850cae14b46b740858046084c36f82050dda021433991d9033102160118063041a141c2828043250636846e5847d18b6140c0c8849719ce1194238821716b22d5c5aa80851691085e01180430322125c232847119ce018c10685070a0a4a0c6d08dcb08fa316c10982050a0647f46048c13181e2f4c042c0850e1203ec27b88370f320acc0d586850875083636f85010dda305c23d8b5a80c7010c04b806300461b7c28085050dda141c1068c3d155212fc62385910cdd083603180231b9611f402186df0a02140c1068da1253e01bc29c85610b0e000c2a086531312181c62a88370ed610046d385d9250e3712106c063086e369c958928721de35046e28cb70862141428080231b9611f42a3859912b20e7c3038837107a1dac40083c10985018e03184550a0e010c36f80230dda19bc6f08da10c8a372c23e82691a3610e43ea882d010b153c30340638a02141c22a9295097646d4611402380460214109820509260662011c08502de12142478daf0086064467380fd008237c486487770522123c0218db7010a0644673816f090a36bc07e8df10e921fac0208063196e43bc6d383a30a0a141c6f08da10936047c2368d5505aa2dac10b8022810b123c0318cb721de369c2428daf0086140428285071b6e) (q (ReplayFast.packedGroup 6 0x134633a85c088cb2d7c22c89d0835306a48154455a4424092219c0cd019e00ba038c24900da01c21e3cb4516920d8456341f1900a203c21941cf841208040f841ada5a21c8c24b402d84da06b40e7826b07f600b4277888f11f2117c4fa836713650e9e44788f908be26ba1d1cbd506ce2bd206dc62b01b5073e136802d07461c3c0e78667001a216a1d1c26d035a09ac14a80a5052e20e42ce81cf233a0b5417083c706c6219c9108e791f7e320c79e41cf84d60a5414b836304be48848128d2324423de40e7902a86c7488481342bf88aa11844fc414d8e5a0e9c561402d91fa06b415f826b052a0a3414b825f005a17c416a82e1216e121447c909525220e8c1b18906805b17fc35a88fd035a0afc1468295052e0c5c2ce85b9005a050c274814d05d6125c10d820108ca48b48d8867b0dca23e48f9909525221bfc224839907fa1ef43da84d118221174505402d947613d4940890711f200b494846b5865223f22ffc33311f9153622c8be288170d54103840a893f117c4d2818713c110ce22f845114450e8e432842f1e7a3de48118f9f1cf203f41d1843288eb0a3c23089f6882b153447b437188be28da0a6c14d06e10f6e071849e835b09b414a80a50b8617143b286bf09da09b412f85c30b8a0a54052831711fa0ccc15f91f30d6a1af420a910f11d606b400d82f707b506b60d684750bfd0afe13682be91fb09ac47e89048d671e8c1e243db87b61aca487c2130035243647584b4920f27a42308bb0920b273c2308b5a835306a477048f991f23002481c9cf1203117c5a948fd84da0fea219c09f0865222e2b783e286cb2ee457d8365187121969108ed2801b48840064685a442219227dc83924120e6a1d4c363075110564459291051e10520e7c65325dd06ae5f78ba9150a2e2c5f88b2109f606ac34281ce91f715442a7854520d5073e06a85cb039d23e622f8a1091ef027c22048f59a1a40aa479cc1f08b2285a33ac6e50ce923c60788ed291df3a9c2148f4091db42d445e4535a04a3de480f8fbf0a6a408a475c6e30dd61bbc2e0449d8b52127244bc89710790d4e05c8353050d1a4615a86910dc60d5a474cbdb25ee2be23f0c6930fc10e6e1cd84e091cf10b421190208c87195c32d8f0a863727645a6831b1679086610c88b30c85239611a930e91c70a9c36348e197222f2c18d8bfe91bf27dc50e8367136910ee317914e881749741aa8209081502c6058843a91bb343400646438432190a46dca0515162f2c5fd822522c918d631a867691b30c745bd48d79da210bc7fe473983e61ce2469ca1b13ee0c7c4ce40e58892225407283e682d305a44694749841e4bd43a448d5969229544ec48d381ca4af2468d2bf1399233e49c8ad1147e0c7457448cd841e1d22059c0b3018923265ed92a91869231e4ec8b4d063e296a0ecc13103b2000c0174525a5f614941ab48c3a5f60d5c15d835b005e081c104807a9183490492c461f8c22187c1264725859e48b439248bf935e287245cca75153629945308a42916f0a0c96348b385060932457c2e71bc60bb2038c12f00e122b607588c48eff0a243bf47c38f86231c7fd47058a9211021c7c38f0e0a2a241b08a788f3b2b743ce48aba012194c80643278cae2762118c3270462091a454c4e3083922964ce84591531228e9108fe29143080c108819c90d30804434489f827a0dd244ecd0d1ff1226e6868ff68fff18bc1894643a2d609321d2c205074a190a2d9c62f061d16be2d785b3041904ce0a281328c6318c47684733877600ba263c7330ffe131a44cc7a30599225e22f845b13ad225617b844491270f141678523259121b64368af4912310bc814479d8f3a2eac1b28bf482534ad40948354911f30045e5836715d522365dd8bdf06c22bf2445cbfd051e2f2a443d1f916b9100e24d8402910b410c2ec904091072f6c5db8363186d22064fb845917a921fe20085ea90fb00f4977487b97ae29f425f8bdc90f3053c0e348778a9e424243ad0b108711d0e3a18edc90e73a9c2128f4090e3308c60e84bf153121be5718add10da1c1425f8afe90db0d9c5e0486b96962b241b38b68835b0b4c0d647638b861d8a433d2ad2419219681084251da51e7656e8ae889772a0425d8a8683cf081c3ce41df83ce077c06244d589aa30ba356c6eb0d5921862cf909c90bb147c89c47a382221e8a33ac675054d106e387841a90b7100442848558b621072429c6830d7e1482428c6170be116c62d685b0900b203c40248498a4217c2423c45f08a2274a378c10d25b5111e22384450402083c378483f933a118454f483d93a211845b248398a3e31ca2cfc45f0b3d201e02288068c171c2c30548378ca63ff23b1c5c50ec5204e944849686a30d44406ce0d059d201e01e80411d51201650c84591841133693884cd03051d8e385876290072df41b08ad28ffb112493147f58c5e0df23f9c2a106191fc661c8bdd06ce2bea2cec5310b391fb64ce8a1b097e2852240c49709c612023f4d22120c51f8615a83568f3b07fc0f841c78442071a02fc0a500bd110e2a5844280cf0c7c03341ad8a6206b2347c68f0f391f7604a80910faf004401742138492084a1c5c21f11ed071e27d81c6870f0e1c1c5439180820e42033c4bf00cd0bc691582f088af1f5c22b8c2309822a623ebc99d0982286a250c5670941) (ReplayFast.packedGroup 6 0x6a443281c508f610fa0e2c42f06da3f8a0d4c1a908f6226c44e87f10b7620da0d4c21b038a235c00585bb0ca63b1c43e8f70820b12441fd81090352121c248859b11820084276859d107200442f582f508fa169c2d581050db60fd41f290d307d211241318b7487cb38245278357029a3e5c7f78e6d1fc61054762410589da11f4008859d05ea04240d484870922166c460802110720414869850d07ea080456643d588be264a082c5eb0b56169c23e8487092216747048a4f06ae05346b48fb51fce3fbc7f28fe31d8a199c2f381050cc21fea1d1c8ab200d0db64f180c3119d06a60d486db00420424276859d1072004424883fb07ea17ac23e83bf0b560db455a837507d207cc099437584c644b21b6c6dd0db60044457909722d645542438207041212d4099844900aa0db422a868510e10db61ac847b02b10d66155821b88be278a0d4c49107f6124401082e7021a0a94276859d1b06046408488390022163c43f82f508fa143410d81fd0402086422488930c820a5c0d4879d10ce23dc22a868522a619ec3f641a983520aac44d843f10de1164407433ba4423fdc7f88f7108063fd20d4c1a9066221c422a4331871e0c7c3b641a98352117c06941a988aa195c0d4432ba4ba065e0a6860913b104262f98097046a13b42ce8021033621a445090ff021249cc16592d30db20d640a680970336067400889d90c12163c2f592090b560a5c44f416b9eba10947584161a26612c20aac3d5096100860d584ef0041034e50189af13e60d844dd402181a6008419a8902804300b4069855b175a1ca40d5802109da0ebc964883902aa08d40b0910509d6454434e844d08c90556016855b052a06ac06983bd002e0084276859d1072171c96483af00260a3419d825f02aa05ac66c82cd07ca45ec8b54155802203942324021805a034c2ad83bd175a1ca40d5829509da171c2ce85a700420cac882815480430ca40d5802d0ab60a540698729077a13b41d785c70b4e16e414b828d175a4b2441c859d0042004c474916b0412241c22483e481b74b2c10f8a488043004c1f3819706520bac136801700420cc447c88db08be036c3c04331911e4be422f88f906ce27d20cbc44d065208240aac8b711d1036e06d8ee1084a40f2069c297051a034c008802d09a20ebc1dd8375035609ac248819681a71344016855b25920ebc06981ab02aa133c2324155805a034c19d81550906434a0aac28d01a60a5c01684d1075e0c5c14a826b04da16e41988155026b27643b2836d0e86117c32989cd026a26b21b6cb71097e297a198c1551cfa3b6c81b8fa101e224420aac8d108be21aa069c33301a5036e48a86530e85034e01684d1075e06ac1468295052e00442ad85b9062e4b242e385a701a64a048b592fb03fa08248eb850d089209ac13686f70db60fe41dd8483077e14943b7805502b2036c22f88711cfa03c476d40db82b2036c4ce92cb02a9036e19892cb01b505660ac845f06da11641d141598f524b2c46f80db922a244c33c815281a70cd419484d104da09ac1fc802d0b3a06ac14a85b9062e034c27184910b9a0bac15287250db6143410d8159066e036c22f88f306da45942038bdc86db116461240db81b623cc50e916513ed036e48a80db114a247a0acc4d502b2116422f886d15c5056645f89af01b505560aa839713f2114444041558f761ee43fb883b02aa23cc8cc8a1c82ab2454254891281a7156c2ce83bf10724b241d785b90922138c17582a5059e007c1f4844901a619bc0ac92cb02aa0db4203845f17b9101e22f892086db00c41c1836d0f761ef43d08761080e2b545e291eb236e07ea203c7bb0f421fdc2548c5f08be2e5a0aad2cb02aa229450089e71362101c4ee48a5a2ca459c33f89ee82b30564452845f117105664d08995135226644d1899102b2071a337c38f0f3a4b2c337845f12424b94401c8030f761e8462f4921970a2b845ef8407174923a600b8051179122964c3821f147d1ea64d4899906ce2642337c9af02a90cde19b88a489ab245488c44d189da06aa23ac2150de611220d5c1ab0b8106be1e885d1088902ee0d780ba835706ac01683af052a0a5c2ad8491174e4b242d38475093f11240f844758412073c95141ab84da170c008802d0ab61af4337889704d609b41fc802d0922097c2e1828d052a00442ad831706520ccc17582a509a22b9c899868f10c213cc23a91a50e0228ec273849f25ca06ac4ff449f94761c043dd87b7093e1ea447484d488eb116c23a44d18d7a170c008802d0ab613442fc83e3234a028c2cf895889a31344108922f1219247e4d889fd228a27e20aac9bb13ca28cc0aa8a2e8f4708d43d1491d87b6246e17b84489233335c2044917922612fc48ac45f08a22892489c45f08a2287a488c425034d21c63f6845910e1241e24188fd896212cc423c6db2225065e11a819688cb211c23248f7977e11644f8486793721164582485b8a9e3402407c80f097e26dc4fd836113d9203e4cb899906c22642402c70d25a51d964ec8b61097e295a1b8c45b06e11cb61ed844a873706ec1cd45f98af217e2179c2f304811ad607890cc8cf7116462546759e7a05f473c406793ee286c0338a1483b307840ec42bf857e27fa333c59d0e1221fa2ffc6af0d6e0f0206dc9e5144e27cc06d8a328b83425422f845b1419))) (q (q (ReplayFast.packedGroup 6 0x29041b38a7a881b155c1de40ff81fe0ef2203ccaf1d1d100e2ba92d888032bcc5e98c13020e306a1fdc5650ad63e321f4c56704a90f96142829887a31b7437286c6878f1b3432f43858ed6446c1e3419f8aa2067a19dd0b706750d9607d8d42816f137c05b43598e26210a0adc47f0332056c0c443558b32103219dc68f049907e6123927f10ed04960fc8124866307e4198822513fd0cc60fc812515090afe4fb828f143109de314862c84371d4c10d423b885a3912116c75d1d1908a63e8874a8437224476f41b98372409a105c14322a906e68358fcb1f5209dc8344159804a11dc3b74153857e11842a64125845a08a208bc987147d042e5338a7e82130a5403d40dd805e121408b40c79e8e3c6c7268ea70a8a1ad203dc07b012b00b4247802080f7025406e83ed04de031c340874700f5031e063885300f5037604a80dd03da123c03d41058e6a002404440dd8022031c03d88490b86187c105858b04e5031e04a848f06a502ee131826107f5025619883550c42025413782630b020d542f885a70662041493985592412167441c8297051a16e40088493090a0b9402980bb018e11ec44d88a3021214940dc88c300aa01dc06e83d7077e0562084c47b054a0b3c088815309de0d943e688bf071e172c11288351241031e2c0801105de44b43a483e1013a042444d88a302a60cec43d87ed09de0efc56e870708b20e3c48e80c718390426469810b0212118427788c881770a5c04a826f06aa04142498331090a098c939855924120d6489683e1024a086c15580bb070a48840bf902301fa14ea10dc4ef0b3d02ee3ce838f01a60c7c25f863b01862b9204ac3550be2169c19881050ab248242ce8297051a00441fd82610122025429280ba8327159c0d840bba4e6124c24282e5054a064c05d847b059e226c451889d0222054c2778365071e22fc32c8921100608ea0a9d09d110612cc1e78456817744b404e87dd0176054c90681f310e1064e172927307a20b3c07a821b1146064c13d92211a863cb21e8d12d013a1f7405d81530d0902ee0e780ba8737124c0cd433186aa214c082c3550c3a04120d8c545104a1612082c3d1012a02441308591242a00443af8763221a0d542ac8297051a20e42f8859d241206c408290b7073613bc19884cf029a0fa424292210a690e6e3af839a836323340d8439b8ab2482441c8011090a124c1cd84f5039e079c36887fc87a316441fd438591de3cf21aac07b06a71644256420b8c221abc35b890e835b06b428040638416018a158c6a305610d4605a835082ab18f40aa434d8b6a0d4a198c70f0c690cae34988b686030e14180431d8df2197218ac5f70a1d061e18e818686171bf4338413b8dd604ea160c6bb0cd509c611e827080c707f403142b18a8e145212dc2211189071618b86468377162c12641b98d1246c20d6c31f170d06ae01e8502828300546ba4131828204c4017405f8466017a0d4c4612585065e12482728327488476340b3893a02cc158407b8042065c0c9814300f5065e176819380f613bc44b41618db623aa08dc8c7132611741a240db8c5e093417b858b04b20f442bf407b80f6036c44b407b81b606ac176849101b601ec3888297051a06ac2ce8d8305da0b9c0868011023649cc11b814502c2024413087dd09ea121c0dd84fb03261b8c18580b309c1064e18988cd09ba10442e9820482c30b9c0a2859d1b061c4441c816104e6163c43f92090616004427a8487073603740f8416184c60fea08dc0db00f60a340d5859d05da0b9c08682cf250213d203dc0db03560bb424885c50b86036c0d582ed00220a3414b814500f60e34309862f069a006c46684e707c61744942407b81b606ac1768145051a49cc2e285c305ce04340088687026a046c91691c1222a1494103820901220f6412d807a823708dc34c80110d7a046c430890d11d6081c107821102c24454359411ba02e3fdc08d900e826b168423d845d13c50456317834c8217234c1c98d0d11e10426198879c81b7008406d82ed09da042c0cb810904c244b409a81150ab60ebc1f692c9032504d619591950fb904562718812821313b401080db05da065c146810913b20fec3048ba7216e0532084c10b032e008413982570b7213b408480db05da0a5c1c6859d00220c241fd83af174e10040d481ad029a0b347f48115026906b616090970e6506a61ea8344832f09bc276810b0042036c1768263032e0c3c423830c832f44b42f585ab0b1e00440cb82c1250245ac409820903720eec1f58315005d065e23e80110b3a0bd4166885f022613ec40983eb03271114232410b8042036c176810909da293c085826f051a064c19589d90fba18243c4814c8327167416582c9036a06b48b58ba68217008408582731a0e0fe2085c02105da167441c858f0bd6169c2d58263020a42dc0a685871ede3fbc42d8e6c820b0b2c0c982c881b7036c0828021021213b42bd853302160a341378355032d036e24881050122008408484ed00220b9c0868133090e138c137829704c206a415a90d302a61824432845506c607143f68c2b15f630e45ee8c3101b622b20e2c42f007a4bbc7bc415380fa034c3ce838f0e024b2c1f983bf08be0cc43e6889b113a21ec01881530b9608ec3268c2d218a2ed20d4c10900420b9c276859d1072004416792fb0d12) (ReplayFast.packedGroup 6 0x33dc649850302fa028a268c00d0de608541f68116832f0a5c0848197199e13442ec8cc889a3065c268806d014609b465881850a05065e268806d00b600cc084819704da03c404380ed0ee613c489f8e2689e301b402d9218832f131c00686f3042a065c1f5844b03e1065e268807d032d134600684d107d60fb4649810909d7176464c44d1842a1bcc08bc44b098e07c2059c0b32596045a263c6e1040614320cbc19700d91276383875a82ef05dc0b888628817088492643c78d46151c28841b5836a102a151c5cb05450e5636483c68043170c052849d004201ac05285c30aa609b41ca91dc8043154c39482c50dde08442768483096a13ac051910f0042483a24ec5530e520b14428861f093a09b42b886ed09da1b1224ec85109fd11d6218847486ab152c1aa44758a9611d42488eac88eb3c0c23a848f1e1511d6404815709063bfa1a8c42306a104160208809244e04143bc4465890640fa1b9c54b06e5105e241908487c70bbc12e43dfa1621fac1e483ff08d50e4e3b390d305950dce0ab880880c7465c5c6814300c50d4636b835109223d6a1a8d07f0082108c36b848f2106151c1238157090641ea0abc777105a1de402085e502ae105a132c36f04c906ee30c81ba80c70e0403140398072193a0acc01702b103461c080d0868f012c2804331875a201a0dac1b50f0d049619885090249044e089835086030d1c18040e585ee0392094c36f02510c562aa831483b301340ec4219814a0862132c0a50a49092e4768438843b343476341bb866a0dec13241af8e1e19dc20d86aa82db0ca401441518d463d82071c58f037502fe38086fb183502ce10e821f0442266200cc22b003101860848b53052e17141bd809500c21ca49804061812a13445758bcb140a08ac1c1870712ae0dec05285c50b8602cc06080bf02da11649888bf70f7a1edc146878d164e03542e5803101e220a41c9824901c62ebc0d181fb029201843ff8b9102a2343a071c37b014a1a3c1b9928100361274071416d851a0dec05285c5048a1a3c1b992810412127448d845c816728141bd80a50b8a2374146846117fa117438684f102da0914345868f06e64a0400d82f703fa092c2bc80b282db3434769410189521fe4080412d852a0bb2071c0e30ba211142bc847507c5038e2e8844901c6083c100844507be06bc135816d02e60664297812c82db06bc28f85d1088a1124100826b175a3b942b8816d23ae1a0441e43fd8e0e1bec5ef416d8ba211142bc847502da0f8e1f1883882db05b40d783fd0a3e2eb47728b5287fb174422283df035e1124071847502e6011c0a580d104d614bc283416d8ba211142b883df0892038c0d784750a5e05b40b9804702960ccc068850682db147c5d68ee50a52083c100852f022a09ac1fe847b1a1a05b21fec12b0331099e2168d0c82d715340b5826d02d609bc72c826707d63d6402e8f631e7606141fe84f708c90ff62bf816b04ce0fac7ac826f1cb201741fe43e7806e090c6a5877108b221d2133c16b04de39646378eb101e2155c1de80130a2a017402d8f591e2e15c41f382670b26126479d86451ec60614263808a8a2b05ac1378e5918de3ac41fec0f10cf105ae0b58e591ece01ec2b5416b9ece145411c85a11ed2162c18b855b02d63d742d483af052a182c17689d90cb63d8a0b5c5a11ed205ac1468f2082d70ff47b38d2d0ef21d042ba8eb101e205ac1b0458b8b163cea2d0c5d91ecd166e32d8185104515d62ba8f668b17097c28a457f852e3ac203dc29500f60b122bdc05b08be486228acf1700b615d428a8eb08aeb0a5c2b5c5d91ed115369108f548a5b03c438a406b8aa64a2c2c9888b107101a60b98b8d00d201ac296453b949e11ec925836c861b059c186453582b21b8c37585b702c114ce37d870706d510ee12c843a89ff15642ff4361807a31fa0b6cffb0bb23fe2058c16d01610916122888d06c227dc230853486c313fc1b085328a6b13b45ed4533848a22344f5846109da2eda27fc245111a13fc2768af884cb12e413244ff88c226d2122c24515b22b82122c36709fd01fe004807f0489140e2a58d0089f7088c8a444df8a9e438a26ac4d51eda137c7ef84fb1cd6016c2818ec30a2b03c490c450f80b615146e685671a5a34041a4877102fa1e6c8cd8c5f0c56176c3cf44fb89f600f476185038a060a5c7f0450389be17647ef450180de0fb404c44fb84d63ef426a8f6d09be3f7c2b38d330cb63f6a27ac42f01e21c9a26fc4df09f63f3c27a8d0c89f7124426f44f5884210bc7ea85dd1d85138626187410ef247b226fcf29008213547b6826d04de3ef4735817b09bb34942de44d589aa098473544d589ba097c26a8fbc89bb098c7ef8ec3052e17647f044d581e2098c7ef8d2d0ef21cd47ed81850115085e5bc882883c31d040d940638b3601a4009806303c2085a239c0a508e6079a268c14325fd12e6052870b0b121634471444783e20f3c22344b3a34e05642d144b183522f6a0fbc6db102d074e381865e81e708ac07940eb83ee03ac0e9408d896202320c7c18f13e902361e7808d0972112a258c3cf0dba1bac65e447d8dd23e1213fc59904fd0d3e1a7883285e7153c179431986322cea059c4450896083c0594465806e478222eca0508b22fda1fdc3fb1f1241ca22bc051263110561dd80528823)) (q (ReplayFast.packedGroup 6 0x27c042878a877f125400241e38f5a00140be81dba44239ba062c1db03c603121d7ca7d154610f454e42798d2e09e21c2c041246e0222198c0d7061a2f3422989f4861b0c345038a0b142226cc08383ff06ce10c4369430d88a62bb460284a51815035e5fb8a8b022e2fec5e58a0517f2300406b887884e3118461b423d9f023a0c2879048823f0efc186411d866e245c4384033852609b429f4009a44e1de400484d280430474308859c800b09c421a80211d4a00cc28f8f2d000a3cc42138f2f18de0fc4725805d1e6a013c24784f902d6126c2f283c90faa42b408f846b08de3c8c26580f5047a1d542d6872c84e30084752851f1e5a001479880af083213a42724005800a147c796803300423a94637848319560fac79a8f331c963cbc02e843709360f243e987df246614ea002c51f1e5a00cc0108ea5009e32ac20684f91c963cd41f5848f1e5e05ac02e8437093617941e483df0faa1dc4856846f000a4352019cf3700423a9428f8f2d091e142c0b540218042392c1988f390066176479b4033804209bc72540218042078479c40218a3e3cb40198f3701e2098c787805b26421cc439e8271075e0a54084802084e303c4798842506c214f2019c07d0b0209cc28f8f2d0bb23ce42ad80f10066150c21284511e6211e42d492091e5e0a543e384f30d7a4bfc084857d1a0e100c79582710709150e2a285d91e721ad429e451f84ce3ce41988e4b051a0a5c78c8ea50883027c2a88440866304241378f37058a3cb42a182970662487221dc0110a3e14a421d453d851a3c6229dc28b1e31142e2c08f350526180417686011e6e12b448541e181e2152c87a87150ef2001c0f043bf92aa0c7c46c430d961e2eaa0c6c2570619045e29d8ae1022e0efc5214117831a13b408b8afc89531b7c88643bf95d649cc564418d95f6063419a8ac8831b2bec57585910d022b2208bc7010c8a045c113831f25ca1ef4397850b15f1045e575822715f60c7c97287bb0fee1d640c68581022e2bdc70c84a900fa0efc1fc418d844e0c7c97287bb108a1bec3318af7022f02340c6410f8df6043c42281170cbe216436a8830821f1bec4178857021d14ee4da846115f104162a08104849f194c02088091a661ddc28b882d049d14be3df84f0896f112c10784b68a4b12fc5fc43c5802a00741e280988a2b434c39244bd82fa14f2031c0d100c512ee3bb851921b911c601b8d5a819f033c0294177846a11c2011cbeb097612f40114031806205da180c031060114460188862863b00c418e438780620e1a280c03123f513fe018881483f700c40fd44f780621c82278c031103511f60188818883f221c484876a85eb042408ec11d0d82107c05282f4823b047441c847c883f107c357820c88fb0bd42aa884f08fa0932275c559241111f62d3820c82af153c0ab442d89c62f621e0c42d08f909a613483c089a31b9431c8448898f3a0404444b58df62dda23cd26f00ba3532205c70308f2102a251c54b0e32090a0fcc71f03f110b6217842d1d7106364da845915e90036006818c81630034058441f801a13fa034c00d00d101ae006806a878b003425141d9801a07621d2c00d07490f060068898873f00342d7439d801a21520efc00d03bd0e5600685b082bb00340ae42c1801a0b02001c00d00050e36006841e81cf00340734381801a0f1218cc00d07810abe006839e852300341484279801a09e2106c00d041908160068204818b003406242a982120a6211cd2212051085610f822113ed084e18c8b4a842308d415442038ab208e42fb92d1049a1abc35b82128367042465341ad81a6117c1224199801a1afc2aa81990d05067630682ae8333042496488390b4e0834427402d83323d1c13181991e8e488479e819d005a3d242a58f1104de393421383e71e7d06760cc8f471d4e06740168f49227e1de43a0802d1e9206cc003854b0a59066601685d91e91031e9118dd5097e49aa016c02d1e8e06647268d2d0ef21f2c1468297021206b406388730b8213b41d741ad873a3cf20ccc02d1e8e151414b8ea7007a09ac084826104863cac7888773103e0b1479e8a2d1e8900b613781991e7a0a5c1988551005a3cac72682430ef21cd41318f1100723d120cec26f1c990666247826f1c9a098c788805b02d63d148ad826d1e55065601083ae822f0e5435240a3801a1e8c921406d811e024c0c5400d870201b40ca8117001a084437082030dde19dc24184b501460664263910e832f19540b5406d8bea065c036826b193901b60ca8e2d1a5a1de439a806d00b60e0427b816a832f06740ca81ad04d6324c01b8243033a00340ca8491090633dc0cb80a2835b09ac0368567035a028c3298348835b0e040368c690942194c051419d832a1514656419782ae38020cac26d033a152c0cb800d07020654651848f192e120c66980a302ae32fa0cac381033a00340ca8cdf091e120c6c580a306e635da0cac26f0422080c0ca8214833b09b40d68d87032e333c13782110406067410ac00d0dc20e34377848f092219cc29d41ad84da045c00686e10dde0a540108ba70196123c3394197801a155c08b90c0821706b40858aaa822f065c00682150de60fac08b4197832e134427884eb032e01b427884d1070248d411f87790e6a016c2ec8cfd09ef00d405144f1832e13441c0806d1c4e) (ReplayFast.packedGroup 6 0x114c2c98199010e0f3c072800b015a4274136807508a615c40cc80e5015a09bc0ed80270aaa021c0f9824d0736002c0128015024613bc30a817d028e0012072c0750aaa15c4043839b04da009c0f98263049a17dc2d980e481db18ac20540ad8f8602bc82d408780ea15c400e853706ea098c0cc85550b26114c137839b04da18042c0810b0016076c04391af01be054c09284c103a618ac5cd845913c1021e0058087000a05f419b4087833a026c3c180ad1a46087407880c90e7603b4043805b1ee21c147bb40ad804e009400a80ad015607ac1ae814705c613b40d688a2833b0f6c05787c281cb18545274075892618742c8826f00ea035c1cd819d242219a433283950a6200442c482630b2209b42aa837509fa03940ff91d723e5083631f8576833b00440ce40d784da131203ac07508c216441cd899a80eb0e6c2c8807515261624131859103320e6c13685550f0a475c00881fd03fe1b0c27e8293051218741bf86df06ba441c1068723091e0e4c17b87db09c63b9406b4075899e18740cc839b09ba0e7c3c291d703fa45ac14c80bd14a628e403a8a5089bb02940ce44d388be075a267c59107362a4a262c1db064e002a1cdc26f04da0e6a261c03709b9104e38d8503082640a225ac62b03a512be16d83b283a7074c927924c894f08e491086751cf2140c7bc4007800e0322252c5b3149d126e48a833708a2117c18f89f884370ab4408821a88f318841a241db891e076a116ce95045911de03e88e488e316343f1446f84d6129a235ca7b069e29ca234c45f08b9114e2ab83eb2615113e38584b9111111362ea869b09e1112e8d68a0e8013152c0be800924fd04ee09d86ad0e1101ae084806a87b7042482d4099a486373c008809905f20f6c0378a28888f2f4c1b38af286d30d0c85291ed1ea10b0e1b4847a850f14c416182868217278c22c810a8347068c33f85108883423c220826f087609ac80e8483092242240b580fd07cd1106910906c8877152c97944218b2e161a164c8af059108ee11d8e3e875319fc1d4437584da0dd2178c3ad0d8d0ab6473903b084240a20bbd0ff10d205da0c6c833219e1df20c5c36f056a05b495a818d009a062c15682f0884b43c41b3917e881f14a439c42f38ca60bca206c28905d90c6e00592c108c20c6a1d7c5310e120e520e2d1c7038a002a021cee100863b6a0acc6c30e5501160228470805700ac0ac432d865a10ea1a9c0170a69087e22385c082530ad409440eb843e03aa19dc0a50675084e109834b85260a5c82342139dba0a5478441d7907e0cdc2778117081a2a8c53e8367133a048c18b8a8b11760ebc2c8835303ae1d7c20d86010c66133c10984250696103c54e43af9516023454d840d154613bc08b8a7d10661edc3c6899d02460c5c37d8aa1068a11ec3148a4d0b9620a4280824914ea0dbc1f04123951613bc08b84411532023454d899d081a2a8c53e88330f7a1ed43b08367042a138c54e83af020e06948a3916509b611a406092690ad2048a220c435066d10f62778116881b13b441f432782fa00120d9c52517fd052e00880a7009617040f883ed012e052c0d4c00b107e469418f81a91191052e84e83b9060503fe80086532009029e24783530c36103400985c123ae120c24782010e6e1b9c90d844b08b9018e24782ec808f16fc25a400d993e09bc14b8327001a052c056826b25e2402480c8ff91f3a0d4485281170ee21dd485787cf052649247f5400d829602b465581b3001a09ac1309009203240047ce8f7506a2029a006cb25008e0fb407f8347001a1704031844e864f0c9c13582970f86343421bc5d91ff50c9e2ec832707da47a4653800d00c6002c80e824f00090c9e193826b0366400c2a282611eee12440028919192d0c9e2ec81b304d6402a006c14b068e02a4055800c85530a4c1f841bb85320aa44274145875a06ea09ec13d028a0c9c21b8317242218dc24991db120910de1938145027a2352193c437028a0c5c028804d021210f424981cb064e0c8a21bc145027a0c5c1a28437087b164424984ac886f04f40a28345042618dc18b85c10926476a109c21314ad109e19a8680884b08ac01f4419a21e002a1eed2211d1900fe37f84c5095d00be13e802f07b60f7401f844c87ff491c89e43f184d61244137832f891e022a181ca31065e11dc396408b85da016630484ad13b1010e76e85411d8a180428e82e7054a010c71e818509be00dc1a491e31a021de43bb82310ac6016439a87a701160c94115830323ee42fa021cedd1d8a16ec769860105da14741308eb30ace010c2f2848b1db106060c0851703610f9e0bf9226879305f408243ad8212065627685c0810b114422c92e68017065444d80851ce6002c65583c9175906560ca80851ce6002c1d68ff7175a13bc08490150862108c76584e5200d0eb60ca800b075a405414b8ecb0852401c2769208875b0eb42dc86a0832b06542e083c9a026042487b41958eae02160ca808520260f2463787ac87930f243d643df892600121e4c3c9202a0214809854b07d6098c7ff83e71ee50f2614b819587be04241ef8295010a404c76582631ee60f2427a81951fed0f7e76581e120290f2676584f51fee03c480387c9098613843a080050ef2438c2a78495202d021687b90f90212002c078828d052a3e6c7f485450882)))) (q (q (q (ReplayFast.packedGroup 6 0x34320acc131005a0564813815d0a920c5c820808b02fe121489d903e82bb05648138131062e411c0ae834b1dba10a481c85a90d06022a0aec1591a1a409a0acc131062e0cba09dc491005904de0be802c80b30b9c02c413189220d8a096c26b1fd504660498235011e0572079c2ef03120b2a076c70d05e1030e2e080c301e60c7c076899a81e7283c06180ed88be42a2061c4ed018a030c4ec812d141d030e06284ed0e0613bc0618a11136628141b3883304421ee441d85bf0d520f0c36786552539030e27780ed0186240a076c45f022d030e19684ef062e030c1af83a7111e0f8434881bd056a0c4493880ed0619030e1158703062e0e5c3de87610e8a03ac07980c3026e0464098413789b6449c5fd81bd175d04c60af8317036d03ce0ea80f3023211da096cbff18361bfc11584ef088e0e5c3de876115e6030c09b8401037a2eca062c50508be2382030c45f00c100f6852823f068600f47754051821204b40288903091e0312096c55b02120ef2091c4ef0b81043e08485c081db4c1c111844481cb153c21d40dd867212440cd826f0c35035e90888a281970cd40f640c5812a04b205ec41b0c6e00848ed40b78aae164a052c28711660b3203bc839109d01d632b8053830a0c9201fc60908422a52015c5450ed20d22013c46b152d008e75b8384804309bc1cd826d004e002c0ed80210246075a010c01104de155401086b100ea1ae418c802704da123c1fa800b03320e6c30085810f860f6c20182050c4e13b42738125102246940b081d30045009e1cd8075004211e41ea8621004309bc008802b00a6009c03a855502b20084131839b04da02f41718293082a1fcc03a802b0736051a015c02705121604300839b00ea00fc136855504c601dc896800b03b6009c05282e3000a05f406280530042032c1038615016e00ac8cf836f037d02de1038209222e155403a8109016e04ea065c5810c020e6c03a803f04da15541318077225a002c0ed8027014a0b8c002817d018a014c0ac80210526105413e84b301960f5c255868c819712241fa40c5914e22d446580ed116102960ac862505120dfc93282070d9501de13681db0016048c0138289007e01d42aa81590736180403b8a49156e2a1c24e87b9107608bc5598695075229da03bc02704da002c03a855502b20d7c131839b0c02160438080770cbe212c3df83411512043c2df887a80ef189c187827680e74b5c5434053804e01d41ff82e30aaa09b414f826302b2032c2d9803f073602cc37e8075073618042c080d7152a29ec25a8a62807f009c03a803f06f20ffa01fc26f091e009c149801107ea042401380750aaa0564010803f00ee014c0394077818a01dc0984073802213bc013802100ea0e6c13681df09d209f4150807308f63b9420e8711075d01ce005905b213900fe104820f00e604c402980dc804f123c01f826f04c6009c052802100ea0e6c136855501ca06740d080cb0b26491c2b881ef1129068627780a507ea0f4c0ec843303c604d404e80bc833b00fc277839b033a26941cd84d2833b0e6c0c5c45b03ad058603a855503160fd4065856d02c212da0c5c571079e164a072c03f09de07c201fc03f091e009c052802100ea0e6c1368555033209bc13180bd0c2a0394071824d0ae21bf43fa818b009a0e9c25381b281cb0e6c013848f01ca15541368075014a00fc13180bd04de06640a387e1035a008422a9155094d051e4f1845f08f503961458026817b0ecc29084a4807f009c1458075091e02f4013826f07ea0ffc2aa8593073609b430088a3074e4a0401f80d7009a12bc0da40bd84da01d42aa85710b260fbc0ed81090016123c01380bd073603943d287c309260a2c002817d071e4a046c0845f016606844cc8991084a26a2072c027051601d42b885550b260fbc247839b04da10fc1229103227a0cec25781e303ad009e2478026810f18ec21885c8804f0664043802704de0e6c13681d701ca002c0ed812382fa0f7a072c39b03ae09bc03a826d068a11ec13183e109de124c1228420810f0a640138ee509c649c2013c027014a01d41cd826d0aaa021c2c9810904c60a6407283b30a4216cc2668a4f06361c5c84e40e581ca3b943bf85b50f8d039684e81a8810f09bc2b880e4804f01d413780a50042155401385290ae2217497a846c804f09bc03a85550b260fd4012c3cf03e10086043826f024601d40a384ed07fe13bc0438025004e00542aa856d0e5a066413180cb00420e6c13686fd0b660ad40ac848f09c60e9c10d90a8828f01d40a3871100ea051c1ff8087004e15540cc82630b26032c010839b04de09b40ce910f0dfa16cc15a815905b609e424781b309d20e9a0d9ce7d0842104c7be419d80420e6c043807519b21bf20a3c025004e155403a924704c6032c010839b04da18840a383190d160b3425241478736008431080750582155413180cb004e09b452785b3212e0c52010c26f010e0084091c48f07e9008609184ef09da021c1cd826f00ea155430085810b2615bc01080d7148229ec54a803f0442074c8de8629151d00862468020807f29045488a7b152e088401f80bf0822458201fc6f5152229ec54b81cd007d0086043812311fa09b41cd826f001601d424783f5004202b40d981d68247021c137848f01cb0fd42e0408780ea0e6c13685550ae2) (ReplayFast.packedGroup 6 0xbbc08540ef8236027409a4057854620a402b40df863e075a06ec0df02a5034610d92fa816b0ca489640a781aa08941c3409381de454a047d2211ea102160ec85b703a901ee24782ea80df0d7c080886a80db1d4439a8001011101ae035826f00a101ae0068ff900d6043c21b406b80a200340368ff904c23dc42b3806b04f617647fd807b00aa01bc7f880850ee21dcc858881f10160f341d58459093205740054085a1ea0a5c763407b801a3fe4028806b00da09ec0b991971d8e001487a877121663b1c2ec8ffb0016093c7fe86bf0ab20a347cc808524123fcc155923280db01ac7fc808f012608d427785d91ff60a3414a8017100a14347f186d904ca0e9a035cff9021210da006c051009601b4005807b0c8a00340538c9f015e01ac1a38123003e1f740b28860814f002c025826f014e15741268431029613bc2768139022e0ff41c18221249a1efc2ec8c012036192422640a7812e0fb4005826f091e093407f8431227e17640eb877104c212fc858871d1ee90036137800d091e09340bc83a2801b09bc053814b09de0032053c423091e0e8a03dc05100da02d4137807b036a014403680d104de17640df8ecd04c244fc7ba8771216209bc0538a1b08b210e45ff83ed20010346028826f003e123c25691a4816b108c13785d902f23b34247901b05620aa2036c05100f609bc80c800b00da402c06880b500de0d1c06e811900090376028826f00f6125406e83c5025607144ec40b580a201ec13080b48233093c247806081a30144130805100f60fb405ad0031eee123c028807b04de4064005854500c20714127926b000a20748588527016901b6028811900a209bc03d90190016098406883470282018425681c5049e112c03680048283012c2ae40d180f63ddc1379019200610243ec90b10ef620741d581c501a21c7a08cc26f00f640641308f770a8a0fb480184090fb242c43bd881d0756071412180d180820efa05ac48b202101469108e6f091e48847378491000a39dc9108e6f00a239d42418e7106e6002a036c13f00da13bc0938177002e201424880c50ed62d4c0d9905a80db01b414881d1043901b60c88209023202d403680d109de04fc00b829909da0dfa09cc4b109da12c421e8bcb02222f7c0a08bdd027249cc0eb887b163e04e45eb814f042a1be431489f7071203542e581a3174a0dbc0a6851109fe06940c38bd9037a2e120a6c4b10cfa10b20a0cbcb0b22109c0884139896222040468bca8223273422f8b4a8203040430b809503ee12e439f41018c2e0eb422740ed841a297206bc36f045d01ce965807281470c7c080408b812a0a6201fc371007d01ae09c81e280c311047514059821e14e201fc2711439007e27784e4803b01746e6401b8a9644fc25d914280330a5417380178036042400b8295051a16042dc8b49162a273c00e80188037042414a828d002e006c04a8059003b273c030841e80371afc424810f09de15642e385a7002e479c14a8357029a025408488390036007411d82c504ee049c908401d84ba004c00e83bd041e035a00dc095021e167442482f50835005e087801b002e0b2c95585fb0b3a0a540764017807e098c087803f003e006c04a81af0212005c98c801f18e2080c378403f802e042498c810d012a044401f823b0de100fe04a810f036e490a00dc10900a2043c04a806b0836022c11a82330146006c0ff828d052a0eb42ce81fd0de20b34940835b0282121c3b5803e828308cc11a820121a6125c0a084d10661006e2fb919d040614a400d408b821e0254035841b011617dc276919c8117043c2768279021e028c183806b0b3a073c04a82950ed6022a0e7c269052a0a5c0e74279812a043c0ff8177014601ac20d825904f20eb42ce4279852a115c00d809511aa09de45184ef0ed507fe13080a3821e0254035912d04ee0eb42ce80a304f21b6c189914f02ce04441399197058a1202051c3ad0b3a0254087806b03fa07fc10083130dc609cc05182cd051a0a541ad42798a1a043a13bc10f012a01ac20d85f70d7e4672035c095017a01aa126c6310c861a9a06fd1af063e037a11dc02104e508be233832b03a9065e0cb80048447088c11d84311d19088e217823a843b11a422e8451140d06a602081d2802300440d4411980220462052c011014900be008802e843700442544211802210ca107c011042101b6008806c81c70044071420780220d4a095c0110255036e00880da840b00442d94115802204520f9c0110e5904ce00881328253004409441ef802213620f1c0110a0d074600881d08037004400d41df80220be20edc01105ed076600882a683ab004412641d39056110a0dfc5d908e906d680485d9201506ce14987a483530f3c18141a1a44239e424792211cf23a0c73e8491005a20240ab8572833b194c0154161806e03c4003852c82bf196c935415d933612fc50441598442041c0c6836708564592013c027148104ee1778d0682631764821412d82b23fac04a9047025a04c42eb9026826304c40af802c825b05647f58095208e3b7409d85dd005a4104096815d2092120c1b9903e82bb123c096d0411dba05647f5813b0bba00b4813812d1cfe05f42f7825f1efd04b60ac812c82770574813813b02ba409c0afd04107e239fc0be848f209243f4232415d82b23fac04a904706a2)) (q (ReplayFast.packedGroup 6 0x7c130804a80bb037c09c404b87e6042403e814b229a18540f8814701de0f3c06d840f0fb90106020804b0b82017411a8bad0aba148c0ad405d8082012c9218bad0aba148c0c4804b01320872020c5c10082017403e814b04de1a04062405d846a11fa023c0b306da01cc4678047023d010603382610b82490c02e823300d2010407b406982060c4c36d92ba80bb019c176826f0b821a04276807d171a01740b680c500d6343482d84eb055501765c682611b9e490c07b912d00ba01a414c91770b6a3b92034c5f1107208742d285a9260d019e13785c10d020a54149880725e209841b48773103e1de43e587710f3642c402e83c106423b9482d814705de44b41f480551b9e138c033874d0839019e1da810a80bb343403e90a900d5010603487c4806709bc213402582d21f5c099841480470fe40128860803b00744de845f0271007600e802309a60202011c06f24e626fc037927308be2c9a00ec01d004613b4599801d004613b422f89c6804700cc4e2845f165d0076019801d165e00cc00e845f1389007611387070706010404380231066117c1b381a5031a041c3dd87b707160e8405080c10eb2017418f8b2701d2386422c801c80bb019c598402380ce008c2778ac080470104277831f0e0e2ae408b845100ba008a043c04108be021a020c04109de26ac0ac89c0810f138c5964067810e019c593408788be26fc033c0cb00dd010627189c28067118422d89c080472afc0468abc803b2cac0468b28800b007413680050922003a002c06f04da0084137801d07d600cc2c882890526098c1bc849105d20a941bd836f0b0200140a380b50572038c084800500821654177802309a618ec0788e5b02323a42020c08101da18ec04381a6804700140848023010205fc04380668047001484980b3004601040958657014a05fc07680870b92020c04f815d094504ae72e81191d2502965438a49156e0d3c53b40419c720464720402380ca03c475b90ca800b002c028800500ca02040788022806709b4010849101450076010826d003a124405180fd11fe1b9c01988f90e1605141bb8305071900ce248826f0336010401980650d3201bc049c0fd054a04ac0514033892203f415280a304de066c020801d00a201bc019814524960dbc47c80b3004e05fc31d8289052a395c72485bf02c9010600e8263092209bc0498e9d1ca601040378033028a390c47c826d014603f42068295054a398c74d85bf0149024e00e849104de09b40cd80a301fa0a94049806f028a04ae925836f004d024e07e82a50016028c0bd803705260a54144816b1e3a3d84755806f0126051405bc5bf11f10076131849104de114c136819b014603f414a8289054a0a4c849806f24960dbc1bd88f9004e18ec076823f0ee21e6c05b800b0b9216fc00e816b0126394a05bc06500a203140bf82ef1c8e22f47284065830a0c9a00ec26d00161244037924b04de028c149909301fa0a94144819b016e15842298263047e1dc43cd801d1cc63a4474e8e5b1c86019412a80a505de0db200ec54b04da002c24880a304de0a4c0cd845302f60204078801d1de502962a782470ef21d043b890af0352436c68e920706c21a6c34f83890b960d3c68f81c3039203543d887af0f5607ec3c9847d029220a4313831305fa2e0a049c54f048e1de43a08771215e074c0d38d1d0126481a00ac12b0335004e14c8013002a029412e40f781ee028a081c16302ce08440f340f7a6120442074c0e909ee05c407b8102824f0b9c037411b9dee44ac69c411185ca01ba07ec2e900dd028e176806e8103028c27689a903ae03f44d18081132205644cc40fd89c6028e0c589a48103075c277845b1349017611583990f7621143fb8759097e053c70c8663014647540fa805d0102160c1e5822921ad03ce14087d681d7085c68f408f9a1a4192037c06f112e13b44ed89d1022213bc4d684e302b22752037c897022213bc22c845f09da2da44818b5f022e21ac046883316c21ef43b0806f09c603ac12d8b6280df240c22f806f13b213b45b484ef022e21ac22c8b5f011a2d8441987bb108a18a43db822b070603cc8b2808e81e717642ea831c80df13bc22c845f09da049c48081d716d22d7c08b806f011a20cc5b087bd029e1d8407581c7011f138c5b140738b9e17a496a401f829a042403981c50236023c07985d9211a03f41458faf0b3220243ba87cf02a6117c1a8845b0f2e007c4eb41538fde0aa207ec14d021207142ec908d0c961944709824d08ea202400d87790d46113401d87bf21e604e2079c14d00e6196c084808f07da195c83c811b008203941f381f901ea03f407d8771210e13543cd85fd04c23e4c07988bc811f023c32b865b244241aa047c7e90caa48848334073829a0424039808f0fd24acc69992ef03f2145c13087770c1e3e42047c07307da023c7af908d0082480c2f28416811f09841fd81b080e7054c0b5814d0302023c0a9816b095a276417482a505da04247b2809713b20a4c144837908ea3ab478f80730036059604f808302bb454c0d5408f82a6023c2dd826103263c4a0a9c14d02fe010408480e5095a091c3bc8801099214248d2414d80fa052e910806a8283072c32d8320823700140b581970cae3d7a08cc4590495042e2ec905104c215947c28d110b0a01941f484350c8a) (ReplayFast.packedGroup 6 0x341c1fc86fc801b003c0cd8013000a12b4152800c8037004c00d848306de004c00282d1001e09cc18482b90a2a0c1c1dc83bb022a00ac20783f880370b4400782d703360074149909306f20dec1b782890026001413982d901ca09043bc874104920a9401388f9041a172431d85cb0b7e020c86680eb240d0036006800b00ca020405280f10499005e47c85cb017e015c3c7878d0f561edc1cc8ba31a3e2b7a009c06f00260ccc12f832904da006c00b84ef0249006e009826d0652097c19980b3002f004c04a800f05a6011416a81f90eee1ecc41687790ea21dc43cd819f062e00741c4801b054a125c916833d002e48840078045034200b481280090471005e00b80290d4621041b585cb0a664b942f185e10a5d00a6910800f008a3d4c834802907ba3e1407c810524da029c6a54017a442003c02281f90ef21d443b8879b02d641ac8368e8f1f0e03e4977926d0986029c974401380de004c0a1801b014600841b487790e6a003c11d8013019e00cc01c82b704ae005c108805f021d00e600780451a0e0fdc0628051244201046ea8ff08067006c0518021084d005e007801b0026033c051823b0612188c18381df022a03341f240158226035c406401380de00cc0098783003637a401980130f06003c00b8039002a0a2c14b819f04821dc4857803b067a051c024403b89da006c9108043035a3f8a00ac039002e005401980130f06006c02382bd00960a34141828101c6031401d88a92135012e27681bb10720a62023c4ed0f06006c164852b248e06ec08481830086426c01d4043808e11ea01cc0170066004c3c1800f021e067c1208771215e00e41458043067a04d4024c0510f2a3e6488083b11fe5010e087819f04821ddc416801b0592177c910813511463fec4208ffc807308dc0878017002a098c01980130f06006c007829900720af4141828101c604d420c813302d2016401dc19f04821dd43e78777105a34347fd8fe3078e3ff201cc10d101a060c10f80b0802f005401980130f06043400d84710b121b9c00b870f070208640fe850c802f00cc0098783002a098c00b803901a2082a01cc10f033e09043bb882d0ef21cd400d81010c8a003c164803b0bbe068445186071f0240ac01c9044802f00cc0098783021e067c1208777105a00542c4801b020211c4322829902261dfc06b82c90076177c1ac860711e9005600782730066004c3c188fb04821de439a8d070492007425683f7018a172c028800b006e015c3c8878d0f421edc00a816f226a375412880ff17a5005606280b325ca0c2a009c06f002600cc00d80211042010c27680bd002a042403b4015802a13b40d64015833e09043bb87a705de005c0268014802f0a640c18016808700846f4810f0042208413182ef00860134024803b028a07dc1e8837d048a1f0406e80ac8093043c0cf82410eee1e9c00ac01523e20ab2021c10f10420a640c18017021e3b941224017833e09043bb87a705de0d6400ac00f0342343421f920d00ea40aa009c013092600ca009c00f04e60964019810d003600540bb8043002e49643a7855f0025010e00784ed04e60c1c177801b1042010c0268297005602bc0d6804b034211540c288a28087208400784ed095a09cc0248109074e0684304804301e2283a024c2570abe0a6408a828502650056087804900de05bc2af800f04e60c1c12b825905de006c41082b9022a00541428299015e012c0d683d10109012e47d82410eee1e9c3048325259a10fa024c10f0abe003c13982590066043400d804924b2004c3a74049846e043c2af800f04e60c1c12b80330036045409982af07c900ce00d80a3004201bc025800f0476341c1fb800f0336028c3108049244223e401984108097006c05180210c42006c15a800f033601241c792210065012600781a1005a04b463688a28077034c2308ada8037006c16b806e8037006c16c806e806701040288e8902fe393a015c30903bd006e149801b05a201ba00dd221007604240078045054a067c12387790ea21cd400d80410b7a02240198263005500ce0008f128057003c020819f008a091c3bc873501121ddc416875100660004015403b852a4884007819b00de0a9400d80410075006e0078045033e091c3bc87510336014471f8e4f1d12006c0bf8121010101067dd8f8a80770dec0494033801e0114831906900123d4200dc00f008a067c1238771215e1de40288e3f1d1a393c7478e8902fe195c00d803b04620d3c1448d1d1cc100ae0b58197005500a67a9906909423e12007c06f001e04fc0078491006609bc014810925e209043b9881f04d601f40a58091008213b4130800f00920174025828b052607ac8f882ad035a04a40a3405d80660074135807d02960104276800f0272075c02e82c3143630e4615814301aa053c2718117038e30c2014c00f04d60bfc024807d244200a4035404180821244007404b82820c841d583c0808309ac03e85c102960244137810f04c2003c09981ed229604d489683f3081e07c410282b901b500a606180c50132063a007c26b001d007e832865b20d1003e1378041003e123c020800f008209bc1f982ff04c2012c276810900fa052c00f914d09de18540a38029225a02740d687dd081e036c102849b023a0b64906404b8082025c1378041003e123c020826f05fe))) (q (q (ReplayFast.packedGroup 6 0x84c76782c70235005e00080090006005c2498126802f0a4c0f0800100de0b8c1bd8017016e004405d806f00020b8c008803724fe1ddc3d380092442007200bc01103c2343401b927f0eee1e9c004801d04c6176400b401d80063bbc75a8ec71d7a3ba400dc657030a495200bc7770f4e1de439a8ecd1e06093433681851dea04ec192401189220006004800302220a4c004800f0336004400b8081006e08fc3bc87350ea2022400080f11d5d005e032860480230024008801700ca05ec0054017806e08fc0368778802b0024001848f01f9004613385d900220024007800301fa08ec1318f50802300240018111000a0a4c2ec8010801b34241914009a4420254006800f00123a34136825f20d23e142bd806f012a003400780091d1a097c7c2826d20d200dc97882470ee21dcc40f8333002a0a4c1458fab002e02540018fcd001e291c74690690f36094c14d829d067e49b417d879900b600dc6df8f5305d603ec15985190a3617b4991862103ae0ff4018401785c241b43019064802b003404a800f00123a34136803725e2091c3bc873504be3e1402d87e51dd90026910806f00120b740078015034200341708e8f0006399c2f386a304da3a2c1798e88802b4884136806f00120b840018015001a0b7404a828b0bb206e200ac26d001a025400a85d906410056006803724fe1de43a0854b0bb205847754009a4420024007800d04da004e2ec8e8a801348841368013001a152c001800902fa17642898fca801301bc001801505d6002400690251f920a2c7d38355090a417200ac2930013003c0068009002a0684910800f0a96000c7278e6706ca38fa00ad221002a01bc004800f001a0114199801302fa020412f927f0ef21cd400b817d0a9600d4281807f039a3de200bc4d71d69004e136800d00250056910826d001a176483140138bb23d42004c01300de0b7c006826d04be4884007804524fe1ddc416800300123a2c2038e668013003c022927f0ee6207c0018015001212f47e54009801e011493f8777105a002200acf5102d6180c7894013801a025413685d920c6439c6864009806e00240ce816a801b1244037800d000601ea006c293012a001403782df05ba003c84981f90eee20b400680130006003c0308e9f1cd232bc74d4013801a01bc16f8005012a0b74007909303f2176472a8e991d42055c2418e96801b01bc16f8005012a0b74007909303f21dcc40f87790e6a1d440018013002a006c03782dd05be097c04a8017001a0f242bd8f8e802b004c00281be802701bc16f8005012a0b74007909303f21de43a88003002a004c00dd08b1fba21347b24013802a01bc16f8005012a0b74007909303f21dcc40f87790e821cd43b887990f36097c1998013002f3e540b584d7211d004e0079093000600341e48f8f1e0a3f6493682531b7a005c144837906f63ec405983fd0025005603782df000a025416e800f212607e43bc874101ca176400a81611e0612f47564015800605847604013853a0c02008cead03c23d92006cf150c063d82001c06f002a003400d809505a60b5412f833506660ca4145801d0046033400984f30772013c24181dd03ca13a427787110022000c4308473040e07bc01783d701cd000e0e08005012a03942378885000600fc3eb80f503d205440b5401190220e7423780110bf1008e00984e5080a02a401283b90906008a012c4ed07a2127a011c013080a02ac054809b09ca001407282410eee20b43b890af004a0cf497d80d700461b940aa8449023900960158013000a06b4442401d8246004c14590c10a46101492080ab059e4b1c372801d0809008e0118fb31f5a3ec491f8fa0804709fc8809080803b1f0410e401781aa036406440158036097c19a833306520254009800505aa03941208771216200340458015002e0094277802d00360cd4012800d09de097c19983290116005c00e800d0036022c13a8333024a0c5c19a813925ca1edc3c680e1012a004c00282d501ca09043bc87e7001e008c01440258026006c12f833506660ca4006808b002e0ee416982d5001e105404a800501ca09043b890b1002a009c2768025005b003c0118174804b0074006801b011609d419980b3062e075c09c92e50f6e1e34070832902260254009800505aa039412087790fce0b4c007846f0052009412281370341009e009801b04be0cd41998329001a022c00b83b905a60b540078415012a001407282410ee242c43bc8015022609d43f38317003a11bc0138175004a00ae0098005054a003c0d681a1025a00b41e4823c804b00941ec80d6804f02cc007813907fa0e643db878d01c200a40118509004d00a61478027a346118a00bc013012a001416a80e504821dc4858801505a60c5c00681950246004c2418275003a004c00280e504821de439a8017104e23e4013845f13ea26cc0ac8a0a804f04e48d18a04802f02cc00790930026001415283a7034204b4016801700b600d40984025857603ca00ac18305760af41a680b904ea0b4c18b801d001a004c007848324e242e426584e309ce10d438885c1082a0ee401287d7002a076c1d280550ac20f2c013859f1de63d5c818839120e1009e84e813923460afa00dc013001a12440318012801b0a54009800505a2003c13982d905ae0a4c1b7837b06f212b40cd800d0036) (ReplayFast.packedGroup 4 0xc08484fb000204240038559021e13b49649209088a0872003c0010012000c00c40018002008400340018012000c0938293006e00440cf82470ef21f2c000800d0012004400b8007006e067c12387770f4e000c131801a800f00240088003000e003c13980bb09f5001e0038021000e005c00880370012000c0cf82470ef21cd43e5800b003a098c26381851fb2423c83a83b71f1d0076828866d20c9002e7fd8d092039001e00b8011006e4bc400582470ef21cd400e922120a2166c83240018012000c00380010042008a000c0070002005c01b8009001e09cc97882470eee1e9c01380790afa34340478ffb003e06141f18324804f00dc003800125e2091c3bc87350ee242c400b8d0d20d248f4828400180021254012c0090006008e1498126800f001c01182630042005c0018009006e067c12387770f4e343400dcffb1f9a3e14832801b20d9008e00b803725e2091c68687791dda1d040b0400780021254003401da11619b483b400b806e002411f8773103e1de439a87712162005c80c85450015001e00b8009000a071401b800f04e608fc3bb87a70ef21d0439a801d1a0e0bbc0038f0500a63b3a00ec005006e08fc3bc87410e6a0072005d0192006031c005401d800e005c00e400781e2001c3f2401d80060024093835f001e)) (q (ReplayFast.packedGroup 3 0xa5c0024001800e0004004800f001602ec11d40018012003c005823b000613ec004800f001608ec002806f00060034088804d000201c48f840018002003c0058021000e08b4004800f0002014497882411a1a1dcc7458e891d0a207c0af400d85260012005c025000b003c00580051a4600240008051000600849108e671d1e3a2432b92048017002c0848009001e09cc00184fb0012003c005810f09da0004028806f000620e414a828d0222049c0d0813d0ab24b2419d83a7043a04bc0f9400b801e001c01e87790f9600041118d9d00263a32003c4910029000600480030002001c0cc8018800f002400782730002) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27595 : (runProg 6 (evenMask 217) (s27595,get4 s27595 0) p27595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h40 h56 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,Z7657,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R Z4857 u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R (R Z5760 u36 36) u102 102),Z1885,Z1885⟩,⟨Z2965,Z6662,Z2965,Z2965⟩⟩,⟨⟨Z152,(R Z3998 u72 72),(R Z7810 u108 108),Z152⟩,⟨(R u86 Z1057 86),(R Z5006 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2135,Z5996,Z2135,Z2135⟩,⟨(R u63 Z3136 63),Z6837,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4374 u26 26),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1366,Z5167,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6164,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z7025,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z582,Z4688,Z582,Z582⟩,⟨Z1553,Z5597,Z1553,Z1553⟩,⟨Z2647,(R Z6476 u108 108),Z2647,Z2647⟩,⟨Z3505,Z7352,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,Z7689,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z4878 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1925 40),(R Z5792 u102 102),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u106 Z3010 106),(R Z6686 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4044 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z5027 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2197,Z6028,Z2197,Z2197⟩,⟨Z3190,Z6882,Z3190,Z3190⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4420 u26 26),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5460 u87 87) u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6262,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,Z7081,Z3325,Z3325⟩⟩,⟨⟨Z618,(R Z4745 u72 72),Z618,Z618⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5652,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2718 49),Z6536,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3575,(R Z7439 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3854,(R Z7724 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4911 u36 36),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2015,Z5828,Z2015,Z2015⟩,⟨(R u127 Z3063 127),Z6722,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z258,Z4098,Z258,Z258⟩,⟨Z1273,(R Z5100 u87 87),Z1273,Z1273⟩,⟨Z2261,Z6079,Z2261,Z2261⟩,⟨Z3221,Z6968,Z3221,Z3221⟩⟩,⟨⟨(R u106 Z503 106),Z4482,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1453,(R Z5520 u26 26),Z1453,Z1453⟩,⟨(R u49 Z2543 49),Z6312,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z7120,Z3378,Z3378⟩⟩,⟨⟨Z671,(R (R (R Z4804 u72 72) u87 87) u102 102),Z671,Z671⟩,⟨Z1782,Z5686,Z1782,Z1782⟩,⟨(R Z2778 u22 22),Z6562,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3620,Z7585,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,Z7758,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4979,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z5935 u108 108),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z3094,Z6783,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z320 15),Z4176,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1330,(R (R Z5139 u96 96) u102 102),Z1330,Z1330⟩,⟨Z2347,Z6124,Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6991,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4584 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1503,(R (R Z5553 u26 26) u102 102),Z1503,Z1503⟩,⟨Z2594,Z6438,Z2594,Z2594⟩,⟨Z3456,(R Z7165 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z708,(R Z4834 u72 72),Z708,Z708⟩,⟨Z1812,(R Z5727 u96 96),Z1812,Z1812⟩,⟨(R u49 Z2914 49),Z6596,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3670,Z7632,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,Z7664,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z4862 u36 36) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1894,(R Z5766 u36 36),Z1894,Z1894⟩,⟨(R (R Z2990 u26 26) u42 42),Z6668,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4008 u72 72) u96 96),Z7842,(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5011 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2170 106),Z6007,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3152 127),(R Z6843 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4379 u26 26) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z5179,Z1382,Z1382⟩,⟨Z2454,Z6236,Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z7034,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z590,Z4715,Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2682 84),Z6487,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3524,(R Z7365 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7695,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4889 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,(R Z5803 u102 102),Z1931,Z1931⟩,⟨(R u63 Z3024 63),Z6703,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,Z5032,Z1248,Z1248⟩,⟨Z2214,Z6038,Z2214,Z2214⟩,⟨(R Z3201 u46 46),Z6891,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z486,(R Z4432 u36 36),Z486,Z486⟩,⟨(R u84 Z1422 84),(R (R Z5473 u87 87) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2530 113),(R Z6274 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3333,Z7106,Z3333,Z3333⟩⟩,⟨⟨(R u15 Z632 15),(R Z4750 u72 72),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5659 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),Z6545,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,Z7450,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z7731,(R u65 Z63 65)⟩,⟨Z917,Z4919,Z917,Z917⟩,⟨(R Z2027 u104 104),Z5834,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3074,Z6733,Z3074,Z3074⟩⟩,⟨⟨(R Z270 u22 22),Z4108,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1283,(R (R Z5106 u26 26) u102 102),Z1283,Z1283⟩,⟨(R (R Z2268 u36 36) u42 42),Z6090,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3232 63),Z6974,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4500,Z512,Z512⟩,⟨Z1465,(R (R (R Z5532 u26 26) u36 36) u96 96),Z1465,Z1465⟩,⟨(R u49 Z2547 49),(R Z6332 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z7126,Z3412,Z3412⟩⟩,⟨⟨Z682,(R (R Z4813 u26 26) u72 72),Z682,Z682⟩,⟨(R Z1787 u36 36),Z5707,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6567,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3637,(R Z7592 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,Z7766,(R u65 Z115 65)⟩,⟨(R u84 Z1006 84),Z4985,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2096,Z5958,Z2096,Z2096⟩,⟨Z3108,Z6816,Z3108,Z3108⟩⟩,⟨⟨Z354,(R Z4318 u87 87),Z354,Z354⟩,⟨(R Z1338 u82 82),(R Z5146 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6136,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3256 127),(R Z6996 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4606 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5558 u26 26) u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2609 49),Z6450,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3463,Z7172,Z3463,Z3463⟩⟩,⟨⟨Z714,(R (R Z4839 u36 36) u72 72),Z714,Z714⟩,⟨Z1817,(R Z5738 u96 96),Z1817,Z1817⟩,⟨(R u49 Z2926 49),Z6608,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3696,(R Z7638 u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3762,Z7676,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z752 79),(R (R Z4867 u36 36) u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,(R Z5779 u36 36),Z1912,Z1912⟩,⟨(R u106 Z2997 106),Z6672,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4016 u72 72) u102 102),Z7852,(R u84 Z177 84)⟩,⟨(R u86 Z1112 86),(R Z5016 u36 36),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6012 u108 108),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3164 127),(R Z6851 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4387 u26 26) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5418 u26 26) u87 87),Z1390,Z1390⟩,⟨(R u49 Z2510 49),Z6248,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7057,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z605,(R Z4733 u72 72),Z605,Z605⟩,⟨(R Z1627 u24 24),(R (R Z5608 u36 36) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2693 84),Z6494,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3539,(R Z7391 u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7700 u108 108),Z35⟩,⟨(R u79 Z785 79),(R Z4894 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u40 Z1940 40),(R Z5809 u102 102),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z3045 127),Z6708,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4070,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5047,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2236 u108 108),Z6054,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u110 Z3209 110),Z6900,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u106 Z492 106),Z4446,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1430,(R (R Z5479 u87 87) u102 102),Z1430,Z1430⟩,⟨(R u113 Z2534 113),Z6284,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,Z7110,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4757 u72 72) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5668 u36 36),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2743 113),(R Z6549 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R Z7481 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,Z7739,(R u65 Z70 65)⟩,⟨Z937,(R Z4967 u26 26),Z937,Z937⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5856,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3084,Z6739,Z3084,Z3084⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4130 u87 87),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1315,(R Z5116 u96 96),Z1315,Z1315⟩,⟨(R Z2316 u46 46),Z6095,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3239 63),Z6981,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4520 u96 96) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,(R (R Z5541 u26 26) u96 96),Z1490,Z1490⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6407,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3418,Z7134,Z3418,Z3418⟩⟩,⟨⟨(R Z694 u46 46),(R (R (R Z4817 u26 26) u72 72) u102 102),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1797,(R (R Z5713 u36 36) u96 96),Z1797,Z1797⟩,⟨(R u127 Z2849 127),Z6579,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,Z7597,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3939 u102 102),(R Z7782 u108 108),(R u65 Z126 65)⟩,⟨(R u84 Z1016 84),(R Z4991 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2108 u42 42),Z5970,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3119,Z6823,Z3119,Z3119⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4336 u87 87) u102 102),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1343,(R Z5153 u36 36),Z1343,Z1343⟩,⟨(R u110 Z2390 110),Z6148,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3260 127),Z7001,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z567,(R Z4620 u102 102),Z567,Z567⟩,⟨Z1532,(R Z5576 u26 26),Z1532,Z1532⟩,⟨(R u113 Z2623 113),Z6459,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3488,Z7333,Z3488,Z3488⟩⟩,⟨⟨Z718,(R Z4847 u72 72),Z718,Z718⟩,⟨Z1860,(R Z5748 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2940 113),Z6620,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3704,Z7643,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,Z7685,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R (R Z4872 u72 72) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R Z5785 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3004,(R Z6680 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R Z189 u72 72),(R Z4028 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5021 u102 102),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2189,Z6022,Z2189,Z2189⟩,⟨Z3177,(R Z6875 u108 108),Z3177,Z3177⟩⟩,⟨⟨Z459,(R Z4404 u26 26),Z459,Z459⟩,⟨Z1400,(R (R Z5432 u87 87) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2518 49),Z6255,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7070,Z3320,Z3320⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4740 u72 72) u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1631 u24 24),(R Z5623 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6514 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7424,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,Z7709,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4907 u26 26),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1980 40),(R Z5816 u102 102),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z3056 127),Z6715,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4084 u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,(R (R Z5092 u36 36) u87 87),Z1265,Z1265⟩,⟨Z2241,Z6066,Z2241,Z2241⟩,⟨(R u110 Z3215 110),Z6930,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u106 Z498 106),Z4464,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u84 Z1440 84),(R (R Z5511 u26 26) u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2538 113),Z6290,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3372,Z7116,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z658 79),(R Z4766 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1752 106),(R Z5678 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2753,Z6558,Z2753,Z2753⟩,⟨Z3615,Z7569,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,Z7745,(R u1 Z90 1)⟩,⟨(R u84 Z952 84),(R Z4973 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u56 (R u40 Z2040 40) 56),Z5891,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨Z3088,Z6747,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z314 15),(R Z4154 u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1321,(R Z5129 u102 102),Z1321,Z1321⟩,⟨Z2321,Z6108,Z2321,Z2321⟩,⟨(R u127 Z3248 127),Z6986,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4566 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R (R Z5546 u26 26) u36 36),Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z6416,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z7144,Z3434,Z3434⟩⟩,⟨⟨Z702,(R (R Z4824 u26 26) u72 72),Z702,Z702⟩,⟨Z1801,(R (R Z5720 u96 96) u102 102),Z1801,Z1801⟩,⟨(R u56 (R u40 Z2871 40) 56),(R Z6584 u108 108),(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩,⟨Z3651,(R Z7625 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3978 u72 72),Z7795,(R u65 Z130 65)⟩,⟨Z1038,Z5001,Z1038,Z1038⟩,⟨(R u106 Z2115 106),Z5990,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3123 u108 108),Z6829,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4362 u87 87),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1355,(R Z5161 u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6159,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z7010,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z577,Z4676,Z577,Z577⟩,⟨(R u86 Z1543 86),(R Z5586 u26 26),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2634 113),Z6472,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,Z7343,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4851 u72 72) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5755 u36 36) u102 102),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2953 113),Z6628,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3722,Z7649,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,Z7658,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R Z4858 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1886,(R Z5762 u36 36),Z1886,Z1886⟩,⟨(R Z2986 u42 42),Z6663,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4000 u72 72),Z7816,(R Z162 u20 20)⟩,⟨(R u86 Z1058 86),(R Z5007 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5998,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u63 Z3137 63),Z6838,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4375 u26 26),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1367,Z5168,Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6167,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R Z7028 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z583,Z4692,Z583,Z583⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5598 u36 36) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u56 Z2652 56),Z6482,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3506,(R Z7357 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7691,(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z4879 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1927 40),(R Z5794 u102 102),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u106 Z3011 106),(R Z6687 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4046 u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1154 u24 24),(R Z5028 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z3195,Z6883,Z3195,Z3195⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4422,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5462 u87 87) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),Z6264,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7095,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z621 15),(R Z4746 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5653 u36 36) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6538,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,Z7444,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7725 u108 108),(R u1 Z44 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4912 u102 102),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2016,Z5830,Z2016,Z2016⟩,⟨Z3068,(R Z6726 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z262,Z4100,Z262,Z262⟩,⟨Z1274,(R Z5103 u26 26),Z1274,Z1274⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6082 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u110 Z3222 110),Z6970,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u106 Z504 106),Z4490,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1454,(R (R Z5521 u26 26) u96 96),Z1454,Z1454⟩,⟨(R u49 Z2544 49),Z6316,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7122,Z3380,Z3380⟩⟩,⟨⟨Z676,(R (R Z4808 u72 72) u87 87),Z676,Z676⟩,⟨Z1783,Z5694,Z1783,Z1783⟩,⟨(R u86 Z2788 86),Z6563,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3632,Z7586,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R Z7760 u108 108),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4981 u36 36),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z5942,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z3096,(R Z6788 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),Z4184,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1333,(R Z5140 u96 96),Z1333,Z1333⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6130,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3253 127),Z6992,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4592 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,(R (R Z5554 u26 26) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2596 49),Z6440,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,(R Z7166 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z709,(R Z4836 u72 72),Z709,Z709⟩,⟨Z1813,(R Z5728 u96 96),Z1813,Z1813⟩,⟨(R u49 Z2917 49),Z6598,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3690,Z7633,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,Z7665,(R u1 Z11 1)⟩,⟨(R u79 Z749 79),(R (R Z4863 u36 36) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1896,(R Z5767 u36 36),Z1896,Z1896⟩,⟨(R (R Z2991 u26 26) u42 42),Z6669,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4010 u36 36) u72 72),(R Z7846 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5012 u36 36) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2171 106),Z6008,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3154 127),Z6845,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4383 u26 26) u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1383,Z5181,Z1383,Z1383⟩,⟨(R Z2477 u46 46),Z6242,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3291 127),Z7035,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z593,Z4716,Z593,Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5604 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2683 84),Z6490,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3525,Z7368,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,Z7696,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z4890 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,(R Z5805 u102 102),Z1934,Z1934⟩,⟨(R u63 Z3025 63),Z6704,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4062 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,Z5034,Z1254,Z1254⟩,⟨Z2229,Z6040,Z2229,Z2229⟩,⟨(R Z3202 u46 46),(R Z6896 u108 108),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z488,(R Z4434 u102 102),Z488,Z488⟩,⟨Z1423,(R (R Z5475 u87 87) u102 102),Z1423,Z1423⟩,⟨(R u113 Z2531 113),(R Z6276 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3341,Z7107,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4753 u72 72) u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),Z6546,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,Z7451,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,Z7733,(R u65 Z65 65)⟩,⟨Z934,Z4920,Z934,Z934⟩,⟨(R Z2028 u104 104),Z5837,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3075,Z6736,Z3075,Z3075⟩⟩,⟨⟨(R Z272 u22 22),Z4114,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1285,(R Z5113 u26 26),Z1285,Z1285⟩,⟨Z2295,Z6091,Z2295,Z2295⟩,⟨(R u63 Z3235 63),(R Z6977 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4506,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1470,(R (R (R Z5533 u26 26) u96 96) u102 102),Z1470,Z1470⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6340,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3413,Z7128,Z3413,Z3413⟩⟩,⟨⟨Z685,(R (R Z4814 u26 26) u72 72),Z685,Z685⟩,⟨(R Z1788 u36 36),(R (R (R Z5708 u36 36) u96 96) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6568,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3639,Z7594,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,Z7767,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4986,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2104 u42 42),Z5960,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3112,Z6817,Z3112,Z3112⟩⟩,⟨⟨(R u40 Z357 40),(R Z4322 u87 87),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1339 u82 82),(R (R Z5148 u36 36) u102 102),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u110 Z2384 110),Z6138,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3257 127),Z6998,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4608 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5560 u26 26),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),Z6451,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,Z7321,Z3464,Z3464⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4840 u72 72) u102 102),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1847,(R Z5739 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2927 49),(R Z6612 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,Z7640,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7679 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R (R Z4868 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1913,(R Z5781 u36 36),Z1913,Z1913⟩,⟨Z2998,(R Z6677 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u84 Z181 84),(R Z4018 u72 72),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5017 u36 36),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6018,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3165 127),Z6855,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4388 u26 26) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R (R Z5419 u26 26) u87 87),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6250,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩,⟨⟨Z608,(R (R Z4737 u26 26) u72 72),Z608,Z608⟩,⟨(R Z1628 u24 24),(R Z5613 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2694 u120 120),Z6495,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3540,Z7396,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7704,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z4897 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1943,(R Z5810 u102 102),Z1943,Z1943⟩,⟨(R u127 Z3049 127),Z6711,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4072,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5049,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z2237 u108 108),Z6062,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3210,Z6921,Z3210,Z3210⟩⟩,⟨⟨(R u106 Z495 106),Z4454,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u84 Z1434 84),(R (R Z5480 u87 87) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2535 113),Z6286,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4758 u36 36) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1735 u36 36),(R Z5670 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6550 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3602,(R Z7482 u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3874,Z7740,(R Z87 u82 82)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4968 u26 26) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u40 Z2034 40),Z5859,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3085,(R Z6743 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z300,(R Z4134 u26 26),Z300,Z300⟩,⟨Z1317,(R Z5118 u102 102),Z1317,Z1317⟩,⟨(R Z2317 u46 46),Z6098,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3240 63),Z6982,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4538 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1491,(R (R (R Z5542 u26 26) u36 36) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2568 113),Z6410,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3420,Z7135,Z3420,Z3420⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4818 u26 26) u72 72),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1798,(R (R Z5715 u36 36) u96 96),Z1798,Z1798⟩,⟨(R (R Z2855 u87 87) u120 120),Z6580,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3645,Z7602,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3959,(R Z7788 u108 108),(R u65 Z127 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4992 u36 36),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u106 Z2110 106),Z5978,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3120 u108 108),(R Z6824 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4350 u87 87),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1345,(R Z5155 u36 36),Z1345,Z1345⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6150 u108 108),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3261 127),(R Z7004 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z569,Z4634,Z569,Z569⟩,⟨Z1533,(R Z5577 u26 26),Z1533,Z1533⟩,⟨(R u113 Z2624 113),Z6460,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z7338 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z726 15),(R Z4848 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5749 u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2943 113),Z6622,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3706,Z7644,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,Z7686,(R u65 Z23 65)⟩,⟨Z758,(R (R Z4874 u72 72) u102 102),Z758,Z758⟩,⟨(R Z1920 u102 102),(R Z5788 u36 36),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3006,(R Z6682 u108 108),Z3006,Z3006⟩⟩,⟨⟨Z194,(R Z4034 u72 72),Z194,Z194⟩,⟨Z1141,(R Z5023 u102 102),Z1141,Z1141⟩,⟨Z2191,Z6023,Z2191,Z2191⟩,⟨Z3182,(R Z6876 u108 108),Z3182,Z3182⟩⟩,⟨⟨Z470,(R Z4408 u26 26),Z470,Z470⟩,⟨Z1401,(R (R Z5443 u87 87) u96 96),Z1401,Z1401⟩,⟨(R u49 Z2521 49),Z6256,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4741 u36 36) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1659,Z5628,Z1659,Z1659⟩,⟨(R u49 Z2712 49),Z6523,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3557,(R Z7429 u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,Z7710,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4908,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1983 40),Z5823,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3057 127),Z6719,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z244,(R Z4086 u102 102),Z244,Z244⟩,⟨Z1267,(R (R Z5093 u87 87) u102 102),Z1267,Z1267⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨Z3216,Z6960,Z3216,Z3216⟩⟩,⟨⟨Z499,(R Z4474 u36 36),Z499,Z499⟩,⟨(R Z1443 u96 96),(R (R Z5512 u26 26) u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2540 113),Z6291,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,Z7117,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z659 79),(R Z4767 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z1753 106),(R Z5679 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u56 Z2756 56),Z6559,(R u56 Z2756 56),(R u56 Z2756 56)⟩,⟨Z3616,(R Z7573 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7746,(R u1 Z91 1)⟩,⟨(R u84 Z953 84),(R Z4975 u26 26),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5914,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3091,(R Z6774 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z315 15),(R Z4156 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1324,Z5134,Z1324,Z1324⟩,⟨(R u110 Z2326 110),Z6112,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3249 127),(R Z6987 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4568 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1497,(R (R Z5547 u26 26) u36 36),Z1497,Z1497⟩,⟨(R u113 Z2573 113),Z6418,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,Z7149,Z3437,Z3437⟩⟩,⟨⟨Z703,(R (R Z4825 u26 26) u72 72),Z703,Z703⟩,⟨Z1808,(R (R Z5721 u96 96) u102 102),Z1808,Z1808⟩,⟨(R u56 (R u40 Z2876 40) 56),Z6590,(R u56 (R u40 Z2876 40) 56),(R u56 (R u40 Z2876 40) 56)⟩,⟨Z3661,(R Z7626 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3990 u72 72) u87 87),Z7805,Z139⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5002 u36 36) u96 96),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u106 Z2116 106),Z5991,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,Z6833,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),(R Z4366 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R Z5163 u102 102),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6160,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7011 u108 108),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z579,Z4678,Z579,Z579⟩,⟨(R u86 Z1544 86),(R Z5587 u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2635 113),(R Z6473 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,Z7344,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4853 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5756 u36 36) u102 102),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2956 113),(R Z6654 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3725,Z7650,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7659,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R (R Z4859 u36 36) u72 72) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1892,(R Z5763 u36 36),Z1892,Z1892⟩,⟨(R Z2987 u26 26),Z6664,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z163 u36 36),(R Z4002 u72 72),(R Z7834 u108 108),(R Z163 u36 36)⟩,⟨(R u86 Z1059 86),(R Z5008 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6000,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u63 Z3140 63),Z6839,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4376 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5170,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6168,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7029 u108 108),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨Z585,Z4696,Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5599 u96 96) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6483,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3517,Z7360,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7692 u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4881 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1928 40),(R Z5795 u102 102),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3013,(R Z6688 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z211 1),(R Z4048 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,Z5030,Z1235,Z1235⟩,⟨Z2199,Z6031,Z2199,Z2199⟩,⟨Z3199,Z6889,Z3199,Z3199⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4428 u96 96),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5463 u87 87) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),Z6270,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,Z7097,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z622 15),(R Z4747 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5654 u96 96) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),Z6539,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3582,Z7447,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3860,(R Z7726 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z4915,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R Z2024 u104 104),Z5831,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3071,Z6729,Z3071,Z3071⟩⟩,⟨⟨(R Z268 u22 22),Z4104,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1280,(R (R Z5104 u26 26) u96 96),Z1280,Z1280⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6083 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u110 Z3223 110),Z6971,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u106 Z505 106),Z4492,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1455,(R (R Z5522 u26 26) u36 36),Z1455,Z1455⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6318,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3397,(R Z7123 u108 108),Z3397,Z3397⟩⟩,⟨⟨Z677,(R (R Z4809 u72 72) u87 87),Z677,Z677⟩,⟨Z1785,Z5700,Z1785,Z1785⟩,⟨(R u86 Z2797 86),Z6564,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3633,Z7588,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R Z7761 u108 108),(R u1 Z104 1)⟩,⟨(R u84 Z1004 84),(R Z4982 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨Z3099,Z6807,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4314 u26 26) u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1335 u82 82),(R Z5142 u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u110 Z2378 110),Z6131,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3254 127),Z6993,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4600 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R (R Z5555 u26 26) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6444,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,Z7170,Z3460,Z3460⟩⟩,⟨⟨(R u110 Z712 110),(R Z4837 u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1814,(R Z5730 u96 96),Z1814,Z1814⟩,⟨(R u49 Z2920 49),Z6599,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3692,Z7635,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7666,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4864 u36 36) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1897,(R Z5775 u36 36),Z1897,Z1897⟩,⟨(R u106 Z2994 106),Z6670,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4012 u36 36) u72 72),(R Z7847 u108 108),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5013 u36 36),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2172 106),(R Z6010 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),Z6846,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4384 u26 26) u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5189,Z1388,Z1388⟩,⟨(R (R Z2505 u104 104) u108 108),Z6244,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),Z7036,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z599,Z4720,Z599,Z599⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),Z6491,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3536,(R Z7389 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,Z7697,(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z4892 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1936 40),(R Z5806 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u63 Z3036 63),Z6706,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4064 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5043,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2230,Z6042,Z2230,Z2230⟩,⟨(R Z3203 u46 46),Z6898,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4436 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u84 Z1428 84),(R (R Z5476 u87 87) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2532 113),Z6282,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3342,Z7108,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4754 u26 26) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R Z5662 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6547,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z7474 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7735,(R u65 Z66 65)⟩,⟨Z935,(R (R Z4957 u87 87) u102 102),Z935,Z935⟩,⟨Z2029,Z5853,Z2029,Z2029⟩,⟨Z3079,Z6737,Z3079,Z3079⟩⟩,⟨⟨(R u86 Z281 86),Z4116,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1286,(R Z5114 u26 26),Z1286,Z1286⟩,⟨Z2313,Z6092,Z2313,Z2313⟩,⟨(R u63 Z3237 63),Z6979,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4508,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,(R (R Z5538 u26 26) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2549 49),Z6344,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3415,Z7131,Z3415,Z3415⟩⟩,⟨⟨Z688,(R (R (R Z4815 u26 26) u72 72) u96 96),Z688,Z688⟩,⟨(R Z1789 u36 36),(R (R Z5709 u36 36) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),Z6570,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,Z7595,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3895 u72 72),Z7768,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4987,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2105 u42 42),Z5966,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3115,Z6818,Z3115,Z3115⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4326 u87 87) u96 96),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1340 u82 82),(R Z5149 u36 36),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6140,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3258 127),Z6999,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z562,(R Z4616 u102 102),Z562,Z562⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5562 u26 26),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2621 113),Z6454,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z7331,Z3465,Z3465⟩⟩,⟨⟨(R u110 Z716 110),(R Z4843 u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1848,(R Z5741 u96 96),Z1848,Z1848⟩,⟨(R u49 Z2930 49),Z6618,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,Z7641,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R Z7680 u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R Z4870 u72 72) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,(R Z5782 u36 36),Z1917,Z1917⟩,⟨(R u106 Z3001 106),(R Z6678 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4020 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5019 u36 36),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u106 Z2182 106),Z6019,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3166 127),Z6861,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4398 u26 26),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R (R (R Z5421 u26 26) u36 36) u87 87),Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z6251,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7066,Z3318,Z3318⟩⟩,⟨⟨Z612,(R Z4738 u72 72),Z612,Z612⟩,⟨Z1629,(R Z5615 u36 36),Z1629,Z1629⟩,⟨Z2700,Z6496,Z2700,Z2700⟩,⟨Z3542,Z7397,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,Z7706,(R u1 Z37 1)⟩,⟨(R u79 Z791 79),(R Z4899 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,(R Z5812 u102 102),Z1977,Z1977⟩,⟨(R u127 Z3050 127),Z6712,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4078 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,Z5052,Z1262,Z1262⟩,⟨(R Z2238 u108 108),Z6063,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u110 Z3211 110),Z6922,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z496,Z4456,Z496,Z496⟩,⟨(R u84 Z1435 84),(R Z5509 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2536 113),Z6287,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3357,(R Z7113 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4759 u72 72) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5674 u102 102),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2745 113),(R Z6551 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,Z7567,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7742,Z88⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4969 u26 26) u36 36),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5864,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3086,Z6745,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z308 15),(R Z4136 u26 26),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,Z5125,Z1318,Z1318⟩,⟨(R Z2318 u46 46),Z6099,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3241 63),Z6983,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4548 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1494,(R (R Z5543 u26 26) u36 36),Z1494,Z1494⟩,⟨(R u113 Z2569 113),Z6412,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3432,Z7136,Z3432,Z3432⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4821 u26 26) u72 72),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1799,(R (R Z5717 u96 96) u102 102),Z1799,Z1799⟩,⟨(R u56 (R u40 Z2862 40) 56),(R Z6582 u108 108),(R u56 (R u40 Z2862 40) 56),(R u56 (R u40 Z2862 40) 56)⟩,⟨Z3647,Z7611,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3974 u72 72),(R Z7789 u108 108),(R u65 Z128 65)⟩,⟨Z1023,(R Z4993 u102 102),Z1023,Z1023⟩,⟨(R u106 Z2112 106),Z5982,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3121 u108 108),Z6827,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z406,(R Z4354 u87 87),Z406,Z406⟩,⟨Z1349,(R Z5157 u102 102),Z1349,Z1349⟩,⟨(R u110 (R Z2398 u102 102) 110),(R Z6152 u108 108),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u127 Z3263 127),Z7006,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z573,Z4636,Z573,Z573⟩,⟨(R u86 Z1534 86),(R Z5579 u26 26),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2632 113),Z6464,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,Z7340,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5752 u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2946 113),Z6623,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3716,Z7646,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7687,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R Z4875 u72 72) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),(R Z5790 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z3007 106),(R Z6683 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4036 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1142,(R Z5024 u102 102),Z1142,Z1142⟩,⟨Z2192,Z6026,Z2192,Z2192⟩,⟨Z3184,(R Z6877 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R Z480 u26 26),(R Z4418 u26 26),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1404,(R (R Z5445 u87 87) u102 102),Z1404,Z1404⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6258,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3322,(R Z7077 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4742 u72 72) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5630,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2713 49),Z6524,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3559,Z7431,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3848,Z7711,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4909,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,Z5824,Z1989,Z1989⟩,⟨(R u127 Z3061 127),Z6720,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z247,(R Z4088 u102 102),Z247,Z247⟩,⟨Z1268,(R Z5094 u87 87),Z1268,Z1268⟩,⟨Z2249,Z6070,Z2249,Z2249⟩,⟨(R u110 Z3217 110),Z6961,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4478 u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1447,(R Z5517 u26 26),Z1447,Z1447⟩,⟨Z2541,Z6292,Z2541,Z2541⟩,⟨Z3375,Z7118,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1761 u102 102),Z5683,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2764 56),Z6560,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3618,Z7577,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R Z7754 u108 108),(R u1 Z92 1)⟩,⟨(R Z969 u87 87),(R Z4977 u26 26),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u40 Z2045 40),Z5915,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3092,Z6778,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z317 15),Z4168,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1326,Z5136,Z1326,Z1326⟩,⟨(R u110 Z2329 110),Z6120,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3250 127),Z6989,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4574 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1499,(R (R Z5550 u26 26) u36 36),Z1499,Z1499⟩,⟨(R u113 Z2575 113),Z6428,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,Z7151,Z3451,Z3451⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4827 u72 72) u96 96),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1809,(R (R Z5723 u96 96) u102 102),Z1809,Z1809⟩,⟨(R u56 (R Z2881 u24 24) 56),Z6591,(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩,⟨Z3663,Z7630,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3994 u26 26) u72 72),Z7806,Z141⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5003 u96 96) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2119 106),Z5992,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3127 63),(R Z6834 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4370 u26 26),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1361,(R Z5164 u102 102),Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6162,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z7014,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z580,Z4680,Z580,Z580⟩,⟨(R u86 Z1546 86),(R Z5589 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2636 113),(R Z6474 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7348 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4854 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z5757 u36 36) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2958 113),(R Z6655 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3726,Z7651,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R Z7662 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z4860 u36 36) u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1893,(R Z5764 u36 36),Z1893,Z1893⟩,⟨(R (R Z2989 u26 26) u42 42),Z6667,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4006 u72 72) u96 96),Z7841,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1075 u87 87),(R Z5010 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6006,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u127 Z3151 127),Z6840,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z429,(R (R Z4378 u26 26) u96 96),Z429,Z429⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6234,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7030 u108 108),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨Z588,Z4714,Z588,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5600 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2681,Z6486,Z2681,Z2681⟩,⟨Z3521,Z7361,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,Z7694,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z4882 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1930,(R Z5802 u102 102),Z1930,Z1930⟩,⟨Z3018,Z6702,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z213 1),Z4050,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1247,Z5031,Z1247,Z1247⟩,⟨Z2212,Z6032,Z2212,Z2212⟩,⟨(R Z3200 u46 46),Z6890,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4430 u36 36),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5464 u36 36) u87 87) u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z6272,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3331,Z7098,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z630 15),(R Z4749 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5655 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z6540,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3585,(R Z7448 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7730,(R u65 Z62 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4917,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z2025 u104 104),Z5833,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3073,Z6732,Z3073,Z3073⟩⟩,⟨⟨Z269,Z4106,Z269,Z269⟩,⟨Z1282,(R (R Z5105 u26 26) u36 36),Z1282,Z1282⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6084 u108 108),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3225,Z6972,Z3225,Z3225⟩⟩,⟨⟨Z506,Z4498,Z506,Z506⟩,⟨Z1464,(R Z5531 u26 26),Z1464,Z1464⟩,⟨(R u49 Z2546 49),(R Z6330 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3403,Z7125,Z3403,Z3403⟩⟩,⟨⟨Z679,(R (R Z4812 u72 72) u87 87),Z679,Z679⟩,⟨(R Z1786 u36 36),Z5704,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6566,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3635,Z7591,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z113,Z3884,(R Z7762 u108 108),Z113⟩,⟨(R u84 Z1005 84),Z4983,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2095,Z5955,Z2095,Z2095⟩,⟨Z3101,Z6808,Z3101,Z3101⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4316 u26 26) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1336 u82 82),(R Z5144 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6132,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3255 127),Z6995,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4604 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R (R Z5557 u26 26) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z6448,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z7171,Z3462,Z3462⟩⟩,⟨⟨(R u110 Z713 110),(R (R Z4838 u72 72) u96 96),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1815,(R Z5731 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2921 49),Z6600,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3694,Z7637,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R Z7673 u108 108),(R u1 Z16 1)⟩,⟨(R u79 Z751 79),(R (R Z4866 u36 36) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z5777 u36 36),Z1911,Z1911⟩,⟨Z2995,Z6671,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4014 u72 72) u102 102),(R Z7848 u108 108),(R u84 Z175 84)⟩,⟨(R u86 Z1111 86),(R Z5015 u36 36),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6011 u108 108),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u127 Z3163 127),Z6847,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4386 u26 26) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6246,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),Z7056,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨Z1619,(R Z5607 u96 96),Z1619,Z1619⟩,⟨(R u84 Z2689 84),Z6492,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3538,(R Z7390 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7699,(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R Z4893 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z1937 40),(R Z5807 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z3037 63),Z6707,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4068 u26 26),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1257 u17 17) u26 26),Z5045,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨Z3208,Z6899,Z3208,Z3208⟩⟩,⟨⟨Z491,Z4438,Z491,Z491⟩,⟨(R u84 Z1429 84),(R (R Z5477 u87 87) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2533 113),Z6283,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7109,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z646 79),(R Z4756 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5663 u36 36) u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),Z6548,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3594,(R Z7480 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7736 u108 108),(R u65 Z68 65)⟩,⟨Z936,(R Z4966 u26 26),Z936,Z936⟩,⟨(R u40 Z2032 40),Z5855,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3082,Z6738,Z3082,Z3082⟩⟩,⟨⟨(R u86 Z290 86),Z4120,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1287,Z5115,Z1287,Z1287⟩,⟨Z2314,Z6094,Z2314,Z2314⟩,⟨(R u63 Z3238 63),Z6980,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4518 u96 96) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,(R (R Z5540 u26 26) u96 96),Z1478,Z1478⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6404,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3417,(R Z7132 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z692,(R (R (R Z4816 u26 26) u36 36) u72 72),Z692,Z692⟩,⟨Z1796,(R (R Z5712 u36 36) u96 96),Z1796,Z1796⟩,⟨(R u127 Z2846 127),Z6572,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3642,Z7596,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3915 u87 87),Z7774,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4990,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2107 u42 42),Z5968,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3118 u108 108),Z6819,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z364,(R (R Z4334 u87 87) u102 102),Z364,Z364⟩,⟨Z1341,(R Z5152 u36 36),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6147,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3259 127),Z7000,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z565,(R Z4618 u102 102),Z565,Z565⟩,⟨(R u86 Z1531 86),(R Z5573 u26 26),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2622 113),Z6456,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,Z7332,Z3467,Z3467⟩⟩,⟨⟨(R u110 Z717 110),(R Z4844 u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1854,(R Z5743 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2932 49),Z6619,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z7642,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R Z7681 u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R (R Z4871 u72 72) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1918 u102 102),(R Z5784 u36 36),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z3003 106),(R Z6679 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4026 u72 72),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5020 u36 36),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6020,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3175,Z6871,Z3175,Z3175⟩⟩,⟨⟨Z455,(R Z4400 u26 26),Z455,Z455⟩,⟨Z1394,(R (R Z5430 u26 26) u87 87),Z1394,Z1394⟩,⟨(R u49 Z2515 49),Z6254,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7067,Z3319,Z3319⟩⟩,⟨⟨(R Z613 u108 108),(R Z4739 u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1630 u24 24),(R Z5619 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),Z6497,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,Z7423,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3842,(R Z7707 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4900 u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u40 Z1978 40),(R Z5813 u102 102),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3051 127),Z6713,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4080 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,Z5056,Z1264,Z1264⟩,⟨(R Z2240 u108 108),Z6064,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3214,Z6923,Z3214,Z3214⟩⟩,⟨⟨Z497,Z4462,Z497,Z497⟩,⟨Z1436,(R (R Z5510 u26 26) u96 96),Z1436,Z1436⟩,⟨(R u113 Z2537 113),Z6288,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3359,Z7115,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z657 79),(R Z4762 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u42 42),(R Z5676 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2750,(R Z6552 u108 108),Z2750,Z2750⟩,⟨Z3614,Z7568,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R Z7743 u108 108),(R u1 Z89 1)⟩,⟨(R u84 Z951 84),(R (R Z4970 u26 26) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z2039 40),Z5890,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3087,Z6746,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z309 15),(R Z4146 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1320,Z5126,Z1320,Z1320⟩,⟨(R Z2319 u46 46),Z6106,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3247 63),Z6984,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4555 u36 36) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1495,(R (R Z5545 u26 26) u36 36),Z1495,Z1495⟩,⟨(R u113 Z2570 113),Z6414,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3433,(R Z7140 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4822 u26 26) u72 72),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1800,(R (R Z5719 u96 96) u102 102),Z1800,Z1800⟩,⟨(R u56 Z2870 56),(R Z6583 u108 108),(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3649,Z7620,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3976 u72 72),Z7794,(R u65 Z129 65)⟩,⟨Z1037,Z5000,Z1037,Z1037⟩,⟨(R u106 Z2113 106),Z5984,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3122 u108 108),Z6828,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4356 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R Z5159 u102 102),Z1350,Z1350⟩,⟨Z2401,Z6158,Z2401,Z2401⟩,⟨Z3264,Z7007,Z3264,Z3264⟩⟩,⟨⟨Z576,Z4644,Z576,Z576⟩,⟨(R u86 Z1535 86),(R Z5582 u26 26),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2633 113),Z6470,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,Z7341,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1868 u108 108),(R (R Z5753 u36 36) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2947 113),Z6627,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3719,(R Z7647 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,Z7688,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z4877 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R Z5791 u102 102),Z1923,Z1923⟩,⟨(R u106 Z3008 106),(R Z6684 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4042 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),(R Z5025 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2193,Z6027,Z2193,Z2193⟩,⟨Z3188,Z6881,Z3188,Z3188⟩⟩,⟨⟨(R Z481 u42 42),(R Z4419 u26 26),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1413,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6260,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7079,Z3324,Z3324⟩⟩,⟨⟨(R Z617 u108 108),(R Z4743 u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5648,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2717 49),Z6534,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3572,Z7434,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,Z7720,(R u1 Z42 1)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4910 u96 96),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1990,Z5826,Z1990,Z1990⟩,⟨(R u127 Z3062 127),Z6721,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z249,Z4092,Z249,Z249⟩,⟨Z1271,(R Z5096 u87 87),Z1271,Z1271⟩,⟨Z2252,Z6078,Z2252,Z2252⟩,⟨(R u110 Z3220 110),Z6962,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4480 u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1452,(R Z5519 u26 26),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6310,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,Z7119,Z3376,Z3376⟩⟩,⟨⟨Z669,(R (R (R Z4803 u36 36) u72 72) u87 87),Z669,Z669⟩,⟨Z1765,Z5685,Z1765,Z1765⟩,⟨(R u56 Z2767 56),Z6561,(R u56 Z2767 56),(R u56 Z2767 56)⟩,⟨Z3619,Z7578,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,Z7757,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4978 u26 26),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5930,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z3093,Z6781,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z318 15),Z4174,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1327,(R (R Z5138 u36 36) u96 96),Z1327,Z1327⟩,⟨(R u110 Z2330 110),Z6122,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3251 127),Z6990,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4576 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,(R (R Z5551 u26 26) u102 102),Z1500,Z1500⟩,⟨(R Z2593 u82 82),(R Z6430 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3452,(R Z7164 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4828 u36 36) u72 72),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1810,(R (R Z5724 u96 96) u102 102),Z1810,Z1810⟩,⟨Z2912,Z6592,Z2912,Z2912⟩,⟨Z3665,Z7631,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z146,(R (R Z3996 u26 26) u72 72),(R Z7809 u108 108),Z146⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5004 u96 96),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2121,Z5994,Z2121,Z2121⟩,⟨(R u63 Z3128 63),Z6836,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4371 u26 26),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1364,Z5166,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6163,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z7024,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z581,Z4686,Z581,Z581⟩,⟨(R Z1549 u96 96),Z5596,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2645,(R Z6475 u108 108),Z2645,Z2645⟩,⟨Z3500,Z7350,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4855 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R (R Z5759 u36 36) u102 102),Z1873,Z1873⟩,⟨Z2961,(R Z6656 u108 108),Z2961,Z2961⟩,⟨Z3729,(R Z7655 u108 108),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27595 ok27595)
