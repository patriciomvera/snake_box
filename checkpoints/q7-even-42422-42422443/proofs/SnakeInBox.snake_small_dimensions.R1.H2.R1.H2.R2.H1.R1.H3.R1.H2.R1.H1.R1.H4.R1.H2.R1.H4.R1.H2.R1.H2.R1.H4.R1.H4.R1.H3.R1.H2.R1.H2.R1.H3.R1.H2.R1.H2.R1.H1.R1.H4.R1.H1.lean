import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s36808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 6567806583544469602324) (lf 57349)) (node (lf 188431) (lf 963864889196724268) (lf 9002984000946279481426) (lf 188431)) (node (lf 11953940565910645915652) (lf 8855220874082240544808) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 891794096455729172) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907719) (lf 3227973) (lf 14093533220) (lf 9731907719)) (node (lf 8486322024707362447522) (lf 963877535526600768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100948774286038799349235726) (lf 8043744281021662281772) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211047) (lf 122606955888682) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 3309923) (lf 9003056034351061729318) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 756683907872915472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 9150512907644345892928) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 122608700719172) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805747849) (lf 927831143100301328) (lf 118761349382226) (lf 10805747849)) (node (lf 103916399648939) (lf 8855193845887406506012) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 1004406080123928584) (lf 1843421) (lf 1843421)) (node (lf 1056887) (lf 103363220307976) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3440927) (lf 801722102901522452) (lf 1204363)) (node (lf 1564815) (lf 95663149137955) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 8855364989270316662824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 93464864047140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885902347) (lf 3359055) (lf 945859281344233508) (lf 2885902347)) (node (lf 15637749897) (lf 1008919579315667022) (lf 15637749897) (lf 15637749897)) (node (lf 1513271053890756686) (lf 9150422825756193669166) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946281) (lf 1826896) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87970662154376) (lf 3375473) (lf 8117414162626811232298) (lf 87970662154376)) (node (lf 1089973376418857106) (lf 9150359758868735950864) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1777753) (lf 981897974504915022) (lf 1777753) (lf 1777753)) (node (lf 70926621024345) (lf 1004423676739420234) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537361555) (lf 774704902311346204) (lf 7969840214434912895026) (lf 10537361555)) (node (lf 35738222026781) (lf 8264925057125391384604) (lf 35738222026781) (lf 35738222026781)) (node (lf 106389051217826615441096736) (lf 105012488142856) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056415) (lf 945830694042075144) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 882786898073387028) (lf 4630814725)) (node (lf 1843361) (lf 837769597188259894) (lf 1843361) (lf 1843361)) (node (lf 127557845942408) (lf 6715398563727063498796) (lf 127557845942408) (lf 127557845942408)) (node (lf 136905372803301) (lf 122609640030244) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957921293) (lf 3293523) (lf 990907372917112868) (lf 24740957921293)) (node (lf 8633913991695816810658) (lf 981902379597906006) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 9150593962542034059310) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986913395) (lf 1004406082942500914) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 3219847) (lf 118759872987196) (lf 14161207443)) (node (lf 1499191) (lf 864770298930003984) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 1080981565829988436) (lf 1843417) (lf 1843417)) (node (lf 17249018089) (lf 122609640243282) (lf 17249018089) (lf 17249018089))) (node (node (lf 85835946946058649289785356) (lf 981891931620196380) (lf 1098981670956695612) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 7896134290838605381660) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 1004400582834143244) (lf 1925349) (lf 1925349)) (node (lf 2105593) (lf 103363488743436) (lf 2105593) (lf 2105593)))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11140382756) (lf 11208302727)) (node (lf 6778363941) (lf 927843788759089210) (lf 6778363941) (lf 6778363941)) (node (lf 120410416439435) (lf 7600923344060025405484) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 1004411579695415334) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3539291) (lf 120957419880486) (lf 1140973579)) (node (lf 103365704237196) (lf 1117024662070427760) (lf 103365704237196) (lf 103365704237196)) (node (lf 64327135158293) (lf 864793388674187322) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 1004410481660166204) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659603) (lf 119859854393379) (lf 120959567364166) (lf 5838659603)) (node (lf 16711606441) (lf 1116971880478834704) (lf 16711606441) (lf 16711606441)) (node (lf 9224371956933029609626) (lf 14965792804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 666607514057605128) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 1008913530189774888) (lf 1098986069003206724) (lf 121506572181645)) (node (lf 12953559201) (lf 6715389554328785485864) (lf 12953559201) (lf 12953559201)) (node (lf 7315726437) (lf 81370236092436) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 801722100888141844) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 107762072190996) (lf 155655)) (node (lf 1319067) (lf 1008913530458210348) (lf 1098997064119713880) (lf 1319067)) (node (lf 1630279) (lf 837761895305265192) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118569510) (lf 972858889748545556) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 11342520455) (lf 3162439) (lf 884772) (lf 11342520455)) (node (lf 1384489) (lf 1008911880586788928) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 8265123224305089069100) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 12617244732) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 3178857) (lf 108863060230186) (lf 10035172900632860393480)) (node (lf 3959873587) (lf 8855193839290336739344) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038389123694614) (lf 1080969471202066496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 972886377539240006) (lf 16712130743) (lf 16712130743))) (node (node (lf 1777813) (lf 963877532305375248) (lf 120960775323736) (lf 1777813)) (node (lf 138001394393259) (lf 6862963500321660567580) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 909801897895477256) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 9127460872) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597587) (lf 3178789) (lf 9002812830075578630164) (lf 1597587)) (node (lf 2214830097) (lf 963865988708352046) (lf 2214830097) (lf 2214830097)) (node (lf 15638143175) (lf 1008898681950863400) (lf 15638143175) (lf 15638143175)) (node (lf 66528037642281) (lf 122607492284452) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3490127) (lf 1098981670956531748) (lf 10403029131)) (node (lf 25841543503883) (lf 1117005970372755534) (lf 25841543503883) (lf 25841543503883)) (node (lf 1728595) (lf 9150449847353957941294) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 14764728412) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 3506545) (lf 107764085456946) (lf 3422724115)) (node (lf 7852236851) (lf 783705505637187600) (lf 7852236851) (lf 7852236851)) (node (lf 66526963769429) (lf 8043744299713359953998) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 1099000918181838922) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 837759151358033948) (lf 1098976173398556722) (lf 12550627475)) (node (lf 4362575917) (lf 8264961085922410414108) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 860268902083624972) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2023615) (lf 9003056017858387312648) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3359023) (lf 990873288056635412) (lf 10000375941)) (node (lf 1335331) (lf 927848737836482614) (lf 1335331) (lf 1335331)) (node (lf 58829174300683) (lf 8264925065921484406828) (lf 58829174300683) (lf 58829174300683)) (node (lf 136904835899561) (lf 122610311200804) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293049483) (lf 3359063) (lf 127550597431332) (lf 95118293049483)) (node (lf 1417261) (lf 1080981571400237142) (lf 1417261) (lf 1417261)) (node (lf 1089988771729391762) (lf 8855301946572114755638) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896979) (lf 1004413779524010034) (lf 7986896979) (lf 7986896979))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 134153036005436) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 8855301925681393827856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398278219) (lf 1080987063388209236) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332443) (lf 1044953867785855064) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663780156267462668) (lf 1080971123422527516) (lf 945859283089244220) (lf 85837127663780156267462668)) (node (lf 516155) (lf 963856087936303132) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1004411577950584844) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 9395896332) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 11408850980) (lf 11208417415)) (node (lf 56628003282983) (lf 963877535123947578) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713357) (lf 8855301941074556616748) (lf 13624713357) (lf 13624713357)) (node (lf 16846250155) (lf 1044926379995160614) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3318163) (lf 9002812839971183280166) (lf 5301985295)) (node (lf 12617883788) (lf 6862891436130552741904) (lf 12617883788) (lf 12617883788)) (node (lf 64327403610181) (lf 927843783457488954) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 990895278490615868) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237127) (lf 756694357259911184) (lf 13556645962) (lf 1237127)) (node (lf 2040001) (lf 9150548910053085855760) (lf 2040001) (lf 2040001)) (node (lf 53332555816989) (lf 630578720997998600) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846135485) (lf 7748299118475156291592) (lf 16846135485) (lf 16846135485))) (node (node (lf 8117288054694580748428) (lf 1116985077504344104) (lf 9002956971651933814852) (lf 8117288054694580748428)) (node (lf 565315) (lf 774711500521963560) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 860280997248581652) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 945837291111481364) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 115458653700116) (lf 1138821)) (node (lf 1826977) (lf 1116999921515298860) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 864783493069537320) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 1044916484390510612) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 3293511) (lf 97861903990820) (lf 11342520453)) (node (lf 57727112224777) (lf 1080971125838446656) (lf 57727112224777) (lf 57727112224777)) (node (lf 999912930287337614) (lf 9150593961442522431532) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 14966882372) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389081661512712200) (lf 3342697) (lf 118758665027626) (lf 10035389081661512712200)) (node (lf 63225878437907) (lf 6862963493724590800912) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804250415303) (lf 8855401031261475225664) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 108858899685446) (lf 16577781943) (lf 16577781943))) (node (node (lf 1777801) (lf 1008913528579162128) (lf 127558113624156) (lf 1777801)) (node (lf 7010609527555859234970) (lf 7895981168451274506268) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 945830694914506760) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 127552476479496) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 8117414150532183326740) (lf 1409359877)) (node (lf 6509830161) (lf 1008901980485435427) (lf 6509830161) (lf 6509830161)) (node (lf 14564237449) (lf 8855401018067335692328) (lf 14564237449) (lf 14564237449)) (node (lf 13282196226605860044840) (lf 107764957872164) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624270987) (lf 3244369) (lf 990899676335603748) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 119857706909780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 63228026200147) (lf 981880382318870574) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132188991568) (lf 15571083368) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5570256915) (lf 3252619) (lf 118759201898546) (lf 5570256915)) (node (lf 4093943829) (lf 819734302656217104) (lf 4093943829) (lf 4093943829)) (node (lf 1549304248956297302) (lf 8265123242996786741326) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130805) (lf 14966161488) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698373275) (lf 927831143905607708) (lf 7748515319844572790844) (lf 14698373275)) (node (lf 106115557187757) (lf 8855274910680699322396) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564909216) (lf 76972189581324) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445859000902036996286) (lf 9002677717688710758412) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1105927) (lf 3506479) (lf 945837292856688660) (lf 1105927)) (node (lf 417827) (lf 981891933365026870) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 819749695819005996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016041) (lf 134153237332004) (lf 16712016041) (lf 16712016041))) (node (node (lf 95118293082253) (lf 3178841) (lf 97867675353126) (lf 95118293082253)) (node (lf 33538124898317) (lf 1080983768276009050) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972369477) (lf 1008906378532257846) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 990896933328093234) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329093) (lf 3539327) (lf 118760409858116) (lf 1946329093)) (node (lf 12282388631) (lf 8043708236831480463376) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825608357357961242) (lf 9150566962934502342742) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946292525157864652858) (lf 122610311331932) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 103914386186381) (lf 783718705078321192) (lf 972880880853516348) (lf 103914386186381)) (node (lf 1564859) (lf 1116978477548601372) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 127552744914956) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3408193) (lf 945849385739436068) (lf 1122313)) (node (lf 56628540203047) (lf 1080966176089964602) (lf 56628540203047) (lf 56628540203047)) (node (lf 120959836651660) (lf 8265069181109560524844) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129722662957) (lf 14966669354) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892722831) (lf 3473761) (lf 8560136018197622521894) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 8043483056850111528976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 1080966172667183162) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114419) (lf 945863680263340100) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642899) (lf 783715955024183312) (lf 13556875338) (lf 14429642899)) (node (lf 33539064487979) (lf 9150593946049359642640) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406669852) (lf 1004384089891045384) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443482301) (lf 846751500763168776) (lf 16443482301) (lf 16443482301))) (node (node (lf 8117414157133615890572) (lf 837764099630121004) (lf 9003002007648207601732) (lf 8117414157133615890572)) (node (lf 1614019) (lf 8855211866882985787432) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 14966489108) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 81371108507668) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 9932996628) (lf 1138823)) (node (lf 1826971) (lf 864786796906020910) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 9150449844055423057960) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1098983322371915796) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3244363) (lf 1098976173398310948) (lf 1138699)) (node (lf 1333122667058069512) (lf 963883583041880142) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 62128917192783) (lf 7084387489496965791790) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 14966931530) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3260781) (lf 134151828045866) (lf 720655664502898824)) (node (lf 133603213598867) (lf 7895981161854204739600) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191327264458147414166) (lf 8855446067257749012544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393817) (lf 1004418179181199434) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6107144219) (lf 1116999919636250640) (lf 134155988795496) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 9150359765465805717532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 990896930509520904) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 8560136001704948105224) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 882786896194338836) (lf 2483134469)) (node (lf 12953329821) (lf 1080959579020197934) (lf 12953329821) (lf 12953329821)) (node (lf 118760544960648) (lf 9150566937645734903848) (lf 118760544960648) (lf 118760544960648)) (node (lf 132506789404841) (lf 122608834625572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3162451) (lf 972888576092618788) (lf 1155085)) (node (lf 102815948431499) (lf 131952334995540) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438002440724053245970) (lf 8265105211006091182126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843694) (lf 16376127604) (lf 17181843694) (lf 17181843694))) (node (node (lf 10403094675) (lf 3449251) (lf 134152364916786) (lf 10403094675)) (node (lf 1387141673934684180) (lf 837748701165731856) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 16711885015) (lf 9150593980134220103758) (lf 16711885015) (lf 16711885015)) (node (lf 17249018101) (lf 990907373118521426) (lf 17249018101) (lf 17249018101))) (node (node (lf 33537050976269) (lf 85767544659996) (lf 8560181066288524214332) (lf 33537050976269)) (node (lf 12685107373) (lf 8043645193033766928412) (lf 12685107373) (lf 12685107373)) (node (lf 942183) (lf 1004396184787566604) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 91268860657676) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 9002983966861419020308) (lf 4764803079)) (node (lf 3020234789) (lf 1080971125167358006) (lf 3020234789) (lf 3020234789)) (node (lf 13893197963) (lf 837764094328520748) (lf 13893197963) (lf 13893197963)) (node (lf 8255283307) (lf 14966636582) (lf 8255283307) (lf 8255283307))) (node (node (lf 11610988677) (lf 3359067) (lf 111061815083046) (lf 11610988677)) (node (lf 59927477723173) (lf 1080987068958376032) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045651) (lf 8265123229802647207990) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 122607492759602) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 107215269134371) (lf 134153572876356) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 963849490866536464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 8855446081551400173658) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 5460866824533992112136) (lf 2056379) (lf 2056379))) (node (node (lf 103914654638229) (lf 878307491728326696) (lf 9003056046445689634876) (lf 103914654638229)) (node (lf 1441187619047702560) (lf 8855419025868775440412) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990819) (lf 105012756578316) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 7969939272735994298380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740061023700435124228) (lf 3522881) (lf 13153894436) (lf 9740061023700435124228)) (node (lf 100617059377319) (lf 105564055699520) (lf 100617059377319) (lf 100617059377319)) (node (lf 14765555852) (lf 981879282807242796) (lf 14765555852) (lf 14765555852)) (node (lf 1639370194860933164) (lf 891817740988891178) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13892706439) (lf 3162467) (lf 7969876236634862157862) (lf 13892706439)) (node (lf 131403384971407) (lf 6420223621556246741008) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632852) (lf 7896134310629814681664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 990899676537126980) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 837759150552727568) (lf 14764703824) (lf 10134659209)) (node (lf 94905178124558541550665770) (lf 6862945485923151052828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305051) (lf 860280996443275272) (lf 15101305051) (lf 15101305051)) (node (lf 140754267373756) (lf 6936723444023752441864) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 778273) (lf 927836092177694764) (lf 115455969345616) (lf 778273)) (node (lf 1613893) (lf 7600842277067709333544) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 860290892853379092) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 7748380189865518874644) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 9002776801278559600660) (lf 90117)) (node (lf 778263) (lf 981879287706239020) (lf 9003002015344788996178) (lf 778263)) (node (lf 11953940565910645915652) (lf 9150368779262130241576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1004411578487455764) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731907719) (lf 3260741) (lf 14496235556) (lf 9731907719)) (node (lf 8486285992611741450374) (lf 981890282822516800) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 8265105209906579554348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1098983323848310826) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361898509) (lf 3342691) (lf 97867943788586) (lf 44531361898509)) (node (lf 1071961176664227982) (lf 7895963147455695224848) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 963875879145603136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130803) (lf 1099000917779185732) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319061) (lf 927848735286345744) (lf 120960372670546) (lf 1319061)) (node (lf 103916399648923) (lf 9150341751067296202780) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 1004410478170505224) (lf 15101304989) (lf 15101304989)) (node (lf 1056879) (lf 107761266884616) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335435) (lf 3473695) (lf 7969795161945964691476) (lf 1335435)) (node (lf 1826959) (lf 95668451049518) (lf 1826959) (lf 1826959)) (node (lf 14564253893) (lf 9150512894450206359592) (lf 14564253893) (lf 14564253893)) (node (lf 62129454243881) (lf 1564708) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5033517067) (lf 3408207) (lf 972880879511109668) (lf 5033517067)) (node (lf 127554691580040) (lf 1080977171206242382) (lf 127554691580040) (lf 127554691580040)) (node (lf 1513262256791076880) (lf 864786791604420654) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129856946257) (lf 14094426194) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1204243) (lf 3441009) (lf 9002893906963499352106) (lf 1204243)) (node (lf 8929061901273685835922) (lf 6862972500923845558288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348821) (lf 1008919572671791182) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950943320) (lf 1044946171204460618) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 783715955829489692) (lf 8560136024794692288562) (lf 10537361547)) (node (lf 4094124077) (lf 8855220867485170778140) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471084095537184) (lf 74774039224328) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056383) (lf 74774039101448) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 9002893894868871446548) (lf 9463472261)) (node (lf 12953329809) (lf 864791194952532022) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 6862972516317008347180) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 118753631862820) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 1098993765584617508) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 1008923975214694486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361344659) (lf 9150666020136072118318) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 882810542271004722) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013756563) (lf 3309947) (lf 120958896275516) (lf 12013756563)) (node (lf 30239992635415) (lf 7896071233846752313360) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 1008926169741606996) (lf 16711950553) (lf 16711950553)) (node (lf 16712016089) (lf 1099000918718709842) (lf 16712016089) (lf 16712016089))) (node (node (lf 85837127537679366701088780) (lf 1008895937198424092) (lf 7969939299124273365052) (lf 85837127537679366701088780)) (node (lf 12684992669) (lf 8043708243428550230044) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 1004406080392364044) (lf 1990885) (lf 1990885)) (node (lf 2105585) (lf 107761535320076) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 801731996492808228) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 927848738104918074) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314768011) (lf 864785692092792876) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943819) (lf 1004418176765280294) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3178845) (lf 127554489745446) (lf 1140973575)) (node (lf 12617883818) (lf 6198808649475800924176) (lf 12617883818) (lf 12617883818)) (node (lf 51133264076869) (lf 8043645209526441345082) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 1004413780195098684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659591) (lf 123158389325859) (lf 127556637229126) (lf 5838659591)) (node (lf 2039991) (lf 8043744265628499492880) (lf 2039991) (lf 2039991)) (node (lf 9224371956382669815962) (lf 122606687084582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 81372987424776) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 1080956280485314600) (lf 7969939303522319876164) (lf 121508719730837)) (node (lf 17248559293) (lf 6862963506918730334248) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 122605478903828) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 846758097832935444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 108861583835156) (lf 155659)) (node (lf 1319063) (lf 1080958479508570156) (lf 1099005860212736104) (lf 1319063)) (node (lf 47834057990151) (lf 8264979106917989695528) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 1004421474092253204) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 3211591) (lf 16375513124) (lf 9731907717)) (node (lf 22542605918217) (lf 1008911876090257472) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 8855419034664868462636) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 14966816828) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907356971112272592904) (lf 3211625) (lf 111062083518506) (lf 82209907356971112272592904)) (node (lf 3691405331) (lf 9150341744470226436112) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 1116998268757901376) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1004421477447696454) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319049) (lf 981874338628845584) (lf 127557845188696) (lf 1319049)) (node (lf 102816351084699) (lf 7084324429206577840156) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004413776705437704) (lf 794719) (lf 794719)) (node (lf 974959) (lf 115457848393736) (lf 974959) (lf 974959)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7231970434992514236436) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 963877534318641198) (lf 4362346525) (lf 4362346525)) (node (lf 14564253833) (lf 1080956277062533160) (lf 14564253833) (lf 14564253833)) (node (lf 13282196226605860044900) (lf 105015977410596) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3539279) (lf 107757508788260) (lf 11476770955)) (node (lf 32438747488267) (lf 117653516222499) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 927837186387722286) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577312605488510992464) (lf 14967079004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5570207763) (lf 3539313) (lf 108863597101106) (lf 5570207763)) (node (lf 3422855189) (lf 7895990169053459496976) (lf 3422855189) (lf 3422855189)) (node (lf 12691900407449987498068) (lf 8265105228598277226574) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 13872528070710259417176) (lf 122609640030288) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14698111123) (lf 878304192388087836) (lf 9002983983354093436978) (lf 14698111123)) (node (lf 4362575901) (lf 7084387479601361141788) (lf 4362575901) (lf 4362575901)) (node (lf 1013431976714764448) (lf 666609717040283660) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1958111) (lf 666609713080860684) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 1098959680724140052) (lf 13221601413)) (node (lf 303139) (lf 100066497560630) (lf 303139) (lf 303139)) (node (lf 58829979607051) (lf 8855220876281263800364) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638241449) (lf 12818677796) (lf 15638241449) (lf 15638241449))) (node (node (lf 10537246859) (lf 3408215) (lf 1099005860212703268) (lf 10537246859)) (node (lf 33538124898341) (lf 1117010368419266646) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 927841584434233398) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896947) (lf 122607492530226) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 3408255) (lf 108864805060676) (lf 1220629)) (node (lf 11437512784544503578646) (lf 9150449830861283524624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 67626206978123) (lf 1117015860944044116) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 122610042896472) (lf 8255332411) (lf 8255332411))) (node (node (lf 85837127663781805736230924) (lf 1116999920441557020) (lf 9002956967253887303740) (lf 85837127663781805736230924)) (node (lf 516151) (lf 981870486714220572) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 909804096918732812) (lf 1990887) (lf 1990887)) (node (lf 17249018081) (lf 115458116829196) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 801734195516096548) (lf 13355901063)) (node (lf 30239321546759) (lf 981891933633462330) (lf 30239321546759) (lf 30239321546759)) (node (lf 14832722061) (lf 9150449846254446313516) (lf 14832722061) (lf 14832722061)) (node (lf 15772246187) (lf 122606687453222) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3375457) (lf 7231970444888118886438) (lf 9731956875)) (node (lf 1433647) (lf 7084252365015470014480) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 8265069188806141919290) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 105015977803836) (lf 8121131109) (lf 8121131109))) (node (node (lf 1499287) (lf 878294295977984016) (lf 118760812511306) (lf 1499287)) (node (lf 2039977) (lf 8265123208911926280208) (lf 2039977) (lf 2039977)) (node (lf 51133398294557) (lf 1004379691844468744) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248985309) (lf 9002677715489687502856) (lf 17248985309) (lf 17248985309))) (node (node (lf 8117414157133615939732) (lf 1116985074618228776) (lf 8117540277710028996676) (lf 8117414157133615939732)) (node (lf 581699) (lf 7895981175048344272936) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 765693306889125908) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 972858889278357524) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 118757188632596) (lf 1204357)) (node (lf 1269911) (lf 819750800632234030) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 8043645199630836695080) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 105013293449236) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187977) (lf 3342663) (lf 972875381952888868) (lf 1187977)) (node (lf 1333088032240467976) (lf 1116999922857476160) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1071978770998050958) (lf 9150666019036560490540) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 13289119814) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 3178861) (lf 120957688315946) (lf 79724190736521)) (node (lf 102816619585683) (lf 7084324422609508073488) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 8265123235300205346880) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 122608834936902) (lf 16577650871) (lf 16577650871))) (node (node (lf 972865490509791368) (lf 1080953530431176720) (lf 14764834908) (lf 972865490509791368)) (node (lf 9224227824150620029098) (lf 8043555121041219354652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 1004418174752014344) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 9127690248) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 8560136008302017871892) (lf 2483101701)) (node (lf 6510092321) (lf 1008901984982138926) (lf 6510092321) (lf 6510092321)) (node (lf 15637979273) (lf 9150548923247225389096) (lf 15637979273) (lf 15637979273)) (node (lf 13282196226605860028456) (lf 107758515421220) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476885643) (lf 3260753) (lf 1044942872669356068) (lf 11476885643)) (node (lf 102816082665643) (lf 119859854393428) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026216531) (lf 1008901980485746734) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541480) (lf 1564780) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570453523) (lf 3375481) (lf 120958225186866) (lf 5570453523)) (node (lf 7852236837) (lf 8264961079325340647440) (lf 7852236837) (lf 7852236837)) (node (lf 1549304248956297300) (lf 8855419053356566134862) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16712130793) (lf 134155384815696) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618171440365453450) (lf 927848736091652124) (lf 7969876248729490063420) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 9150422815860589019164) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 122604942032908) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 9395535884) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 9002956945263654748180) (lf 1006706695)) (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 8264961094718503436332) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9150666052579048063144) (lf 134155384815652) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10537279629) (lf 3211609) (lf 103365233573926) (lf 10537279629)) (node (lf 59927477723179) (lf 1080983770423492698) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610195) (lf 1080963973643927606) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 1004423675128807474) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704491029) (lf 89619861889040) (lf 120959433146436) (lf 5704491029)) (node (lf 16577388723) (lf 8265069165716397735952) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608357357895706) (lf 8855446079352376918102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056435) (lf 1099000919389798492) (lf 2056435) (lf 2056435))) (node (node (lf 121506572230797) (lf 819747502097350696) (lf 9002983988851651575868) (lf 121506572230797)) (node (lf 1564855) (lf 8265105201110486532124) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1004418175020449804) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 9396125708) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541129293831) (lf 3440961) (lf 1098971775351734308) (lf 22541129293831)) (node (lf 88858040197222780681601030) (lf 927847087293972544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13557596300) (lf 8855364991469339918380) (lf 13557596300) (lf 13557596300)) (node (lf 1639371844329750628) (lf 860285396771553322) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11745222795) (lf 3490145) (lf 9002857875967457067046) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 8264843985735028801552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 9150593969139103825978) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114405) (lf 1004418178778546244) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159239) (lf 878297594512916496) (lf 134153975529546) (lf 12282159239)) (node (lf 32439015923739) (lf 9150666003643397701648) (lf 32439015923739) (lf 32439015923739)) (node (lf 1567303803656110108) (lf 74773166325768) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 140754267570396) (lf 882780298319003656) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 270363) (lf 878304193461829676) (lf 1044942872938086468) (lf 270363)) (node (lf 1630403) (lf 9150359772062875484200) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 860285395295158292) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 1098959680723779604) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 134150351650836) (lf 1204359)) (node (lf 1237135) (lf 878307492130979886) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 927833887852838952) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 3260747) (lf 882808885621522468) (lf 1812045835)) (node (lf 11342766217) (lf 981897979403911246) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412305) (lf 837765193840148526) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 655423) (lf 16040714415) (lf 16040714415))) (node (node (lf 79724123619464) (lf 3309933) (lf 6936777505910978658346) (lf 79724123619464)) (node (lf 837769598262853778) (lf 8043555114444149587984) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571222) (lf 9150593972437638709312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295513) (lf 972888576562495562) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959644179) (lf 878294296783290396) (lf 16375513196) (lf 3959644179)) (node (lf 1548349) (lf 6862972507520915324956) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 990866691188293640) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 882780299124572168) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 7748515297854340235284) (lf 4630618117)) (node (lf 15100813469) (lf 1080971124630487086) (lf 15100813469) (lf 15100813469)) (node (lf 127556637982856) (lf 8855446054063609479208) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016103) (lf 111057050353700) (lf 16712016103) (lf 16712016103))) (node (node (lf 15944059559947) (lf 3195219) (lf 7248412708) (lf 15944059559947)) (node (lf 129205167038635) (lf 131954482479188) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020455122562727954) (lf 8265123225404600696878) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 16375513183) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013707411) (lf 3506553) (lf 107764756545596) (lf 12013707411)) (node (lf 1387172460931465252) (lf 8264979093723850162192) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1777879) (lf 9150666037728258162766) (lf 1777879) (lf 1777879)) (node (lf 136905641238745) (lf 1004423677276291154) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129237020685) (lf 107212853379100) (lf 9002902924058358759484) (lf 51129237020685)) (node (lf 12685107357) (lf 8265006121918684200988) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 12818939916) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 93467883945996) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617434119) (lf 3506485) (lf 9003001981259928535060) (lf 2617434119)) (node (lf 2751766533) (lf 1116992774085738550) (lf 2751766533) (lf 2751766533)) (node (lf 15772377291) (lf 8043618180232095678508) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 1004400584578973734) (lf 7315742795) (lf 7315742795))) (node (node (lf 11611119757) (lf 3391835) (lf 11140726822) (lf 11611119757)) (node (lf 59926403915789) (lf 1117015863829921888) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 9150593966940080570422) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 105564055560256) (lf 13288210502) (lf 85771907383428)) (node (lf 12953510057) (lf 981863889644453904) (lf 12953510057) (lf 12953510057)) (node (lf 9224371956933029675210) (lf 9150593986731289870426) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 630578717038575624) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638221) (lf 927833893154439208) (lf 9002902928456405270596) (lf 103914654638221)) (node (lf 1441222253865320508) (lf 8855446047466539712540) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1597603) (lf 122604942622732) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 8117540246923703418892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188972292462395396) (lf 3547567) (lf 13288128548) (lf 1188972292462395396)) (node (lf 96218610196615) (lf 105558753960000) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 1008900880974118956) (lf 1695823) (lf 1695823)) (node (lf 1639371844329701420) (lf 909820589593149482) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 13892968591) (lf 3195235) (lf 9002893904764476096550) (lf 13892968591)) (node (lf 131403384938639) (lf 6862945479326081286160) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 8043708263219759530048) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1004423676336767044) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237141) (lf 878304191582781456) (lf 15570108496) (lf 1237141)) (node (lf 94905178124558541550665754) (lf 7084306414808068325404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810651) (lf 12818907144) (lf 1810651) (lf 1810651)) (node (lf 137455329837244) (lf 9002758780282980319240) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 221207) (lf 927848737165393964) (lf 990910671452045392) (lf 221207)) (node (lf 1459221260487139394) (lf 783718699776720936) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 134155989721284) (lf 846758100181942292) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408145) (lf 7969741118750436147220) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 548869) (lf 3424531) (lf 97866467393556) (lf 548869)) (node (lf 778255) (lf 981891932693938220) (lf 1098993765584830546) (lf 778255)) (node (lf 1876165) (lf 8855256902879259574312) (lf 1876165) (lf 1876165)) (node (lf 7986798631) (lf 909808494965243924) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520455) (lf 3293509) (lf 14764703780) (lf 11342520455)) (node (lf 8486322021408760414342) (lf 981891934036115520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 8855401020266358947884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 12819251250) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361898505) (lf 3424615) (lf 103365502009386) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 8043537100045640073232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 981890277923520576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 909835982755938374) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220745) (lf 89619862028304) (lf 14093746258) (lf 1220745)) (node (lf 138001394393267) (lf 6420241642551826022428) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 891787499385962504) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 108860778528776) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597579) (lf 3490079) (lf 8560090972305744085012) (lf 1597579)) (node (lf 8191210140627507527822) (lf 95663149309998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995717) (lf 963862685006069800) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642341) (lf 778276) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80396297311661228071944203) (lf 3440975) (lf 990895278289027108) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 1080977173353726030) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 8265006131814288850990) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695761) (lf 14966997074) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 3457393) (lf 93465736773674) (lf 1543675923)) (node (lf 4094058533) (lf 7084333429808762830864) (lf 4094058533) (lf 4094058533)) (node (lf 66526426882133) (lf 1080977167783460942) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259515496) (lf 111057922941002) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550643867) (lf 878297595318222876) (lf 9002857882564526833714) (lf 12550643867)) (node (lf 4094124061) (lf 9150368772665060474908) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095471648) (lf 122604674187272) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 9002956938666584981512) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 9002902902068126203924) (lf 10000343173)) (node (lf 15100813457) (lf 878307492667850806) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 7084333445201925619756) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789388457) (lf 122610042732580) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887652997285959254020) (lf 3490133) (lf 990910671452045348) (lf 9887652997285959254020)) (node (lf 8633913990596238000266) (lf 1008923977362178134) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089990970954113218) (lf 864791189650931766) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 1004410480989077554) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 3416479) (lf 127555966140476) (lf 14161240211)) (node (lf 65424633258023) (lf 8043645186436697161744) (lf 65424633258023) (lf 65424633258023)) (node (lf 2040025) (lf 1080983764853276756) (lf 2040025) (lf 2040025)) (node (lf 9445854497302812360920) (lf 990910671653404760) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280084) (lf 1008913529384468508) (lf 8117513251714218213436) (lf 85837127663781805736280084)) (node (lf 864795044787617948) (lf 8265069172313467502620) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876163) (lf 1004410478438940684) (lf 1876163) (lf 1876163)) (node (lf 2105569) (lf 108861046964236) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 846767993437601828) (lf 11208351879)) (node (lf 1368103) (lf 102265520816186) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8043645201829859950636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 972868785353195558) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3244381) (lf 11140956198) (lf 3154255887)) (node (lf 11611226252) (lf 6346382602065745772560) (lf 11611226252) (lf 11611226252)) (node (lf 64327672078421) (lf 8265006138411358617658) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 1004418178241675324) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 734172510832263184) (lf 13288439878) (lf 5838921751)) (node (lf 1581225) (lf 8265105194513416765456) (lf 1581225) (lf 1581225)) (node (lf 1810525) (lf 122608834625599) (lf 1810525) (lf 1810525)) (node (lf 16846332125) (lf 6567707497755597504520) (lf 16846332125) (lf 16846332125))) (node (node (lf 121508719730829) (lf 1080971124227833896) (lf 8117513256112264724548) (lf 121508719730829)) (node (lf 1153027620231151776) (lf 7084324435803647606824) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258181) (lf 747678908379611156) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 882786895388770324) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 111060607123476) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 1080971124496269356) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 8855274917277769089064) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 990873288258060308) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342520453) (lf 3227975) (lf 846774590507466788) (lf 11342520453)) (node (lf 57727112241189) (lf 1008913531800387648) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532684431) (lf 9150566939844758159404) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 13154902084) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728588) (lf 3228009) (lf 11409162282) (lf 10035389081661512728588)) (node (lf 3959840787) (lf 6420241635954756255760) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415315) (lf 8043744292016778559552) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880247) (lf 990900776048754758) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563942537) (lf 981891930814890000) (lf 14496399448) (lf 14563942537)) (node (lf 138001260109995) (lf 7600833263271384809500) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 122604673957896) (lf 778331) (lf 778331)) (node (lf 974943) (lf 118756383326216) (lf 974943) (lf 974943)))) (node (node (node (lf 1089541) (lf 3227941) (lf 846758099175309332) (lf 1089541)) (node (lf 6509830173) (lf 981880387217866798) (lf 6509830173) (lf 6509830173)) (node (lf 15637995657) (lf 1116985074618368040) (lf 15637995657) (lf 15637995657)) (node (lf 13282160193960349040680) (lf 103360468844580) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3178833) (lf 945863679390810148) (lf 13624254603)) (node (lf 58827831894059) (lf 117658683621460) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757764691) (lf 8265069182209072152622) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132323242064) (lf 15570821224) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3422740499) (lf 3277173) (lf 111062620389426) (lf 3422740499)) (node (lf 7852154917) (lf 8264925050528321617936) (lf 7852154917) (lf 7852154917)) (node (lf 1549291054346977364) (lf 8855401038958056620110) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 13872528070710125199448) (lf 122610042732624) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 12550627467) (lf 864780749122306076) (lf 9003056040948131495986) (lf 12550627467)) (node (lf 35738221912093) (lf 837755298235498524) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191840) (lf 1004384090159480844) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1958079) (lf 81373255860236) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 7969939277134040809492) (lf 13221666949)) (node (lf 319523) (lf 107214598209590) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 7084369473998944649260) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16712081641) (lf 7248535588) (lf 16712081641) (lf 16712081641))) (node (node (lf 11610988683) (lf 3424599) (lf 134148204101668) (lf 11610988683)) (node (lf 24741897609229) (lf 1008926174237950042) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 963870381587464246) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 1004418177570586674) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946329107) (lf 3473791) (lf 13153992772) (lf 1946329107)) (node (lf 11437512784544503480342) (lf 927820693713305616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133398212635) (lf 1117024657037197396) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266875) (lf 1099000919121363032) (lf 8255266875) (lf 8255266875))) (node (node (lf 86322065875085) (lf 774711505823563816) (lf 8117540273311982485564) (lf 86322065875085)) (node (lf 516143) (lf 1008892084881096732) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1004413776973873164) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 118756651761676) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 909820588183601188) (lf 13356032135)) (node (lf 56628540153895) (lf 1008908582051905594) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832672909) (lf 927836086876094508) (lf 14832672909) (lf 14832672909)) (node (lf 1126030764498567338) (lf 1099000915765919782) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956871) (lf 3408225) (lf 846767994779959334) (lf 9731956871)) (node (lf 25841409253391) (lf 7600761199080276983824) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610133) (lf 981886979388637242) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131093) (lf 891820484734795844) (lf 8121131093) (lf 8121131093))) (node (node (lf 1761431) (lf 774708755769425936) (lf 120959835799626) (lf 1761431)) (node (lf 136352328237224) (lf 9150566924451595370512) (lf 136352328237224) (lf 136352328237224)) (node (lf 53332555767837) (lf 860268901815189512) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248985277) (lf 9127100424) (lf 17248985277) (lf 17248985277))) (node (node (lf 8117414157133615939724) (lf 783720904101576748) (lf 972885278900027460) (lf 8117414157133615939724)) (node (lf 614467) (lf 8043555127638289121320) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 12819005460) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 990873288056274964) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 120956211920916) (lf 1335429)) (node (lf 1269903) (lf 878301994572759086) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 8265006128515753967656) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 81371108990996) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342585993) (lf 3162443) (lf 1044932977064558628) (lf 11342585993)) (node (lf 1333122667058085924) (lf 113255335444515) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1071978770998018190) (lf 819750795330633774) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 14966898758) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 3195245) (lf 127554758180906) (lf 88520417976457)) (node (lf 133603213631667) (lf 7600833256674315042832) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 8855419045659984740416) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 1099000917913403462) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 1080971122617221136) (lf 134155183489116) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8264916049926136627228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 972852292678778888) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 134149546344456) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 9002857866071852417044) (lf 4630585349)) (node (lf 1319069) (lf 1008901980485607470) (lf 1319069) (lf 1319069)) (node (lf 15638143113) (lf 8265123222106065813544) (lf 15638143113) (lf 15638143113)) (node (lf 136905372803303) (lf 122608700391460) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3293521) (lf 107759387836452) (lf 13624369291)) (node (lf 96218878664843) (lf 123156241842260) (lf 96218878664843) (lf 96218878664843)) (node (lf 63227757748243) (lf 1080959575597416494) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753663541480) (lf 884831) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 127555295051826) (lf 82814444134824463330082835)) (node (lf 7852236821) (lf 9150404794865009737744) (lf 7852236821) (lf 7852236821)) (node (lf 15101272279) (lf 9150566958536455831630) (lf 15101272279) (lf 15101272279)) (node (lf 16712130777) (lf 972892974609006674) (lf 16712130777) (lf 16712130777))) (node (node (lf 1286173) (lf 85767544397852) (lf 8117450201319434911804) (lf 1286173)) (node (lf 12953559227) (lf 7600923335263932383260) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 1004393985764278284) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 801717702841630732) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 8117540251321749930004) (lf 1543577607)) (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 14698537163) (lf 8855256905078282829868) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 12819152934) (lf 1925227) (lf 1925227))) (node (node (lf 11611021453) (lf 3277145) (lf 107763280150566) (lf 11611021453)) (node (lf 59926403964941) (lf 1117012567442522202) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 8265105215404137693238) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 1044940128856637490) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 107212852977692) (lf 127556503011396) (lf 10182981046450943836164)) (node (lf 12282290327) (lf 8855364976076177129488) (lf 12282290327) (lf 12282290327)) (node (lf 121510733439179) (lf 9150593984532266614870) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056427) (lf 127550597431391) (lf 2056427) (lf 2056427))) (node (node (lf 121508719730843) (lf 837761900606865448) (lf 990895279363031100) (lf 121508719730843)) (node (lf 1564847) (lf 8855401011470265925660) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 972854491702034444) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 3473729) (lf 11945787428) (lf 9740061023700435124228)) (node (lf 88859811120682653817520134) (lf 927848738507571264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765605004) (lf 9150512896649229615148) (lf 14765605004) (lf 14765605004)) (node (lf 13429734148749317144620) (lf 846770194809847850) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892706443) (lf 3514795) (lf 882796791798988838) (lf 13892706443)) (node (lf 96218744414351) (lf 8855139796094808195088) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 9150666026733141884986) (lf 64327135043605) (lf 64327135043605)) (node (lf 136355885498596) (lf 972885278027612228) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429642887) (lf 819744752043212816) (lf 14093533264) (lf 14429642887)) (node (lf 67623924949035) (lf 6346436651858344083484) (lf 67623924949035) (lf 67623924949035)) (node (lf 1567305453124878364) (lf 122604673597448) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 140754267570364) (lf 1098953083654012936) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 270359) (lf 864785697394393132) (lf 972892974139195472) (lf 270359)) (node (lf 1663171) (lf 6715398561528040243240) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 801722103908155412) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 91269397528596) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 6936777493816350752788) (lf 1335431)) (node (lf 1564823) (lf 927837191689322542) (lf 1564823) (lf 1564823)) (node (lf 14430036103) (lf 8043708250025619996712) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 122606686879780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3293515) (lf 891816085010481188) (lf 2885787659)) (node (lf 15637749927) (lf 981897981551394894) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 8264979110216524578862) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 1564752) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170764) (lf 3342701) (lf 9002812842170206535722) (lf 87970662170764)) (node (lf 1089973376620322978) (lf 8264916043329066860560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061472918) (lf 9150666030031676768320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122649) (lf 1004421477716131914) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107127827) (lf 774704900767768604) (lf 7231970451485188653106) (lf 6107127827)) (node (lf 4362575931) (lf 7084333436405832597532) (lf 4362575931) (lf 4362575931)) (node (lf 53332555800657) (lf 1004423672310235144) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056439) (lf 7748515291257270468616) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3375401) (lf 7969876226739257507860) (lf 2483200005)) (node (lf 1319057) (lf 1116988376039227438) (lf 1319057) (lf 1319057)) (node (lf 1044953874094915720) (lf 9150593959243499175976) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136904835915945) (lf 122609103093796) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 24740152582155) (lf 3227987) (lf 134148203872292) (lf 24740152582155)) (node (lf 129205167022219) (lf 136350381572180) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361377491) (lf 8855419035764380090414) (lf 133605361377491) (lf 133605361377491)) (node (lf 17181843688) (lf 16376389748) (lf 17181843688) (lf 17181843688))) (node (node (lf 14161191059) (lf 3539321) (lf 12617121852) (lf 14161191059)) (node (lf 1387172460931465236) (lf 9150422809263519252496) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 16711885015) (lf 981902372551442516) (lf 16711885015) (lf 16711885015)) (node (lf 16712114409) (lf 1044950569250971730) (lf 16712114409) (lf 16712114409))) (node (node (lf 51131384569877) (lf 963877533110681628) (lf 7969903270327254335548) (lf 51131384569877)) (node (lf 106115557073053) (lf 8855301932278463594524) (lf 106115557073053) (lf 106115557073053)) (node (lf 106994141370981130044981282) (lf 14966423564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 765688907835981836) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 9003056024455457079316) (lf 4765048839)) (node (lf 6778331173) (lf 864793393975787578) (lf 6778331173) (lf 6778331173)) (node (lf 14698504331) (lf 8264979109117012951084) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 1004406082137194534) (lf 7315742763) (lf 7315742763))) (node (node (lf 6346382602072256233604) (lf 3473755) (lf 115459861659686) (lf 6346382602072256233604)) (node (lf 59927477723149) (lf 1117015865977405536) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158341) (lf 9150666024534118629430) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 13086916643) (lf 115462009143366) (lf 1237015)) (node (lf 1581239) (lf 1008885487811330064) (lf 1581239) (lf 1581239)) (node (lf 8191345281055680184474) (lf 9150666044325327929434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 76974940848136) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 963862690173468712) (lf 9002920942854914785348) (lf 121508719763613)) (node (lf 11806492703664705601568) (lf 9150593952646429409308) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1099000914021089292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 765693303332306964) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188972292932182022) (lf 3178821) (lf 13556596772) (lf 1188972292932182022)) (node (lf 100617059360903) (lf 107215269298240) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139655) (lf 1080958476085788716) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 990896932791222314) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3228003) (lf 91266713518118) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 7084306408210998558736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 8265069192104676802624) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 1044942872669577284) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237129) (lf 864780748316999696) (lf 884816) (lf 1237129)) (node (lf 94905178124558541550600218) (lf 756690504942682140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 14966390792) (lf 14832853149) (lf 14832853149)) (node (lf 140753864720572) (lf 93467615510536) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 221199) (lf 94568939421740) (lf 8117540285406610391122) (lf 221199)) (node (lf 1459212463387459588) (lf 8043564134837543878696) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 1004406080929234964) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 9002758786880050085908) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 90119) (lf 3490067) (lf 103364025614356) (lf 90119)) (node (lf 86441664369572614215221262) (lf 1008900885470511148) (lf 9003002018643323879512) (lf 86441664369572614215221262)) (node (lf 1613957) (lf 7084387486198430908456) (lf 1613957) (lf 1613957)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663))) (node (node (lf 1122439) (lf 3342661) (lf 15570108452) (lf 1122439)) (node (lf 8486322024707295297670) (lf 1008911876090232867) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717255) (lf 9150548925446248644652) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927759) (lf 14966734898) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361882121) (lf 3506535) (lf 107763548586026) (lf 44531361882121)) (node (lf 1466419) (lf 8264898028930557345808) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 1008911876090396736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 1004418178912763974) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563844233) (lf 107212048072720) (lf 134154512400466) (lf 14563844233)) (node (lf 103916399583387) (lf 6715389547731715719196) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810589) (lf 1004411577682149384) (lf 1810589) (lf 1810589)) (node (lf 1007727) (lf 111059801817096) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3522847) (lf 801722104780570644) (lf 1335443)) (node (lf 1318945) (lf 107214061338670) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 981877083783987240) (lf 13356277897) (lf 13356277897)) (node (lf 62129454227497) (lf 1826852) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9597722763) (lf 3457359) (lf 1044938474622779428) (lf 9597722763)) (node (lf 32438747504683) (lf 1117005968225271886) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756624) (lf 8855301942174068244526) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 70926084186193) (lf 14497079384) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1812111379) (lf 3482023) (lf 103366038880306) (lf 1812111379)) (node (lf 4094058517) (lf 7600842263873569800208) (lf 4094058517) (lf 4094058517)) (node (lf 66526963769431) (lf 1117005965339295822) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872528070710259515480) (lf 122609103372362) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698127515) (lf 878301993364799516) (lf 9002893911361545863218) (lf 14698127515)) (node (lf 33539064438813) (lf 819740899725983772) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471083827036192) (lf 1099000913752653832) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023647) (lf 8117540244724680163336) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 7969903248337021779988) (lf 13221568645)) (node (lf 15101075617) (lf 927841589735833654) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 783720898799976492) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016101) (lf 120952655151140) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731940491) (lf 3539285) (lf 1098997064119549988) (lf 9731940491)) (node (lf 8633913991695749628042) (lf 1080981569252753494) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 8265006136212335362102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 3359103) (lf 12617351228) (lf 14161436819)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1117012562409111636) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1004423677678944344) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 1080953531236483100) (lf 8560235109484052758588) (lf 85837127663781805736280076)) (node (lf 532543) (lf 8855364982673246896156) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 891789698409218060) (lf 1876131) (lf 1876131)) (node (lf 2105537) (lf 111060070252556) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1098969576328445988) (lf 13355835527)) (node (lf 30239724216359) (lf 107214866645050) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722117) (lf 8265006130714777223212) (lf 14832722117) (lf 14832722117)) (node (lf 16846250187) (lf 1004421475300212774) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3277149) (lf 134151559610406) (lf 5301739535)) (node (lf 103365704237196) (lf 6420169578360718196752) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076821) (lf 8855301948771138011194) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131123) (lf 1004421476776607804) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237139) (lf 878287698908119056) (lf 134153707094086) (lf 1237139)) (node (lf 16711688361) (lf 8855401004873196158992) (lf 16711688361) (lf 16711688361)) (node (lf 53332555817045) (lf 12818677855) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846332093) (lf 7231790284410349322248) (lf 16846332093) (lf 16846332093))) (node (node (lf 6936696433977169445004) (lf 1116985074618007587) (lf 945863681135755332) (lf 6936696433977169445004)) (node (lf 1597507) (lf 7600833269868454576168) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1004393986301149204) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 81369229459476) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 9932767252) (lf 1106053)) (node (lf 1564833) (lf 1116987276527599660) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 9150422822457658785832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 1044940126843371540) (lf 15638257863) (lf 15638257863))) (node (node (lf 1122437) (lf 3260743) (lf 882803388063301668) (lf 1122437)) (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 8855446056262632734764) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 13154115652) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512728584) (lf 3309929) (lf 115460130095146) (lf 10035389081661512728584)) (node (lf 7718002739) (lf 6715389541134645952528) (lf 7718002739) (lf 7718002739)) (node (lf 119311441748119) (lf 8265105220901695832128) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1044943972181205062) (lf 16577781975) (lf 16577781975))) (node (node (lf 1777825) (lf 1008895936393117712) (lf 134154915053656) (lf 1777825)) (node (lf 138001260109979) (lf 774704903452196892) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 945860934235734024) (lf 778327) (lf 778327)) (node (lf 909407) (lf 120955406614536) (lf 909407) (lf 909407)))) (node (node (node (lf 872488965) (lf 3260709) (lf 7969840197942238478356) (lf 872488965)) (node (lf 4362346513) (lf 981891932828155950) (lf 4362346513) (lf 4362346513)) (node (lf 15638143173) (lf 8265105207707556298792) (lf 15638143173) (lf 15638143173)) (node (lf 13282196222757368004648) (lf 122608163455012) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476787339) (lf 3211601) (lf 972885277557686308) (lf 11476787339)) (node (lf 90068884532267570048622626) (lf 117660831105108) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 47834460741651) (lf 963865983540953134) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323209296) (lf 15570108511) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5570224147) (lf 3309941) (lf 11946033202) (lf 5570224147)) (node (lf 7852154901) (lf 9150368766067990708240) (lf 7852154901) (lf 7852154901)) (node (lf 1549304248486510676) (lf 9150548944137946316878) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905775554793) (lf 122610311200848) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 878307490923020316) (lf 1098976173398786098) (lf 14698111115)) (node (lf 4094009373) (lf 8264979100320919928860) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564941984) (lf 105012755988492) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1827007) (lf 6567707499954620760076) (lf 1827007) (lf 1827007)))) (node (node (node (lf 882786900221427845) (lf 3457327) (lf 8117513229723985657876) (lf 882786900221427845)) (node (lf 352291) (lf 963870386754863158) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 7600878308063751618604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145129) (lf 14966161444) (lf 16175145129) (lf 16175145129))) (node (node (lf 9731940485) (lf 3490135) (lf 93469628776486) (lf 9731940485)) (node (lf 59926403964965) (lf 1008926176385433690) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076883) (lf 981884780365381686) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 1004421476105519154) (lf 7718199347) (lf 7718199347))) (node (node (lf 5704425491) (lf 3506559) (lf 115461874925636) (lf 5704425491)) (node (lf 12282388647) (lf 7896134284241535614992) (lf 12282388647) (lf 12282388647)) (node (lf 104575551798932480008470554) (lf 8265123247394833252438) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 1044956066809110620) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 878296496611885096) (lf 8560262131081817030716) (lf 103914386186389)) (node (lf 1581247) (lf 1080949679992766492) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 122604942393356) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 120955675049996) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 93463857414180) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 1008913531397734458) (lf 30239724199943) (lf 30239724199943)) (node (lf 14765605060) (lf 8043708252224643252268) (lf 14765605060) (lf 14765605060)) (node (lf 62129722712109) (lf 12819185706) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11745239183) (lf 3440993) (lf 7969840207837843128358) (lf 11745239183)) (node (lf 61026049810471) (lf 702640712344371216) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045637) (lf 1008908577555513402) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 1004411581708681284) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159251) (lf 878296495001272336) (lf 127556905664586) (lf 12282159251)) (node (lf 1531963) (lf 8855446040869469945872) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927572) (lf 666607518017028104) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17248788669) (lf 801715503818375176) (lf 17248788669) (lf 17248788669))) (node (node (lf 8117414155484147122316) (lf 819749701120606252) (lf 9002983993249698086980) (lf 8117414155484147122316)) (node (lf 680003) (lf 8264916056523206393896) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 9932890132) (lf 7852564549) (lf 7852564549)) (node (lf 3440907) (lf 1044916484390027284) (lf 3440907) (lf 3440907))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 127553281785876) (lf 1597573)) (node (lf 1564827) (lf 837765199141748782) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 8855301938875533361192) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 122605479493652) (lf 16577781959) (lf 16577781959))) (node (node (lf 1384585) (lf 3195211) (lf 97863783039012) (lf 1384585)) (node (lf 1333122667058085896) (lf 113262784577614) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8781650092016033906830) (lf 8264961095818015064110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 13557555274) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3244397) (lf 11409391658) (lf 720655664502898824)) (node (lf 133602945163411) (lf 774698306382430224) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571270) (lf 9150566950839874437184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 122609103142986) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 1116982327450206224) (lf 15570141288) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 8855211860285916020764) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 1004421473286946824) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 9002812823478508863496) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 7305793440084505690132) (lf 1409392645)) (node (lf 10805813393) (lf 1008913530592428078) (lf 10805813393) (lf 10805813393)) (node (lf 127557845958852) (lf 8855419032465845207080) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175145191) (lf 108858027065380) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3342673) (lf 1098986069003108388) (lf 13624500363)) (node (lf 129204361732267) (lf 123158389325908) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 1116988373153251374) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175186152) (lf 1826924) (lf 16175186152) (lf 16175186152))) (node (node (lf 10134659219) (lf 3424633) (lf 11946262578) (lf 10134659219)) (node (lf 7852040213) (lf 7084387473004291375120) (lf 7852040213) (lf 7852040213)) (node (lf 15101272279) (lf 8855446074954330406990) (lf 15101272279) (lf 15101272279)) (node (lf 141303956283625) (lf 1004421478253002834) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069837) (lf 89620667334684) (lf 9002893916859104002108) (lf 51129237069837)) (node (lf 103916399599773) (lf 864776895999770652) (lf 103916399599773) (lf 103916399599773)) (node (lf 876647) (lf 860280996711710732) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 76971182948364) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 972858890620960788) (lf 2617319431)) (node (lf 1466531) (lf 1080963977066709046) (lf 1466531) (lf 1466531)) (node (lf 15772278987) (lf 7084387488397454164012) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 11140849702) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246853) (lf 3293529) (lf 108862791794726) (lf 10537246853)) (node (lf 33538124849165) (lf 1080987066810892384) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995625029) (lf 8855401025763917086774) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 105015306715186) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312403) (lf 107213926793251) (lf 13154222148) (lf 10537312403)) (node (lf 16577388711) (lf 9150512881256066826256) (lf 16577388711) (lf 16577388711)) (node (lf 121510733439131) (lf 9150666042126304673878) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056411) (lf 134155384815724) (lf 2056411) (lf 2056411))) (node (node (lf 88521223348365) (lf 864783498371137576) (lf 9003002003250161090620) (lf 88521223348365)) (node (lf 1581121) (lf 9150548916650155622428) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1004421473555382284) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 76973062357004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188959098322862084) (lf 3506497) (lf 12616957988) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 105558753935395) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120959836651660) (lf 963864884029325356) (lf 120959836651660) (lf 120959836651660)) (node (lf 1639371844329750572) (lf 882798991828877354) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 11745222791) (lf 3539297) (lf 7748515307749944885286) (lf 11745222791)) (node (lf 131403384971431) (lf 6346436645261274316816) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632900) (lf 927847081992372288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 1004421477313478724) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 878301992559493136) (lf 14496235600) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 6420223628153316507676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305051) (lf 1004393985495842824) (lf 15101305051) (lf 15101305051)) (node (lf 1153058959936684220) (lf 91268592222216) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 270351) (lf 878307491996762156) (lf 990907372917112912) (lf 270351)) (node (lf 1728707) (lf 7084333443002902364200) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1004400583371014164) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 7231871355800711905300) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 7231925398996240449556) (lf 1597575)) (node (lf 1826967) (lf 927848737299611694) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 8265069178910537269288) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 105014769303588) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3342667) (lf 103359462211620) (lf 5033271307)) (node (lf 128104447402121) (lf 1008919577168183374) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 8855274920576303972398) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 778320) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170760) (lf 3285391) (lf 846770193803214890) (lf 87970662170760)) (node (lf 1089971177395601554) (lf 8855211853688846254096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 963883575726997582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 990902975072010314) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107389979) (lf 774708756574732316) (lf 846774591849726002) (lf 6107389979)) (node (lf 35738222026797) (lf 783712102706954268) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095537232) (lf 1044909887320743944) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056431) (lf 9002893888271801679880) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 8117450179329202356244) (lf 4630683653)) (node (lf 1581217) (lf 1116999921649516590) (lf 1581217) (lf 1581217)) (node (lf 127557845958792) (lf 9150666016837537234984) (lf 127557845958792) (lf 127557845958792)) (node (lf 15638257833) (lf 14965932068) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944059559941) (lf 3277139) (lf 972892974139195428) (lf 15944059559941)) (node (lf 6862972516324592599178) (lf 136352529055828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 8855446057362144362542) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 860290894866645042) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3187075) (lf 115461338054716) (lf 12013723795)) (node (lf 1387172460931350548) (lf 7600923328666862616592) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 16711950553) (lf 1008923970718318676) (lf 16711950553) (lf 16711950553)) (node (lf 16712114393) (lf 115455969452114) (lf 16712114393) (lf 16712114393))) (node (node (lf 51131384569869) (lf 981874339434151964) (lf 990895278289190972) (lf 51131384569869)) (node (lf 12953559213) (lf 927827290783072284) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 860285394758287372) (lf 1892581) (lf 1892581)) (node (lf 8657838145) (lf 97865930522636) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 1098959680724369428) (lf 9597689991)) (node (lf 3020201989) (lf 878307492936286266) (lf 3020201989) (lf 3020201989)) (node (lf 129207314800843) (lf 9150422824656682041388) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266891) (lf 1004410480183771174) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3490139) (lf 118758396592166) (lf 1171471)) (node (lf 103915460059277) (lf 1117024659922944112) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 7600923351756606799930) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 882808887433527356) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175955) (lf 117660831105059) (lf 118760544075846) (lf 3691175955)) (node (lf 1499305) (lf 1080943082922999824) (lf 1499305) (lf 1499305)) (node (lf 9224371956933029675162) (lf 9150666047623862812768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 7231754255613330292744) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 1008898686447255592) (lf 945863679390908484) (lf 103914386137229)) (node (lf 1441222253865320480) (lf 6420241649148895789096) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876069) (lf 105013292859412) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9932406804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972292932182020) (lf 3195205) (lf 655396) (lf 1188972292932182020)) (node (lf 6715398561535624495238) (lf 963875884313002048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806795) (lf 1116987273641623596) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211051) (lf 990885382885965866) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 3260771) (lf 9002956955159259398182) (lf 1187857)) (node (lf 1071961176664260774) (lf 7600815242275805528080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 8855365002464456196160) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896951) (lf 107759388057668) (lf 7986896951) (lf 7986896951))) (node (node (lf 1777815) (lf 878307490117713936) (lf 16375513168) (lf 1777815)) (node (lf 94905178124557991190806554) (lf 8264898035527627112476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853149) (lf 1004400582565707784) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 97865662087176) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 107213927120940) (lf 972892975481421906) (lf 778267)) (node (lf 1459221259480481796) (lf 8264925063722461151272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986815079) (lf 882810540257738772) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 93468420816916) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p36808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc41b8723268f23bc49bc939126d4d162c5822d0ada168a9a1c6110ca54d0682d91f109be480a99fc7950f3a1dca264c6e1099103260d180c903cd4cf63e18774a677165c387841b0a394ce62cb9233263a1c3c28e4ffd9ffa43fc26f90faa66f386c7a184df1e054cd681a91cb09be46da999d1592036137c8c344c9828e1322998c56b0ada356a997c58b0f7e168c95583dca65b0664255854ea6570fd433585dca653173400f8284a64f164c2a082410f8a16b21cac3d107294c962a082410b594c8e09e84caa643135426f8e45086238d298fd31f09ae133c857531fa17e138c856531d80c20a1298dc5950b2e131298cc6190c2a1ec216ec2dd1f6546d61fb813d0991430686084f109be4712860d0c123694c5e3ac8394a36b46d48e2843109aa4732860c4e709b606f48d8843123853fb68608fe909ae3fb2860c4f109be4302950c7c325414c561fb84c8a627180402c862f00f64c4648787eb91d21faa987d16722e611f48bf525984a618441404849a4b22122365c0e505e5181630286cb068a16f413a87e312054c3611b83bb0b0e4c221cbc3d1072d4c2e1e88759072d4c260d281eca60f19ac05b82c486070f5418152f7a5ee4bea982cfbb1f820b4c7e953038bca18ba980c2ff25ff1a6434a85dca5fb13f429743fd87d20ff297dc24f013a0ac22d8c7cd0b614be62f28400a5bf1974127809d25be0ac497bc8430fe14bd60b6851aa5e30f4436986d70731493e1f68661249e4bc2979c2090426064a978c24f01460ac2201c5eb080522164748884901f23a440752ef910e20464368810a467186c919484582a6071241bc5290b451ffe3e387788dff127c11887bb0b161a141e680e506de23ac4788949124e207c42489470ffe249497582f3021a043c35686af054a180c02b809d005e19742f082b1108e211447489310fba23f441b800d0b7a09d40af86ff040e1e440ca8747072d4bb63e8824707c94bae34283cd01ca0bc2974c3c125cf1f1c1f252e58b161eec24f85a4a5c7090c1f252e187d217ac1ff52df813a4a1a96ed2c30f821ec296dc3f30b32165c21052d98fa24b62090c7330e821ec208dc121041a046a96cc593048e16c296bd07905164352266c14709990d2e1e5834aa5ab00d41ff80770fcf1f9c43f52a7878e4a9a969c03507fd4b461f9806701f61082967c34f24654b3643792cb92922122964cfdf05163fd2963c58b0b4a070c962c8ed102b251440a52c38eaa1d4c2ee52c184864afe077811ea57b41fc86d828b1f114aee331869c8507094c141523384a648ca95cc28b21754ade2fa873d0ca54ad63ab857f0ef14ace0cc8552a5631a1435752af8d0a099c17944938b3203ec24952ad8b1608cc95385a5255721dc479c8f511e54aa61e592a784660f7a952c74f033e0dea951c3d10ec24a8634587b0a53f1b840a3831e83e31b442ee87050de907be0f7820903e14a062de92810cf14a76303805d08254a6e1459299a43601e494bc82b0fcf25043f352958d221ae2949c04903be056a948c06d08794a3e3ac87b0a51b1f0c3b9528b912a20b2944c29124354a1e017810701854a163ea887ca50716f4940c913127e23e293fc2db24fb1a9432d8674a4f704ec01541d781ba07340eb8224a4f30e1c112527787fe49d633c891791022256498891684c7225449f887c830300ec12782cd0be6098a0bcc18102f20892939c5ef007e13d420152718e2605dc28d526f845a081c2d1881f129223aa406c91f10191cde39787370f6149b634786b8a4d71a4418152698eae157a933c0ab01b919ee2c985b08cef184414e835500d20a122dac67b0b6a19da932c1830d7b05ec11246b78d6e1e5c35e52638cb619e2930c5b70c59495e09c8137044920d631792571069497e0e681d70196497a249c69b0925494e1ea83008efb166434d84968ef71dec3c9877ca443095c9104005800a000c929525f844a04dc015483b8b32124a3f1c7e31075497641c889191d2224292dc7910d5e251c92cc9491241222649f88948fab1f544445257927e2422836c65d0cb641b2421c93f108549464458896917f197492847db8fb622fa485c0050002180420847d78fae242a92ac62f0b721bba445c7d71115494e32d8450a4a3244c33c524f88a21f7c423524d8cf2227644a893f12250bf61ea82fc8fbf1f7c44e524b8f6a1c9a924c93f1069491e301862ea48b04f40ad52438dde14b43955241822248fe478923d924e1ffa91dc17102ea00aa0b9c17302de00aa91cc16902ce00aa1f2c3cf07c948de3ab81a70abd48d6072810ea46701b414252318b2a1154249522f876608e41f243dd878e0f72916c13b063d48ae7dd82db222d48a67d9908905aa41a2913c2db1fa9316e91383a9073a316c62e856718b1489e9129227074631942b38c66a44f33942b38ce2a44b318c1d18ce0a4472d845ae852716b1488609d86d7063d487e105821303d94876106821503d9486e1258262862b094c2e58315050d48663cd8793034a0e5290bd077065a449a90ad1470d4a4512909c06500d20892908c7990f2606c42af4d519aa214a42928d4e9aa3356c2918d50a41f01240ad4f5b89a2138c8274f599eb63d6401780331f553d667ad8f6100723d627adc031006e00f47ad409185ba0b4c7dd40898bb2175c04480910055483616982d920d1) (ReplayFast.packedGroup 6 0x4e9e48386aea74b065c0e353a38eae1582495c87912554e8612285aea73f4e5c2d3539d895615429cdc6830d5d4e662d2939791e624a29cac69124a54e4e34d9252a7231a24179538f9f063e549c6c4f51ec54e2e7c68f8309d23e529c4c10f25f34be43574819a47a20629c3c7db11054e164668504a6ff4b949b6d23f021d4dae1479086a6d315049adc2410cf54d562c185aea6970ffc4428820a69323f447553398fba2082920c49f24824b92996c20711fd4c0608686ad25f3200c49552df8d1e1aca96ac4150a394b4e073810ea58f41e42f7908aa567137480452ad8d220bfa954c1470dc20c82950c00f0036056a37fc3d10dfd4a6e1ea937ea4bf035c92f527787aa4daa0ebc04903ad49be2c5926ea4ab0fa493b524f8bc64952180c253060148d637d935a92a314a49a44605849a18124a7c3d52601253611692c692970fa496a494980664a6a4a3c25326d92516294934a9287094c99c49418b1a4cb241bc7b7106d24fe1e392ac927316349aa493185aa4b7a496c03525f1249e3aa92a0924b028c92742dd85b20b72365c3cd0d95100e1f48402923f0fa496948f58f9e1ae2474c58d2565237e3df92a887bf0f1c1ef42f1879a0bc2157c24f055d0ac612782b090f708bc91a45a58b161692206c3eb0819104e1f58412869b0f2c1a64275849a09d2139c24d04e509de126827685e70f34179445187da11421a4c3cb06910de61e4837887b70f1c1ed43d9878e0f621ffc3e907fd0fee1f483fa89730fbc25c440f87d6103a208c3eb082112de1f784b68a9f16342a745538b1a154a241c5910905201e43d880690f321ec43c485390f6214a401c87b1005081e47a8206826b23d409a48c591ea231240dc8f5103522a647a88a890db23d446f480191ea2002006c86d001920ce43688328fef21b43fb47ed90da1fb23eec8e90fb9235e47488d6916b23a445a47f591d21fd2460c8e91181241e4938924914f249c453484f924e213a420c9271081182649c86088fc324e43f048c39272230a42cc93910b1233649c88cc91b7251446d4867928a219a42bc94510ad23f64a488fc8fdf25243f748d992922362464c949119122864a488a090cb2524432485d92922172482c91f1259239e48f88e691ab247c46a48e592622392458c9311161226649888988fe724c43f948d39282234a457c941115d209649f88248fa724fc3e948b9927e22e23c8c94d0f21240e4a887909203252c3c848ff929e1e4247ec9470f211d464a187508c13241430448fb920e18222dec8ff0b7923e647e85bc904f23ec2de482591f216f2411c9030b79208648085bc840f2094103481f9046081a403c827040d201641082068fdf207c1034135900e04d23f0c805026902963f780a4801b1f8400647dd8fba00323ecc7d900191f4e3e9800c86ff0f241bf437787920dda1bdc3c906f50df61e4837c8aa316342a845038b1e140a282c58f0a0914262c785088a0f163c28344818b221202242c5910909113e1f6844e88a70fb4229444d87da113225dc3ef0975168e2c585a28b3f162c2cf45a18b1616827adc4eb1eb54d961199364a6a70f449a952698b2a49a22d8c5930b614c962c99324a63b094c98e52f58b2e4bd2995c25526554c5e1e89316a61b034c986532387ee4c8a967c61b259d4b9611892e4a54f1efc95344cd8dc21332939c3e924e54a961e492a4a53b0fac94e526b87aa49aa91bc57f246d0bfe1ea82fe860b0f5418244978b32125a15fc255057d0b0e12a82c285830954160455b8b2a156a232c3f508c948b612b922c89231664248448f8b32123a24ac59909290d661e98358898b0fdc262439987a20e621c9c3d107250e461e88390850b094c142428184a60a02143c253050d0b1612a82c48637095c18d431f84ae0c7a263c3f7098d09fe129827e8a3f165c28f451d8b2e147228dc5970a3548be1e8922e8647095c191431d84ae0c72190c25706410b1e12a82c688430fcc21044cb87ee132a28bc5970a2d14662cb85188b5b164c2d645638b2a158a2afc5950abd15762ca855c8ac316542b045ab8b2616aa2d4c5930b5116be2c985aea6bf0fcc9b453298a764d7a98dc3f726354c1e12a93068bb7176c99452e984724ba2938c59724e14a7e12b929e8cef094c33b5383823e4e060328282860309fc142861506014dfe09e925725ea4b429bec03f080120fe49c883ea6f7218c467c8f5119d217e49c885ea6f3019411253778d221ad29bac0ef26e708f408f4ffd910a24ba7fccff91ff920f6965883ca6e308e41f2536f847e0f929b6c06526ce0a0a948c06125214dae3d882fb04494da6036861b08414d9e07b80f3005510061f48400a6cb162c3df85a2a1f340548a181b91f9d43de9a686b29ff73fec26984ed09d240ea7fdcffb09c2137481e4ffba09a13d48f144c987ee13227fbcff721f213d47fd4ff789da13a47fb4ff9a6ca3fe427a90f6a6cb138426e8ff6a6c70eb42b6932ea6c30f54077926aa6bf05b499d535d89c247929adc7b70b1e4d5425588d911b625244a288eb119620dc0fa8504a6b31edc294856d268a4d5e11688f7038a207643d881ca65f08cc9975355833e1d3c2558550a6a71d641c950b19fda42b47f284db21614d4629485251a1d169e2c585a6a69f14a42928c2ea69b1a3434585dca69708b42b693498b16)) (q (ReplayFast.packedGroup 6 0x1ffc3cb8b4b092a10545b484cd16c20ea42b384ab2389336e1bf8cf5283a4fc469d8b572836161ca6194cb15ba2b6c6ad8cdb0eb20eec0d293170ef21ffc3bd86d70f2e346c24a883b082e105422b85dd1aaa13342fa8d4b075212ac8e486a5238d336ea0e94c31a7633d45b89495283a4fc469d8b572836356c679819f2986532c67a8b71074652e21bfccf5283a4fc469d8b572836530ca6580f501f203eca6686851aba537c24f8add1ab63e9ca708cf3054e1d3c0cf835b06fe0c2466d4fa7842a161c7d34d5d842a037c2c3899713322db46ae8b3d1f4f0eec93d93169abb0a9c3a7819f05e2212c43383a306f933d6a0e93f11a762d5ca0d85872986532c56f8ae11abe2dcc6ae82311f4e085407a80f901f6330c7ed927b262e33d415f82a71a9a159c1d191209fb70eec1e08cf5276a34727d3d3f1283a34ec5ab941b1aba2dcc6af85872986532c92f847908ea11646a6911b0ace538c20a84270846355c2918fdb1f4d497ea0d8d5d15c22b7c2cc85870196035c88d83d529c61064015925f0342523c1dd823503d5446ea0e8d5f0462330ca35944f19ea4ed468e83c10ffe0d6c3a9831d223534ee9de8d3aa8d70b0c349946aa7db034c08d4d3ba83a4fc49f68b5796ae357c5b9849b1a752d5e5ab849f093a34e25abcb7109322d5aa71c69b01f61252a65d4cb1925538624f8d1b19e6356c1cf819f2971537e56d849f15bd53762f783ff1ffb3ff437754db9cde0b3471154d9a0ee3f041669104a4f7083490e81eb01ae49eaa6bc427084a0a8aa48c165292153561cf93eb854e4faa88dcc93198633d466e82a707460c2488d54d386fa533c1ee54d184664ed6153839f0e9e067c9da837d299f219c43854cd9982127c59754cb9922127c59054c9a59a0bc2a27c3bb289d531e11993b4a7cf1d3c9f3541b8af6506aa62c5870ef1530e1e194c181b60ba2a5fc1a5262d520636b86f486ff4baca40837ea97b08bc97587bd259621bc1ef54bb833215ac42254b999e6324466094938e9e524aa28c8fd28a148fe91f810ca6031eec118930090c70594380820710c60d2a13ec0f704fa0c0a908c7932421207e40f810ca96f010c06e54b580ae09d2a4bc69b292d52ce17e821b06b152c633482c4a95f0cb47ca54ad890652ae45388f0a953036c1db9308a94f0c2495254a586120deaa51c13b063552860bb851ca93f05b428e5495893e5252a4ed3670605526e1fb83f50ab952661849126a92f03ec1815495893a523c69c5493854e4baca40837ca9231c041a5548f89264c1c9c9548d88ba522e0d78560a91311543c98797290f1584a42c2151075520e40d886aa903219c425547f80920372a3ec2b524a551ee0b692d4a8f306642a85431842a1582a12c48509061804a188452a42306c4a129210a7f7066c1bd43b187624feaa3bc2b3272703ec9c9547581861fdc44354738fae21fa7edc1071fb551c63d18778a8df105424a546d842a047aa35c66b107551a62fa86f4a79b1d5c9e6546788321242a32d259246610fa9d5c2332755518e2e085d10de94fce16182bf0cd64fcaa30c8cd11dd517e20c8494a8bb236c476545b87ba071ca2cc81b10ed515e073810ca6031a0c0739300a8ab45f416c907ea84f1f0c94a53fba7f60acc1f28209041a509a971c7cf25c5514e0d081a300554b9e12192e6903f48f440f48a391b6228aa28c9210d59513e0d2930aa89b17e437a54378d0a039445588a11006214c4909436a8971a1407288eb11e24b2c91e8907286f4baca1b810ca8931e543ce8778a88f19e4a22c7f71239510e1539104a8831c2c3d8543f8d12120aa1ec6db0f6150ee3e783e4a8731a24178543785aa1ab2a1ac7d7105550ce43b88f30b4d50c63ef8820a85f1b4437a542d832e0e840e3542b81ca0432a14c7c726dd4fee15987930f2e0e5c10a93faa56323c4483923d11d64b2c072868525621b2c147810ea84f4fec3cf8396a84b4a7c1ca53ed81a64fb29aac7cd26a9508e0ac8157005550863e1926ca83f0a9c1be541d8f8a4d52a0dc757034e4f329cfd39f0d5950663eb8914a82f110c241540d81825032a0ac2650545504e3e285812741504617e83030d2a0b129e4c5810f8a4f22a07c833110d503607282a7021a4baca05d2cb0ff150260748484a80f1d8c2b153b3845a127c06092e5276623c40fe923d0219501638081650a0d500e24f93aaa7531a0c9d4540181ca4ffe1ee93b902190c663ae8318a7fb03b408f431983520c641cc53f98d0a4fe29fdc2b324a54fe69e093f792561ab29fac8d910254fce0d88560a7e3193c35b53ef88ca11ca9f6c09502353ef616d8fbca7d7067c3a7837ca7d3071c40c810ca7cf067c2a953e5841a086c0c953e381264dca9f0c06105054f7e40d8862a7bb0b3c86753db8cfa1ae29ecc61105054f5e9dc83dca7ab16042d753d3834e15829e8c68309054f3e0738683021e0a4435753cd88aa15829e5d28b0cf14ece11693b2a793091c2d753bd81a608dc9de53c788aa124a08ec0d302394d5611d9354a78b11543c1c1b10ec61582358c7a50a391aae35887830d554f0e11685a4a78308ac9dfc7bd07b94ef6078811ca77719f417853b9900221da9dbc0ef24a54ed63df83dca7674b949d8d2c5038d4ebe0779394a7571efc9d583dca75b05ac1b653aba55616929d4c0e70905) (q (ReplayFast.packedGroup 6 0x55167d39314862b0d3c18a831e9edf184476a4f659eca0cb41978f609ecb3d9419b8f6eaa7b11f45a6551787020d3c18d5283a506545aa95c7570ab554862e58284aa0f0b0c2e48282a96b17846db93b1a86a486a97dc47b1db504c604f80c281370fbc098809b0fa549360c7817f044944860d385629db7027c76d4f5f8c0201642084edb8cb61142485c60112153b5e32e82d525f53b561a782849da31d643ba4ec38c0652d2741c6010c5d39f61a7831e9ce71c4c8904e13813e196c92684509c1f00e40198f5e9bff4e1c2004df98aaa4c8a6f9c041276137a615081929b7f1efc2d24da98f720f74718872684db388c6d7826d1d860cac6ff426d9bf2388c6d78de91b7e0cac6d4426b849a09ac13693389bd3383c6f48df309e213d476887711db537a67078e131bd138ae2fa86d50e761bd2709c32b0be6010470982cf1c553866115945a9bd338646f484f109ea39f43b88e829c1f38647078de91c320cac7394e1985be5422707ce0f1c3237cc19b8eda9c33383c196832b1c31383e2f980411daa100444388331c1e0b3c7094ed59daa0cac76b4e5582663952707c5f3008206041e983cf24360a24146836d0e7a383a76ac2cf065617cc020818107a60f3c20088871066486c144828d06da1cf476a4e558d9e12ea6fcce231b5e395475f832b1bf139567118daf1ca953be2f9804107fd395619283311be5394632e86789c970f7c718c879127938ae32e92549c3f1ee41ef4ddf827a483a6d7ce5529de36bc1e883d307aa0c6ca51831d0042174436b82c71c3e38ac7288e311bbe1e8c1e8879b079e392c1e281e50ee5392e1648e4b0cba536ea6d891b0cf138ae7288ddf066a38aaa77ce5529de17bc71854ff8cba19d2a77d40f1d71536e4429272a81f0f441e995049dd7008418d4e7987a20f4ca514e5587a20f4ca518ded07a20f4c19b831d0dae3ae26d0c2db243506060c08e852a7a39526b6d28b0ce9242e02c956283033954a90890b03023a4a485c90b1c46395414482911b4106064858eb3030235b471185e7243620ac3eb8e9d1b6f1804352862c830336dc0c04dd98faa10426dbce231caa3764a838db69bb33954164951b29b535e632e88950cf1060674681811ada388c48585e71af20a44a0795609af306046b68e231216179c72a8d7924360a246d0d4ef1af535e6711890b0bce53fa0c0ce231caa0f4c1ea818100c20a1c2e48eeb1d6506066b68e8d1caa0b24a8d8e231216179c1ff81811af20b3c6d04181910e20cc72a82c92a3635b4711890b0bce54841488dd91cf20b3c0c04db79caa0b24a8d8e231b6e0b3c759550788d2541c7594d6d9c4654ac72a95212a8a35b4ab2c189087d5516aa28e54aac711f420855619c4600cc1ff490baa563ab2002c47d000a4944485555f8c0218b2aaec0c5288a498aaadd25108a1211e42387f52a0554ae72a83d307aa0a7492c4d6d807a54ac6b655598daa4c52aabc5d1058d55563f38400aaa700d420087e700f15546a7f921aaa9f2244410551b87a20f4c1ea82c12a360afaaa6c85f1009552e09987d2aa9353ac42486caaa8f172c1405545853653baaa1d53107fd55061968e84aa7f016403d553d87a20f4c1ea953b863a0c6c2e5953980360a1aa9bc0ab058d54d604e80c2aa0f1e8c1e887ad07a60f541648eeb0b9219b41438019057d3bae1e883d505920b3c1608e6e9bb300cc02c953083030f441e7921b03020cac19282c91bb2384ca838eeaaa6719ac05b82c6aa63221c3f6807aaa5f233c47f552d8cc21142a95c0330062377aa94c1071d39549e25c95258fb6223a94bd2972435548e2c880e9040d54861e983d52a3f186c0368286aa3b19343a2551b8b9200641435513813e544aa8cc6010819545e3528674aa2b028c3308452aa2720c43fa80c4aa23079c23681eaaa1f10bc0c9550d828e1b84191550b903621423f9c7f3018554261e883d529f5541e0ef83c4aa0b1b5c18e5503813a03123f9c7f31059540636a9468a9ff20c444283fea9fb078490754fb81560afaa7cc60129ef016420953038c024c0aa7ac50b236953ce3678133097153c636a9322a9df0f4c1ea94ed80c209faa75c6850d5953a63de93ff845e4ffaa73c04107f6503ea07921aa9cb095412982fea9c3130428f543d8dbe50f21a4c6fd06120d22a3ec02b26ce51f29d0c7cd274150fe074943ea9bf05b40c954cd8f2a1e9435a54cb8162029c23954ad8462039ca5685a6a973034c11b81eca92b015c01a807b0fce0ff2a47c1b10ec6157a045c0eb01da00aa040c08b010200aaa35c24127ab1f149ea53b9a7720f7aa2fc5810f8a0ee43bc54578e220d6211dc23b0b594ed6118849b28ad0d363808165069924064338900a76317cc200539b845a06642b4927ba762168a92fcfd105b6421a8e4c6fb223624ec47988cf0b4e07d428251c78c524e6a8e2d083231a0b6c7e6512182ee147a88dc6fb0e4d3f6e0d081e69f4f05140a082249abb07b498481a3058934ee1e881a5044934d607c868f28bd33d60d2839699e7069c66dc45b0ac12cf6693849b16c12cd669a849b16d90dfe67a8cdb093e34eca0e93f12986532c5ab837f19e6506c5b68b3525d22d2a59acb3d07461eec11983dd276a21bc59788650d36124ca539307166a09e41824cf3a8362db44cc85870eb20eec0d293170ef2) (ReplayFast.packedGroup 6 0x11261a78ed50b963592098c1310892133419888c52ad213c426f8f3b0ee23b92462d5691de63b8426d87711df513362248131099a0cdc78144cd889204c40a585970b2a13d499b83f7099a3d4a224c131089238d427a8e5288931124256d5691c81112609884df1c6904c6283813108623c4c2368467089212b427684d5118a55a47948ddd1eae0b6c93e44ad8bce3c746eb8f2d095a3d2a462c5e71ba63c647958f41095b11f4aee927e88934c847228e4109da55a4729413187f2052c28382230422166430f8e9508da119c7ac81312ad2561c08c84ad089236cc71e8e4f16aa38fa256cd75066e369a098c14b1eb2119c3d587990c3e12b46ba8d6b0d66369416d8130895b052c7ac846707f2088c10884491b6638f47208119169e38fa224c0590aca0fac029824b0bce0a44a9f93130fca1fb43ea89111ebe104c31685250df61ed419b8331029e1c9c3e9893b118a13dc256882508923ca43b88ee29d2b3b4c74a84db1c82364c79585e7052200cc02c807b0fda24446db8f409d2b39246ce8f2f0bce0a4474a87ed122236dc7a84ed387e2165c2ca84cd2ad23b4c27995c99ca63d4e1958edc9da739247a9832d1da53c4e78995692b8a3d4c2768f46ab8b13cc2738f4c9e273c4cae1c4e709b63cda789cf3b09aa3d1a74acd9d006254fa5aac10708fa1a945aa4e5d8b2e1664ae84e5b843e08440c94de78276056a6e4c34f06d9141e2838e949acb0c74180c3810601141e2cc859726be3962029c5fd0c06180402995f32b46141c6b1c1851be1141e301860100a657cc2fe8e612ba60cacafe85b880a7141c300860300a616e4aff85fd0c0618046b18e6125b6006c02985b90c3e385c6f88dc92ba60c9472e4d638c02165c2cc935f1d2917fe00d831e80a7014c2908071043e08442ff814b032517fe30086030b66187c70b8df11b92574c09d8f13006617fcae19221069e39846b1883124360b6472e4d638bfa1facafa45ff8c3e574c3018601066657c2029c6010c065714af386010c06014c6b295c28b73165c2cc8e5a80a7180430195c50312379cb0095c9006a358c2ff85b30b721624ab495f709be04ac200887d110e22e440887ed097212ec0aa819900a6141e14895d280a701fc03d822900aa014c4028506ac03579c21186010c063594ae1873f0bf21bd436b8ec72bff0cacae94d65866e574a6b1c5970b3235949af8d62abfb0a6c0308ed4abf72204afcc8950ce5396e763935f1cb557de2cb85991cc64d7c78355f5a5b6014403d55f38b2e16646c3935f1aed57c66f8813b1c2e372474a8e5d8b2e16649af92931cb937262cb85991b9157be14d931cabdb0a341488d76aba7165c2cc95d2abd702ac16155e9852235f2af3c1891be157963f68892abc70d3c18e55e18b2a16640568464abaf2424315524184624902ae6c31f07314f2e79385491e81385e70b8e269d031a942ce8d489ce300840ad4e17a7963ac47388e811c2d3c4e2cb85990c0618047894e81ab323a0401c81851b4a575c148928910621fac03c81071e6139c67388df0a5070d3c13f494980ae2522738ce71279656647408eb101721eac3cc86b505ca573412585e70cba165c2cc95e11d2a4d7c72c86032505578632e860125073a841f785970b2a1a949418c850966322a738d3cb2b3239c2740c2db059a3a029e5cdf11c4e00e475885e71d323adc16d95e10cb64f2aaf0d289030a35f2aefc47d2b5949f62f08f332b8649f423e95dd9226222476d55db884e38e2098c5e10b26165c6c58d931b1a027c32d86a524fa244c48d88890fea3b6c2298131093635242558d52a513179c94455d98bce486aaebc5970b32016402b8f139e264d7c73555d597a203045b055d38c061804ae8ce1d26be38e2701c2330f7e0f7c95593649bef57446fb4de78b2e166430186011bce4d7c70155d1865a378a5a7c47d020e2d3aae7c47d1a415736ab68ea4ab970a3ca4a55c98b2e166430186011cbe4d7c77755c78a9a152c99655c58b2e1664733935f1e15570e2cb85991cda4d7c78a55c189ae3a42adfc2910322360aaded5691d4956ee05c8474ab73061421f55b78a923952adac13b064156ce9108ed8ab630d3c91055af89fa167469f55ad80ba181c20855ab8b0e07aaad4c5950b3211f42a48bc2ab4f165c2ca84c72636006c2e592da969f165c2ca8599169e12ac5a855a5a68e1caa402c8cd1009568e03192daab4321f41fd559f83ca1dd2acec4991a89566e0c48185088149562f59254ab3316542cc9597816e19ac23255958276564e36b8320ab23041c577558f80320372abec5970b2a558aabdc381078955e61459494a87303a4a1c4b678b2e1664abd957d1a5a55e424d8b66ab1b08b4ac5d3970b494bbe977815491a7234c43f558981d21a24a6455878f561e6435a55859a5612745b2557984460844abc55838f7a1a0c117849d2b034e9c1ef557f8f76127c9729397a72e1aba480c74f1202529aabec2230b2e08442cc8499093e55e45a7557b8446164c2cb82110b3234ac6a9849d16ca55e60498118aaef015c4a555758f7a0f6a9d3d3a710e955ce1da82c4aae31fb4a9f556f86563702ab6c5970b2a559aab5c4dd1ba555a636a931aaacf04f4263556387ee13326e4cdc926be36d2ab0c7c50477161411d43978ec606c41cb528f8f864a3aa39d4730c59)))) (q (q (ReplayFast.packedGroup 6 0x17ac93154ab879a548aa50c22f2855500e1189402928315ac4a048378b1620da957c3cd255d4a2601992889d870a3c761545f8d1e1252707c0411c1d50b638594e0a79b1d64a2f4cf38afa33ca9e5c57b279924b61f4892ca46f165491b537b8bca247a99bc4eb08014c862f78400a4ff504415f527d83c6056a8d6c5d90bae48ec015841d0a3946a692b815aa0bb116407a8490a0971c4ca5050238c1618343d84f5f8dfa0d2a1cbc2b3072d3d4e2d294ab09093d460d3855e9e8f1e943cf86e326993cee109820b03d1198e33184649e5f019c1124f2781ce126c2404f21a2ee3c5e7c681071f993c4e7899023064a3faa789c331064e424a77dc3d9259a1b2a771cee306560cdc8d44ee3a0960cb48104ed39da646b419b90249da70cb4195905c9d6f06041458d7a9d4350f41904e9982ca1c04184850526f6524274ac5690b45231629388c49d230c2419e4e49877e4b9a6edc6930bb9373e072849f247e4b9249fc7bf127d3736073849d0d0612123e8c2470fa216b26dcc0ab058936763cb879f0ee536363e0874497ab1a0cabf4bc1978212645ea4d8b833234b2699c523127251742d041c5845a0712696c22d038d2d9e115942c969f55ac6e248c58f6e446a259c8f710f24a9a098c337065e38a2002c5070422086430f800509662d3c4628dd71c2e052c0988b6703d2187c70b8f4703761eac3cc85930b322f345df8f2d0d6612645e74b678f561e642cc861f08ce3c747a586b31a5a3cb2462cb4f096655a428387ab0f32166430f88c516ce374c79d8e1708ce04c478c8f410d663cac696c47d0d4a34925b3c507169e187c27e8d2d0296385cac38b671b9d34b630f850709fa164c2cb85991be204c468f8d3f2b0e350424c8ea0918b141c5a7861f118a133c27e85650b26165c10882191a5a2f240f4814b1c2e34fc2ce8dce9a5b133c27e85930b2e362c2b48d3e918b15945a795690b26084410c861f1ba6385c0dd814b026207a44628f2a969f12ccab4850708da34cc23487ab0f32165c2cc861f0d662d3c7978f3b1e423d44352847d09fa34b25a7c7ab0f32187c35985930b3236349e58d9d1e322d3c7954d9d8b2e13f426785491a821a9478b4d8d9b161eac3cc861f0d66164c2ca8f411e561a942ce8d589b17165c2ca84fd099e34f2699c4b308da11a4ab480050a0e16542cc861f1e3a3d1c79b85492b0e3d2c79686a508fa34ca6bec409086d309627e94f2899b077c05582df28fd12ce2838409000a187c21b444b984a149c61440bd8dae39f2002c0bd1d22001428387ab0f32164c2cc861f089601642668131006212cc2f086b31d4236dc352890f1a4a35243f5849b00f112ce266844b08620014ab48f310262052c2838223042208646be81191b1611f474c846703d2376c2598f509b17014c2c985991ebe348c5a687d5020e127c4848db30bce18b26bec5950b3211b42348f511e4e4f2cae744cd8a0e112c02c80052ad2164c2ca85990c3e385cac384cd1c9e3cc46ed803308da11a47a88f27279611f47af8d311a66224c24f87ed00f1133630f8e17089600142668ea0952b151437a44cd8bc2141c6db890912221f544198f5f08fa13346d98dcd0066486cacc82cf1b7113362348e98889710c4ab485070b2a166430f8d930896385c6b5846d08d2561c6d28d9d1b163634352847d0a9234ca225c4310a0e04c46c6861f1b4a561c3528d8d0446164c10885991a4a352423e849b1b162d7c23481188603306c61484991855001605e822304220864af3814b026213340028e9108620464af48a951b6638fc6ba81070ee207a45774005817a0014adf8e34800b579c2668131051255a472c850708d210c41808d7d0bc239247208e3d1c7e35d4095800508953926148832b1afd35f672782911b49133605e95690a0e084410c814b0262133474a8e351c8211a42368e3d1c7e39240f58d7d2b513a560a580bd2ad2141c108821905223a9474a8d831b0211a42368d8b1b1a36740f581bd2b513a562188e90899b3a5414884cd08620cc47704e95842208640a581e7044638d47178db3086206e46ba81192b2238fa6dec77108f12a563b88dbc817b02f454a81891be200fc2f281310802221c40895bd02563a543b881891be206440aa95e91b7b36cc0dd8e4886031b5c1a7831f063a006c18044cd8662360205eceb700823a542f28e590e7e06246f881310802221c419832b017a13346d08ed31b4913366e084cd1ad502f675b80410bca141c0c48df1026210044438833243621f4ade812b04963a541f580592aa61f4c05e8dbc9d6f3a546d985070bca187c70b80370262100444387ed032254fc6ba4e95ab7a3a5475b4ed3899a3a1a74ac1891be200fc2f281310802221c408812b01722a541cd81550c3e1eac3cc86b5007e1794200887f0fae3a543528ea09d2b148402985930b2a18ac6a48d450f6e4e6a54ac1891be200fc2f281310802221c3f6873f0f3208441f28d650a0e39641a784cd06da0a2454a4d7d9c9206f47174d659aca38a41988ec09acb0cac1938e2e96ab34946a4849b16bd2a56a9f8d7c896706ecac8444b80b20fac02985970b2a166423e8a951a3e34847af84b31126222c006844b104d2d3e2ce86a508fa34da462c59d179913363cc821100c20a6c1a78ed506da172c18e83e506030d3c3d782230601) (ReplayFast.packedGroup 6 0x5bd2906d087222a0b3c8cb5117a20e0b3c83c5109a0f60b3c88442cba41a445c1659088adef199434e409185a2024488b56f5a20a451c1679076ade71eec9cb53a78f7a4e9c9e056f1832e3862b67c7b92d9e0f7ab77d04f09ba40fab76c1990ad20712b75c7bd07bd5ba68a896c121055b9e3de86aca5674acc808539f8f764e7a354c7bd0d515b9649593beadc7102425496e0acc74d4cb319316adc31bec28156df87e60fc421e56dd87e60fc421c56db81aa11cab6cc2b307720b8ab6bc13d0dc524f6b3a893cadab08a42b288451a0d520e1d292a5290652eab3ac8792ce957463db85272ba22312b5cc7ad0f56199416396b9015e0892b69c1fb06f55b46172838105d15b3e7188728ac6b0c6c010963485c30954170427580ba09d2b66d33b0bb958d618d801b2c692ba61d5839d15d15b2e0cc945aad9338c488d56c78a424b62b62c09705455aae11985a6a6f31eb43d596ab26f20a1aaf3c7b70df6149caf3563581fa58d2a3dc53b28f55b0e0a384caad8317ccaa856bf877e1ffa2d7c2090b5d4a5e94b807aad7b196c94056bb883201bab22c79f0f4a5912b1ac7ad0f5604fcb1a56b981665aa2b5bc5cf0baa1a72b5ac7b907b9425e30984209fe3425c7f856b38dae0c7ab58c0f109215a6eb4d8ce7074a2ef2ad2d5a50b455abe3db87b91a31409e1969026ac331ee4b0c56ad8f3e0b7c1ca96a8a53300cc94c56ab80d25a2266bc6fb0dfa335ab54c665058d5a9e2b58d12ad3f16fcb4f485790ae21c2b29d6572ca559861059660ad4b095417256a381aa046ab4ec13b2d395a862b28d9cad3f170434e569dad3a022aae9c5eb2ba5516611583ab2cea51640e0545b84560eaca2d569d8bae0c7ab4dc3ab073a2ec2b44c7ad0f3e1eac3cb9688ad3302a40538224ad2f012c06e55ff8f5a1eac17b82f92bfd49e63d687ab2cfe591c93c569582860e0c18d56938cca0b0ab48c30929215a3e21d84410a761082b46c0b304495a2e29d949ead134c64143538591de12a49c256878a4e0594937568586420d62a36c20928d928460bb8a1106b1588610a8398a743095412b8a832c4229722c2c58527415a0e0ae8358ad03066410353498b164d2474a409581e2025408f526f8ad20664937567f8cca0b02b3ece31298d569637d95a4a96709541298257296559ee1d594baacf322a443b5677827653f2b3ac22b07560f72b39c53b25e959c6118849b0b4d59be294966d8ada58cab35c5cb0ba21a72b34c3ab298d599e2c38d9caccb0eac1ce8b88ab7b0e4cade8394acc706b416156618436047ab2fc20907c921160cb83a51089597633295eaa0a34d1c394460b8c16194a6edc6971bb5410682884d1208124063de8900acb71e5c9b4565984f601bab2bc3f707e6145a508c25707ee1b842ee4a0f941e28442ee4a09940e28242ee56558e9e067c2a855cf84aa094cae75653a4761472396c6d50de91ca639687810e5116c612085b0aca30d7c143564f834e07a2b26c0fd04493d7e1168aea926b15ec2b0485586121bf419d893510aa07ec7af49358676215442b8865126a0dec3bf8724ac97054c27c4f5f90ba3d7ab24c093023516c62a085b0ac831474b208516ac8f02bc16156458ac6084c28f56438c861ada9c1d3e12705586e2bf93d2abeb200443553578f6e169a865c021003603f285ec17706b1424604995f49f6320943f24faf82ca14127d5cfab1f620cb47d74901879624027f7d3570b492c5624f849916293f9e3db8c3e9da73b4c7f7964321953b8e77190bd21223f9a7b2cf652c35590e1978337212959060b884caa74b08b41d393a4ac7f15842ad81ab262958f61d49432ac771eec2d34fef9da63fbab1cc5790ac157feaff8224ac6f1eb43d587a506b20e2c112563582860892b19c3ab265d06a60d881a9099555460209550ac2707946ce56118286584a7cbc49917dd3d967b28f6b06563e5a0e5d611192507260e481f3039558c65f4962f832e4d660a99358ac5b4d7c96882fc95ff2c2457f962b89322c1ab14c069050941ce0be8224a0d73f74835832f20e558260549608ac4f122c2375625a5520d62b11c57b0ee558860d88398ac3f01b414147e78fce01fab03c0692c0d587602b95d2ac373d947ba4cff99fe126c68c561987ba585e718872aac2b34249978d48abff0854aff82fcac270e0c19055f18f3e1e5caf856118a5231f2ac7c00f2b1d583e2348490ac1b10142fd5091865e4242b05c3811b71425e1979096a0c70cbc831560983a2037241cc83911224a72b03c3550509581601a9254a86708cca1956038faa104ab00c0311ee557fe1c380b3282157f61c382c4abeb03c49b955f38dfa1c9aaf8c5810ee550ce3df9433298d4d263a79348abd3008406e55e7ab4a169aaeec6fd0e55574e01a95d298e7126c63955d380f21f9c48f55d1a68e169aae7c0ef05f951cea3983feab7f002c06245ff869e17fc76a55bd81660b0aaa2d5692a8951f6a72947c90c7163c43151c98a4e47228d6c70b23593bee1178efa9a67159c69955a98bd21bbaac8c03b07fd539e2f994e6a95b126ca5655498d0a552292fd25f232d4c0624e9300a7f31ef49fc5401845e500291ac527246955ae27493209d2b08b474a4dcf8462373a6c5c5691b15368601c8da0a6fb17949be528f87a24a3aa91c03b080136de2f08db6a9c3)) (q (ReplayFast.packedGroup 6 0x13d47a28f391c1a53d4bce8f0c8a5b220c47381791d51113e2aa8f23123e21f444497a31ea9018e75d85df00c621f4a7783fb24e613a46f081871c85018e45c806309ba5eaa031c06311125e8c2e185df089e061c2b783fb0a5a220a2b7c4e909de15ba296c8e711aa163c2c5852d02f215be7a28f351bf23c6a227c0b11c4905e62c6858b0add02c619b8dee80c7177c7268041270e53bc43e88890faa3cfc03180b1066e3852058cd670b8e17142c8858d0b12011409e802b0132113c0588f2480c716442c7805100c6103c78840b1816a02c40bc538789ba10049c397ab8b1a163c36284b6af5302b401557a78b1a163c26e86c508064e1c25b48d191722342447c8d5111d5e9605380ad10755e8e2c8858d0cb61132a8cc5910b1e5462bd0c6a509415e7e09e802aad9b0fc420296cc8f9b1f342d4579d80b2103a0cdc7e91162128a050c84301420ac40cd87d2ae93161cba444538cb6114a03cc02f00f15cee212973aaf371a0c2b684992b195e6629e807eaf2f1eec2d257958de21bcc6ed579387a61c243d85213848216aa847d213050d407e8478337065a407aa58c70f0a390e261c494b0a11f3f94197908eaf231a449359789af120bfabc7d43d06391b6636e86d90f615e3638587b10dba147abc5c73d28d15e2607982c4af0f184414254838612520abc2c4a72f0722c444057818da61b443d856c9845e1ee4b6483deaeff1d641cc577d8c9a1acabbdc7c925295de6117839f07b94e460749390aeef1a2413386caaeeb1c1438185dcaee71a0c24e86ac869708bc1a55771845e039c3de8683093a4e22bb7c41525aa086c24a434ba772043a185c30b06955dae31d976aaedb1d5c3a9879d0a723634379964108364b0abb1c7bb2ec5392e3db8e4b118911862308496aed7191c96157698f821dcabb3c41529c55d963da849f2ec623bc4788937120e1c8c3c586aeaec708c424f85a6aec31bc46c6407f8e0e147203ec07f000201f229fc7cb0a7e16a2bafc6170f615d760838fd4aeb74bcc0f4575982b2055c1ea9367044a068ca11430584a60c12babc22f2e495d561fa83f108ed5d4e11783dcaea34ee40865739845e5b3a9ebc6d50989489691283a9073a31629b5ce3107b543c6b9c936b21e104469eb8110ae575cac8a9919509ea4052ba7c4f1229d5d3624e94e8ac2f585c1ef574ba2a6460c26f9014ae930f0c3bd56d390e621bc42f88652da60d2aba3c79f0f261ad2ba2c6370c864b0ab12c177209649c4b0f9624ae8754dc171574184ce434a90ad2152279534e3cf87930d7119063208635258507de0b5835883e70e7c15387bd0d0a07cc17881f703fa534a0f9c84b2596219c437837d03e64efa322d439287e22a442846398c7219149614005800a3ac2b9fc2410a861f2c33d53f78f7a4fdc1ed41d781b6034c0eb558d8f7656320dfc1bb037e401a914c3f324515cf617b972eade715b42b38bb897b315b42b38bd8a66f00c499b55918bd6564291ac567246943262f990c8ad5f1ed4b5756398eae58e2a04c689281155ae01a956a9b4317b46d0561b8eae586ab0fc61b2c3d50b60b8942c99e71d7c67954bf877652faae3c58d2b8d48aeb79963aa453184c2ee45a38f6e168a892c91707f542ee2bd84c4859b48a495c922b059a3f4a7ebc28d21c93ede7db91251fae0b3485d573b88ce5ac2b9cd0f12e6f13a4275901aae6b31441338c46942328449385331a6622f72957d2cb255d473e20a904aa1df473c877828d2145462e841918b051a437ab99cd07176e15a46825731a106463c19b9012ae5f01847b5571191ca22022acc0b50ab206ca7cbcf9717e14cce99997111fe54cce26e84f51fd14ace8ec90f3051a42a27bccf7925664ccab96cfd1051a3ee2b93d72722895caeb95901b09de4022b95c4f309e24562b94d07f22f60a3486d5727a0ee0a34869491d923a16d2892cfb722495c8630a8280a7331eec9cc86ac9f7b5c84b754fb79f6e0b3c7de4fb79f6e0b5483752b9a4520b3c91550fda32e3e4c14890889f4743f495c8fa29f2f3e5c5f35725ae424efab91cbe528662fbab90c92b2dcd54b6051952cae3f0a2c03c571d89aa139c901504f89da1394269904eae373ecc7ef81bb21094ce602e9338ae3331f463d849918d95c5e12a82e2ae2b11b43bc57138f3e1e5c963c46d0ee5482e2f8919aa3e7179c90550c98bd617948644fa58bce17b42f991f29f3b03bc9c14f6b8c2a0a0a7b4d2c70be217cc8ac45158a2a158a7b3cf9d1ece3da426e8f6a9f3b3e7427a84df1f493e767cf84e11f395c4626f90c2ae1f1fb403b570d8d4a3e4ab85c49919ed5c261678ffeae0f4444167918ca6d7463c27a9012a1e345648a884ed20113dde7cc8f911eee3db27cccf9926d641827ccc2910516438a7bcd33309c213d48a74f7785220a347bb4f71a1e23e647b8828d1ef143c687890a7051e4192878c28b052243c2131c26308a142b68568fe509c242dab82cf931eda0b3c7be57039f1a437c1459082ae0345f4167910cadff3e34841829123155bc61d096f0ab171eecac552bb85ee5a4a55ec48725752ab655e8ab50a4e2ab2904c4d109d23e923f3c91f006a1f9a902d20909a213a49025209a41213748ff56fd80b2015c86b56c38dc25b0ab7dc03d1ecd511e32e82d5013a511c06156f9a0fe0b6c7e456f58596) (q (ReplayFast.packedGroup 6 0x36423f0c44d026a02642c7858b1e923654316c4252e76041c2988b648a5737442698dd488c7113404484170d2e1154247444d8c5a22c429584250b22162c0318099026a02242c78d2b153e2a843f084631a463aec2c6852d1ace12f42ee865511663c246ca844d1e3522ce2c8858b01123aec3f08d2309ca22cc2bd8d9a916716442c58063013204d4044858f1a562a7c55088b108c6348c75d84e50a5a359c25e85dd0caa14ac212858d11663c7c786844d80b2103c4468899089914ae2c8858b013204d40448d231d7614ac7a44d678ac6084c28c84251a733d242698f3c88c716442c584631a4517ee0d5802a88c722c43f085910b162a8454f858f1a56022409a809900c63aec2fd8f49087e134c20e841b08c63cf22fdc0630b22162c5508a9f0b1e34ac04485fb097a18b422d85dc8c5b163c2c58591265234aa2fdc063011222c421285910b162a8454f858f1a5604d428b845b0161118e25f84bd0aaa1774231802b009a17ec31648b18b16164404481351d76348c45888fb91f613a427284d31df2155477848fb9dea13742778f350aaa3d12458c58f0b161644695808911622a7c55081350fc210e4220860f00c612f445ac8ad0bb922c62c8858b00c604d404487e1088210e43078a9f154214b4459855a8fc33aec04c813501121f842c8858b1a46050421688b0828305047a448b18b22162c2c78d2b02da22c2459c57b011122c675d8063013204d404487e1086e163c2c585911a562a8454f851d016222b622d857b08dd1f862c8858b08663d24691852b89ca15ec7a7445f9bb6123c24a845f043652c42ee4089826a16442c6858f0b1602242278d4f1a6214ac298c5190a2e086c3d28494889f04d420f4089826a022420fc24102eb1f1433d414189d23bf2044c58b0b1a350c09a80631d76162c2c685911a6214aca718cbb0b1e353c8258cd9159a0fdc82e82af0436050491d8175092a132c2039689087202240228c3504ce3fda157d4b125aa1e94385848f02f3115c2ee41359d7616342c7858b055e107c0bc81351a9d061e24784910f4a086c28f417982f2026475d8531089e061c24784910f3e1e3e10a8562889f05e4298878d083e026475d8429084610ac77e8d9f0bde13bc2278f4e8f1b15ec3afc48f09221e7ca18475b8ab615743cf94848b5f06c4a034531855e107c75d858f0b16164469585390dda34e2285c57b0ab5107e157817900c6142c2c8858d0b16348c55a8d43156e105420f9645097a376a285c2af0b1e162c69f42af8a6a0abc0bc87c50af216bcb1c441f891e20ec285841f042a158c296c75b0ebe1772251c68f107505e60bc84550b1e128c2c8858b0a8234aa251c4a302f211542c8858b0a6a14e469c44a382f2115475d85910b1614d43768d2282f305e415744a181e21252157c58d0b16163ca358d4e830f108c21584291b3e3bf479e80350bde4e1a0bccebb0b1a162c29a8d43026b14e43768d5a8163183438585dc814b1f0c35c4099814a3aec75a80991d1d02960588423014902c675d8eb501321a942c8858b026a02c477641359d6a1a940528ebb0bc616442c58431094222b43ea95191b0a128c71b40a59d763ad404c86a50b22162c05282af02f204d40c380b1aa3202c444641879dda119c78241798d4a16442c584a1115a22cc3ea88e72a3205e42728f08826b178c7a281351e1902c645884a0814b3aec75a86a5014a16442c584a11166235438f858f0b1614c2052cebb1d6a026477a85e3084e36542518e4281331a942f180b1055e026445688af0faa21fca8c927325c2247c01d852d030e11ac05245a98f9616a2316ce0d09da3d122fdc4e509e638222ddc8b1111914b66e38d69085637520c3cd891e36061c702452b8b2216342c7858b1a9e105469844a385221a942c8858b094222bc45a8915121e18b42db8672855f16442c597a30942080e4578896826b1804a8c871f0faa575a031c40500c63a3a058c5910b165e82052d4ef07f613bc72340998b1e162c274871f07f6234c295406380c6187c2fd40639d76170c0318d6710fa14b444480991b4635ccbd180412f4e36246c8855526460cdc6b7409990fe22bc43e88890b22162c75a97a30946128408380991b6211ac71d409981fe21f444497a30bbe00d49c385c3013201ccaa882c9059e0cdc0528dd11b9636aa052c78d08d6381204cc3370b1e21f43ea8591081e092c07f88892f46177c01a93871106235448288870fda0fa42e181ff0406081404c807b05120a2c15786c71bde16ec05287d3026a02c41648de50f1b15bc05680ab1cf50abe196884d040a1e3c17988690b1e1f542c8840f0666092c44497a30bbe4e1c42183e90f1207fc101837b0f1a02c409a800d014a197415740b1927602c23c6c24b0f1e1e340ff8203040a0b3c33780a5104a1f4c09a88fa813303fc49b858f0faa1644207824b11125e8c2ef8035270e1fb41f485c30f1e1e340ff820300f60a24145860901620b2433788250d8e1f8400680990b7615bc6f2cdd11b9737e46e545bb9c0237d49678de48adf0784a3f40b191125e8c2ef93870b8602c42dd8e15031215ba70ac78d0f0a163c2c592428b7716ec92a4def8cba0b3c92a4d678bbe247c6d18d7300824b82296c88311ce14b46cd84ef02f114b643e87d50b86177c2c8858f006a4e1c29684e909de) (ReplayFast.packedGroup 6 0x36c26e3c5250e5536c643a890710ee22a440087bd045e5dcc34180e70bc2120c086865b018202ec33c889d08a536ae2b6893e822308bc1d680c10221368e1d093c09b3f03747db4d9b8f8e0f04a624d95845a15a4bcb945d0aa1364643b88a9093a1a0c073941701ce127443b88012b7604326c4c597288136161df943a9ae71274b924377832e0dda206c7c30c9e1ad211cc239081935be022979e9adb139c272901a9ad3083c10e81929acf039cba645538b4a51742a94d55875e4eca69cc7b72d0d1ffe3ac87fe9a6f0cbc8454cf59bc604c47294cf3ae42496435d4cdb857e02bcb464cd98d0a1eecbb1849f272d33563dd9763093e512a61ac229281924e6314829691f7595c28d8225027a022a46dd01f234e0cac82148cb8b92170432948bb8b9a171432948b58b9e171c329430584aa0c12459d271246522c601b81b901891f862f68d6d1b411e363c6905723da137c8ff478da08213ac26a91e6837f06fc7d681bd1f811e26af0846e8f0b093c04e87d28f03093499c475ba8ea247a131c26329dd12ee36284ba8bf7179c1489289286a3a0a2bed76325565baa2b8c56b28f114562b594bb27ea24e20ffc7070a2d075e3c0877f095614142a888db119505e61ea86990f610266116927a80c702642a08062813302642c080628133484c031c09900c616442c7858b1a5607fc0eb842902da05e428d86d10e0e51a20bcc58f0b16164404c8d2b00c605e40ff841b03ae10945508a9f0b1a34c436a88b483af163c2c58591013234ac28a85390e0e018c0eb844d8daa4bd20ebc5910b1602642c78d2b0a2a14e4383858d1a62075c97a84bf089a14ac2208535809a056a295c04502b511362c58591013214540ff8d23089a109c2c5859101322a7c2c78d2b03fe106c0bc8aa10bba16344568d30889b163c2c58591013234ac0b6853903ae2f140c9823f047a054c67e844d16a514562c7858b0b220264695817900c6145410986f50daa1b4429d851a8a2b16442c5809902f216346988aa1153e163c69581ff083614b428a857b0abd14562c8858b013205e42c68d3115422a7c2c78d2b03fe106c29680630daa177466d858b0b2202642c6857b1a6106be0d785fa889f010cbd441ff8b1602642c8858f1a56018c0ff86d12d1507fe2c580990b2205e42c78d2b00c607fc0b6807f0de907fe2c7858b0b2207fc695440d877a50ea0ebc0990b2216342c58d310afa075a102c16d03f308d40c941d780c602642c8858d0b1634c42c78d2b02f2075c54f8aa103f2113c67985dd0e1e101c20d82052ca6117423a4205889e07fe29c86f483f311a4b0d41d788f202642c8858d0b1606d43c481ff03f2081405c80db01a631c45a9840d08de14542f682cf05b2075c675930706fa39fc73b8e7510d6077c4008deb021213c448f97110ae1075e2c7858b0b2234ac5508a9f0196035c91d858d1a6233cc2c48763291e12fc69181d707763ba476f84f11bf514562c7858b0b2234ac54f858d1a622a8467980cb01ae48ec06d85890a2a1d8ca4784bf1a46075c7238e3309e237820ebc3d101ae036c06581d703be4d9cb238cf48a2b16442c58c71036a16349838e471c6638841698e2d03be3784278803f0ae25c44201440d9c9a018c04c85910b1a162c698844f02f22a8454f8cf30bba026477f85fd0b1e162c2c88d2b29de106c43e8f110faa10320bcceb500c617d40bc809900c617d42c8858b0d6e34da04cc5150132018c3b594888a2b02643e280990b1a162c2c78d4f0f2a51ea122c2450b55118e22a84150ebd117e22a9486813302642c093250131113e36986d51ea102662c6858b0b1e02646a780630af616342c5858f1a9e1d5c22a963f0daa1d6a226c1ff0f0a062ca2c81071add0abe0d88763072905e63528eae82831c1c29c92d48133050404c821b00c616342c58179159e2b3420a844d089e1484157444f8b1616340318099028205e420a80fb1976088410682150b1214ec99485312096423c66c94f11cca537c1338097186911362fc85f50a7610da0bcc099041a14d433d4141813208549e540998a76018c04c946f02821b5420a853082831e9420a9640826b0fd40bc4099a4621e7c04c821308aa145424840998f4a4b52031c44f00c502263cb87952edd018e044813501323aec2c7858b089a118c031814108be105429586ed1aa914ae20a88fb09261944b0f86510b1e162c65c8c2f06c633541338e5688bf113475d81350112118c03188fb0f19018e226858f0b161f84031844d026a163c2c588b280c71134044813500c6163c2c583f708be11342c7858b0fc1118e2268089026a018c2c7858b08c614ac3f083f10b1e162c22fcd3f097a2ad422f452b8b1e162c09a844d0132118c75d852b11621094459c5311a7d22c62c7858b087e1f8620a8d3e8a5716442c784270866538c7878f3d2f5622ec445840d253a17f473484c385364f82231c13501323aec231852b086634e2231cebb00c604d4044844d08aa118c04c87e11162109424784910f4a086c07a80f925aa11341f8808900c6163c2c58ac31bb6130c203802a91633d242768e108fc311541f8858f0b16013409e87e10ebe105420c8ac3005614b4a4647e1827a01342be815a8c5b1054a3d87a5091d14ae75d81350112113422a80990b1e162c3ad846d0a561f842698f3d0c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x25641f38587250226bc3a488e8934f25fc4e782310e122a443dd811d14361a14072895907ce15949cc92e52afe3d4c47588f12896178430092cb1142236491e92eb27a2043c04e8661005e4a0433c85870af6244c4d78a8514fa12d46f5470987e20fd4239897f1dfa160454689cf0b0e26bc114856514fa047450d80e50172266c53a93f113b204343fc923d259623c4bbb85a1106e29144d387091525273e24f849b1522266c53a49c9846248fc2d249a78a42148cb2b8a8093370fcc1fa8f088b07193421b42439e462a0211cc49f0d5d047608e82390b06142c97383b5004a174c72482c5276e1eac077941104860f5401485cd03660894b03829b023d160e11c94130b0526562bc8f3c8b0729f440c80b9151a04744d7856d0b0608b424b8a7507e20fd4237857b150a26546c5881511da20dc549977b15221264bcb499593ee04741d789ae90330fc41fa84728b0708e411bc3f107ea5b6a08ec239046e03bc08e44af87e20fd4069858708ed08e62578ff70b062064974823887670ecc77c478f9ba2372a11cc2390bae0d04014831f003e17341b282851392266c1b489cb117618a47bb94290ee21aee0c28ed28bb70374166423986821e3c11c8365133508e63e786910ba608e491797910bb60a7435d478f8f9e007c2e985cd05120a1481a8e250f1d25ee3da897a9033160c40c84ae92f7039c24e86830c524e224abc3570509228e1ae8a5490334ba41ae89a68d931944b6f46238f4a0bfa2c1c4af1fee25ec2c18581036a1e3c24b83650f8e4dbc2b2839b076a26542bd8fa50c4628345698aa501824ed4313c8191b15188e2c5822907ce1eec9d992e512ae27ec50289f3139e23ac073868317aa06643a783c911fa4e6431386231146365436496bc932b08a42eb85c50ba617345048aa114de2b6406080e7093a065c9f4478f8f8e175c01485d30f1e0d6c18f8f3920391e3e3e380250ba60fd41fb899507ca0ed43b482c51e7e1e3c9ca49958d220f5410682111e8a49ac3d883570bb525ee71284ae92df29547398ac48b0725ec4c8899512de160c4b3496f92de4bb401285d3002e06d406e83b5212526564bd8991077e4bb24bdc97b1f6e2652849c2c50599415e1da942892f725ec1b4899892ef25dc739898892f7415c4bd83c90f7615942c38967045a125c4c184990b4a23cc3418591212625ac1ad89770dfa23fc2bd874f1319415e2c389670762415c4b750938c52563282bc3f707ea16bc4c68199075e4d644c350418f6e167c2938f23131140d611c922f2f2140a63e7936e9fef12bc9748ff6a03f407c56e87bb15c1407e3da87b715b140769bb829d2f213fde2578025002e5d5471280dc9f6f1f3c94a4fa58936127c5524f55934e39cc4de4f4fa266465419690849e933f547df832d1f653d1601285d30f3e1d6416292529e7f00a400f80250ba61734bc882c503660a149ca820d0446086c1ab92769e7b0fd41fb952a9e731f1c1da965f262d3cd63e987e500f5228e9e888a311d13c960b685189e370fcc1fb86fd0df629147398a809e2302e42394f0f8f925df2257d4271e222a4424b8a7512fe3c3c78d807113b212bc32885452dbd12be54687bb04621a0c24e895907ce2a4c7918a810df6149c2d394ad11de23ac47888cd114248f46e693b500b2027c017807b0fca29f40b0c7d302c212bc2824f2387e60fdc78fc16d0a76146278dc0710a825b72787c97f1522125c53a83f107ea3c3c546858108dd3c3e2858a85093a039c7874f119e220a241f883f32dba10ec2a288ba9e232a444bf849714ea127407380711e2251ac5464f118a162a14787c231021e48f447892e50ace29f2285c3f507ee1d5c28544978d360fcc1fa80fb092d3c368fe91eb09ba481a784c68f091d3c160d3949a9dff4ed4a0594389dfb0fc41fa846e9de30fcc1fa80e501ce3bc23bec0fb0ef93be690c93709deb29347398aae9de32a5c3be8a269ddb0ccc8494ee9a99e4a92771d5932552050c93446358b7e172c31a90f68dbb1b742624edfa466525a69dc2351a753b4611a964e9d771bd47714eb5802600440ea81b29d5f3abc1998dca9d5f3abc7f983291fc13abe193833521313aa6bc184a49d1f0b344e64e7f845a15a47f748b3a03e22ca73dd6992c9939de20d8a118e26284273ac569265d39a6249882698e72c7c6398c8e9ccb308424d8c3a9caf37540a392708f9715ec934423b8f9608ea726d0af217e137c7f54e478daa132a721cfa5219242d42f090b29c771bc437985dc986714a42918c329c6f1f1c7684e33a086139481f4e2d8cd20e52712c3bf2851388621085c908c9385689285b49c231c1c28d4e0d864e4252445c5d1111513061f9841b02e2146c26085dc9c13179430194729c0b1f0c35d4e01af0a0fea6fdc2e901560b8a6fac68f212d37be8bf917709d2453229ec16d0e0e14f428d4deb8e9215c26f2c22d0ad216926f0c23126ad02461cd809126090b7616e908905ae3f4a6eac7132179236e89c832b203522ce46d90b68aab1554b614847908e3b5a15dc2bb0ec20e62445c2b7129d12d602c83ef0faa1f4c25a94f8904f22cc9af424f80b218041f7802f0bc2093c04e865d104e208444587dd095e53e26e8c32d06660cdc80e4dcb9b960cac19891a49b9740d419290289b63039c11583c70b225bacac188772d02) (ReplayFast.packedGroup 6 0xfdc4c392350ace26244bb86fd0aa623f447590410932061c4c145538d061a144c1849712e512c60cf874f0b1a0f2447481d30462127cbb188eb09621bec69985528963074cbb188eb0b1a23a41f983f709622abc7398a4d0dfa154e47e86830d0a289c54b44b183a65d8c47588d9093e08c42c685670aa61544258880712be1be437e88fd0d061a1454c849714551be60e9976311e2241c475849f04620f9c51f88fd0d5a55fc37c865b0c4a4a042be8cd5023a2852403c1d32ec623dc475823107e60fdc4e58a3f11fa1bdc28f815d100e039407389f2947f1a0c34289f39492125c50a49cb83a65d8c47582310dfa23f43418685139615f408e49cb87e60fd41fb8187143d26661f983f70df61bf452848e99d2a2b7455f83f107ea23a4570850b15aa159c7ee8a3f139626647888dce93973f7451f8efd1e7e23c448388eb2596142c56a88e915c227cc74a901f15ba074c4bf8aa90d5a50e47fb82d305aa4e6c25789ca9fbb3a5456e88e915c23cfc47b88791fba04727fbc5d70b8a174c1f885cd07ea5b6c5074fdd84665baa77ec8e915c23a5456e849f1df93cfe74a8add157e142c56a856711d2407c57081d32ec6167c77ec999093225fc5544a75893e1ab2474c50b1dfa2b542eb85c50b0e1bd44e581991d2a2b741168abf0ace266c55481d314ea054c7aa8813102a236447693450b421dfc2b888e908fa3cfa7aac3f107ea3c440e14f3f87e20fcc82284dd206d3a562c08efc9ceb12ccb554e4d847e3612014c5d70052174c1da8e4d2cc537fe3db8e949b973f74800832d200533561188cd4958359f488d496f87e60fdc37d86fd12dd163e2c7858d158135ce07380e51e7d29261f983f7149239cc54c497787e60fdc4bb4a1587e60fdc50a8e7314552a861f983f70df61bf47aa4a8d83a629144e74a51958239cc5284995a5d2058a45dc4d523c9074e0e98efc90331a0c6b94583899e40ea0e9c581151a265440c85210b0637fc56c81d307e20fcc45d41d381720fc41f983f50d9227846e5899103a627141148369086e10e40b1861f00e25dc45508497092228dc06f83630212295495787f883a73d147d2858f07ea0fdc0f281d306c60da452a81630e021ef411783df10e621bc42f88fd29221d1c1839121072a2b3c3a78a6e9bff160c54689950a462aec54689950a46206405c85650a420fc41f9843900e2024c92089868b0714841f883f30b06160454689951cea2a3480e8994959727145b38a6e932b26540b18acb132a5b1c0b14acb958a0da47fb4995932a2b147fb8995158a159429085d700520d8c18f8dff073a0eac53494bf13792656b9f8819017215942908acb0f7255844ca89bd2d962b02468d2fd09fa04cc36788d1097140762918527157d3fde557852915951b2604b86c89f6f13a48a74e759cea2b727d2c3c7079a047451b4ef181be3bc27d0c7bd0d5d3d1634186851e7f2a8424b8a369b970fc41f98dca9bff37fc54c96dd0126262424d93aa9e7b206cb764f1ba39613448db4f058b0e271277cc3f107e616c445dc4370872025c45d4e758a4a2ada513c497144d39361ae831e9c27135427591b09bff0fcc1fa8dff2d6226226ffd40313362b226f5c3f107e6160a6e5c09308712a362908a8c9b2b0eb45044aa585163dfa549ca690b5e2b02546c3f307ee3c92540c0c11c312916b839082822327140888990943708643d84a0d808217cc50649fb93f60c94195832d143629143b896dd030a4162522c9fb065629141f883f507ee40f4823904d151a4152522c1852db9286e54096dc941b37fcadb49fb860e5b744fd90a3030a3c4a4fdd6dd13f61dc4863832f143527ee50690c513f62912548c11d144d2a362a484d7148b3cf455949cf948a0e6c2eb85c50ba617341fa89cf2ac20f0c1e0961b141228140b1932f0ace27fa4e7ca450a16005c014815b07365b7454689cf156627fc4dd818b077e4f540b18e75156d2a3652283f107ea1dc42374a45a1060fc452291b329de220444a83f5237a0fc48d994e123a12a162c38efc950306148174a45948a420c19883330bae00a42e28a751e26416453ec6f506c60c7a53ac029002e056a52fc6ff093e4ac2522d0832dba0fd452f8a45066206148234a5fadba0fdc198818520992916841858707e20fd47828a450a92281406d8470948b5b74198818520a9286e0c28fea941b00a41f8801707ee4c7c726815b03c643124fdc3f507ee42e42a490be93ef0cb48c749f38d0a1a0c5548497147d2766942840084eb181c13a49cf87e20fdc7fd91ef20b2137c90049af8f3a1dd24acc58728911c262c3846e848702e495c416392b22a3438484af135e08b4121816311d61c242858a8512b22a3404996dd0a8a29f45498567106d058e46c88c9003e1c244bf850b150a047450d8a7501d2256454680ff079a0fc42e680932d1e5b7430f85210a8a29f45498f1b0f6e12ac91a85672dc2297c4a8930d135e49bc1f883f703f6058c2a7847d23f217a44d3cfa11296477a4bfc3f307ea5ac24acd4130e130fc41fa846f12b202e43848a9112fe047450d85650b02373c546495992b22a342c0975492b31c24548897f023a286cbaa85651b9e25642bd8a8492b325fc08e87091522273c1188a1b0d0a15949cc89a70f764b94a25957f0bc2384c47592cb0d96180c975865d11b2)) (q (ReplayFast.packedGroup 6 0x7c0e9822d2c750e9e13181f5002e074c1d383f3134a0474b1e973f13890fce1d380170f82098c0fa81d307ea586c259836902c658f41f983bb0eb23c143bc43f3802e0d8c1fb853d0b1e07d400f8f45146e2b145678a6f14aa047438083a312010e9e13181f50592007c00b81d3004a174c1fa82eb05860e9c0b187bd2c7a0ea41ed886f10ca0fccb0d944f09662b3ca6a8a6e8967150cab043f3802e27142a18a8c874f0da400b4263881607d400f801703a608dc36483a7093e098c4b543a7802e102cb9f86c903ea074c4f0826384b2420a0fac1d30816273a00fc3a704c6007c1f985cd050a12cc52c801f07e61734142826303a6005c2a284b30a065cfc56c861f1e462b244fd81f52922218442e884110de0a5c1338a3b11be0472281c1d3231512ce0e980170a8a19348c5426393ca098c00b41f5802e01c40fa44b18f925472257c7bf1ce9125e16f83888817151400b43f386c6005a1f8c70109610f9e2b68844874f005c2a286c884c715146f58016846f005c04981f58a8a5b7204cc0e709364db4b38402981820a9c7dd4017802e0fcc1f881f50132024c21d861f04c600a425789c5045623a44b781d30bae17142e985cd046e3654b0c409984c6005c257850b03a600a404c8ab3137615a4b194099802e098c01482331e4612bc28581f50132074c1d3936511da20541f384b32cf626f21f3c1f50a16005c25783a704c600a411983f307e2024c21d861f11d21bec24b8950805304740b18e490051098e00b897f095e03fc28581f5013223a40e983f107e60fdc5338a6f135629ac1318a630f6e4d14791809311de23ac534843b119a236437d861f0a0625044a2840b08fa1ba44d34017950a142c0fa8017074e2acc4dd8569156d0e9e1d385670ada27021d3c9c50ad62b3a00bc50b03ea23a40e98017074e0f9c7d2896f132227145678d730aa60664114858d0ae229542588165100915c60fa899111d2074c1ae816309ef1bb4b6443e783a61edc41b93450462259a1d3c1f511d2074c55989bb1bfe2ada00bc50b03ea23a40e983e7002e0e9c559898713762adc7788d39149a0d74b198162802f0f9c00b88e909561bb447481f50a162b3c477893711890f9e04c8f2309662abc7918989137a06640a981f50aa608c447688151ea9098e285809914ce29ac2558f2314d1005e474801711de3c8c55789bd0dda098c557401791d6236447789371186233428581f511d2074c1f386fb0a06005c55b8963138a2b3c4a085710cbe1dfc3a487090e4613e427b86010bca00fc9a5470983ea2adc24bc6ed11d1005e474850b002e2acc4e086ed0a162acc47782639186074cb254017892e1c2447781d3119a23a437d850503f623ac46c854f0aa2197c3a687b70a0624dc00b88071b8d005e0e98025002e0fdc4e791f5059242fc23e80dd04c6027c7ec48a3806a550a403c3f107e6187c0c8843a8e9b0fdc1f8914e8e1323ac46c81d311de233447486fb0a0a07ec2a887490a9e197c281893707e20fdc4c3870923be127c24d8abb13362a5a384c95d11d21edc37d81d307ce17bc1fd887d104a1804395449791d623640e988ef119a23a437d850503f615443a4854f0cbe1edc281893707ce1c8c300870912ba1d342f284968e9b175c2e283f107ee1bd48f4470983a623a437d88ef126e1edc46685030e46180447588d90a0a07ec2a887490a9e197c46183e709f213dc01f85e507fe21f4412815312a912ce1fa83f71525125e41295a0874f0f1c1e68a9083eb150477c41878eb20ee499e40998a163a54474818703ea2b3c04c8a05046e2b3c47483a71c9a058a1d3c7b703a626344cd8a9d096659c204cc7b703a60fc41fa899b153a125c4c68473095e11bc05c89c10aca065c1d38098892f074cb3888eb11ee4b2c43c9779023a28bc153943883eb061c47481f512de1d3c2c687c306de0f241f883f508de11cc2b285870172125c3dc8acb10264f6c47e449787ea0fc4237858708e62adc01285d3002e0fdc08e8163058e2a3472680dd25c606243b88f7883eb0dbc47481d3004a174c1f883f50f6e07d454289bb1bfe15a4476881508e602e49cd93a516ce0e6c4ff811d058e0b8a0fac3f107ea1c24474923503ea3c8c4de41f58ace23a40e9822d0df237fa0c3c8e9030e2aec56c8ad3246a3c8c5644187a03e0f2447481d307ce061c5598961159e26642c581f5153a125c4bf8a2f131a1a14118849f2ec6335466c88eb273e1884312859f91fa1d2c3a6928083eb162c4cc83c903a61a0c0fa88fd0e961d342cf89c1045a15b49a286f991da2054422459f89321a0c4b0899503a65aac47b887911e2241c11983e707ba4e7c357839f0c42189494041f58932074c47593452d5626544e04187a03e0f2447481d307e60fdc2c6874f030e25bc55b8f4511fa23fc43788cf0b3e29547398ac5095614140fa88a32dd6058a2cfc58d203e3d14474896f11fe233c55b81d30962154e7918ac4896312ac7d74187a03e074c258818712fe154c3418685152e287c2b38e030239154e80f88e907e60fdc2a9859f0df61bf477a459f8792074c9a48a851375154e80f84b1030e154c24c874f0b1a0f2447481d30ace167c47588ed11fa20542578aa1045a21122a9c97f079223a40e98a97246a292437e9349095e26ca0c3c74f0b1a0f2447483f307ea) (q (ReplayFast.packedGroup 6 0xbb6a3582ec8727531c96682f285df29740cb89ac85db5c5c1c9825704aa4d4c1688253120227c44cf8a07032e08b42c8898321a60dd417782ed061227bc4b7942913e9164612b825526a616424b7c58b05a20f3412b82530f7e531c43b886f040e25bc47e4393a852264412b825526a65c5c1c989f493230b2412b825526a616444c848498d0a1eec975884914e90e4e1c9910493230954882498d951225f424d8a72931321bc9658877079a039411786cb068e081a156c37b055a0df24c1c257224d25c61b18a0e92df1bdcb4148e981b626a206ac0d52c91237e06988e8855b0ab4302478185163e022c8c59113e20ebc4d4459187460e944cf439f82da5e621c8c7bb0d064be49da43058592008c12a80150bb50b463c0859105a2573c4b788df0936260c4c942d18b2225c43c082d104ae094c12a95cf29ca4ab417e89690f4a19f43cf899301be0854a59839906ca25e43dd825512fa08cc182896d073e443483f82cf2e490c164be823312f225d42c5830507220f0c4b28987a756259e2b6898487230f2c12b825304aa467c88f898721d90c161cd82e112cd0b464b8878104ae094c12a94e505fa1e943cf821529660e6416889d5060a274a168c78105a253943d294b307220d9452143918f025394129825505a20d9412b879f05fa08541cc8a5d060b0c2489742d18b2208c407f858b0f022514129825505a20e444c68963298e0c14a7282fd0f4a19f406f94b31312291a4c6c2d104ae0954897837122190e461b783d704aa237c4c1898d07360b8c1c8498d81ce08c4129825529ca0bf43d2867d0f3e085410d94b314ae1efc1e394c7275650cc43b85650a4222a424284830812110c28e8561158e2b4438081652b8d0b463c0859105a2095c129825529ca4ab417e879f2c4229c246fc94504a609549568aa285a308c44a2825705a24eaca63830514c2047454d8569297e26c2182c5651b210b464a2825507360c1453082d105c627c2168c25505a24c0416982d920dd0b4612a82d105ae41ba2c8c8df0f02251454f897113be260c56b86830b22095c12982552b9e539417e898f12de1e943cf80df042a52cc1cc8a5314da26241b28a8893130f2c12b825304aa1ef4117912f221a436c4c3c373068b0dd41a183452659260e1298255255925c63c0825304aa4ab44b8497faefe0f124bbc6f706b125c63c089452b9e25dc4b8896f1326126c551497184a60a24b9488b506d225dc3c0825504a60bf406f95cf12e2264c54787bf257a01c41a5497192ee1eec12997290c3e095c3c094e50f3e095417e821507321e94a5980df0cfa573c95e86af00e210b4491968b12e20d2c42f8a7f14ba5a4452149778f02573c14488df128a094c54f8ad7131e25bc95e907f21b65ca4038828d116a0da4bb88a8892e7039c1a5497191be1e044a2898f1302174c4be496f91be1e044a2896f12bb25744c7496f91be1e044a2896b893e127454f496792fa25e41d0896492c7500c9d5895d89322602354c6a9125655d24aac955159a270c2b58ab492ab25544df8567136d25562b4856d15610e4e1c9899f074227c21c9c39f075a26a21c8ca0b151e0e7c538430584ae09541c88393042a1e7c1824819845e20624a2c0fb0d360c1246fc78104a6095417e820d27a9218634184992dcd1e0643089ed0f0221c612a82cc8f03218400a802312c603744ae88df0f022864a098a330f7e251440a887107b9251643080150046258c06e94131466268c05c894511be1e044aa496392c6507451949638f022864069897111be25744a283d910de219443b880104ae52fc50b81d10172094c9da8a1d279628b4a538a131baa28a4a108a39093e34cc5114961884a11ba4afd01921120cac89b495d8f022864119822b146650744d149559b1628b408e83c492a30cac0e0494590c227b4480c2552de923a612a94d891bf21844f6878107522862430c25505c6201c4d1885d142e065c1cd8781143208acb5280b907b221dc40d88610381233e40a887107b121860a98a2290bb095c12a83b926a50b8606d82e0908b17642e38a94908302e4b52480787865c5a068c0d105c120161df97168f031e041ae8a128f030da411f81b1142e095c1b289d106121e0451c8d8513da096483a47818362285c51e830913a220143c082570d3e18a445a8855234609641df89ec8f031e04402c1b1142e0e9497489a28f0308fc1b481b1142e095c129835d06ca284c4e883090f0209644f683bf1b0a374445a81851ee11e0612b90748363095c12a83b526a504760d8811c8e9b18a42e947098f7e0d2a374c7b72bb91b26308829f2639175e1ca83910cd257aa2e9c23309321736341801e8b8b03c408f458f878e1ee437d952f2dc115c62db95fa88974d3c2254553a106135484045438c06179c146862e87e700fc1f9450ba02635b480a45038f4a1e5c3a244b3a2fe403c205c33720fd0fde382861c87eb00fc09583f3a5de10021d3d2172291098e3038780846f1974b0241f589d2134c8f241d389ca138c26791e8837f06fc87c4163845a08ac1148b46823b095c12a876307310446115822912f900963478f0e803f1ef4ac04017804a23dc43c81f5003e005c1b481630f7a0ea41ed4025802e5cfc13183a703a607d40da82c9003e00942e9840b2dba2a3403882c3023a1ef411b811083a7) (ReplayFast.packedGroup 6 0x224c428939106ca2734133835d13dd224e40d83e713f9067606883c10b5a03441cd82d1033a26044c7897d298e21dc454943f08861f8e06882d107760f0cb0d897912da53444c5419d81a20b4444f819d153e0eec1e18a6d140e0a9c32294390886212cb0d886729aa2b320cec2d101a20e6c12a87bf280202e40ce83c3059a27e20cec2d101a20e6c3df9401298e21dc400887b005e21bc96588a9275650cc344943f281250e49c8809f033a152c4b587e2833b01641f680d10736531c43c87bf0462162c16880e5079a092448184ff253a224c446800d113254540ce856712de2624525489f81a20e6c1688a7307760f0c52e89f5054e1914a1c84431096586c43393eb15051f8e03882d104a650fca0494392722545444f87e3257a09d24b5d43f281250e4bbb95152ae2227a3ecc7d9113254522d6c5b1132650744e38229154603441cd82d10b5a282c060942b0ff248f4965887528720a9c53883b507b22a3a2d6c7c50b62264c06883bf151e2ae42c082410a7e16b456f85210a6e1bb4b648ac692a35dfc0ca8fb312a23efa4aec96b12b92a3610f822300dd2a16506819280d701ac7974a7f8c8e18ec2ee4a758f764f0a537c22f003d29ae06093fe94d328cc0f44a67816e19ac1614a63a1520cbc8464a5981f200aa52ac399044a0bd49c04a5183524c5a526c5690ace2df45808d9b093e53a46084a49893e08c49bf4a47893a58aa520c5f50daa1cf437a4a3f8a2e412c385831e9073553c2084633a91e11ac2d740c7818e0462318c83904e916ce31985b30c6128f6018807a8c27184cbaf4017802e38ea31ac0170c6928ee00b949c9117005c4454a39802e35ba227c017089d14b600b852c8163005c0584a37802e43da0d7c017035d28ce00b94528c73005c31c4a2f802e5daa516c0172ed9190600b86409457005cbba4a29802e5d62513c0172f29288e00b9744943f005c6ed4a1d802e3d1a040c0170101286e00b947c8117005c0454a19802e508a50bc01725fd251e00b8946942b005c9a6494f802e253a509c01725b907c600b81f0941f005c9614173802e05ca506c017247127b600b923a8057005c01545dd802e17724f0c2531eee27844f681851fbd281689a832d2331280619690e693c3052c4f9825713c23b4c14689ff9a6e41d24f9c2531eee03441688771030a06448c589ed210a41847ef826709ce17642e386f506c6292a4f6c2531eee06144f989ed04ae0a344fdc32b226927ce12b825321a241841958ff493db3f7c146901693cb034442e83c31351278612b825313c2419c19590e893c3095c129833720c5274e12982571baa2b0c068839b02d60d8c1ac8adb0dee1e543d287b90d66187c6e38aad2c3127462939432939f17ac4a549cb94a625d424d8a46938b085c50d43e7845a0f9a0fac4e503e9270626b8a0c937b1a147d0457d87363aba185c2330af9057e0af830a937757fc4ca49838156260a4dbc7bf2d5526ce75b8e22926b1d5c49a49ab845e5baa381c7032ec1125e0558496934f018c74f49a5802e0bac1689366933712749e74999845a3fba4cac66524f1260eb56965c92ef095cb4e49718daa5512431c3cb10c524063db91c891d313b4b8e46158c2a4de246fc0f92d751636115967a8b0b4e4cb164375ae0241fa176c32b22650b86133830921a103a6068839b05a2176412b80270046175412983c107860bb41ba8585277a163415389f5140e27e434480e90726099c4f78dd50ce64cbc2b282e08ce7095c1298dd51402281c2ec85c70baa173c29389708b1b0dd49de858504ae52fc06883c107360b441298a5d14da298434480e90726099c5208dd5277a176401380230baa161c170c0d305c211d21bac0d107860f041cd82d104a60dd44fa896d045e0f6443b88010b1a21ec03892bc8b1b03441e187c3283a281c24d926d13f10dd606882d10782095ca5f82ed0736176412982a704b229744bc9075045e03941ec8877100221c405c81df02123f7c7cc832f21160d163269468868717ac33942ed84ae094c12a910320d2433c1458f7d030a0cac7ff42e188ca4c5491b40d185a209544ca88e928860344474899505da0b441e6825704a6161c1708999133651242c6819f068a25b4072823106ea02e446f89f90d12126c9da881f0ff20574965886506b21b2c952834313dd237ea1080d086eb0bb42c380d10f861de43cf92b50046175490e837508ca4b7c24a842508f10dd6176858708e90d1606887c305da4ad42c380230baa4ef4069846508e90346474899505da0d141ba80d1120225dc46f89f513de260c50394c710de2194a5c81a7294e280a4c1d4130689237e4ca834511be0bb24bbc58705d924061af834505da03444bb8901132a171c12985cf139a27bcb9383630ca525de480899505a2094c4bb9741139925de17680d106890dd6973834585da4ba41a24373833e524a1a2c25505c626544c1890111d20b441e6825704a609544b68a0b13ea0394342822f0f7a4efc88290d31d1221bc1b983750fde0d1447e815d12ee27ba4d1c0f110752656474839d132926663e182ed05c24ad45014995933226524cdc2ed05c24d5450348e984ae09549a988e92dea27c2474c2ed036a095c12a935311d20b9a4ccd2e905d92656176825704aa4d4c52e83a305c227d24c8c027002a056a2c8c1531309)))) (q (q (ReplayFast.packedGroup 6 0x531c1c9887710de21d440092cb120e21ec97589bd005e015c32e82d50141053611880e50f761a1445588a1286e214c401892125d60bcc087810d29d61abc02b802f0cba02862f0828f0cf2246c04cc7eb00f50006014805b0392044411882d10f76162c34293a91b9a05341a3800127324e7c2a5854d05dd00061688573088a111c1f680e5049200049728a491b9e2f54475802f00b2178430088d90cf24a044898749014212d42a8400185a215cc11885690a96153400093b5048648f4478963a80030fb411882d101ca1eec2c5868501a20e6c1e6800119b258ec04c85e111d64ac401780592596219447e8847055a0bca000c4090f76162c1688685079a095c129852100021abc92d892912421bdc27f94ab2596057415582f28003187c2f0860113c2498c489891b122a1f543fa87d72a0618bc0008527082515ce223823101ca1eec34292eb1dfe214496588f3100224846f2810f29d61abc01785e12ab90d1e2a3811100b608c401487bb0b160b442ec802704aa3354a2585a50a9615342a4824305de0b6c16a84cb20e10bbe290840905a21a141e6825704a65524356945112521bdc27f94ab02ba0aae1a383590a3a293a121c23105a203943dd858b0d0a0f349da8391103e1fe430f8501259623f44f082f3068e18c20a6c05b005207249d4811104620b4407287bb0d0a0534428892925d60bcca7586af0c06187c2f082432a2a091c44d889719aa512c47387d70b4a27842b985290c5d090e16880e50d0a21441798dcd00ba4bac9d480a30f7624a4a7586af0bc20fb412182479ca22274a8a4243836a0b4434287bb12521abc2f0861f0cba2144179858b079a095c0118249002a0b2416a82cf01ba50947da89e10d9a181447f41c981a20b4453983bf07820ed44fc89b1186a29820a6c23105a203940688801021a053453983bf078227e406089b0829b08c40728801021a043c3dd88f30b4a5d8c2c583cd2752373404f814d0a02148c10381b70ae6238c44484532a2a21220a6c0e50d0a053449092cb25d60bcca8a92512539053634294eb0d5e114c92894f880b7044406882d11302016c4be83c1077e0ed44b2896d12f20a9ca1c885110360f9c4c2405b9302044416880290d0a03441cd8963298e08ccb92887710de21d445492cb120e50fca1c89bd088617843f1896500b615a44bc9515054e222445f411185a20534014811105d61a7cb5b80d10736176401381c9079e0f041df83b50f8e270c4d8899f1352164c1b982a7137e19143ab857908861ec43e8855b0a1a4c520e4c2d1029a039401481110d0a03441cd8255048e07244d88a7307865d5ca74824313f1091e16880e501a20e6c12a8a89138653a41e180b9059a281a0e4c2d1029a0394014811101a20e6ca0e89ad0f7a53a4ba980b910ee22a49d484430b0211d20a6c11112ca50744c7411185a20bac014869f2d6e008c00e80fd029a07244c0898f12f2091c4b6819712a606d4168868501a20e6c12b8249077e04444be8991274e1ef49fc83dd0b22178443b886f103622a496581c1287e5024a1c86610c02511c9408039061e3f82123c1970b260b44068839b054e1914a1c87c50886212c965886710de0df46d187470e9e25f44c583cf048e15e42ad87b10fa21dcc2868970839300a40a681c905de08a416880e50b5a04343fc92cb25d60aac4fa82a714b90aae0da82d10c4e0a9c53689910555189e9e48a068b5b030450393c913e90bbe11482d101ca03441cd87bd2ea629ac4fc8a070b023642155c5d904ae171cb9f8eba839303441df8029036a05444c8900f02a629e20a8c2d101ca03441cd81508363406c802832d1fbd067645a89e082a32104a74414d90ba095c12a814d140e5dfc10493d4829b00a402d822905a20304a1587fb102a008c0da801501ba03441cd825704aa254202dc1b501a20e6c168802304aa00541dc83b501ba25b44be92b927f100a62d6802900b6053442e8a6c829b27940a6880510ba29720a6c0d107364eac2b6885d14c9016e02d8029033a16b40118255002a05440d8814d1b3e267a0a6c23101a20e6c168814d05560304a15923d10ea531c52e875927410536068839b0ad205349d589f483630b44068839b140e29b44e180c1023a08a4a158acd0ff6066440a8955038d054601485ad01a205441da8a6c82a3067402d802901a205441da89a882a308c4168815105560304a1587fb102a06c40e4856d14c90726068839b0392054c53242ab93e20474501415181a205341da89f0829b08c4068839b05a20304313942a80b700a40ce85ad01a225944c78979023a262c2b483b501a20e6c9d5897c805306742d680d1073600a402d8965131e20144c3897c80b700a440288710462162c16880e500520dbc0ce80d107360f34124889305de26b44ad8a732d4a02e4086881f1dfe1fe43fd82ab2596228440a9391287e07046c5805b02a205343ec489385a203441cd87bf10825002438c029033a16b44e18805151208a416880e501a20e6c1ec8877100221040864029805206742d680d107360b444b28981131e25b41168197054e50e4428884b11e6219ca0f877f12ce1692014c19d0b5a0b440148a9f140e270c1538229018250e4a05942a8053008c0ce801501ba21c41688255136200a44fc487181a20dbc1e28023002a03741688871133e) (q (ReplayFast.packedGroup 6 0x173e3df93fe8b8f15cc6f845af8aca0864108857303d2165c2ca8df109e6136c2788f431e0655f426295a708d210c476e86bf1e2a10bc7948f331eae369c12883eb00b23ac432d847d0bc2014c41c45ad810e00aa2c8c6bf0d8a1b1c98d8ecc8ae7104c28381df0aca0b34acc8474882716b420985910a0e0e6c2b287ab0f421e642c98211043216640f480b901a6036c58e8c710ae60f046338d67191e1dccab48e0709ce13c479b8ef3085e38122d6c5910a0e55b41e185731d49164620985070b2a159c2d6859107860f0463245ad8b2e16541e18c808b23104c29187bf0ace141c1cd85950786164464686ed158116462ca859918de1eaca1984991e1e322a209c5070b2a104c1e18c788827164c28385910736159410882190b320f0c1e08c6d18c61efc20981e90172034c58b849b01ce4ffa209c50707860e6c1e08c630b2616441dd8c590296165c63b87bf0e9e08cc2098c51298e21cc437893710ca4a941b18c7f0a4e231419683928b230f0c63d45799d9a13f476345738b26165c2ca8c83191212ac63d45518aca1eac3cc89610d65141e2b287a10f321de227fc5950b32567469044b583123cda222c49d1a45104e38083092da60f721f3cdb32ade36b21d9ce3d0a9239021c9ce450312378a1bccf1d0a923cda1a3c5970b2a55b4abe93d719e90d167a183371c810c160988df71c3504c609895c885e7015c02c8506849314a49a241f7942e28ea0cecff1066e409a0b8c0b3031641ca0a8c49b093a3522088ca112c3e412a074d48106c64882050ca3f02e2146204cc88310fe24143eb924e80b74a7c2d74025832a4f2a00ac1950e8e0e62000c001002a1a3c35c802500b6005412b82530f2a1f3c031c1f706d9009600080250029016e00a82530c9e5b12014c7572c45008e9448033013220c200ac023002a264c014899700b625a445a82f280b7094cb628015132603441cd8029132e0d944be957510ea241c439893710de008c07482890f6a0b44342861f0542028435489bd00c60d7c4cb895305a20f3412489750dfa09c447e872500fa196436186eb1f6100a600a802305a20d8c4ba80e904ce0dac4b4401580b600540148a5b06be06744f440298222016c12b825302a237540b5835906be1e5445a89e126d203441cd89d713ba277c01489d085e7095c12986290d763dda0a8c111004603a400a805b01a20e6c16882531486295c1b6822f07b20a2443a8097120e0284151805702a2187c4de4111802a008c1ae8a572792294c24f82f2802b044402d802305a2095c074826706ca27a445a8015211641d4843871f065e420c0c48fde802b0d9416880e904ce095c0138015060a0cb418488db13aa0ecc0ad4305a27244d438f83372262062480242f384ae0bbe897917f065a41fa088c02300b60d041b682d101d209bc133800108f6095c129809701420a8c0a8811120fd0546083802301d2000423d80d104ae009c088908b20ea3ecc19792931fbd0446019807b0fca1fb43ea88872b5a53bc088832d225610948944111a2ce10948ac405b86d6008c1b480e906c60b44088973f0052099c02d8a5682230b4407280d1073604441338a4314ae08bc3428151297a3ef4a7482d513dd044616880e501a20e6c4eb89e3045e1a140a894bd1f7a53a416a89cc81d3095c12980e88143095c0e440238002508401180d107360b4412a811105de02844f1896913ae1ef4a00815101723a3a050c11101410bbe08880d10b9e0efc1e08305139a4adc4f942ad855a41fa176d01505da4212156d4e722990aae82a8f5b207d090e118810c823b1eec35740238bb2171c011973f0de9008e011811184a65b142ec85c70ca21bd2011c023005202864f9873d1169016e24f8a528053278c4b4849f13bd008ea1080018bb20004014805b004602842d8811d27e204441a289f283933db4a578f7e823b008c00082d100b600a405085b1131a095c129836506ba04444e5826701d34344500906081432a8c547849b27922b5a011c05b005200040118aa3093651ac56b402380b600040119355014203a408840a1804604749aa805b05a20394068839b077602844fc8a9f14c2531c153886f0c9e4b2c9dd8e048143008c068800100b604741dd935505a208bc1cd85d90b8e17542e7849b141229b415380a128721dfc3dc884b06fe219c1b083790612272a08ec807004504464ef849b13b5008e02d800101a20e6c01181110392126ca63887710365a9435b80b90c3e19346c58aa71536047453087c30eae15ec5b387730b3a1b94b9c41c98002016c2d882d1045e03441cd8a9f0d124fc44ef83d91df621cc133893713a6272a088c05b000226c424d85b11385008e1eb805b0002034412b802304aa00541e280dd2efe082408889b109364f544e1411184aa095c1eb80d1078a5dfc10481950046175408e8465004e00549ea84750aca1dc40ad8111140e2ad406081531f550446068839b09361efc54089f880b726144c080d105a251ac4c7805b100a0ed41e0896d12f2259415383e72a1650e202dc001130251ac4c7898d0222016c4bc411184661efc068839b014225b41e189650ada065c4208e18814303441cd82d1054e56241ee405b81a2008c12a801507760ee42ed896c80530004a35895c800303441cd82d100521a14088805b01ca0534000975729d2) (ReplayFast.packedGroup 6 0x39722a8c447111e4bf22a6d291050914d61678e508a0f165c2cc84ff8c1e108225dc4fd088e5494a7944ad9b4e0cb46bf44539b2e35dc6c9844789fa4a721bccef71cce365c14596c0868f041c3ad43058b2a165c1829563068a381a0cfc453001612ea0a7c5970b2a3b64ab18f40818f0d1c063819f000a0de4a0a814e86f30f9c7584347833e031c0028eb106f20d1a1bfceb106f30a3471343618c7e1772063c19f0bea1cf437a80c70aca0dfa063c21f018e08441bc8193033e10cc7588005088e0a341a3c097029f0d1c0a785930b2a0d82223c19f018e0d1cab485930b2e390471f95db2b5e39120a8c1511a450ece2c98597089630b21bcc185009a031c0cf85f9068e55a40a785930b2e16542cc815b00420ecc22386f50ba211941bc84ad096b2f345e4852717a112b6063819f2ad20ecc2cc8595029e01340ad80210bf2111c37a85d108ca0de42e583470f561e642c985690332352c25684b50d724ada25ac61f068e16642c98d23029e088c2cb859506ca193c9f197331a92560c91144ad868e067c0a5814f0b26165475880051c2e1c841f3945918520d94b994447868e067c0a785930e7a0dac758800507ce2df42b48c2887cf0994af6828f1ae90ece0a7804d033e031c0ad801b004217e41a385930b2a350c5e5822d07661cf41b58eb1000a309c13295872bda13fc71f43b38b2a166469085971a7a164c6a186e50dea351c2e585d10a4e574496d84651e1611f478e40c78312031a1b0cb7d185215a461340c78a8a067c2fc8df129023594111819f0862084420385930b2a053c4aa8423085e00141328a8d043e0864ab485f90a8a52040a4802b018e1eac70285210aca1bd41b084752b320d1c0cf821f000a09943d383591be2053c2b287a10b2616541d983652e660f9c0dd8bcd179e0c2c57743b386da5afc1668f7717d10d860cf839b000a09941a3814f0f42164c10c85950b3202e406680ab25e20f141b28f771856309c5808c291836039c5264347833e053c1a3836109b6133c1d98447085e10942ca85991c163c2c29a80210e7a3cb4a34847d0ba2119478e4447833e0ecc1b084cf09b6053cab485930b2a3ac470b8df12b0e06247a58dd708d23cb41bc86a517b23562209cec91d9611f476343b3ab820d821bfc5d10f1211e21b0c19f2ad20dfc1b08ef286ff067cab4837f1c0e06140cf9569029e0d1c1bf8e070bf201340ad83b31e6e3cac2ce801b00423d042c985970b2a16646c984131e0e57dc7108551084a108475885cb0d4a0a3c37a836b1875104eab48f2b0b2a1664204847d087e3c6439e84650ba251a21d9c1891c0d0dfe0cf814f068e55a4ae184311b263cac1bf8dd308d23c6423e84231e0d0dfe11185930422165405c81bb020e0464579856715e10d8627884e3096a381a0cfc565033d0d1e1a3856b0b2616542cc8bc30ada34c21a3c5930b2a16645e285671785053e2b2814f033f1e643d08772829f053c2e38565043208442b981e92ad2067c26d84f11e3211a4779419f8aca0864108857303d2141c2e380d30172104c2cc83470baa0d84302819f1e620f045a0837d893633da0cfc0b90baa1664167839b07760f046708b4119ee1d3c0cf837d2bea4ed21b0c565043208442b981e9068e053c71e95e10b82174471f86f50b3a1cfc7224347829e171c2b28219042215cc0f480d30172141c1cd81b50b2616542cc8b5d1a46350c2ba83bb0782239c6778d0712321d3c0cf8d670bb638f472795e108d219541a18e34829f053c1a38361029e0dfc2218565043208442b981e901a616542cc83b31a422d6c24d8e3e86c3053c1bf85c70b2616546a1854906c20d1c1a2437f8b8e136c25685c70b5e57121b0c14f088655a41d9414f8b8e0d842738565043208442b981e901a602e420985070b9e053c1cd85930b2e16541dd83c119ca344c687832b04b24a9460a8869119a0fc41af8cc6829f139c26d85930b2e053c1bf8b650776096459d8b071d320d7c599437f873608bc1bf80e7021a48f443a83d886ff0e6c2c985950b32111a0a7c39b0b2616542cc837f045e053c223cd3107760cac6758ee907b1053e27387ab0b26165c2ca8d67029e353c6ac84f71e1e356a0a7c0e707da16242a68447045e0f1c01e824b04b2053c1ec88771002081c084847f80aa3cd21bfc4e709b6164c2cb85890b2a16645b28b6b16a609642a5847d08fe2c1c2c7836b06fd173e2e3836109ce136c2b28219042215cc0f480d30826141c1cd85970b2a16642b385cf16c62d441e08259168a531c582943310e611f4466836b2dc22db22e7c5670b8e139c2798565043208442b981e901a6104c283839b0b2e16542cc85cf1a520f0412c8cfb183a50ccb64836b1669173e2b28219042215cc0f480b90a0e0e6c073849b0b9e159c2e384db09e6104c2cb859504b2189c6868c1312020dac68b46278782141a1b0c565043208442b981e901a602e428385930b2a0d842ea8d4286c3171c2b28219042215cc0f480d30172104c28385930b32152c2a685db0c0a0f042cb85991a0633dc5a083370656096411880e70936218c60895d1198a0d84685460587360caca63887710de200443292a50c0a4ed41dd8b388c0b0eec67445db87362d7419583bb078233bc683837b045e533c1ec45d5873616542cc8d2116b6039c24d83c11a0a))) (q (ReplayFast.packedGroup 6 0x524045473787a605ac1124721847a03bc11246e18f1e298c7f146d98162594a35ec381255101a6034806504491aee0a386e11cf90d1e01a83468d5f178c92346ad8af20734112407f8a3a01fca1746a98d521ab482984ef20751ab626b84d920851aa6b77905a8d131d641da87768c8b03eca2f463181660892315d08b23320a447ca462785ee5aa20bbc71302ee589472b802b011606b41124005800a2952035c00500d5184e002861282e300140b845ef800a5e3a2eac0051cf5173e0028d3a8b8f001492645b9800a336a2dbc00511f505e600281788b5f0014bc64599800a3a822cbc0051451165600296988b27001436c4591800a5e022c7c005211d162600297928af300148d44573800a408a283c005251d1376002943c897300147d344ad800a4a6a229c00524ed114600289268893001498c4121800a0482209c00514250f9e002873687670014951437f800a49921bcc0050d790d160029256860b00143d84225800a0892179c5af18590a7e11583ab119e1632111c5b708a1087e030829f27b1084624f8c1e829f041c4a5413190561f5caaf40c78872183c329409b8b86194a029c5d108c900c62e586f4800b00140c48e2700620cdc6f8403180623af2002c005018e3aac10f821100a6064c0f1814b01360c140188131029e088c09d94fd02b6003c1bc837f09d20bcc71c83451b650dfe78a83451bb90bce17986c51b2655e4afb43799b8a3bbc1a2c5071c2d0bce2f894ef11062414377871f1d62141c0978d872af23982111c09b00a60c1401885d51dba38a476684ad1d8a16e42699578829f00140638eab03c6052c2ea804d08da056c09d8dc11d8e109470b4131800a031c755821f0422014c0c981e301360c1401885d50b2e1664204814f0262119c026815b02763b7476685790826134c68f414f800a031c75581e302960c14018839b0baa164c2cb85951ca6390419c84d309fa216c69e8d3f1e7a2f22098c409087a00140638eab043e08440c981e3029604c420485950b2600c4002839b0baa165c2cc8edd1d9a12b476285790b22134c2f88059129655ac69e8d1f1a7e2f24441849b0332241473f87b70ddd04c600280c71d56087c108819303c600c409d94fd02b6003c0978131029e0b6c6ee8d6b169e36d4abc8dc4829f369478092052af239aa098c0310baa04c40a78da51e020bcc73541319c1e088c0988d6b1ba63714179c28b0971088e7368d771cc6397c02c956b09fa495443e85b72c0504c60988d831de6046410cd5e5088d04c6a77802310fa0a2c3ea84528137014c00285d5018e3aac7678e450262382c0f1813b29fa056c7a58dd7001e013416d8e17025e0de2029c1851be20c1401883450262014c216809b09fa3c5419b8e38813700c4182834509aa164c2cb85991a3e34fc04d849b01262d6204dc0310135014e04b80310f321e9c3a28053076604c60188f4d066e391204dcf33066e38fa029c031026200143d7822305120dfc72c8061089100c600280c70ee23aaa011c2db2d81001601180051d160cc46b140058136008c0c88e450baa38a426e83e7060a39040028eb1006213540a58e2f018e3aac3d587990b26165c10882190b3211b4a8895db1b6613f471f86b303722f0469f40319c9e178472081911c8a13540298e35006200fc20095a310fe16fc3eb94811c7e1c5c352862a8063390471c8e4f1c6a111c2f5803f13b1008e04d85d5018e3aac0118d811aea35fc19886d71ae204eca7e8d6b2f16385a011c4dd0046026c0028eb10baa031c755803105e6385c6f881891d9e59dc6eb42f381360c142ea83311dca3b9c39f858f0bf204642b98ee080633ac404d8005051e0bcc18285d51c5239041f38e4500621cfca4085f900f638d42b9c7ed09be221c496402389ba026c01183e7029615ca011c4dd1d62026c002828f00a617542f385730296171c011862f1212244492488331d864a241a082d92b65008e14782f30baa164c2cb844b06be488401182d91db115ce2908e5a89bb026c2fa873d0baa520474344b989a2539a04dc09b1d790e4e030812e8137026c74541198066015c145807a8137189c3628333066a378c08c8e350bde137404d8eb10726061438f8d751ffa55aa04dc6270666046471a83351bc6175471483930ae621f43ea84b91c3a0a74308834f263a026a2b9d56b0b9d12e619983350726189c04d842d088e38e2097c29d1edd026e1998d750c4e0ccc08c8e35006a137419a8de30baa38a409d8d610d8a0c140638eab0b26165c2c494fd1b660e4cab5887d110e220c3ea88b90fda23543188e5d1c3a15cc02c92fd069e2aac66684b9081e34fc04d80770dfa04bc0af80e704625532318c05700ee041c71f411986660cd46f180c71d5611b46d981850726385c26981188c4f0c147208f4306663b92182c4a92ad255b41824605827649f22edc021058917562ea83251c4d0f9e0638eab2ad23ac46f88e17000a39040c48db31c8a11b471a84d1030a35d41f394948bab175474541199aea36cc0638eab044608442cc8467084a38fc08c8e3d1c72041ca9e45d59c4e0cb40638eab0ee23af22e7c1851ae9171e6fe81891dce031c755956d1dca385c0028e2f1b8611b477084d1030a55e46c043b38b26165c1d9844b0b5f30cc61e458f818e3aac3b886f50dae3b022b9ce4109fa) (q (ReplayFast.packedGroup 6 0x1a44b904a53851229841b18a5294c319340498f7694bb0e1418e4a5b80d20a0a52bcfdf051a3fd2051d16b22be4444051917694ab190c2ee477f8efe427a529c7c92ef633ca527cc5304ce3122526c7b70dda41441244a4b8b2251a2521d61f087528fe3ab8304947312bc6484a298f3e1de2088cbf30a42149c5f5811106d9284627a84e1236126263ce89889417282c5088c910a4a320a508ca110a46321a505cc7f141631ea0bbc3d302ed284e1328281089306042244a118a52282e2938c76941325247fc4399869e541c1cc441b883610744814a07835e15723ecc2170fb1280eb799732854f0a9c8814a01866e46624ffc1911b1916be2d794b10bb927f6348972e931f5cb47d948afa0f2456419691289137436486b80a3219d044e0898f6c91270f441124871a5ae3e0a040c0810d6d1c863e186b30f3e5c522ddc0490af1129e9ee9060810702d40d784648103020c844808127e2129c449961e894f03fc0418081084a10b48ab8f9321ca080e2f9828b2c39028e23e84a5040654b2040c08322ca5924844917d0d3e03fc04084331f2600cc02c846922e211f4252970f116d020604191570146224c9f880808147020c8be80ff0d3e0b2484494ef10fe22bc252847d22e2221c3f685f300824d848728a6700ba5c7c44d40838146020c9f893af01034f6400d8019001e094c04041158e424e0a089cf871f0a27fc7c140a381060b24b2480ab25760292041c4a72c92020c2128113022a41a432e84690145129e041842502260dd408ad36105921a7c07f8a6720fa41fc830811520f5044e1678083084a592434f80ff02260dd486787b1022a11a48854113810610cc3ed88e32c924d8416484512bd5020e04184a7022603fc4f2887120c1020e08989e50226020c2f585bb1137592434f80ff2e0a10d4522846b0f5e138c2ce8e008b77129c089808320da41a4b82842d0145129e08989e5022603fc4fe82cf0226129c2168f7c894f592408982cf219e020c34f94ef1efa03fc43f88af094e10d43d89111022a1674885846b0f5d0fae83c907b113641f208ad5df08fa16ea089d64905924d84a8495eb0fb61142041c37520fe5924164936129f657ac32a808301fe3e2486d828b00ae574c8a640838156095405c8043022a044c216808320fe453486d915b07d600ac12594ef0bda0fa43038381131e21f4412912f0d9e45d2051d0610f62028c83e46618cc2028e051847d2ab6577a4ffc47d1d5253ba4fec2cf219e27944fcc0570516574a1f5d07f227a0b648be43b38cd20b02088c71302220eccb12426387d6098a44dc47d113527d6334830493e711f476d8203094927c612a817b068a0134112806f016600aa4f7cdbb1d660b6c7114091812253624f2d11722ad278683b914505223e024efc60d0e29277683b9149066e401a16ec2dd20ee3f0416d914693b717942f0915693b300fc7ef49d78bda482a4eac21b0cee0c0a4e9c0b32bf915de2bb93ee93a30e0418e85d11b71273e3868358939702cc16249c785e62912260d1ad098250b23b0c7610eba29fa4e1ca2f2ed126fe2b992b69363020c9fe40818102022c9b949ad8f6a1caa4d4c71120b5265e308858e932706646714991abd60dd24c7ca3904da12e24c6cd9d0825262e3d4821d0a39262633680b0930f1d741cc49858f3a19b438649818f3a19b2107c4591075045e1078221022d25f6189808a92f3008407e444b8b221bd42df871485e7112c179497580d209fa4b8c2a32a3e10ea4b7c353060925b6a9c831e92d711ac99f49218ed224824b3d51b041a259a4b4d63f0989259eb2385c90b1d2596386830492c71f042c4496182d60bd41ac495d88920a124adc3570609028694f80a092af13c435449558d5213d49a049538b0a10f2387cd890e1e17724a8c5d1058924b65a6849916b9249e25c931492431dbc182491b83ca499a48cd32b08dd245627a84f323d51c4627584ed09ce47c2386c7110e1a1772488c7670609240e29681af0ac124063e082eb05a21cc40bc801691ff164437a48fb802e5c4a47cc7310e720c12431c19910c5239e1c383c491c7083c110811e91b708d40f348cf9eb64734278902e918b57e448642bf8156175c15f48bf8152037245ac0d10f86288c3ba48ab8c32255a44fc79d0f4a19b244ec7c10ee9226e2f58ea9123d226610a820d03d5225e14e93428c6702ac33593070c6611922ddc5bb0949224e07793e28eff1dfc8e0488f9456104a04cc71f09d20264ab5487180ae273a434c5e528e5219e0c5817d0b2921760c5817d0449216e1af951e82e302bc0b84853869e547a425ca330449212609d802a908f148c41b94612dc11f463e889fe90834bdca9a48398f8220ae5078772900f174418e42bd86260af40154805a116489c8cd4803adf245f23f1c1af0abd02de0668475016e0b923edc7950f4a1ae23ecc7a30ac11f4619b88da8f6344248b247afa10a444c16791928f130b241668789260d1eae94585b48f4f27b428c47a187d60fbc8ae47998d161ae23c7ca1d0d711e16a9a87850fe11e26a4795968eff0cdc81647778d7e0c7a333c66708c916f68419013065644c20cfd08b20fa42248309085210209340cf43eda5521e0cab1419f8bd2196c1f685490d8a23e42de88990fb6067a095c4fd02561b14a9384468eb70cc4199901a8e9f) (ReplayFast.packedGroup 6 0x1e9422692289b2301342bc4d898ada500a6c3c6ed2ba136160b6904b29620a126c1d47f0042483a6c0d07f2d8245326bfc41d00dd31d66488c75164135de2b985dc9aeb17dc9a14d73a46610f26b8c019036601a26b7cf931eda0b6c7ae4d6d806a01da6b5ca7f0cca19a41f34d65ac3e10e220dc41b2645358eb14851c99d7110c6754a9195224d7a63ac49b18e91cbe323872e9ac301a49ec4d5f82460fca397c72f0825146693892330a2e146430c96289ab703046c54d4f8d520c826a3ca1f091d34f661e849f16150e865e68d07074233ba69dd6eb07be5abc6af48bb865646722c1cdcb20d60cac19b911c85573d6c15584e70b050aae7ad88bb0555233e46791b2935326a43884ccb9a3e52446654d39a33e0cac8164d37a66642b2698c4d309da3fa2694d12323ba43ec33091da86fb2d041be8d069a4342fc7f584e1218d345e631893f18f534363ea95ac99eb0d441c182248dc313a426991b08afb15f43704cf3a36e0cdc8154ceb8332153a09ac41702692aae24d8c6083bb084c55541d583ba07541124ce9a53e0452253c4a721c9338e354811499b71a9480c4ae1a0f64184570907496d7076c0e8822494a739a4b0f49858f4a261219ad00f066a45fa4f6d00f227a0cc483f495796d63f7a28fc9ed0a3610ac28f46a9827e294a0bbc1770d5213cc4ab4cd5a012135c8084b6da0162db48b34ccdad661b5c449c143027e224c18e4c8d866e420a643c33118dd320e83d9081184a41d213bc60304ed0fee56783fa99030b341c082dc98df0cac8934c35a0ee539c89d4c338e7a307a613c2e505d20ee4a994c1f813651a260ed6c114e52f4656794ee947f1f1c51f4bc9acd616425e3c65d20d12f062638f78976730a4615849f16012ebe18b835896fb0d3c08a4acd85922b32557caaf1c1a429a5b6c33720f52dae19a908a96cf150c2f393b096c73de45a9c4c9022906c60d8908682f305e4b03845296a30a348734b4f8ece1e4a59dc7650f2527de84189f722612cd683e912d065a45ca599c6f308252bfe248848f29c6083410d96b895e35b441904ae18976420256fc6690cca23e256ad00f066e45fa500cad5162d1ac61468ff5065643420d8ca01202d045608a81b08b5f1ac42d7496587a6259256ecedf29c50c8e1c5955706451df69c993070ef900ee020803a95b70cb489747938f3a1e4c3a24ad99fae422256bd1c5151213b44024ad598f6127c63e42af855e54ca569c7a50f3e1b8c50f4ad197de2bdc24f8bf0959f4a14ad642af855e565a566ca67059915de2bb84788137172c04d4acb89ae4802564c5531fbd2b1e6b6850b09da4652562d0db22b644bc25d9174958739bc74986611d2d111624f844495832d047018b5c957f43848c8828d21092ade55b9154948f2f1c57a849b17b5084657f8e6515fe291c1084abb943e125250dca1706050b5e7e8908705ae451201dc03b1f6509f613e8a1a956f43541469078956b18a45d94ab3ac3e186c2c24ab1a282463c19a9012955f2abc198832520492abe8d1832b206527ee80b89fb210d2ab663d8b17093631b2555c20b03cd0af612a82bc94d70eb45354aa982d65a1227bc52509ed0e4624c839087eb137c1fa4597846a165a553c3a92cc92456276891492370b7c48d49d185be27424b3c2f512cd14d62f68534829b127c0a64a5d8f7257ca51dd4e51475222e2e0888a945b28bc516494f9542253a36fc6df14b91a263e3868884931edc1244aa3893a4ea2550d5cf000111261328448953f12746d84a9d8f6a471a540c3ad15012a6e73b904a8fc30b6c3f04515874a145254cc7132c492a5e1198e4a952708d4bad4a918926587a133c2671df52a3e8af911122ee45ac33090de951b41e48ab82db1f852a267ef901905b63eb24d4c4e313511c4654487111c652a268f591ef09e640f2541d07b20fa418483f866120d129e68729165088e4612539d00920f20cac89449a989d226a2538d15920f20cdc8044a6d85ca5b44163495789b6255c8f448278852209a532ca150b11298e1dc82c694a7050c1124995a9920f724aac021035a573247ac8f507560e9467248f597760e745d7489b9e2640bc851832b2341020604980808fa3140c1b647818ba219a44ef83048e1f27b428d46358f8618d435a868b002e140a33bc0b3058d19ce37d8dc682ef4d044aa935d0d510206b5180808223285418240d38e1e0c12040c08101a60a7435b40d381021adc308817681030444040836501a64ba45ba92e3076a2f8c1cd836917e6065c04080d30b622fbc9ac8be882231adc32786b70c6e024cb3096430b6217143e1936101a602044e6836d17ca2fbc08880a50fb628541ac8e030dae5a822e2c64d0d6d04560a587d081a71adc049828901a6184433b8265030208f4a36811482ef08f47ce93e282271f0c3bc40d38d6e034c0b583d326c208f404985c501fe59242d889b128da16540678177085e10a429d816b0d3e4af405287a50f3e59741ac81130992198c235855e82ef0a249b08a53012608f404097030ce605dc50543eba0ee1e0486940d3812626cc9b086b714a608f42e280810d3e03fcb2485b128da59843ed859514c61f3c97188f5132a4af406983eb03265c0c6ef851b14150fae214842f0226198c23580292a0249a2089c89b02260a2c1f5908894c7294c144836c94c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x315c1d28b8a9e0717c494c49d793ae42242f090869e030d3c92c4807ada2201c5364575837615d2191c2250d520c8a77fce231d0a0cac6f64efd8436052452c4d65843e359277cca232e8d3bde23c846f015a198a30bc61708413bd64f785b89de74b247b14a4f949e2fba778d0d129e64372050d04b01412b5683f818915a93bbe83f82ef245a2b52776d141064a44c2774c32520093a26083819a958f3d8c5638f949ba337447bc4cff962a0cd266ec71f1d112cfe59f8cff093e33724d4c001005626a406e4d399a7241fa773c15109653b960838f489dc33c8457b4edfad2a0452555caab18cd3b7605380fc9db30e0408a43a3875e0e8c5bc4ed398c650cc63d4ac383022b0c74e4ecf810e2a12766c6911ed5393631b8e4c9d970f3c1b64109845e4ee40844ec989fe10e2270d1d3238613848174aa18a5214945e949a9946605224c3c52113511d763ae898685571484155432381660c8a50dcaa114353ade07c94669bb701946ed4a3f879e28fa71bc3b51c6d259e10a896691172a844454c398cca3ada424c25710912ae600080811571278e000808113c523ee2e588fa94bf1eec52f49f1830a27c21ccc39904fd112e3ca844a8983170c260400587a200125aac22927d126263d289888f0319943c046ad80921ab2526c529149924b661c8569187905465aa8151125931ce34d8bc5841e106620c8e68962b31cc576cb15163a12746384a47948e2f1424f8a4715da2f120a8c49f02a13b1e1d28be297570ebc55383a317553b1676283af0756319a762cb9507522eea370c6e122813b065c58b95172e0c2c5724ebd853a0a6c2204e979d2e439a0a1c31f063a050c9854ebbac6e353a75bc2f92c8d0ca619490749d67285c9294eb1811e16b248bc795122d031e06384409d5f08c47af4e65a10639948454eab8d520c6a698cd31218613547f94ea9a062429419b91d69d4b105c34b848e9d473d8c563c3371ed9142e563850b231e13cc8c44e1b8926587c70d4ea1943e20ea74fd61103d13a6626a84ed23953a5e7fa833720c13a56120854103252c165838b05246a2bea749d183202a13848ca4e8fa0aa481c27091fc9d0f3a1c8c84ddb85ea09fa037cddb243a01ba745c70b25e93a26843832d22693a1e7c790850bf6458273fd17f22f213648ba4e7b9f2a39debae917e9ceb060474984471d451c36386836c98df401c63790769cdf39f42e58ed49cdb000401581711c9d39ae02e907a870b0d4c1c283049cd3296424a4e67a2aa539c84342ad855a403c8ba84df22990ad615a8e4e841f00ac52c820e9c8b28ec72b8e44967f2cfc5a44e6589a63eda646cc8d202501d601980749cc708f42db81928337066c03e4e61a0720cdc8f04e5fa116439c1458f94816302c4a4f4e5dad823db202dc05b06392bfea998afe967f2cfc5a34e5b9d1a5b047114e599d1a539c7114d399a720cc419290209ca72df47bb4e4f934a0bf2726c4170875376e0688ddb1525392e3db87268dc31b8478d4e498a8211024bcd2a10af225e40ad4e45a5a20c0a720c541087938fe7b1832b1efd33a66748f789c7b3e0ca738f6c9c775d2c26d974e9c7300d401f8f609c6b06247bc4e3397f6304461594bd160138be8a894e72105321e1a7953a8b0b186c0368584864f0c9c64390748b0b2acc2c296509c532f2437a485b90b60a8a713c39d193538861ce8b789c3b33841d28bb68e1b1c340314e1b8922123c07c8f6a938b5b04457427984f20a8a0f3c215041a079a311c6231389386694882869c2f133c8a74e0f85fe253c17e87a50f3e269409d96d69c1741fc8bd82911f1137c64d29252975f4bd43d48df0938b253c17e821b175e26921c7c35106a60e3c4e282249c0f381c7054e0d88123732705c3331f520a2c8804e0786660a441468f7a9c03429c851871f21512cfe24c849f167d337624e8cfc94b303d452c48cf8556233a576c49915d9335e66b8cdd0e02355a5fcc6850d062fe26fec68527ed2b2e90484d109d243fc14590c28eff0cc419990428dbb42ac87a828b1f350e3e112838f1a9d05ce0b9835883eb1d5c36e41d383ea074c56584ef0efd2b2e0e98acb23dd374e11a8dd29bef14f4938836c9be305b428d8ddd8f2a37720facf0d03ea47c426892029bd718a43554de38eb217ba6efcc29095e30426eec79d0f4a034a6edc1ed034628626ebd22d063e059c0c94dd383de4c24ada4559828a156213ad25d04e9374694f857c9b97372c6e883291dd937468d58325218d372e8e991a1065a428a5e2ca4715e612745e249178f3a1e943d480d29127224c18f477f89b2478a19ac3350efd19d648b86749b8f2f340608b5c9b8b078c99f4dc3806a015caa14dc1941e1dd26dac06b044a02bc0154db39f8244f40838f808c6302bc3184db1802657a2065c0d7019628326d6c59528fd369e09d85989b2b365435c4da58c724a326cfcbef095e2f926cdcb9515ca126c5c643438686100a6cbcfad020e403a6cad26d0cc527d6a8489f51b712dc6a4b9596922f245c1ff48698eb20f122b8c3ff0ae221a25b4c9330e450d0e48b83428b27164c2624b65a4462da45b2852516e1261e4c382df0729358e8258d628f5717b43d5921a9a5f126c6ca85290a4634ba5b4c5290a462da26cacb3d0936149c68f4d71803635c26c9c44914b511360b680d30b5e) (ReplayFast.packedGroup 6 0x1a4455489fa92e1a6c4ad48638b0e1dea422c66905851e064c283588eeb1f0403e8de3113919ee96294ba8ccf11b43bd45df99e6426a2ebc5bf0b8625b22dbd6f314b9143e1a7889289ff0d441c5822489f728e46354379954e2eac78242458a1e249a11ec549048d066e2f485e12331047e2f0824681df00a4333877281d71cec60f4095839e0de202dc09300b501f63cb879f0ee9016e9f6809311c6024c9ba809301de035404a842500b608f4040811b023e51b484889b108d2012c23680eb27ca21240ad8245004e04f4792807d1ac230cc4e188cb2bd6175cb818a0b04b22a0a03ec05b047a047c9f280ef01aa046c025815b027a3c94236824508d20204144836b053a01f4a3485d11e2257acb7a8a0b151d01f602d80ff09f627dc59a8f4f0392167403e819b0fca4c3c23e88b909ca44acadb915c89f744bc8bb917521b6456c73f84ba812b016c06a80ef087208f404080ff0236047cb30946d212226c42ca93e509fe012490784fb1092009c09e8e631d1649c4708879528d2265c33d8095018e232c2ef95eb05de16dc4f28a452e0a252c3f3891f00ae2b2c43e88b91de116de7cb971910e22b2cb814095847a016c08d811f27ca012407789b10872424427f9661241e04f47088e8b28d21654424828901fe0252077c09301dd02ce0598adf058905de236850a81df016c21f80ef02ee0d7491992c125b20da422096a3023611a4025823d023e5984a3690911eee4f944bb920f080a009c09e85b71e7216e22dbc05b047a02042eb85b7113e2eba2ebc9c7178505de02d84410236012cb5180ef087e08f40408177023e4afcb30946d212226c407593e52c3e11b44248f77048a1e042eb83a32dea3e5c89e417780b6110408d804b01de10fcb51823d01020f143ac811f257e51b484889b102ee03ac9f28f11109223e461c897e82ef0f143ac804b047a047c95f961f08da5da40bb40ef80b610fc9f180ef10b51e06b238e2d0b711d3e09e94fc8d131d64262c7c50ee90f6e3b283e6873318ecb7b81208603015c6b642bf925a2e0a02dc0d500b509b632e8f0681db0d3caa38e7c80b7024c02d40cfa00e44fc26f913a81172f945f48bef17d62f8c5f682331a65016e2a2823d023e03c40c4805b0102022c067842f0a8214ec04d9469057e5c6425940cfa8da08f495f805b11c6033c1ae8975011614840408f7717e62fa45ba8bf117c21ed437686fd0e4e24ec47982490a822fba067c23d00b6022c08f80f101da4afc0c48521010209b421793d90a8214ec06792bd2e320afe04d946916c509b611e805b01164afc07f826d1c86290c7868f770fce3972136c11b047a016c045811f01e203b4075946d257e238c290808108da15040678f7714b6541c1b6834f006225fc3bd40cf9f2e367a045c23d023e03c4a3692bf11c6062402d808101fe022c1ae8975057e10bc04d854128d23da413680ce857f51b411e92bf00b6238c045835d12ea047c07880ed01023ddc15f854106ba0624b478031019f33a406742bf847a4afc471808b06ba046c08f80f10312020423682bf1e2250a215fc1150f8e1a246ce85ee819f0c0456a408b8312016c290808b085e150429d823d257e047c040809b01da4f6407880ff28d23da4067826d90e23a5c12c95771ed9033e5b18d86811751b411e92bf11c6047c02d811b0116150402d836d047a047c07880ed02fe062429080810a7610ecb47935f28ae00c47bb84c91ef2361a045c36d019e03b4075846d01160f140bb87590731022e06896f501160afc18994fa82ef0db40788081078a3c4499f806304ae25f204acf69115e1f9c0e4405b810214841b2823d023e03c408d805b085e062414e92bf1d8e150413680950c9614eca36817f0512033c1ed823d257e047c07f81772c8e17447b488ad098a28220bbd46d01fe1d3c2648d371ece3fe40bb96c100ae11ac7308f031a511d3e4bf857c84db016c290811b085e06241af8365053a08f408f92bf1d8e192c29d854128da05fc14480cf04da0f6ea34884529021b543a7426d847a047c07880df28da4afc05c826d01020f6cb238a670ba21e04237876f0aca15ec15f84c5060e3de44318eee87b73da4b8296fd1e290256b8c8ed318c60eac5c7405b8a8208f495f82a3047a02541b2835f031225c429d82650302046c290823d010211a408f946d12ce163c23685cb0062332c3bd839b12fe0c1c264805b09665c641ed8e92999708f408f80df28da02041ba96f505961ebc4bf830700b60f6c6654f15ae0a228c4f24ec78852216a6dbc5e10d4a23146db419d833a46bc866832b20bd24463b689109b0f0c046ef4d5984a601b401543a387463b1c5ba4bd988960c125e1cbef17d22dd45f98beb1f2e08b46c348698ee621a43bd40318b7e00c25d4c7572c7d26662b68998871702cc1c589511a9d218eb8c88631e2a380c1d78bb687b72f641ed856d0ace12645e143dba6625abc1ed8a5dad4e2eea1edc6ed07b621cc42c8937067a29740a98ba897b32f646ac4ccbae66218c3df83db10e6217c78c849919953c666a0949119a535665ed8d19053e356278ad61510c64cbcb8548639a0e2f346a18d3f19a208ac4314a099ece282469b4f118eda2f24a264f0da0f23e0c4a490d49e171e6ca384f078bd2536a45dc8bb213535b66b680352aa915662ac84769e0b)) (q (ReplayFast.packedGroup 6 0x54442bf81a109952e562739084972700045e2821084771cf411d43f58ee23cea11dc545047608d41fa8363015e35a4755811484770fd4219842d00b6000404780871466151411d823502fa08943d6849521e2054474e43f5846a15141b1836b015e06d410a822127ca2b94219842d0e7a3da45c9847b21e2045474b8a712a1a0fec1fa4b938a8a4f9402d84330e7a08ec8788ee6815f08d405789a89723123450f85f9086d26a60d283bb2b550ede5ae93ab168102be2a281a507a208d402d800102ae05640c2817b289e36d421f817b0b9e513c0ac8157134a0f4405783b71352078417449a987a205ec2e7815902ae2694a2780af046a52a2057c0af1872211409044dd891e30e424840d781ae26a21c7c4dd071d1fce01c82db0fe636825c7c039051a2d9a471c79d0f2a11244714b8d8f72585a250c5e10c42128228bcddd0a2d2e2e1e98eca9713041c10141318bce0a440989288970f179c5c2c29100b225d25bac05b02ae36c259ac1df030605ec6d64b3386da39cc4eed2a91ba9255e4ee875b12ad2b960349786959717ac3528e14957b518c37a81f10daa1c3a553ca172d512a9603e8e0494bb123c41d842708464f92521c0d10f8218f43248dc0935f1e544d749d38852183c72b92d0937b1dac3b285911aed268e3dc87248eff534c99e45df8efe177a4d0c057051625d24cfc6f1146d267604080010c825d1a4bbce9f03dd1fe66dc89d303d11fc612282248e8b53c499187530ee51cae01c951312ed1ba601c80331eb91b761c48c3906091ace39f94808d03540ca228e508cff07f408181c68ceb4c540e94645846a2a4c04a8d5c871f0e3c44945ff8b8616fc2ff45a78d4a19d22cfc77b07125da22c4d075154a434229bc19927390fd680583f522b912c66a783210042256a251c2650302094c59940c5818a2e3a22fc265292d0c66120853702e90316062946b1729031602d8ae50b36031418c849f172d031622f85290a462e645c8853d0e0e03144cf87c1145a1624182929f170e0f3c1e88b8b17122a9c1e283091d7d117e22f84af0c89117e5c3845f172e1f0c02d8ae5018a12bc5c583691732378447789370dd2187c359445f80b61a7c2cd845f1d811286350859e88bf0d9422f8b9900b62b94118963b11e2241c4d0899d16ea37ac314922b2eca19fc34085e90dce4a0222fc05b0d3e166c1b48ec0863302045ca80c5133e0c646cd840708be34d41078db1148505863b38bd8818b1e944cf84a1172e1a2c34680c51732151400b84b0818b058402d84a1172e16c46cd8b95171a031457244a18f2e12849b48b9489431a7c2518161171a016c572849d018b039c11884a1018a0432251cb99172e169c2518b8e82c31e94a3d81608b4f2e5c5cc879f0f2e1e944cf805b0a8a2b943a2836917162e3cb2d8b951d82127c49f85230aca159c5c8877917261c0c379968b26520f1450b8abd0f05128eb9f805b15ca19445ba861f0cfa1e945ca8231093e55fc915852309c62e441b1968b246610b421286dc82c32e4423d868f0d362e5cb2d8b950e56169c0b084a28b4f128c5cc8b970f762e14118836b16ea4ac42d38523171d05865c6869b170a03943d2965b172a0584121947b247a2e4447885271bc105865c6869b170a03943478b970f6a19f43d2823128f62e442938de119b223bc47588f12562188446692cb247a2dd4365810f00ae00bc03d835f0fca2e1c3ea8411280903163fc823109424b4c07387b70cfa3784a5688eb1142121420480591bc223bc466809f005e1e944d0899d2d162e445c786fb018a05843f847f98a522e3a250c0e70cfa1e943fc923d114223c42428de10812149cb458b9088bf2e5422f84a106322e5c395c49f0947016c57244a188ce128c211842f09422b9424f8e05172d128e5c7805b15ca127c5cb8f0f173214a48c4445f972a268c41d848f15ca03d424f8b97082a0c645c884070846109c5c780dd0a463c5a18ccb950102366c347899f06322e3c25185650ace2e4c77c845e894715145cc853b17221bec5ca87b70a421a3c0408ae50462168c47789371c0a148430f872a86331a3c0408ae50462128c4de861f0c9a2e6452e842d20ba123c221845508ae0c645c949bd8d1e10dc20a89bd1e1e2e624decb910812020457282310a4e168c47788f7119a21e4a0292a7170e19161ae8b8a86331a3c0408ae50462267c30f864d0c6e190c5cc85dd14ba023c2168e690db212543228b912c8e149c18c85a3171226f44754a5d8f6e10e420a8b910a4e5692251c68f0102267c2b2859d14863a9cbd2947f296e4f9472684410946190c22b85dd0f8616444154a438aca1a3c4cf8a4308e3115423894871d4a10142964a439726159c5c74a39858625fa514ca290f763f9a514cc3b0f6a30f2504cec90881176e1668c810bb60c6a4a8c31b063a00844a849c78cba0ac24dec8d927cd26c6b7289bc925726f449594c69323264440149978f2e28a24c2c997030a26124cbc1852dd23e341449703132e463c8418ea7066627dc8a0812f069e04ecb4a800f00d207640ad49978c22420c8a885f3256e1a7c48f918d110222542da4985adfe5ba24bec30506a617ba4bbc039243525d6019929692e3095450682c5058626942e7496d8b0e07ba4adc05f01f924ee89a8f7f052241d2496c2151df9238e1ab8280915b) (q (ReplayFast.packedGroup 6 0xbac0c8818517160c5c55b90f1080221f40d88e97249209dc1468e6a862f061402d80010d6e04545b3831706a6187420285dc97170a247bb82c9030a0d0435b811516cf045c0c881850966016c0a385ef07c60db438b973f03623a5c0a88b8f0aa52d865b08d4d093e352a09ac1351d4128ce08b805b1cd927be5199510918f053c1b648419ba6379a26ed4e314ce13723d6c7ad286a36823d4c71f203513be277901a84c3045c130479b878e0f346514785859a45f47e4907f221a00e601c85ed0d011d2e026804908f11a261dc868887a7180c3a543cf903a231a110c5ed0bce465a10bc88707f90606019828b16cd045e42081170f523ae208bce230442085c4f7879b1b7600e408b8ead2bb220a43ea8785030209941e983cf0bf20624396836d1d4e535c73a47a99c4639e4aa0479b8302045c75682171b761c5c5c74117842e36ec3c28181022e1cf475c85f1086635ec74e805708f9045e5c58117054235ea08bc2171b761e142178ea7042e045c3cd87a9084a5a2c9b4952916c930ce37e8e4a8f0b1e14420cded1082503c75c83371c452106742832b1c451e16110821713de396a186c841061a1e1208bc093022d11263b2876b08913026b81842f1eed2f6652c8490978b3f4c083917c80f3015c38f807926221aba5e1d4630e192ec6adf81548d5f0a3c3574bab8a4e168a508c28f1c1123a65089334837306e447484f309b6480248ac711122a261c2789206973346e438f91ba972f100c939919a96f3048c0154ab596f22ad45d84b95820e00bc3f687f700ee001c9434b75a24a394227fc4ff11252cd6b0f93d908752b0e7ef901905920b6454482cf200e582c7ff4aa7a67e3632531c65b1b6d2986507877888971e9422544c18ba21302356c2170d59150e1f7854294bf085c59a48ad84aa2a9a29bc56b0a6d10663d488ac803b007420c4845812611023ffc84527e511861da87fe81eb03d423041118102000413281810f8604422dfc2850b96094c2df8eb304fd08ce119805b1d5d01be11a806e93e308c452f45718bc215c24d9d2a71a75262e0c189f091ff03fc69747cf8bf223fa2d7c98b0b5d112e3d4844a898317642604419801e1062193c39b064d1ae6316947b08ae245c32194cc868f016c57b427584ea56b21a1d2df0d1e292a130c631058505a69888a3c829f1adc81483b506ba05a4a518081079e389459a817b0312061497483690f9e08fc35c92950fb649b4b5c82cd04c254044878f4903920bbc7b488af029e001c1a34261810259cc9508979009a28220b4d0291c4a0ed497483690f9e0d741e78081000226cc2fa95050b621ae494a87db2cfe285436a967302d2064404785bd14160b3443380dc82d30d941b489b30bea1f3c814823f06ba1f6c04080010d72285436a9673076a389494a967f14c249b42d895050ee24ba45318261032616f40b48a0b14125a5c1664261810200b434f842f085229cc56187b12e0a01641a1826104b2228a1a1d069211242c432e8342958703145348aad1fda054c77996c094d34af46c04a6386ca0da44d985f5079e1f3c814823f06ba1f6c04080010d72285436a9673076a389494a967f14c216c4a828771003237d4531817f085e165423c4a63887216f450582f3059a09642348a82936708fc1ae87cf20520ed404086b9252a49b4b1a81149303537c504490f809a4912484c18902290d863258360805b00b406e8f5891b70ba453182e4916306f42ce86a517b520eeb948d80837323a4747400b806e22c40dc800b02a91f8616d94e68fb300cc90d89491052127468647ad8bce1a9493087e08f47179c4d0447d820e4a62208c1ef0189088e44487d500b211f41118410848b1b54122454384a2552a1b8d14322660dc488944d789ae385c8a843d5a1a63e0402b83d489af135c271918087ab3e048a3913b0bd6228a0f0c1e10ef50f4628d8df70f2a4dba158c53d157908764c0851a842f02e410e8daf042e388caa08eb8844306144d9421d842e1e8c3cd92c68007242448788430fd60ac4001807a842f060410b8221030a388c7568d7b043a1c5c2a193110231088639e8217043b0f4c910818104ca1ea41e78062842f08741e99221042e2dd4a7e8f0a842f542410b83cf03be25fa10ec8db08da11a406d87d929e21eb4110883b043a0f443d483d503124a8428d836b0062518c21095371585236e14482c903023a347118e590be6062475384e309a2025c4d08d8f0e9e366241ad0851f9e0b6c8c9474b851e20d476143118e960c449fd423b81421322064c23b078603222d6c2f905c9075611a805b0002023c043817d03aa29a22bfc32b1f7d0a9e15384f109d64622153d01309c64052064c23b046a151406480db046a016c00088db1fb63ac4979423b86d202bc1b195050afe4894637836b00b608ec057854506c654142bf8eff169e23e438180010de6285cb3f87391426289ca0e89fb172a16b4358832b17f630241538be8972b016c0a8907e8aff0dac02d80af046a15141b19505047600044fd85bd0afe2d3c3b887030de62e5c5ca8fde972f16b419584e7226516b639c8ded200a406447c8a17142659fc3588fff059e2f841848be28aff54142bf8c6f06620c94381831d200902a611a805b000207ac0f792f30152068402185ac8aff3f7c8418ac909d6139c36a9079210a) (ReplayFast.packedGroup 6 0x3f7c80590171ec608845c241a997ca4eac5f740f3a31e420c4fb8337245a404a045c08b0a8a3632045c1170f820d8c02d80010de61bc41b5873f06d2022c3cf8a27142e284c00480f3054a2b7c16096932cba11340578011004206b40ad96b3072a0e6c3b8853f04220b148e288351512139c71940f386d2016c1b583630f82022c3cf86f30de2000450b8a130012289c39f80f3015e25540a1839b0ee214fc10882d72efe084c0d4851b058a0b3452f94b725e50b5e00096b3253e004c6d8870f059a0b165f4972317de148c5f5414382864d4a079c05b06d60d8c3e0808b0f3e1bcc3788001142e284c0048a270cfa0d8ca82836900b60dac059839b0ee20f1429f81b5042203cc1668a5f019103ce5f28af717e22f7c5f18be127ee1ef4a5e9401061200e483a40b3adea2f945f18be1073a5262045c11706d20dac39f836311f21d5c3ac8b4f1676541429f80b307665bd4045800917d22fbc5f68be30ace0dc2045c53f00b60d8c38b827f246653b4007801b073e0b145c9808a8167045c39f88f9167614fc5a787550eb21d5c1b4805b06d61bc437987c106c61c5c16b9233073e1df405992532dea03cc58a808b058a06140de8899296d0b167438c5b13c102ce08b873f06c6259c05989f5058a217432281bd062f004473842d7af12286a165ca011da50b0e08b82c50582272c079837e851b004414642bd85660b8a15ac117046a212a146c021056907de20496e0837f03d401541bd85ba06fc208419f822e2b7a091cf9509ca13cc7c681891ec5017e3b987570e890026004800b222a465c84382210aee00f47bb81912316017c55b84eb0802220444a853481531a7c02d847b28d62c5202fc00b1eee109c8b18009241a421c88a90e303225ca4330916f00be11a4172405f8d6e08848cb805b083e394458a891308f63432005c05f00120b9456c82cd00165ca435b86a518f9002e2bb80091eee06448c584ed09d6139c0058ab7157e109c2338a83051a0cc43b890d280bf15dc7bb81912316017c27584e7033e2ada02fc1171eee017c0548ab70aee00fc721972700b6219c02180090002021c0158ad90596048c0de40a9822e3ddc02d8867001206440c282e3296e11b4054405f9eee06448c5818b00be2b6423697290b5607da02fc1171eee016c43380430aee05f40008ab71c860af40da8b6b07e6017c5bc42bd80120b0c56c865d05790b0e867828d20d10af608b8f7700b6219ca5b8ad90592390c55b8577007e169cb9441f78d6e3a0455f419f88da2afa005d08b16a24662004c11700123ddc02d81710aee06440c581850362255c74b8115051a180c12686bd0702422c84085530bc60fbc362800b131e0c5ca9982c715b241f432a85d1104212c43ef92fa8017010c16f891b260e067a004c11705123ddc02d81710aee000433b97270012002c1988327210e0af416482e900862b6404381f700562adc09190c9007e06f67bb8191231615dc275833108020fcc44081bd112a2afca70846b20f90af608b86d702e205f40c582c30b7213fc02f942906da023c15e41f79eee021c0218ad92e4e15dc0c8918b0316061402d800108da27bc55f97290b561adc458400b822e002433b97271eee016c0b8857703222b7c163800b12b60c9c08b80010dae0e345c888f88017045c7bb800906c619dcb93857702fa062c19183268013045c0048adf1202045c004867711f20c0c7bb81911676037c7bb83692e4e15dc0c8918b030a016c0388abf0a7e22640de84e7179a2edc577859d0e11002633b97270aee0c9c00585c305123ddc33b8009285205f40c5836d06a607dc13bc76b022e1d9418241f7822e0be475d400b822e002433b828900b6000400586d7142e50a43b5876512de0db2005c6770512016c000942917850026a4b86772e4e15dc7bb8289031606440c2805b00022afc0de80090086002c2fc81f7003627bcb9485ab0d6e291a005c67700123ddc0c8918b0aee2afc2739727037a2adc7218d5f0086021c51940099eee06448c58577157e139cb9381bd05d6263c01b83e5156e390ca91887d110e492440887f702aa002c19883270012048c16b90610dae0c7c1a0827687cb3ddc0c281ef0322462c2bb8abf09ce5c9c0de818b084e17e43968f250b5612d20fbca3b03ee1e943cb86d707ca018a33bc6770dba0b7c35881170dba0b7c7bb81710cee518c46d46dd822e19dc7bb81710dba518c16146dd8cee518c08b8f7700b605c41628677077652dc3584677822e3ddc0b8817d03161ce43988adf0cee09844dd86dd060519de08b8f7715be202442e83870cee0c0c480c79f1201202608b8f7702e21ce4398880915be236c08b82f90ece23e2404c11700b6010c16f96090dba2172358c3171222263c2bb80371eee06448c5818512ee27ec3588ad920ea17840948771157e06ec1f9815520f2202421385f911721cb464149778aee3ddc0c8918b09ce1dc455f4911822e3ddc0c586d707020c746a7835305f2244218bcf77030a3b6408b8f7702e205f40c58185062e26ec16283890ba2045408b897d0f2a0f8cabd892112ed0c5e08b8f77011e021c51985770316061418b85ad19c515de7bb818514ae405a18bc1171eee016c445949702e206440c28317084e1adc87884b30aee054218bc98f006e0a247bb89d711160b240438a33292e)))) (q (q (ReplayFast.packedGroup 6 0x32070c5c5001901ce3268634801b01cc651814f001901ce00680730b6232ca039c05b165208bc0068cb705a201cc24d8cab0d1e1ae465786fb0a4e2e3430f8e0480e7003402d8073254e21dc454880117f632dc3dc869f16520b4449f84af0aca14842938caf26521ae465580e712e64ed403880b901c20b2423a844309061204343840929ee412c4468281112a16d47d140e180b62ca4953887710020b440068cb7095e149c65786b919564ed405c8803188d01ce0398097001a193c65b84af0a42149c65792a710ee22a4006805b16520b4435c843f1956102407384850cfa3812039c00d0c9e016c594849b19561a3c702400d80b632d4594946b1966127c65a80731946016ca358cb3196e2ca41858527195e14844d58875120e003443086ab1bd632ac30f8bfb082a025c21f400d996a01cc651805b01ea311ca358cb3196e2ca41858527195e14842c589ab10ee2004479887310be2164437822f0f361ed4338866f01f218a4310871b0e3e1a845fd88fd01c20ea400640e180b62ca41048235173e29ac6f280e719624f2c655400d812e2884512805b1652537c1af814b192a0cfc19e815f04be0b6c366810d1046038c070800c81eb06fc65580f501b6016c5948cb5023a32cc24f8073194632dc168830b127e149c2b28caf08f211d4a3d840508ae245a0dfc05b165232d408e8cb3093e03d411a8073194632dc3a68bfb012e26ac185893f2b0621cc29085650e3e216406d835f29522a4c64a8c9b0296389c748411da83a03d665a8cb701ea2fec31480f980b62ca465a8073194626ac43b88f301f21594972946b196503e602d8b29196a01cc6519583195626ac43a890710e624dc1178cb70f6a4c9c659849f023a579c3c58caf0e4a51ec372933e81eb32d40398ca300b62ca44d58875120e21bc432887711e62e7c164879b196e1ed45108a2506be325437e83ab28d632cc2c5849f25ca37942b28cb101ea326c0cb830906f61e1c53784a12dcd03d61dc875924221de2039d3c9196a32dc5108a2500b62ca46598231093e0d945fd862906ba579c64a8caf00e632aca3d87a501e901ce37e83cb0c52127c118858b0f6a1a0c1c88a9d12f62f5492d802f124624a4039885f126e22a40af872515461bac373809f0a96197c13587dd06921d4207ac35d26520a040b680f501f2021c6bf40f58a761054792870b02da32cc11f8cb505a203d40c98071011e0f040df84ca8783016c5948395097e037c6588a490ad215945cf83c1113103d61688185264604f407a802b009a10e2005c61f001515de04993ec8a2f1bec69f41f1805612fc3f1411787560ea406240a380d215da037c4330bee51ac39e842500de045c05182dd059a1dc426e872d0f1211d2051c11b0e7a1b9430f80a31e422c5c5908729126e2c74477824881471cf442e87950f4a184a037c06f022e028c16e8803238a1dc42ce8834814701bc2fb80a30c7e10cc08d8001141e1cf4a40842528d603142c394bf02360004396946303e2145c7a8885d1e422c5c5908b19163648d458841178866028c14e873d0bee109417282e90e5a1bd43b8876d082211d4613888f0b5a49a42c792f280df10cc051811b00020a7439e85f7084a51ac03787710e5a518c0f884750a2e045c33094c3179a2bcc5ee8bd30a4a3c82330c11b163a2174790411785920b3426e878880df0ba416e80c50b0e487c03740a38e7a17dca408425086651ac08b877108ce1d943b580a30cc1240659e8d4a8f432bbc5df849b17990c365558b1281471a7c37a946311f21b4434882e905ba56f442e967f1e42028a08bc73d0bee5204212843328d611d4480876d183e1cb437a88f9022e1b443488789184e299c42e91111e42457c7e68f8d231a44c43d0865d00b200bc18649018e7a265c47ccc1f0f86184a42ed68b141520461c087ce8c3b512430e8a6089b33a4c408901109b2406a0dcc85d0372413c80d48b1a032422444fc3372335223e5b88c2690cf03141158229162521760dc8e8f20361364826484b8c620e22410c34f0dbd204674984db09e6461a1a1cc1b185630446b38b008247048c7c74117822e0d0a404c11710b9091608b824483ab045c0ea47f7822e219a318c1170c61058608b81608fe3045c4de4517822e145a3efc11715c91dd608b87748f9f045c4be438f822e0e3a3bec11719e91cbe08b889e8e1f045c7144095822e02521c5c11707151c2608b8d908b77045c2dd46dd822e26321edc11707b50e6608b83988d63045c7554385822e0e12354c11714b519de08b89788cc3045c4df4645822e369a2c9c1170b25184e08b8a4a8bdf045c3e745e3822e364a2eac1171ac1113608b844c8b8f045c39745b9822e353a2d5c1171ae1169e08b86a88b33045c4934595822e2daa2c8c1171791163e08b898a81a7045c0694579822e24822bbc11712b915ce08b88f88aa7045c4474069822e01a2035c11700d5146e08b861282e3045c0b844ff822e17ba277c1170ba912e608b85c68963045c2dc4451822e1662209c1170b29104608b859087e7045c2c743e7822e15e21f2c1170ae50e5608b84b8871b045c2284121822e04821bfc11708250dc608b83e6868b045c1bf4323822e0d12182c1170609089608b82248123024458a42d7822e1fc2162c42308dd095608b82551ad50b0627884ee835b) (q (ReplayFast.packedGroup 6 0x25403381d103be08d42bb8085034a0b5c0c882fb0545069604b81f9040a059c98a408586be1854151808502fa13ba0b0c36b00be540406b864f0aee000404a806703be0744a618587046a4ba4a0e81a502c212e42179626834b077c1cd8235034a14840bf842f1376163c0a883750595069611a800102c3032c6f440d780ce017c3b3876d03b608d404a806703a2017ca61876d08221d9c18281a5044a104c1dd835f2a0a077c2bb8161012e4f94151850d00d2035a0b0c05f0eda0d7c1b58160834b0dac1af817d02da277c38a86190545038e07189d920f1038e020803d2011019e02f8587012a51240d28997081a038c2fa815902ae530c11a857700024ba4a0e836b031205ec2a58a412902518c209827514b248dca5f8a192dea2c54033885d227a316c8c440e3839a05640ab805f298608d4045803106be152c07189a507e506962c3805f046a07ac0d281a12b2603ca04ac587046a530c02f809503de0dac1dd946303c21fe416641e18aee161c04a94c303de0eec11a805f06d6518c3fc8ed103d2068472381e103223d64290835f2d2a0e6c14492e9283a06d49f882cb0b1e17e421784230dea06b43c286bf13f60c9c26d919322263f3c7c7824f22c10c9e8ae9081296a461204ac587046a017c2bb800102ae05641af836b030a518c0188327132e02540e789a514b21a741f9864f05450c9ea61815702b205ec02f836b28c609d41668189030a0d7c2c38391046a50746f883270f2a1db40f681a729e24bd450583519dda420a193c0310c2617bc70c82a284eb08d4318897083b70dc430940f398de0c9c7748fde81c70a8c0be81851132038c151405f90c6076c079805f06be161c34141e19e7608d40c981e9042a038a0edc863077609d40f081e51b3a0f0c0ed80f30aee50741a892a909b212cc0a88a0114e211ec07d94fb190e129c237845709122b0c3d8803f159e2e5a1a8d2a909b212cc2348a5d02a109d6079811483c3218c2bb8001019616520edc7c300be15dc00081db1b4a18e4acf41db8f862a94b0986b483b3015ca9840f380be15dc0008275031203cc0ed8d8c81e7062443181cf03b20eec2c3974904ea078402f8577000250740da835f02ae05640bd8095030a269452c84b1059a0d44151885b07e6527c2e58a0b01e50d4616680011b4a2c543c242759b8a26ba0edca430c9218f439981e30db9047622985e280bf530c08e81e110c60eec0ec805f059a02540ab815902f6269477a405f823a218c0f1933f03b20e6ca61857700024ba4a0e805f17d231ec63194c710de4b2c43285e5012a055c0ac817b134a29640068c6d272209941ac973480bf047443181e31b3a0eeca618577283a017c58e81db0f825da432287571e9e159c58d41db96420624091c6ed0a52463a02fc11d030a218c0f194c30246073c0ec83bb03c24ba4a0e805f06da1cdc0ab81590312269454c8a0b231e3c5c37684fa80bf36743e0805f0c8a3d240838e7e823b161c0ed8235298604743108957077607a40d182cd0712167c3fc928d1195076e11a811d12ae15dc00092e903ca07440ed873713860db20edc621298604744ab83bb03b653ec2bb823503a2175425381e5267e3674974941d0436029c0f98f692e56279413a847b09de256c00d81932e0a52543a192bd00c605443e1845084eb09d421a84292e0a1ec4567891e84eb086c0c9842d07f61ec20edc95703ca08d408e83bb29864ba46ce89d504ea36743a180a503b509d60f98d9d032611bc98382ff16fa1b220f9c4332a1d076e465836d1b7236745be82fe823b0454974857712ae18840f987970f861f041dd876f06e60e3c954849703b650741b68351190e0d042ca84130012129c08e847b04ea1ec42448a5d08dd047626c895b023a14846c344979b920bfa1c7c95706e6076c97494c3077607cc3ca87c10ede1f0ca0e94fb1b72174408a92a90b72136417a80fb001259cc1798d8686e7255c0f9862129861dbc166823503d208541c5811483e707cc3388957298608d40b5884b0cc107ce0f982cd0c4107ce338862112ae0eec2bb92e9283a076c0f28b7d01720e6c0048d9d0ee61ad43a38757092e0bfc08a8307071e037c0f98afd180e305c609837317ed07ce0f98c3718763034a688c0083e755d4437886503e6302c57d849f29d107ce0f992a517f91a0e11a8edf03d119c6b3389570776197a330c5870ee5197e27f81148c43197ca61941d0c4231ea32fc9570776197c95481148cbf161c26c4621a5d2530c63194c312ae0e6ca63886f10ca04542f2c3bb18b20e6c18392a9254a48dc63c458f9c763354ba541e183be0782160c9870e22245416090548b17016c58e454b82f6060c35644e18f921bcc0408001133d132e268913e897f0d3c50944a18bea10442ee43cb80660a2c90d43c18a76412a1c8d5950dae379c1dd884086f71794200434985b64a22135c5f50e76194a12fc5f50c161a7c2da422386e223e20dfc09f044505e68038e9909c1057e4558178823b4eb40fc410d801e006476740f9935659e46e640f5845e5d42071c05b0002023404282b481c3016c00681510e5e2b72006c05b01c232d40068b292e7e32cc24f80e30c76191c07a8ca3001a0b4439e8733127e159436e40f586d20032071c00d01c62fec07a800906c653b207ac545087e587c00440e386d6) (ReplayFast.packedGroup 6 0x35c37886f3142d0756199832883a31e1c17841cf8276545a0b7c4c72ac6164c00d816f1ed60d620e6c04d0b0e379a0d4cadd04fd069e2df80088347319c4d88c488343323ca198c68833f07fc36a964082af0a9c80484e722a1029e053854a82633fac27a90c6823f466c1679118823b00ccb7d4109a2fa41fc16482d91006297c89e40f585922642070c0ab296d032e0658b7b074a301a065c3ab1c41032650f895a81670eac631406980420c4c163406780b601a40338dbc812b115c6a340698dae17e403480d70e621bd2034c6d72c221dc4034814724d200842fc806704ae287c331877108e9019e36b803900ce0ee46d8831f0eda1d9c12b809501661bcc53240b3812a1b5cb2186f4812b00e403383b91b62563c1da838101721dc412b920f012a02cc2fa86f301924e4c9e296c30b1e003407080f501960a8a07ac00917d230b46158c111602279490684a70f6a0394ae5810881c300e403383b91b6202f2064c0b3012a00e403383b91b621b5c18f834f0191032e227846e81930ee46d886d7063e0ed41c087710eda0e142fa80091b62483c05c839b2d3e393c17e804305460d0c2c793e50a764c52059c6d70072019c1dc8db114f9025601c8067077236c4034c6d700d20c7a033c6d7063a019c034c5f906c61bd2033c76d0ece1f3c01c86d7064236c416482df0ee211bc3b68ee300423654033825700364aa4aca8663090e287c34b9393091617d42dc80690512163c0718e67012a41e48ab94b522950256565808dad824222034c2830012163c1208bb280cf1b5c190801b00421dc4771825700ce02cc3318a1f0d2e4e4c2fa82831075019e954959505120ab202fc08100022852027c2eb05a2285a01cc04f017200e411a806700be15dc974941d00d21b5c04a944f2b26541495485b90042006c0d0816706c6037c2c386f528d222642fc876d0ece163c06487a5011a047407e92ad00120bac0708b01182228a407a40c98072017c0348095289e161c36b82350b722264059c7670eda1f3a04ac04f007208d4a61805f01560254a3189a91b71025602f86d70f821bcc1b180af115a13fa034c03901e601a404a838d0f86013c11a806700be15dc00092e90ece074406b86910d1a178c00b8062812b01a40278039046a019c02f857700024ba4079876d0ece074406480cb016501a64ac879500be1e743d281db0d6a52fc0278039298601a46dc80c928c501a602781d103ca017c36887a500d200e411a8067298615dc974809508320db437a82ff1baa05ac39b85f90826163c9eb95590036506c07e40b3823a018a04ac7310e7a13840454069a986017c2bb800100d21cc439e811e80d3530c97494bf244a013c05c8039046a019c02f8577283a0db40b5806901be085404a84190f2a1e743d281db0d6a00245d98b01182228a49ff4095842a00c403186a905f6035c63740698b2a03ca027c039046a530c02f86e525d2507404a80690b9e08940d381a11c8e013c4b6839b01ae26ec16680b318b231e46318c7b254e21bc43294a718a20d8c63f8a972ce631da059c039298608d402f809500d2089402781a112da1dc40d38e470aee00042c781f30166047e39f8635011502ce02f8039012a08d403482250342173cac994c3009e25b406b92e900ce26ec1668771034e391c2c781f313f606d4176895f00c60754b398ab3035a1e1426d86a521023e2c098915c809f00e44b6823500be1b4401c806901661cc437a85f903aa013a059c05f0ee200e404a823500d2173ca61857700020ad405982cd0ff2067ca3140b380be1dc411a86d10072025403480670aee4ba4a6187950f3a1e940ed86b5044a06840d38e47283a1cc41b686f50e260d5c2fc81d511be282c004858f162a377a034c21503ce1dc40f440398b0e530c0bd815902ae08d402f92e9283a06d40348391297e02cc08f8997243a07b40d381a30072357493f85c90946518a01cc2dd040a316c8a390771f8200e4882411fa97e052c03394c300be1b942bb800125d250741cd876d0ece035c0e7811d0cfa26ec1128e4f06b20b3452c811f0352311462b82e1189906a60d48b1d149e3bec62441a9a54e21cc42c833d067e06a41848c4304ce2c420d4d2a710de4b2c3df8c4f161e310424d897305161b2a08fcbef17ca2f845f192a710ae3a42059c15900be01a41c894bf2986019c0bd8157046a15dc00092e9283a1e543ce87a52892076c35a839b039e089406f89a514b2178c2588009059a08441a38be917de2f945f88bdf17ce06a4495856717f205346fe94bd023e120a034c17b03be51240e681df02b2055c11a80672986017c2bb800125d2104c3568a19134a01a4059944f015e518c13a40b3a9f6564c1ac80b300121cf403142079df2044a0afc15f0bc508168429143064a44ca0fcc17b0b2d07be4d3932c83d7269c92d41e1934e207a0eec9a7040d06964d387ee82c3269c3c8413f934e23f206bc76d0ece0c1204ac3f503b90236a61869b2cba513c190813f0b0e265cb138594810b0b3458a406782c2035c3d280670776017c1af9505012a07440ef87670eda08d42bb8001034a023404280970546032c229408d86be1a6c30a82a3011a3bf440441a582c2035c1af809500ce074402f8587046a15dc00086d5034a1a6c50f86150bf20a8cb138808834b017c36a816101ae))) (q (ReplayFast.packedGroup 6 0x16c585822d06422fcc1dc875905de30fc4f589e70762300c37f92e50aca5afa190c03917060c84191c56d18590c861778c3f00722e0c02d8d55161508b601c8b83045a30b42b68c0f05de30fc02d8b0b0df24b92177c039170630b42b6814f1832166c177803907562e0a177c7c3187a020458593ab093649b461142e781022c2c61e849b184627a435c82f285970f3c27c42b19c360022133c0ab2d2d098e01c83c484bf17e4359425789ae460c8c484d122a5092e2a282258ca211020fcd08b233645647ea862b004507b61c688da82b35bfc717401382b2004a0f5c6650cd204820afc589065a397a009c049009a11e4026804905d2062402287690ede099c0c182e50772004c008800f0af606cc0af81eb08e63af444741eb85ca0ba41dc81ed03d5057e2bd82e90ede1da4172835f02be07ae447847283c70d5417a8224839b16fc17e41a9a54204ec73741818c6e2952048c2e7012103c6078848d00020dfa0bcd6b100022f62099c6d512d102d6a6580b5044904be58a8e1b00122b4208dc5cb0b860a0c4e74109832e529207fc32b1ec503a65be8e9681a3587cb9084948197123c5ec813b15a5024e2918b0280ff351c24886d50dae24b2029c1850866014cb938039200e485435b80971856054c5c04053807201fc1b184270862024c030829b030a57bc13f81a91b0a5cfc0c590070b965dec06581bd0fee5a5c17182b31bb61ac42cc80531a71032e224846d05d20b7467f409f893a354a03fc431083e0614803809702fa109c2188433013e17e4396807f2902226c55782f30196282c12c909d211a428426a88d109fa12ec3148d4120ca27f470240cb830a027c2fc94811a720344023818b010e27bc396900705d2109c219846908da1c844cb848f00a5027e04b8185084e10c40498433013e3804803857d15620cdc050823b17320bcc8ec91cb256605e431484fd069e231c6a0409f8afa2ac419a823b02f2352c5b089010b3a3c242338ea880a7024c52390c102a1009e190802705de41fc029802704ae0c9c8bb917b22fe1c7c08d804d01fe179c6f3805b030a04247c485fb030225d48ad90db00a207e44294027823617e401380e9225d009e08d85f9009a014c07f809f064e45dc01c841f121e4a840ad91750042009c158813306d204bc3b38759227a0dac06541338dea0bcc01886d1012e0a8c21f818306be12b4a8f412f864e45dc38b87c111a2456c28d801708421a4c2b9411b80a603fc04f907f064e4534a73945506ea200c89e8845099903fe0c28e0a81eb016c48d409f864e45dc04f914d1bde138c2689179068645d204fc09f030a3e2204fc05322f641fc19391770522027c8bf84e509a645e48ba846722d241fc029917b0bce1d3c4878fc9100606d4395409f813e0e148ba409f864e014c038843f009a17e48bd907f0522179c125917709520fbc267917908da0734233917d1f92046c401912f22d20d24000872b0d9e196c41481b5111220940ad8edb0bfa060c010832308f619dc15892d080a741fc193917706b245d402984d1099e134c8a6917922fe11b421281cd08ce10cc8be8fc922b644bc8b48f890dd217b402c81330d9e196c04f854304c6244c07a90da80db01b4097405380a606141ac83270872078c8a6907f1be6221c41985f31f12436c95e80570796554c07f810883c70c9c75e8519104e4b3c548848705960bba029c05322f20d648ba832722ee013423684251006456c27e8f2518ee0ba43b881e31bce0bba029c18503d641fc029914d06b245d47c48df304be44f4192912f2b6255e486d425f90fa22e42fa832722ee019c8978c251caa456c2a3860f04be56dc88691692656565c368848701ad097e44088950a6a45f20f5c18522fe41fc56d907f22fe0d648ba832722ee014c8a68f892ad6220c4828333227a220444a86c50c3e3a6c09d929322fa200cad496050b6a1c6438e86590cae07aa029c5f706b245d4193917700a645fc212915b06e6097c61295b1225d097e8be88bd112a03d639e829d0596307ca31869101ea097a1b9c32722ee03a45624053a0fe45f42f6835922ea1b9436284331f12014c418892f066656a489e82ef0e2e0dcc86d83cb00b604221b9c13b009a184414e834f039e35d44a393950501014e1ac9175064e10cc7c486c522ee2244460842522b6016461284fd088e44bc25b840f21b604ec09785470a9211ec73e801900a645a21acc37320fe29048bf838914820d621c4d17922fa0c9c8bb84e5229a37cc440889506660cb429a913d225e1af488643858072243a1b9c343027a0dcc83f914d064e37bc8be917f066644f40c2929308723f2440187e105de29a414492ce86e70d0c1acc327084a08ec17743438af653c219ec5f90e590ca62ff9342864f0c9c56a43218642403a193c3270312403a190c321064f41fc0a589ed0656019c8974321881645fa18fc1852ac90c4e3428c4485db291c58a83ad167d0b86119816317750b5e844832d226d03260008a1701910b460f4888c8597184412985c711f10b1e22a862c856b010471c42ad807e00f4b0041bd85d206f210cc20912fd017602e8219147904ae276812a84eb1df42dc426787ca146c21e424f9312594a102d4e315fd07fe3fa880f03762ec20f6c5ab050907a632d95f883cf0a443d640a38dbe5a5405141df8e62) (q (ReplayFast.packedGroup 6 0xb1c692815101ce042c2048513090a19f451f92a71a11042e2bd952b097a24d410987570a3a1e543d2877303b6513423b843d017201c408543058f82016c5af80e708a2121433e8963060a334c383848b82ca3502228c4090a020e7c6a0410382060692227cb5f1a4a0544969441980722f3a1e2c78327a60f1204fc525013d10460c49212881f3f7c1489016881b060c1f3440b8eb20de21fdc70728f50fd60138ac71b2e041c73b83371f650fceb9f815087e30ee498b43ef893a4b4a1f2cadd01a1059e0b3814881a309fc03280d0872f033423a4157854e055c8a9406b80d612342104351807214aa18ccf631efe0cac7b64141828200e45c04141828230c418c822d0df630ac292805b161208a437683512792305c1d58da886a30c641168c2b0dda0504618805b161208a461d8a290ada0f3a18ccc2b028230c4b9f8c3b0a4615b41b4835082830c640a043898f72516a0a0c05b161208a46158c3b0ada05041c4822d145220dc376963311de305c49b835d2be630121c4c05b161208a46158c3b0ada05041b48c2b0ada0d46b198c16828330ec0b68c2b00b62c244f18529045a05041b48a2d0f821c1c1cf8c210422305c182840901ce1efc33e8f5285cf08ac2b48dbe840f5c347c84143828622d40408001040e0ba423682e685971ca49a3883682870f940a182cb0efd050e1f283970fb6193c32686370712509c219842502860a041a785b110ba0d420a1c7db0102050c2d8885c82875c0c0a143e5872e1f6c32683890072509c32780812b1e4f641f2842508d211b41338a8f0f9a21721f2c2e70efd0f6e3fb94b6872f1dfc21782e687135bd416e82c9014a36e4af586910fb6141a052c68b01490b9e0408001040e1f0c01c82e6859700e43e18dbd05960b9e3b282e70bea1cf41bad48101e50b9e3278189030a29040ed92a10d1e0dd450442cb9b7a02040008206857754042c7409f80b62d9447f809f1a5508065508bdd0a462f5a0ebd141099644ea0e8c5ed23e5072e7b084f51ee9071e20383892d99070e3429724836b2d74577856916b506be09d803902b506860d0946b191d068602d81a10b362c540e18039018a06bc645857b08aa52245d4952b0daa00a20d7cc7d0ada016c0d0859b162a2c7c24d81c3190a148c1188199035e324c1b18c5502ca0fc40eb88c911d64d120d7c19903863214255856d0a46092437d9235108e23bc4758409119a4b2c46c94e30a0a153c29b8c4b040224940e841a1834200e406241a1a8d6016c58f822918fa070c6428c8f0ada148c2d088ef126e06841ae836919ae071c64941a1838632146478523036a06bc0d04135826a2aea0e1c1c30632323a0e1cc7d007203142b681cb038631a20e5c1cb06d2324a0e5c153039615b412485290dda23bc46184f9095259ca0e5c6f70e0e324c124852911de24dc0e3c6ed1c95070e0e181c7190a148c63e41c78386072c2cd870700b651ec58a893e83874cbc01c8116835f045c6344145875a0e5caf38d4d1a16174c6934011803200440d7845d274501ce1a38bef0aca01cc5f892e511ee21e40a289ab17c905162b28bef17d201cc5f892e511de24dc1b4822d0a520d743768be10dfa492a039cbe917de27342b2814f17ca05149d5932f0a4214a403982e6828b2f941d580c482870ba477041138072016c1708bbb01721b940a285650af6344c0cc81130a4214ec6838d0f0956054c0e1411380b6044cb39862d0fb62cfc01341138172044c0a2857b1a1e050c68d8d0f0af6344c68384ab26a246020e1c2cb0385050e01c8bbb1a2606642b2805b05c21bc43b88d0706c612ac0a98515198e070c67281650e02205c0a188cd04aa35f4284414588de044e01c8bbb08da044c0a28d131a0e15ac15d853b038d0aee02580391776044c0a28d131a0e15ac236846901720aec1ed83e51a1e12ac8fe93510b8a346a1f2d6731e3e1094a6643db99fa00e45dd856b0332016c1708b471a322cfc1ed91f7029612ac0e18d0f10263c7c4508e0c857700e45dd856b0c5a071e68784ab2305051623684692a55044e236803908d21b540898d13028a14ec5d441458096016c2348001126a082410a81af0b760432089cd070daa12a4236803900b611a41708bbb168e02e40008547033215acb6193d71c8e05b429d96cd0c5a36c40a28cfd05763394b2a88dd11c2229c40e81c707361d54a2481132c82383468c43db80722eec1ed8d130ad647ec8fb84d520910f6e02d8001140e1574104810c87a3016c6c141a78512069a078c0f108410f3e293911b268e2eaa086c05b000204321e5d23300110ef61de94c08777002410843b190b610fa16ac02f05a90eb66a48d232b06341a1cbcd031a3e560c6a04391884a4172020c03500823db21c7c11f211507560ea92168497025c1254109874a04221c5c03514210e2638584c0823b010408e4321842a0c8200ec01b00390dfe2c885dc86eb05b41e843738592176a1acc5d911f50b5616a868085a70b4c6bc435587ae26ca1a1c5f50fe10c9e114867e86470f6ca34424584360912190c20907150bbe4a28c72857f115470d422d845a51ac61e422d8b360bbc61f805b1a7a0c9c60c822d06422fcc01c83b906460e5c15f8b83066b0eac9d5432385de08b41908bf300b630fc58583b900722e0c4f589e718061bfc19192e4864f) (ReplayFast.packedGroup 6 0x1f614e9259069e238cb0f82530c220074507807d0f86044437180292d1605ba03ec29d003a4d0c3a18d64803b170414e85ff003a4f6400c88db053a4f64032854b0229007614e801d077e094c2e185c114fe0db403e82f705f60b942a58b7c80fb0a7400e83bf04a6170c2e08a7f06da0d5c2ff85f7059215e403e8435031211e416f80d480fb007414e83bf04a6170c2e08a7f06da0d5c2bc946b00b6190c2ff85f70c22530c30f81331ac6538c08589f716ca12d4114807c826710b423c82df01b2494c13e820d095a4f92085c67503a604f416040d59eca160c0ce8237116501f6044844502890076325801d0b820ba4171953705ea17fc2a5857c803b03542fb96d9043e094c2e085c306c2587c21c93d9077201f400e92590d12061c013834f02a2294471a410381020004320837081df4aa40314003807202240008b5d06d2341c0018cef179a0e846d1887310b2217c43b880110de219443a890701de0d8c66840ef8f7a08bc18494a71a861f042bd802906d603bc3728c291a46266c19d40ef8f820424b4887471a7e1de43b987070183289c06b4015a5d60032001cb5d06d2341c00080890a8a000c1f983fb1a7e005400694e309261a6c20b845706c6154c202864706d61534a4b4015845e02bc5e683ab277e21bc965887310be21dc3de83c70d0a039497582a506c633440b287012922077409f83070029000e5ae83690112000c00680c101ce348c1fd8d3f1a0e08bc0578bcd07564efc439885f06c6334422f834c8183341c1178089015e2f341d593bf10ee22a4400887310be1ef438b8a6b27fe043c63d80bf06c63344a3b83ad1a4620646e685e108124c4c1cf828f069a34fa001c0af179a0dbc68387bd16ba08bc38b868501ca29ac1d593f9277e26c443b886f0bc22004965800310f60f4c3654003845e26c42f080e50d0a1ef4a5e834b1df61974147827104de000c3174089818203bc02d8b5f00722f3c1148d0907560f6443b8801103623cc43783c728d6352422781031a8a0b9c2b4819901120c9c1b183fb034a122c6694103a8d6016c5af8039179e08a40778d0907560f6443b8801089e35241e382c727964f1c6a08195001a04cc085887a81df51ac02d8b5f00722f3c1148d0907560f6443b88a910de0f1c55c8d49020615942b48d450eae042c25781c1017206dc08081a501de0c14bb48d25144e11c2077c039179e016c5af8d490ad235140e080b91a1212bc290856504520eac1ec8877115220044798d4d032603bc6a041c180b62d7c01c8bcf045234241d583d910ee20049da94a11a4a4f1c006410b8aca042c04441039a1235243df805b16be00e45e7822907560f6443b881b127e054408396f11b16040c67893c51a89030601c80c1179d064e02d8b5f00722f3c1148d490a4e2eac2b2848282671efc02d8b5f046200340729753265e21dc29381dd1a9a05941b18cd28217016c2cd815100721f045e785691a8a1d5c20e8455026654aa044c10328d6352401c8bcf08b2353402d946b02a2040c6a48039179e03046848b5f0452042c43b88f326ca2eac044862d1a81042e01c8bcf01823424a3596691a91040e01c8bcf01823424a358d4900b62d7c11485650af635140cc810b02a2040c6a6819310ee4a9a0c9c8f310da4d945d585211a8210543168f25088612a42a7410380b651ac085815100722f3c5af80c11a1235243df85650af635140cc83c704520d8c1fd83ab19a63504a63816510de040ca2d410b80b62d7c01c8bcf04520304684946b1a921efc2b285a52cea23da077c10b03e211da060c4190182389422840c180b62d7c07780c11c4a31f2077c419047e1184678805b16be03bc69280e706d235340cb83c9074a4f246a48229157207845aa824302ba15a43fd923d1a8a2054478875703823784a46814b0a42149c0c9810d090a3502077c45b08c233c41d284192792352438b87b708ba35143ab82c708aa03bc2ad8d410ebe2334254852703ed117602d8b5f0ad2379447688151ab646fc1df8c7c8833389420c946b1a920da422e856508b316742b484591a8911760d083af28d635241b48d4d08ba016c5af80c11a924e946788151045234b46ad81fb032a35143b1841d08aa35042b186fb1756149c9c2445d902a23b440988d900b62d7c114859b02a20da46a685a3175614846a084150a62107431684a919d63512228c1a1075e4f246a4805b16be03042bd8d451b162054476845108b70da46a6441d80b60b1c0a841f180b62d7c1638d2501ce110c240840903e2023c21c41f182da14743ce845d157207c404384388217016c5af82c71a4a039c994816d1572101c202852d291a07c40e3841d08b6042a241cd4900b62ae44db81510906351422a8eb71d4a11bc23a804b080a240a241cdff0831116602d859b02a2353407782c708aa1d7c4668d412dc654aa044c45708b22ae429085271a8205b420a81c725aa02242d784370f3a17d43b944518f6e379420c40ef9a9a1edc47788a50b36016c5af8ab90eae15eca4684510886115422d8d2502a2039cb388f270906148429384090cfa3504a4f816d2652071c3ca80ef094210f40438485811e07c2228c57b2a561d5c6a687b711de016c5af84512ce234941639489026704cc01444518af654ac6a688a510e61ff402d8b5f0462166c29085271a82))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc1b18775011615e4b4a83b909720c6c18e85ad0042174446d4093842e081c04987c9010a1ad2103c73104ed07462f881d08127009c08a973f010a15141b5836300b6061421f923307760dac1b18545010a061421f9233070a14f4b9f805b08f6002423681411766081c4fb8f49020e024c7444217810a085c2a28502842f044c042846d0f4a1dc4174808a82b7016c01c81830ced044e04286b6815f201c17282b91dd502163a0806f06c6016c0008113010a04843b0865e810b1d0c219811327ca01bc1b18085046a02bc3588114810b119c2198743022610949f284910f3e19343a0935b00de0dac1b1846d0236021434a805b06e6009c563821102a2291c58a815305ca0bdc96440858c9a1d0c3a0935b00b6009c1cc82e50109046e0378114822718ec21285f700de1ccc02d8001009a00e40c183851bce056c23383e70196432c08d8a0f022508165de8ce71992520c68a4201816a11920fbc4d509a6406a0f8cd311a41072e4749006826b06448784131826204d4878828b03223e0a09ac131051609948788191271a397a098c1310322072c13292d7211604c40c881cb04ca13d49644131826a04c485741cb83963dca0f6c39b081622720f0d33711a614ba03cc28f00f101a60348af083a700e41e841c1827a106c98a41b7809a18120cec04d035d064e2d487cd1ae905961a794ec828b004c4244135ae6e3f9427690b6823728bc09041138dc6013a088c42909b901be03781110e7a03ac2fa811b0c1601bc15087a5112e00b40898a412ce6518c1af922100724a843b88365026a525c504413580720a241ea8135042a152c174966306f1044e39e80eb0bea046c305806f0ee20d941508289112e00b4979811307aa520409ac039262e0de4174898305c5044e016873d01d617d408d860b054201bc3b893e5112e286c36b86d500b6000434a8baf292e00e41b287970dca187c9b481131a71046e037873d028902b61f58c3480df17d439e805b000200b40568a4128c62ebc03780392542061421c8a0908f211bc244854a80df00b439e80ad2426290402d80010bea518c5d780eb183e0d94144803903060614a4088970dca187c212870900de11a410a83d105920fc408d820515062a3c09a8f931f1e3e2c7be8f870bda08f209ad6fd006601ec4ba87e50bda1f5453c411b804e044e0a88b57013e0592056c5f50e7a03ac44b805b005a044c0568425023618fc01c813505fa0c0c4cb806f05be099a09ac73d0bea00b421992f328c65204075805b000204d40c981bd262e54da0c9c76d06fe08141dc84dc826b00b439e805b01d617d4a40843325e6046c1b2803928c60004079897f0eda0b94b07837e82371cf40758c1e815b1cf42fa948100b60004016847908de02b408d8209031610e430786f528c6283c36a86d10abe04d4232411b88de044c39e85f5290200b4086811b05420d7ca6f84391302112c09ac48701ae03ca08dc0eb00b6000439e802d0bea026c46580c7026a023c041880882271cf4075802d041a086c6f48c1e822300b4236806e8217268c7188e1e81d703ac033814281d7042c01c87c3029e193c39e836d02d6016c000861328c651a495080ea821717d40a7864f0e7a0db40b5805b0002288c3e181430ee20e6c2d88637005a1b9430f861328c651a433e868f0d22273c22686d50072046c13284c31aca006408692f300de1f2c51c822708d21d740888113032a16dc08581931696126c8bc419586fa009a0c9d3510b6e0b2a088c1932d6a21cc49b872916ca3bec088800c8327009c48081118b7a354414f820081d71a4408d40d5ae123f7a061c007018500b60c480eb0852035482e8435085e0a2402d873b02220b2426e8039005a5c144f287b12dea54fc3b887ed0576085a088c5f500b60004075842901aa044436b84351c5610bc144829d0326163c3b880f2832729cc71e96c102df52548304111812a0d8206ac61f0dca148439d805b01d6193c06a85410222530c013816596ae2cfc52387292d5e24f206ac11101aa0efc171411182220d94075411182225074075864f00b61cec29086e50c3e009c5ab8b3f162a5abc39483a926d5044606a80eb0c9e016c39d85f50dca187c0b28111004d059637a87c50da61b5c2c093d504321de2088c52116ae2cfc5238b1505da5abc11583dd10e624dc391853b0df605449b195851aa5035608880d501d6193c39d85f50ed61c3a088c0d50aca03ac217864f00b6000439d85f5022211cc05c877102ca036c15b81890d6616041a182f91c4a12e40ca8d3916ae2cfc52396af28b5059606a842f022211cc055805b0ade1cec2fa8374828b1dac309411181aa15ecacb40d5886a38ac21780eb0852016c00085f501aa11e423785d10da61b5c055811105be0abc232855f01b2084c10a9659010504fe117822b15e904ce1568fe48223137431940eb885e1504075860d0fb609aa075c05b00020444075838d03021b540c481430ee2163a088c05b026615ec237845502220544013411180b61cec2bd846f08aa00e429086e50c3e053c01387a1120204441be413381d6534c3e1822324da050c3b88ef68223058cb67410b99f2337c67e8d01246a33ea06ac63f123101f61298611003a283c14e93d911c6006403e80d526861f0444e81210772189c96382e481ab00643e192c703d9) (ReplayFast.packedGroup 6 0x29ec1938cf709f212749e6800313e229d2081c6f10de6000602f8103000104263ac8369007204242848e1c82130da401c850704660424432886f10d623cc3ab899d0112000c9df832714064b92283c7650a7d04261b487570eb21d1c01c85071c3a338408483631989141e1eb80390eca14fc11987570eb21d9c3a3806f06c6267404480032dd621dc43788f310ca0f5c11985070a130e741d58bac8a0f1eec8a285070b4a1a948ea45078f7606d424f85070212333c2b48ba68a0f2eb46f28cec82130424a538bca879f1edc1e7406b842a01aa147c71f0d5d091601c920e82cb0a6c0b2401d8bea007204ac5c10129082e105824483b30a3c0ec4505adaa09fa0ffc03703fd140e14587d889f753b4a3240958ba20252170c32d1f7d0ad649891188467058c11982b505c113e61b48c6285630544158845c89df127c01341fd929a07f44e444e1864e127c68342b7802606ba10bca67042d05166fd814484270adc80b419f8e0e5e641f9853904265da42b0819e836706cc2ab855889b714ec22644d78b8a063c010431da9c6084218dc31b063a006ca9044b780720dc2252c107172a22dc25242b799b6009a15ac22f056d04ce4cb84b6823b0ad408e813289a3405c3d49012862b0c5464344cd81c6023453996c1178e4952046c08d22ad132e7b18ff50f46405a137c36d01024cfc04d8aa9003a225a000c00104dd0876000821c8383000475840c18002070205bc0010181016e02d80b6898f016c63a413f80b604fa001c05b000500460008010838f00040e341b580b606d2048c05b012104be02d812e81970004065407f800201fa0c0c00103010256000809484cf016c13342e180b60b82186c05b0619130602d95d4849f000412740e180b6038225fc05b0999077e00081de897b016c43344bb80b6371a25bc0010c3912d602d89008967016c3d044b18002273a1dbc05b076d12be02d96968953016c52f44a380022af20b9c00102e5128602d895a892f00043c0449580022b4a246c0011055122e0008838890f016c556448580b62cfa241c05b1401120602d8aec81630004058447d80b62c12107c001041d11e60008bae88ef016c33b44718002245a230c05b1b611136000844c81070004041445f80b6563a1bec05b06f9117602d8bb288b7000428f445980021e9a228c00112c9113e02d8a4682a3016c0a8444b80b62b02069c00101a5084602d82108893000436c444580022a120b1c05b02c5107602d84ee8837016c58a40178002005a20cc001145d0fce0008a2c87e30004b2943eb8002287a1edc00114390f5602d94b687a7016c5ab43d18002283a1ddc05b24cd0ece0008a0c81bb016c06e40fd80b603f21d6c05b164500ae000802a8743016c581439980b62be21c6c05b15c50e2602d8afc8707016c58b437f80b62c4a1bcc05b16410dd602d8b3686e700042ee437180b62b9a1b0c05b16190d6602d8b2486a3016c596434b80b62c9a1a4c05b16990d0e02d8aee8677016c598432780b62d02184c05b16710c1e02d8b64860b016c5ac42f980b62dba176c05b16910b9e02d8b0685a3016c58d42cb80b62caa160c05b165d0aee02d8aea8573016c57a42b780b62bca157c05b16e50ab602d8b4284ff016c5a3427780b62d2a138c05b1689000602d800084df1f2451b4253904212fa121c03f02aa2034441937d0806465a10ec21d175d06563b884768287075c61a40ef827a0d42061c033020e030c23e40eb899e56da040c0eb0d6e090c04083bf02850206129858101d6061c35b803904a6159405c87c308da15ec06c926d284e1e6403e87db004e193c04080010c86193438680ef1bce3de40ca87a112021ee4b788389033233b2135ce5f158e0cdc96440eb8f8600e404082530af611b4ac780011df21adc32786430c9a09aca1393d901d64cf493687991dba09bc5048a9b118d09be0408db1000214ec25c84c7117e3ad41c1878e84d700e404083da84a702040008ef9251a090e07586b6847b4f7cb48422b8d4a16cc2f088c48453144430b422388ce421210dc6a51c11070636a81c084330b4448542178f061ffc1d9948a8227044c0c28061053631bc4ab84491da9052638b92fc822745147c0937b110e20cc1a49076821b1f0c01440f180aa04943e940c98a8a10da023c1830043011c01083850a7a06240c28039009a0dac1b48363010a14fc02d843f246603242fc87310e720f9c95080f1082e146c5a78027148e084459f83ab1ee103260238021031202145534047810a016c000806f0bee18ec41c40218042011c07940b7ad3623d40138b3f093e2ba2023c545016e016c042804708660324202847500020b943358a2b184e077c6c6404780b602dc213839f02fa011c21980c90a8a04341b5802106c6021429f80010fee0b7c015840508d2044c10b931d115616fc2e58699042a05244b480d70f25085e17f888b06b2253a089c00104fe009c004821100fe045205bc5450192021402d8001080e02dc54240c9804204540378731011500860ce85450041024e3b986df0ef5008602d8363012617e436b96b3199a54146eb802101921d642b9409386c6021404993e508662a9a049c08500b6000444985cb0b8620e2042d73f0226024c042836b06c6016c10b8703063a119c23696d1190204bc01342178226024c042846d0e6a)) (q (ReplayFast.packedGroup 6 0xbc03890fd01a6455c04682c905ba0b3403b919b0102439404e8387018203ac0418771232503ae1c3818303c5020e2b280d3010644dc16682c92112085c56694f122e227048c240c192ce0d1204ec02f00e243f4028808d00ee466c16682dd05924c1c0ca4081805e01c487e8081232d020e640959480ef42248ab94ef10fe1f5c028802f00e243f404682cd05ba00d48c6919701a60b5c147808280a3034c0c4802f00e243f4069807700a2023203bd18d01a600bc013846d232616742349171009242248cb8051251220a441887d51172235c485916500ee466c38f84e50a6501de8b8919301a617e406081af230a03ac89b40518072012416484a907765bd2017c02f006b0624069402f804e00bc8ab80d3231a00d42e1864b0c8e17d4844919b00ee01447e98bc508e62e246fc90e528d61464183405181a60124028407781a61d2c028c1af05ad00d6013918d005e455c01a80512326138c2ce83fd110e1fb400c919309c601c4993809d0006225a028c019005e01c48ab80d300a22f1484494ef110e1fb404e8897087211ac112874f14a5014600c802f22ae42242f9820312961f9c872805105124d0c1b19786805f10948b2802700b2043c23684671fa62f148b8802f037e1f9403b410f885e464c9098019004e1094069842f231a0534087815100de13948cd410f8bee04f4212842f009a05e422a84570722043cab3414da31a009c2ce9165230a133c27e80191a7e14c40a8410da03201bc44f40d3a0324224458833112be019c8a340b586b6098a052c2d70107073c872408180ae276c45191568033006435b407d8c3612b46ac4019803202940c04019a84202042e880190866021c0be808f031611cc04180b5284e077a00cc06f021a1744a108081003210bc0bf818f040211ca00cc5d100de1934321808127e201f400c847508e6159421287c329a622d4058839b01a605340ad8207036e0f6c22888c6829b00e42d8814f0c9a009ca10814c82b701bc0408ad681a700e42d8814f0466193430f802728420df425a848701a6380c28b961881a750842d88027029e0df432684b50f7200e4259830711fe2a040cc8d4280334fc42e8814f00de193431b86432842119400c87c329a612342338a0908f2034c3858555033e018a03ed421010201f4acb82e480fb17440ad806f0c86020423a84730aca10940c39427016201f41fa93f1029e16c43268307089630240fa415b80725084040831708ca11cc203942702b5081eab393230e165a2a0fac22d08fa0e820efc4a11011076e0008aa683af065c4c941c38c324f820dac9dd24e1067e9f88ecc82070004081415780722eea0a6c233098e031418684871c3e21dc4798837053e3222064c185026601342fc80c9007201bc0c4843f03060c5c23b803107ce128c968413380de566a064c047049601bc064821106c60f2a04fc09f07a5043e23883f0813f027c0a8410987de560c5c380f8813b3e4c844811921c901ee32e809d005e01ec79a87e50fd2210c41282d30622271a081c0172ed210645a740b780de21c4b8184e91cbd02462368fc881170aec5dd849b093e2ed4a108bbc80bf0214285405b80522ee2027c30f2501005e2a28001113a10643c9400180de0da42a2808b0206017c000804f0de600e404880170ece1d641e8836b037a055c234843f082e0fcc0138a9100b63dc4108401786d6042400087c10ef202440818731016e0d8c5098009002d042600087c103be1de2048c0010a7d022e0818001009e1f04023873f0e62022c04887790eae1d1412b40918e62077c05b801302b5017e02f8431005a10ac064405f80020244027818502ae1bc4379805f01df062c010409180021bcc01c87c1012215cc1b187670eb203bc029842728d604cca69829b07ca0da402d40ef8f820d8c2b9875909fe06143b38001009e0fcc0fa88cf05563c4a048c7c10832076a00bc211004d000637886f30002043c0848771009e1bc4379809100de04243b890070f82013c01383630a8a02143b287170192146c91980170caa053494f80ef09d622ea077d14501de47420a6d145200e384c3c680efa1de08aa048c0270a8a5cfc0428091088203bc0eb4091864609540eb83eb0e9e0242087c0850495042637886f30072081c1f5805f06d25cfc013844f07561212027c1090ae65cfc37986f107d604243e083a90aca1de41cd8369009e017c044800d0cfa00e4372823302a2000c3dd814d033e0f740e189b1068621dc43785e101ca53a440092cb021e0b54178419f87361eec2b2856927824e9c9fc887710de178445492cb033e06d41a4943f2872110c12382c90789067e9e0886f259621dc400887310b24e9c07294e914d621ec36581bb0f460cfa0a6c6f10de6017c0448003075215941b4804f001a0fac01c8327140633dc0a68aa31b9a110c204819f17510ea61b486f10de6013c02f8089001a0fac33e80390e2e0ea41d7973f0466054400193ab076e05343dd957f14ea4e649d98cf7154637342f092b10cb63a0ca0c8678875f0ea41b486f10de6017c044803906862edca01973f17990ea637886f300be0224027800d07d60da401c839b075e0d0c4da89b9176e2efc11785090f7a0ea408b849d09f24f345e644f993e216921d7c39b06d21bc4379804f00be022400683eb00720eac1d78a771c3a) (q (ReplayFast.packedGroup 6 0x108c7e88fcd007e135404440b5813a02d406081890361030600c809d08da009c01786a501823e547c781891ec613cc04440c180320274013802f0d4a11b4234819b0846022406080c9018e45840c484f3201503268b6818909e64032063c6a5043103068b9862b14c6459a05ac431013b027423480c1016a199a060c01908da0274013850b28d6054205ac405009600e40e984bf019a0e140c2854b254205ec21f80fd1c1e02ce17d821d0b0902762368019004e1014234809d0a16022401f81b0813b012c2498083084e074c3bd885b00c501d619b8006808f1eb47d6403f8d4a00ba01ec2dd05d200e40628957031250a40f6840b007a131405981231d8900f608b80c518d60e9471b8c5e800f01748cc809d000e00f40c8862a807b0064023802e800f001c02e908b12ae04548ac90f1007a3e540fc862b29ce55e403a403da036001c8ac803f00ba4664017803d0012439c10d8026807b02740c5901b000e456401f805d233243c48c7837b1106235408a86bb259e00f4046409da116255c08a8007013a456202ec00722b204544ab908b00ba0276144802f00463f5405a96c080bb0064017908b022a001c8ac805d086a1d0c7ca8429004e459c03690e71cbe27e45e8849d028101b600c832880bb422c4ab8115000e4564878806d1f2a0174abc880500eb047c07489d080db43c48ac839321ce37cc43e87d5085a463c8b384470476461a02ec019000e43c48c7908b022a3da48ac901b00e24cdca73888304d62354308806d0bfe1aec329803da2ce05248c34007807a10cc80d81152116043401380071faa11a42368075013a017487340b58592047c4e88381016901762198f95084a10bc8b380a1231e01741f69186813b00640138115053a18440368b7d085e064c18e828080eb00640138433051209ac2178e1b0326142c0a84007a116255c08a8f95020e001c144826b16fa0c6c1b783810569001e6d087f31062001c3f58074807b466408a908b005e00f404e88051faa0304013403d803200bc80d908b007a255c08a9199084610c48b380271f2a18ac0f386a5028252d47ea82a3023e2df44e840c38c06015c0b4862e8183006435287ad03420a2400480a5ada2032a04ec01908da009c28586a5011102365be811512ae0db41f180a280c70b2416f83c3077e033406c806300021dc4033806f28c60db41d9808d0962375400485f9099a483c0c2813d0312104412b8158811b0f0c031876d0ece000401883bf019a03641d9836d06ae027403382df059200bc0468092813b483c95081390306114c141409381c629cc92a865d20d23ffc1959102811b0064031800128c601bc03387670eda0f0c16f82c90bf211a4a3584db1c36009c559844f0562032404f81530b7a10c40d6406380c6023404985ff0229024e031960d00c617dc04682df077e00bc1dc82c90126062c0c7824121e2191c1b681b52e620294179887104d6397c13690688127018c2fb808d0b860b7c1e183bf01b20ee416493d5004e08cc323836d01260274b9590f11ef214ec85d409d8032038c017839b0112003427086a70d46045453882750182037c32e8994812700641b693931c9e0bf44e9815116662d8a046c06305be0f0c1df80d90592483c0c281af027a060c0c481751bee024cb0685f7130a17dc046864702be0bca049c01d2c19018e1e180630126027490792a10272060c0c4836311561f7c6c6409d8772024c06581148127006403182df01b2027404993930c460bfc70795f1004e33a40a8409387860364031809d05be0efc1dc80b90126483c0d792a1026e04f409c81830312107424a80c308320482061c1db0e0636342358705018502763e0846d08d24b1c6ce810309160b1420c83f681275cfc1b18ce90032022400681150006024c3dd85651b9e0d0c19396f10611018e00c814d0316063c0318469018d018e00c80d905be0efc1b680eb0c460ee40a68241019a0ecc03192a906a60f0c087814f09b236742378a5d0139056600482f302b1053e00c846d02b5053600c83b905be0efc06680d9076603ac03192a906da0d4c1e18623021e05340a7846d0b02056e2bc80271ef2182c158414f803213649ea802708de07cc158414d80320ee416f83bf019a03641d980eb00c64aa41e1836d0c46043c017839b059211a423580e31ef24f540138089001a08cc270845d0d460f640048a7110de09bc06092cb0b4e197406f82f080c70db4031896b092d043e0d781830962125c22b847681d700641df80d9019a4d0c075961f063e2df41b640eb80324d0c1b6835704ca03a40c28183031201f421f409381261f041b640cb869e0c6a061c3d10cda0dca060c5eb24ea100a052d0091ffe17ac5ba409d82a2009a046c02f1eda41e411b9068810705e409e80ca80f30064044407783aa0e9c192913880a3079c0134047828200d63528026805f00bc7c9818501a500be0288fd3005e4224110807121fa465c0418035231a011c8cd80d300a20b74166802f232e3f4c5e280790149011e03b8035231a0144017807121fa034c04682c9008e0b32046c0511fa600bc844822100e243f48cb8083a51220c43fa80c3004d011e02380830546259c02680390819020e2fc8081289a0db4a3180830f8e1d4c226404780320e14938835f008e020ea3582f281030064023407780a2) (ReplayFast.packedGroup 6 0x10d421480272e0a1ec40a8953f08f64e4c14495ad094e00e422f8b3481bb15040024091800a0374218809081bb10bc05a40c7804e1a9403c401180721182002c0050592004404cc04302fa062c209803901b9004604c806f0882031c1648005013201bc90680ab148a00e4230802f0ee212bc00887af004e391c3528175099e01e204cc2c9000a00e422f846100760264025846d004e484c2858d9d041e054204cc0c70592001401d802f27ca00e422f8a452e0a0e3c4f290f1013248342f480e3080221f423080e101e252542538611053a0a12078c02f00f219bc1f485e900760a242df81cd094e4b24006824d2af20cbc13490750eee2092070c2c9000a00bc01d90f100f219bc06393e5015600e422f8a452e0a0e3c4f28099241a17a4071840110fa0fa423092f306c60d7c1ae8737013625fc1138e7d05fa129c3cd800d049a55e402b949506020394342826920d23f7c41282a90d821b0c36280f10fa6420409396c303de1ecc01440998c3e026472981a6818f0014055803b0592031c08a803913a20d74abd40c7800a00e41648267018d02ae01d82c905ba5bd405580e1025206cc0b780c683670b74b7a80ab059200e41ea416f809612bc11a844482ab06440ef41298076255a070c0272dea0b7401d82c90072099c23080e128d602443bd857b03be044429d8bc102a1024601681de80770b240e98189000900de2a28005859200dc0028a8d010a20148e2803b0e3e497c01784331ade02440e2832f151210941c28f25083e0c1c7728026810b00e41b487c1010a21a201dc03b006e024408a403b800a2a3401b8805238a00bc01c838501223d2416d84c109a64202002c02f006e20142f491c509d200ec2008883120a001437786c701220712002c03705ba20148e284e9007600bc2f4840110fa22e41fc83e9083e0b3401c82c90e2e1c7c92f80790cde1b9c04881c5022a079c7a48251030a0c5c25d88251ade149c2fe94f3210204f40028129260e0b0c0d989350ba24c8a094c2c9070e0ed41a2836d12ce0a240b74005830605ec425835f06ba026c4738263236a00146ea409185ba0b3401c82c9190255ec1ae8950806f0b748e2806f012200da044c2f504c100de544802f00021dc40338835038a139c0948037151a090c195971a806f04a4273833d011200dc0dd8155101623942ba859d004d02260448fca83db2a2427a8a8c83cf0b6c17041c5a0ea0b6c7df41a383be10fa0bad081059e443a034c06905c900960e982cd097a03140d081850c3e052c0ba81e7022e009424085cd18da36ac63840258342079cb75887710364e4c0d1819f053e00942c58c891b6615ec3ab8455078900960d0849f0ada071401282d083d306841b0849f1891068e0d089b1034636ac00641e78342319c1bf8c632f36127c2b68c612b164e4c1894175830606240ba41df805e009c03f81df03ce3db483c908700821a941c5906103d20a2496781ed0dca24220f6c289259e41e484580211fbe03cc3b8908509e201e20f4d087005e07b483c41e783d206240ef807f1c8607cc0f396c10512002414892cf1c7d079e01780270d4a06840c48f832012079c94483311f8620b489d82df112a53fc88341f3805e009c0f486a500fe062408e82d904b2050415181f314e62a3488b913b069e27420f9c02f03db1a942b841e98312078e80b8331228a27ec03381b083bf10ec03fc02f004e108c0ef802104be078c03f81e9020e008401781ed03ce27ea0f6c0b9004200bc83d89f320fa119cb8d8039027101fe211802703be097c0f1802f00fe3ecc843907b08d200fc2f0821920f901fe01381df04be0084017807f03d31a944fd407f83be1cfc010807f1f5a022419e8fca80ff00bc2f6842303be097c0f1802108d201fc80690172016103c0f4890d2abd01fe01381df080e17e4211802108d201fc03c803928d6054c0c941e380420c620efc1df1f2a062475141df8846062405a81df1f663f5419b8fac83bf00bc013810703be3f7c843908b20f600fc4f9807920fa13cc11141df804e00bc0f381b081df05045bf849f0719006600c80ee83b70064102413f803204fa0e7c019112d000e00c8002828300640a0409f8032027a0d0c019034106fe00c8ab4836f00646c341b5803212120cfc0190905066e00c8354832b006422e41938032113a04dc0190135054600c8150830f006410841818032106a0bcc019119505a600c96ae82b700649a141598032329a0a7c01917b5053600c82f882930064176413980320ae2099c019177904be00c8d1c8247006468c411f80323452087c0191985043600c82ae81d7006464f40df8032355a06cc019197d032600c8ba2814f0064688406b803232f2010c18900de061421f80190122152c1068215009206bc05381d3031204cc2fc8021289a128c01894630eba1b4403592d101ae5d0a063c06f0881024600c8039031201bc0488317254206140c181330bf200840268709094600c4a31946b018e4b44210885b11b612240978026818f062403795b88183390c00494e71f06268486a409185ba02443ca87a50e6217bc6de409182f6060c16482cd05ba26ec06b40898112052c0de8fb300ce15fa044c02f011210c40168f5d004e3f442f084671f8e03040638fc4811300640178fcd09aa022404886a500de3f42060c019084a)))) (q (q (ReplayFast.packedGroup 6 0x34047946b00060d44117808b00d61ef402e854507be21cc42f8363192e0244004803300de017a048c2652c3e0d341cf8cb8811f022c0358003011e00e41b8966d1b56148c24c82cb07f60d2a047c4ef00d5022e0358003001a022c04784ef0581023e294830b2cda12da045c00d000601ac3de946b00ba0d44660822f0c52387cac18873195a24dc3398cb90107105404a905d0a7651ec16380dd02da1bdc10381c702161b94878406ba8d6000c06c806b021e4a9c43b88f3001a0924041406b800601ac041c039019101ae3e080ab001a0a7c035405fa1e2061405b405d80ba51ac5ff405d8732050424f805d000600e45bb833500722ddc2b6800c80bb00341cc8141093e08c43dd805d16ee15b42d288ef126e0da411685290dda30cc1ae8bf480bb0ef40028bde8067009c2fb8425085e017c037808f039e00cc02e804b086611b423480cd0106028412782df0af9020e5a981b928d605449f2849080bb012c1c2803908da11a41cb808308b206bc2a592a101fa484c707809f097e372a019c05d009a0174219842500be01bc2fb808f039e00cc1c2806f085e10940d78f1f13ee51ac183405d8866109402f806f0bee023c0e7803305ca0ba4037805f059210bc2128433005e01745638b6d022a3a5c2f48c8d0d7a2524045403385920fd40178e7b0bd202440838fb31f8a3ee4019850305161eaa048c04d035e0722047c06f085e023c8c780811919023e037808f00f210bc212808103ee017408a84ed04764042047c081084a023ca71842f0ca200bc037805f0866046c050823b00ba2db42f4809102ee11b42d4815081232b1c16483f52da2032c74b850303e2420427e8304811f02042178651005e1d04037805f05921094219805d158e2db44ab81150bd2028426482531d2e140c045d08102563f7a02fc42f28d601bc0138005033e022c040805e811710bc21285f7004e51ac00284070302025482e8449034201bc21981cf141646347c6915f231e420c86f85e90a05016ea7181808053074490d40038116000c047946b000a005c01c802906fe0aec1dc8375032e016c0da83270a460fec156405b82921eec00b839b01220c9a014c08f007200043e08003000a029c02d8029023d016e00087c100b6127c3dd8017073600043e0802918ca0ee468281d70121029e0478039000651ac0028547004e08cc05880168117000c047946b000a005c01c8233004e06d404580c7014e02c624f81a100f20ee41b181da814f005c1cd814904e20c9c3dd867b2689000ea3580a702c60014633812304fe023c0588cfd01ce151400b87c10002040c1dc8ce50792065c2828813114206946e6815d00521024bcc80031a26145468740b1814e51ac0028c67011e0fec2a28d0f002e0d8c08183b9198e339411e8504814f51ac0ab408f811e009a00ec01d02b5023ea3581b5011e0524091812f046205a4058813300f214a4124856d0dda23bc1e78937014e1c9c20a86f72d1502c6047800529860682047c0f5000a023c24f837f04ee18a41938a4d29860aea047d46b02ae346c07a8629036a023cbb38d0f0df6034405889ac81a351ac0da97671a1e4f1c689869b1266040427040b1a8d606d404797671a364d44270408fa8d609fc0478105007208cc0ab8d1b02d203d43148a8b150e06d40028ca5005e0f3434280b104ca034415f86cb01aa344c4268851109e343c0cc883f126e1bec0ee829502c226b428085ed0c120382058d46b011e01c407a8d1b001201bc72f86ed09c1023ea35827f01ea346c31480b1032206140478ca501f60994004843300de43c427040fb8d0a24e441e86ca811f06140c5808f0322055c0b481b5278e5d9ca71869b01f60bbc6898d0f084e0e542708ffb022102c6a358d1b01ea18a47c8806f024a05e4a358d1b1f1a049c20284251a0e02c49a84127a8d64e2c2704125a8d60624217938f1a0d044637d852516d20406255852511922364b7089410812110c24740f581ea51ac60a40f782020694092847e81eb05042778388802b005403c40f19a6e1d6c0e540c78af6522406340e18cb21d2494040dd882a3c7a06ac53b239d031e22a93cb005215eca9581ab08c65562055c001005101ee4d5958301f2180402c85e110de219403d409182a62662044d46b02a100ee002803f034100de013803f22a900460f58178800b00dc008800500760224048880503da10bc0aa4091800a00b40aa4037802200da044c02f0076004454482cd011208fc00280ab059205fc1f189bb0c62212c40881c5065e2014a3195728113004400280ab00760b241318089005a320408a408980220b3400280ab0592063c0bf89bb01560b2413183870702004400285210076063c0bf8191097200bc54481c5065e2014a3180d704c2022436880fb01ee0a8c004944d045239040db401181ba00440488151004d02460638005059204440ef842b09b9004604880050076004429d8b6280230244002803b005a03542c7853b05920044aac40d5818e001405580f50086077a063c00501c200b4164809113ca00ec01780d50156031c26f84f102ea1ebc10581e503be0f540c68412818f0014070802d241a031c01740e181c2483401d802f01aa02444f2838f09ea031a070c38f007600bc06a809113ca13d4939887d110e1f543f682c901ba00ec04880e3000a) (q (ReplayFast.packedGroup 6 0xf40a1401b9ba2014a007c0250036003c01785ed009201bc0118956809300bc2f680250036003c0238021004706bc024803d0045011e002800b00460cc42654023800a002c7c089a121a5006e0118025003601bc7808043800a002c021833322b2397ca734043800a002c056401b804600bc2f68005004a006c09d802101da011c021401b800a008c012800b12ae0304941801b0179011e199800b1c0e539c032404380163e047b894e70085008e012800b0512011c00782a300de016c09d8245005e00f4011405b80160a8c037835f1ba1003e35d834f0bae005c078813b035e003c18a4017802e5202023c00505120094005804700423da402d829d29ce018419980659f3e268487d4061800a539c0108f690016010c7c0405b808e062400582a310a610f2016c005005a014ea7385de808f0014144802529ce011c1989008808f001461a40239f82008c89d4043934243aa012c039008e010c02994a3070248b436d9695253e488409d805b001e004c0308e6f05fe415c0c480250fa101860c485cb00160d9497a802512a5016e4d28344808f00e4021805300c2528c1c0922d0312016c023804501360da40124061a45a172cb4a828700ca0d1202dc043008e014ca51838100160a8c1b2802480a700e4021818900160d74023957b004a1102023c2b70085011600584408087019c01bc00b0086001453896c1051200dc96784388087002c0028a71158e01d4b60840f25920a243a1806c806f00dc03a92c8806f002c563403185ea12e2005c00b004200c402181850af900c601b800b8086002c018803300a60cc40234043830a010c022800b00ce016a023c213008d0006000833c80b700cc4fd8027007e011a022c043006602d40224047812e0502022c033001600bc0d88075008e009a021c185006100de02281ae8063001400596c1032200bc2f680050016038c90d8831110a00440378097006e0502008c0e314e243c4200400b80b6010c144818500d605c40188009001601bc0088027026a0224a4b8a6d022900c6021803100d60a24b9e80611156061405282e901ae0452018c061051201ac0b881850062541c01c82f51012239c19080f280d7061414480310006001402d804300e20b940d0802f0072045caba8873107e002c13282970c3e01ac03d8067012501ee017913b1f82044c0de406b80c222ac0c2818b13fe0232005c2890062000c00281a1030a00e408b957510e620fc02d80710012002c0378297004e29c403a80a9085a2f448054031847e0a241b4806b001606141ae8031011901ae03d808b0512009c2168087032208fc0c2806f00d65cdcb98408b86d200240c2835d036200c601895ee80f7016c8aa804300f60efc174407b8512009c9e4842d010e064412c823f00b60604a71821f21aa0614037813100d5016e144805b006601ec00481c32e5e0a2401980090316061400c808a80f700cc004804300b6009c144842729c601ec04382e505ee00640c581851156022e06b808c80f70014a35818080b70a24021805300f600e4013805b0512000c174811680b7064421393c900b60d7427d405b800a0ba402d407b80660022021c0990512021c03d8009115609943fb81c102fa062c0c281910086022c96a845b267614744a18147072a130c213802712c229cc04482e301d21dc4153408b851201ec004818b030a022c1cd82e30eb60244079408b83220614045809d011e255a045c08b0316061404782e318de02460b286d705ea143a047c19105be161421b408b80c6014a041c3d92aea04fa03dc2890316021c0c28191006610b40378027026a01aea35803300de01ac046973116da29c408a8e9717a2028423d809e80d701bcb9887170c760d8c08a8285253e3a5c5b680750aa2404202fc209042a1c24979405580aa00e4a358233004e03bc0138195045a000c02f966f05cd017e0138195005e05043528187045a000c24f805f09ee30ba02fc083000501761c18c6301f231b202ad3c91c4a0d940028bef06d208b4002905700720e8c5f196310189013e294852301bd0036a35804f00aa00341cd8091011e02c465483c307722e74053806a801b0154027809106b2056424f87bb001a017405c8039173a15b40a981fc80bb013c174808e80ab013c0488ca4809f51ac058804f01563302027c04f019202c40458094809f00e45d083510192013c0fd8199153e32ec0638cac809f00e45d083ab00be017404b83d7000a3124027806b07723e040648351135621dc40d8a31146a08cc02a80cb195901564d58877100221cc42c886f07560f1c6b38a9f021202ec05f80f700aa0ce40968f34809f03241a889ab10de219443b88a91002206c01c8ba107560f5c5188a350466001402f80d1195a127440c8d6715463734969958300f6196c3008625009e0dda068cba10197031c65d858d00190326006946b01b2017c02e8039019259bc1b5810e8163017c1b5805c80d703ac0358ca1075a51ac64e809101163262035c06b00722e6a035c05f00ba0d9c64c80eb075a51ac0358c9c8157025408780911952003401c8ba50ada0eaca01408b81160c2a053d62f00190256160800d01220d64b3784b68123017c1b2805c811f0014622405f8512023c02f83bf2852017a047c05f000a4f240f48026811714a4006406b802e0e6c6c4800c80bf) (ReplayFast.packedGroup 6 0x4019806f00120a2414e800d9ed2011c01b8dc300550026000806f12ae0024001839b010621d4483887310be00043a1871700de00cc7b490f1008a001c01e8047006e0454008832f03c2220ca4888d50a661efc1b1861f0dbe048433e807904720cea004c00100de255c1b68003000201bc019861f001214ec2148007005e011c01b8b6316da17a408e80e9080201e402c8607060221f4ac18dd880130004037836d02d63a54119809b02f204545be800900c601a2004c00300ae01bc019861f21e24f94028867d00f2054400f40019c4a002400080810a8a0dac0c28021001e012c0228047006e00c4015804103b255aa004c00106c60dac00180d30a8a1c5c025803d008a178400680710032038c02384eb0802220c43f88d50fae14cc9538873107e0054004924700550056132923300864c0c014400d8002034c02585e1007a0d8c1b58717006e003491981a2801b012c00480c30055000601c800d02aa025c1518ebd087e0174017804b004e00dc3528015016a11a4236802100020134909805b02a1005601782c9005a2e5448e400d82aa51ac119836d000601ac03182e3054a00bc025803b004e01140cd86a5002e0eac437800d032604e40a792cb01aa013c00a406ba8d6000c16482e9073600bc025802d0106009c02286a510e6050441f800904ca010c252810708f604340a685290111003615e800c802b0bac00a406985d601a2005c00b15c1019e146800c80cb002c73240619c8a003202fc27d00190176175885a80b7002c5644057a92e0032029c00b10a90146181800c809b124c006404b8016421a024c00b0531011e0059078808b002c841404380160a4a01ec00b1fbd00ee0059076806f002c7b6403580160ce2018c00b211500b60058fb28057002c8304029801641ea012c00b2101008e20481a11416105402e401b833e3b4a00bc39d075606fa007c08106c635ca005c017005e0014011801b004a00cc010800f115e074c7a4800b039256440148886804b0084007800b12760cb4315401b8046008400d80330075006e01180210076008c00b81d30042006c040822d000a0d1c0c4800f001607244fb8cdd1ced008e00b8025006d005e01180170042003c00581c9052200c4016802b01b600d4308801b06ba00f201ac021001e002c0e48291006200b406d804306c600d2021c611003600f69508284806b006c010802d001e002c0e48291006200cc0c48d6500360db41ab8183019a00cc0c48013001601f421c402d801e002c0af402b802e0084011825b001e002c0e48291006200cc457825d07fe221c0028f4900532e5401340178046005c037800f001600dc49d829101fd008e014800f005a008a014c029007a00a4002800f183900a600d806300560084019800f001600c401481c88057006c0a0802f006a00da00dc01b051200ac01ec0210077001400789c48037006c01bc00f022a01bc4fd402b803600cc01580210063003c502402b8066078c00dc01b001e00ac016c02100ed00ae00d8023801e03ca00dc01b0046187c02240238036002c30f82a3004601341c2802b03a612fc23480cd087e10146ac854b026e02cc42d402b80460084014800f00160722014c00f005e01447a440238046009601d80268047006c00b80010016187c151800f0046012c06d80cd004a09ec015805f02cd0096005861f0761008e005801b002e008c1958f63005e01447d640238ee20014144800b1eb25764418800f000a44c47df90052266139c0ff401b8512006c002818900160474aec8831110a003c539937b1c7d006e005861f00fd005e08a800f801e006c2fc801700ce006e007819d0036009401183e107c60014007803300162b1c0d8928910620d743f580a302323a5a012c3650037003c00d85f900ce005a00dc00f0062003c00d8025004700b4007401b80ce003c0ce802300360014007803300162b1c0d880750f460a442688e97045a02940424023803600140078033001606240118f591ca600a441492490682003c019800b158e06c476180e8806300cc05a401b8036003c012800f003600b60ce89568037003c019802d00ce02d400d402d833a003a00dc00f0066002c151834f051200147ac80291052210c00d800f0066002c15186bb069e5b4401695e30d7e208405782e505ee1f3c00282891eb200a4417890503a21dbc0dc807520361344377402d800a003c019800b05123d64014882910860a8c1a7802d0037098c00d836f005e01d47ff8ed71f5900b61a79695015e00c417240258bf2005a011c4d706d9006e1c08950801f002c012800500360084037800f051200244f092cf066206b2007c01b00de390c01086d7004a002c0078047259e17fc54a843c801f0094007801b00de002c13c929f0042390c005811d000a486c418888500460cc480b8f6326f64022011c005019e30d200dc01b006e00e40d480371ed20094011401b8036003c175802505120a7401681890092074c01e835f253e1b84021404985c60acc1af94a2805b3da4002800b023a1d6c2ef921b1f02401c4148831066e492444290f3266e015c1398ab106823744016401b804a002c00d89e1066618aa00dc02500360014005803900921dec7248072809300944ab80390276483c174401b800a003c012800b051209e4151929f04f6006c0c4814503a6))) (q (ReplayFast.packedGroup 4 0x51ac0068005004600cc03780470062001c1b68003008a13a400f80010781000e0068023000a01bc01c8003005200cc290853b03122d8c00d4007801a0014011806f0072000c014803b00561d640188033008e1d0cbb480450aca13a4003400d8512025c006802380960014012803f004d003614e800c80030004011402b8002098a014c001022d009600081a080430004062401b8002006a00fc001141500760008346803300041c140178002162a00ac00106f1004e0008bee80230004629400f80023172005c001192100260008c7a800f00040cf8d1680033894000806f001210d4216818500160d8c3648115008a00f400380291d2e4a7c095802480170004004803928d608cc150800300e2187c02a819b10e620fc02440098012002c000801300de00c40d781d4801700e40048189073600040a5806f0066002c38b865100060114023803101060104274887310b200d436394dc80170004005829d05120036019806f0019002e004818907360004019806f1ed2052c001800f0016015401780b7008e00dc018808300560fa40209321060221cc437824d04d221f40728859259600d436388250cae1974178400b801e00240bd836d00260624000806f0066019c15b817328ae1e94030805f027a01940058044801f007400040098072) (q (ReplayFast.packedGroup 1 0x54006801d0c5200e40108a4d0031001e00184ef00060004002800d00260da4005862906ba004482b9429001e0e6c02986ed0011000e00280248003) (ReplayFast.packedGroup 0 0xa358007000a0004001801706d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36808 : (runProg 6 (evenMask 217) (s36808,get4 s36808 0) p36808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z7069,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),Z4290,Z7836,(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z5219,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2597 49),Z6135,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3635,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u76 Z172 76)⟩,⟨Z965,Z4532,Z965,Z965⟩,⟨Z1999,Z5403,Z1999,Z1999⟩,⟨(R u63 Z2811 63),(R Z6344 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,Z3773,Z7396,Z354⟩,⟨(R Z1179 u88 88),(R Z4777 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2198,Z5730,Z2198,Z2198⟩,⟨(R u63 Z3037 63),(R Z6564 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4018,(R (R Z7552 u24 24) u88 88),(R u76 Z602 76)⟩,⟨Z1478,Z5070,Z1478,Z1478⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5988,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u63 Z3233 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7100 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),(R Z4341 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z5289,Z1817,Z1817⟩,⟨Z2652,(R Z6175 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z211 1),Z3680,(R Z7242 u82 82),(R u1 Z211 1)⟩,⟨(R u92 Z1016 92),Z4636,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5452,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2860,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3826,Z7440,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),Z4797,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2242,(R Z5818 u106 106),Z2242,Z2242⟩,⟨Z3088,Z6616,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z645 79),Z4127,Z7583,(R u79 Z645 79)⟩,⟨Z1503,Z5098,Z1503,Z1503⟩,⟨Z2476,(R Z6022 u118 118),Z2476,Z2476⟩,⟨(R u127 Z3255 127),(R Z6863 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,(R Z7135 u118 118),(R u1 Z45 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4422,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u100 Z1870 100) u104 104),Z5314,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2684,(R Z6212 u82 82),Z2684,Z2684⟩⟩,⟨⟨Z261,Z3704,(R Z7279 u82 82),Z261⟩,⟨Z1071,Z4676,Z1071,Z1071⟩,⟨Z2125,Z5504,Z2125,Z2125⟩,⟨(R u49 Z2914 49),Z6408,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R (R Z7517 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1341,(R Z4852 u106 106),Z1341,Z1341⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z5840 u106 106),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u92 Z3115 92),(R Z6668 u118 118),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z692,Z4172,(R Z7717 u104 104),Z692⟩,⟨(R u126 Z1542 126),Z5166,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2526 113),Z6052,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z6948 u24 24) u88 88),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z117 65)⟩,⟨(R u26 Z882 26),Z4482,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1912,Z5365,Z1912,Z1912⟩,⟨(R u49 Z2719 49),Z6260,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3741,(R (R Z7316 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4724,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2146,(R Z5656 u106 106),Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6496,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3954,(R (R Z7535 u24 24) u88 88),(R u15 Z525 15)⟩,⟨(R u92 Z1429 92),(R Z4887 u106 106),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2345,(R Z5886 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R Z6731 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4240,(R Z7753 u104 104),Z715⟩,⟨(R u92 Z1644 92),Z5195,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2542 49),(R Z6103 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7040 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R (R Z7085 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4300,(R Z7848 u118 118),(R u79 Z742 79)⟩,⟨Z1765,(R Z5251 u106 106),Z1765,Z1765⟩,⟨Z2619,Z6151,Z2619,Z2619⟩⟩,⟨⟨(R u100 Z177 100),Z3642,(R (R (R (R Z7213 u24 24) u82 82) u88 88) u118 118),(R u100 Z177 100)⟩,⟨Z970,Z4538,Z970,Z970⟩,⟨Z2016,Z5408,Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R (R Z6359 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3793,(R (R Z7402 u24 24) u88 88),(R Z374 u24 24)⟩,⟨(R u26 Z1236 26),Z4781,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2215,(R Z5735 u106 106),Z2215,Z2215⟩,⟨(R u127 Z3051 127),Z6583,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4028,(R (R Z7557 u24 24) u88 88),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1482,Z5076,Z1482,Z1482⟩,⟨Z2401,Z5999,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7106,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4346,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1852 100),(R Z5294 u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2665,(R Z6184 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3686,(R Z7247 u82 82),(R u65 Z225 65)⟩,⟨Z1026,Z4644,Z1026,Z1026⟩,⟨Z2083,Z5462,Z2083,Z2083⟩,⟨(R Z2881 u24 24),(R (R Z6387 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,(R (R Z7491 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R u26 Z1295 26),(R Z4806 u106 106),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2254,Z5823,Z2254,Z2254⟩,⟨(R Z3095 u28 28),Z6628,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z656 79),Z4142,(R Z7617 u104 104),(R u79 Z656 79)⟩,⟨(R u26 Z1511 26),Z5123,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R Z2501 u104 104),Z6030,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3259 127),Z6882,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3536,(R Z7154 u104 104),(R u65 Z66 65)⟩,⟨Z811,Z4440,Z811,Z811⟩,⟨Z1887,Z5323,Z1887,Z1887⟩,⟨Z2688,(R Z6220 u82 82),Z2688,Z2688⟩⟩,⟨⟨Z281,Z3716,(R (R Z7290 u82 82) u118 118),Z281⟩,⟨Z1076,Z4684,Z1076,Z1076⟩,⟨(R Z2133 u106 106),Z5605,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2926 49),Z6420,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z455,Z3881,(R (R Z7521 u24 24) u88 88),Z455⟩,⟨(R Z1363 u28 28),Z4856,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2300,(R Z5847 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3136 63),Z6679,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z696,Z4180,(R Z7721 u118 118),Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6068,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z924,Z4492,Z924,Z924⟩,⟨(R u102 Z1957 102),Z5370,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2744 113),Z6283,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,Z7331,(R u15 Z320 15)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z4756,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2150,(R Z5680 u106 106),Z2150,Z2150⟩,⟨Z2979,Z6519,Z2979,Z2979⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3982,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z4892,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,⟨Z2352,Z5955,Z2352,Z2352⟩,⟨(R u126 Z3213 126),Z6742,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z719,Z4246,Z7758,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6110,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,(R Z7047 u82 82),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R (R Z7089 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4308,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),(R Z5261 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),Z6159,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3649,(R (R Z7220 u82 82) u104 104),(R u100 Z183 100)⟩,⟨Z986,Z4544,Z986,Z986⟩,⟨(R Z2025 u104 104),Z5413,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6364 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3800,(R (R Z7406 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1254,Z4787,Z1254,Z1254⟩,⟨Z2223,Z5740,Z2223,Z2223⟩,⟨(R u127 Z3062 127),(R Z6595 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4036,(R (R Z7561 u24 24) u88 88),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1494,Z5082,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7124,(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4353,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1859 100),Z5300,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2672 u36 36),(R Z6194 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z7253 u82 82),(R u65 Z233 65)⟩,⟨Z1048,(R Z4654 u106 106),Z1048,Z1048⟩,⟨Z2089,(R Z5489 u106 106),Z2089,Z2089⟩,⟨(R Z2885 u24 24),(R (R Z6392 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,(R (R Z7496 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R u26 Z1305 26),(R Z4831 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5828,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u92 Z3101 92),(R (R Z6648 u104 104) u118 118),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4158,Z7691,(R u79 Z660 79)⟩,⟨Z1528,Z5135,Z1528,Z1528⟩,⟨(R Z2505 u104 104),(R Z6035 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3263 127),Z6900,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R Z7161 u118 118),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4452,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5345 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2693 100),(R Z6230 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z287,Z3725,(R (R Z7307 u24 24) u88 88),Z287⟩,⟨Z1084,Z4698,Z1084,Z1084⟩,⟨Z2138,(R Z5634 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2940 113),Z6434,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z476 26),Z3886,(R (R Z7526 u24 24) u88 88),(R u26 Z476 26)⟩,⟨(R u92 Z1370 92),Z4878,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2318,Z5855,Z2318,Z2318⟩,⟨(R Z3149 u62 62),(R Z6696 u118 118),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨Z705,Z4194,(R Z7725 u118 118),Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5176 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z7196 u82 82),Z141⟩,⟨Z935,Z4502,Z935,Z935⟩,⟨(R (R u102 Z1972 102) u104 104),Z5393,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2766,(R (R Z6296 u24 24) u88 88),Z2766,Z2766⟩⟩,⟨⟨(R u79 Z335 79),Z3761,Z7350,(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),Z4763,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R Z5690 u106 106),Z2154,Z2154⟩,⟨(R u126 Z2992 126),Z6547,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u79 Z551 79),Z3990,(R (R (R Z7544 u24 24) u88 88) u118 118),(R u79 Z551 79)⟩,⟨Z1452,Z4899,Z1452,Z1452⟩,⟨(R Z2370 u38 38),Z5960,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u126 Z3222 126),(R Z6753 u82 82),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z723,Z4266,Z7765,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5205,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3372,(R (R Z7051 u82 82) u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R (R (R Z7093 u24 24) u88 88) u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4326,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),Z5266,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),Z6166,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3665,(R Z7226 u82 82),Z194⟩,⟨(R (R Z996 u24 24) u28 28),Z4628,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2038,Z5443,Z2038,Z2038⟩,⟨(R u127 Z2850 127),(R (R Z6372 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3814,(R (R Z7410 u24 24) u88 88),(R Z401 u104 104)⟩,⟨Z1280,Z4793,Z1280,Z1280⟩,⟨Z2237,Z5747,Z2237,Z2237⟩,⟨Z3074,Z6608,Z3074,Z3074⟩⟩,⟨⟨(R u15 Z622 15),Z4044,(R (R Z7565 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1499,Z5086,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6014,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z6836,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R Z7130 u104 104),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4358,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5305,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2680,(R Z6200 u82 82),Z2680,Z2680⟩⟩,⟨⟨Z247,Z3697,(R Z7267 u82 82),Z247⟩,⟨Z1057,(R Z4662 u106 106),Z1057,Z1057⟩,⟨Z2107,Z5495,Z2107,Z2107⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z6398 u24 24) u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3861,(R (R Z7500 u24 24) u88 88),(R u65 Z437 65)⟩,⟨(R (R u26 Z1309 26) u28 28),(R Z4842 u106 106),(R (R u26 Z1309 26) u28 28),(R (R u26 Z1309 26) u28 28)⟩,⟨(R u100 Z2276 100),Z5833,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u92 Z3110 92),Z6659,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z688,(R Z4163 u106 106),Z7702,Z688⟩,⟨(R u126 Z1535 126),Z5143,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2515 49),Z6044,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,Z7166,(R u1 Z92 1)⟩,⟨(R u26 Z875 26),Z4460,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1901 102),(R Z5356 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2705 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3733,(R (R Z7312 u24 24) u88 88),(R u102 Z292 102)⟩,⟨Z1094,Z4712,Z1094,Z1094⟩,⟨Z2142,Z5643,Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R Z6444 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3930,(R (R Z7530 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1393,(R Z4883 u106 106),Z1393,Z1393⟩,⟨Z2339,Z5863,Z2339,Z2339⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6713,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z709,Z4212,Z7731,Z709⟩,⟨(R (R Z1627 u24 24) u28 28),Z5184,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2538 113),(R Z6094 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7022,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3619,(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z164 u36 36)⟩,⟨Z948,(R Z4526 u106 106),Z948,Z948⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5398 u106 106),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R (R Z2778 u38 38) u62 62),Z6314,(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,Z7357,(R u79 Z344 79)⟩,⟨Z1171,Z4769,Z1171,Z1171⟩,⟨Z2159,Z5726,Z2159,Z2159⟩,⟨(R u63 Z3023 63),Z6555,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4002,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u76 Z593 76)⟩,⟨Z1469,Z5061,Z1469,Z1469⟩,⟨(R u126 Z2377 126),Z5970,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 (R Z3227 u118 118) 126),Z6768,(R u126 (R Z3227 u118 118) 126),(R u126 (R Z3227 u118 118) 126)⟩⟩,⟨⟨(R u15 Z730 15),Z4282,(R (R Z7821 u104 104) u118 118),(R u15 Z730 15)⟩,⟨Z1712,Z5214,Z1712,Z1712⟩,⟨(R u113 Z2575 113),Z6126,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,Z7062,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z7081,(R u1 Z4 1)⟩,⟨(R u15 Z737 15),Z4294,Z7839,(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),Z5220,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),Z6136,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3637,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u100 Z174 100)⟩,⟨Z966,Z4534,Z966,Z966⟩,⟨Z2001,Z5404,Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z6346,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z357,Z3774,(R (R Z7398 u24 24) u88 88),Z357⟩,⟨(R Z1180 u88 88),Z4778,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2210,(R Z5732 u106 106),Z2210,Z2210⟩,⟨(R u127 Z3045 127),Z6568,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4020,(R (R Z7553 u24 24) u88 88),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1479,Z5071,Z1479,Z1479⟩,⟨(R u102 Z2389 102),Z5992,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3234 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,Z7102,(R u65 Z29 65)⟩,⟨(R u79 Z755 79),(R Z4342 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1846 100),Z5290,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2654,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z213 1),Z3682,(R Z7243 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4638,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5457 u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2862,(R (R Z6378 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z406,Z3828,Z7452,Z406⟩,⟨Z1287,Z4801,Z1287,Z1287⟩,⟨Z2243,(R Z5819 u106 106),Z2243,Z2243⟩,⟨Z3092,Z6619,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4130,Z7585,(R u79 Z646 79)⟩,⟨(R u26 Z1505 26),Z5099,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2477,(R Z6023 u118 118),Z2477,Z2477⟩,⟨(R u127 Z3256 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,Z7136,(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4426,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z5315,Z1871,Z1871⟩,⟨(R u100 Z2685 100),(R Z6215 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3710,(R Z7282 u82 82),(R Z270 u38 38)⟩,⟨Z1072,Z4678,Z1072,Z1072⟩,⟨Z2128,Z5506,Z2128,Z2128⟩,⟨(R u49 Z2917 49),Z6410,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3871,(R (R Z7518 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1355,Z4853,Z1355,Z1355⟩,⟨(R u76 Z2287 76),(R Z5843 u106 106),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u92 Z3117 92),Z6672,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z693,Z4174,Z7718,Z693⟩,⟨(R u126 Z1546 126),Z5167,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2527 113),Z6060,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7175 u82 82),(R u65 Z118 65)⟩,⟨Z887,Z4484,Z887,Z887⟩,⟨Z1917,(R Z5366 u106 106),Z1917,Z1917⟩,⟨(R u113 Z2738 113),Z6272,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3742,(R (R Z7317 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z4751,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2147,Z5658,Z2147,Z2147⟩,⟨Z2961,Z6504,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z530 15),Z3958,(R (R Z7536 u24 24) u88 88),(R u15 Z530 15)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z4889,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2347,Z5890,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z4242,Z7754,Z716⟩,⟨(R u92 Z1645 92),Z5196,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2543 49),(R Z6104 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,(R Z7042 u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,(R (R Z7086 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4302,(R Z7852 u118 118),(R u79 Z743 79)⟩,⟨Z1783,Z5254,Z1783,Z1783⟩,⟨(R u113 Z2621 113),Z6152,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3644,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u76 Z178 76)⟩,⟨Z973,Z4539,Z973,Z973⟩,⟨Z2019,Z5409,Z2019,Z2019⟩,⟨(R u127 Z2834 127),(R (R Z6360 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z375,Z3794,(R (R Z7403 u24 24) u88 88),Z375⟩,⟨(R u26 Z1238 26),Z4782,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2217,(R Z5736 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3056 127),Z6584,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4030,(R (R Z7558 u24 24) u88 88),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1490,Z5077,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6000,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7118,(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4348,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1853 100),(R Z5295 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2668 u36 36),(R Z6190 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R (R Z7250 u82 82) u104 104),(R u65 Z226 65)⟩,⟨Z1037,(R Z4649 u106 106),Z1037,Z1037⟩,⟨Z2084,(R Z5481 u106 106),Z2084,Z2084⟩,⟨(R Z2882 u24 24),(R (R Z6388 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,(R (R Z7492 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),Z4807,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2263 u36 36),Z5824,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3096 u28 28),(R Z6632 u104 104),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z657 79),Z4144,Z7626,(R u79 Z657 79)⟩,⟨(R u26 Z1512 26),Z5127,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R Z2502 u104 104),Z6031,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3260 127),(R Z6884 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R Z7157 u104 104),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4442 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1891,Z5324,Z1891,Z1891⟩,⟨(R u100 Z2689 100),(R (R Z6226 u82 82) u118 118),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u102 Z282 102),Z3718,(R Z7291 u82 82),(R u102 Z282 102)⟩,⟨Z1081,Z4688,Z1081,Z1081⟩,⟨(R Z2134 u106 106),(R Z5625 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2927 49),(R Z6424 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3882,(R (R Z7522 u24 24) u88 88),Z459⟩,⟨(R Z1364 u28 28),Z4857,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2303,(R Z5848 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R Z6684 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z697,Z4184,Z7722,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3296 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R Z7189 u82 82),(R u65 Z129 65)⟩,⟨Z925,Z4496,Z925,Z925⟩,⟨(R u102 Z1959 102),Z5371,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2745 113),(R Z6288 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,Z7343,(R u79 Z328 79)⟩,⟨Z1129,Z4757,Z1129,Z1129⟩,⟨Z2151,Z5683,Z2151,Z2151⟩,⟨(R u26 Z2980 26),(R Z6526 u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3984,(R (R Z7541 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u92 (R u76 Z1440 76) 92),Z4894,(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,⟨Z2355,Z5956,Z2355,Z2355⟩,⟨(R u126 Z3215 126),Z6747,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z720,Z4247,Z7759,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6111,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R Z7048 u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R (R Z7090 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4318,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5263,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6162 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3651,(R Z7222 u82 82),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z991 u24 24) u28 28),Z4548,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R Z2027 u104 104),Z5415,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6366 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z3810,(R (R Z7407 u24 24) u88 88),Z380⟩,⟨Z1273,Z4788,Z1273,Z1273⟩,⟨Z2229,Z5743,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6596 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4038,(R (R (R Z7562 u24 24) u88 88) u118 118),(R u76 Z613 76)⟩,⟨Z1495,Z5083,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6008,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,Z7125,(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4354,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1860 100),Z5301,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2673 u36 36),(R Z6195 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3692,(R Z7254 u82 82),(R u65 Z237 65)⟩,⟨Z1051,(R Z4656 u106 106),Z1051,Z1051⟩,⟨Z2095,(R Z5490 u106 106),Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z6394 u24 24) u88 88) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,(R (R Z7497 u24 24) u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1306 26),Z4834,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R (R Z2268 u12 12) u36 36),Z5829,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u92 Z3106 92),(R Z6652 u104 104),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z669,Z4160,Z7692,Z669⟩,⟨Z1529,Z5136,Z1529,Z1529⟩,⟨(R u49 Z2509 49),(R Z6036 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,Z7162,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4454,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),Z5348,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2695,(R Z6232 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u102 Z288 102),Z3726,(R (R Z7309 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1085,Z4700,Z1085,Z1085⟩,⟨Z2139,(R Z5635 u106 106),Z2139,Z2139⟩,⟨(R u113 Z2943 113),Z6436,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z478 26),Z3895,(R (R Z7527 u24 24) u88 88),(R u26 Z478 26)⟩,⟨(R u92 Z1371 92),Z4879,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2319,Z5857,Z2319,Z2319⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6700,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z706,Z4202,Z7726,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5179,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6080,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R (R (R Z6957 u24 24) u88 88) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z147,Z3616,(R Z7201 u82 82),Z147⟩,⟨Z938,Z4522,Z938,Z938⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5394,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R Z2774 u38 38) u62 62),Z6298,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,Z7352,(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),Z4764,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z5703,Z2155,Z2155⟩,⟨(R u126 Z3002 126),Z6548,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u79 Z555 79),Z3992,(R (R Z7545 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1464,Z4901,Z1464,Z1464⟩,⟨(R (R Z2373 u38 38) u62 62),(R Z5963 u82 82),(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,⟨(R u126 (R Z3224 u118 118) 126),(R Z6754 u82 82),(R u126 (R Z3224 u118 118) 126),(R u126 (R Z3224 u118 118) 126)⟩⟩,⟨⟨(R u15 Z726 15),Z4268,(R Z7766 u118 118),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5206,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6118,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R Z7052 u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R Z7094 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4328,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),(R Z5285 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3666,(R Z7238 u82 82),(R u1 Z199 1)⟩,⟨(R u92 Z1004 92),Z4630,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2039,(R Z5447 u106 106),Z2039,Z2039⟩,⟨(R u127 Z2852 127),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3816,Z7412,(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),Z4794,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2238,Z5748,Z2238,Z2238⟩,⟨Z3079,Z6611,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z630 15),Z4124,(R (R (R Z7566 u24 24) u88 88) u118 118),(R u15 Z630 15)⟩,⟨Z1500,Z5090,Z1500,Z1500⟩,⟨Z2454,Z6015,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z6841 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z7131,(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4360,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5307,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2681 100),(R Z6203 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z249,Z3699,(R (R (R Z7276 u82 82) u104 104) u118 118),Z249⟩,⟨Z1058,(R Z4664 u106 106),Z1058,Z1058⟩,⟨Z2108,Z5499,Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6399 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R (R Z7512 u24 24) u88 88),(R u65 Z440 65)⟩,⟨(R (R u26 Z1310 26) u28 28),Z4845,(R (R u26 Z1310 26) u28 28),(R (R u26 Z1310 26) u28 28)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5835,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3111,Z6660,Z3111,Z3111⟩⟩,⟨⟨Z689,(R Z4164 u106 106),Z7704,Z689⟩,⟨(R u126 Z1536 126),Z5144,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2518 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,Z7169,(R u1 Z102 1)⟩,⟨(R u26 Z878 26),Z4462,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u102 Z1905 102),Z5358,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),Z6244,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3735,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u102 Z293 102)⟩,⟨Z1095,Z4714,Z1095,Z1095⟩,⟨Z2143,Z5648,Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3931,(R (R (R Z7532 u24 24) u88 88) u104 104),(R (R Z510 u90 90) u106 106)⟩,⟨(R u92 Z1425 92),(R Z4884 u106 106),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2342,Z5864,Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6714 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z711,Z4222,Z7740,Z711⟩,⟨(R (R Z1628 u24 24) u28 28),Z5187,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2539 113),(R Z6096 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z7027,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3620,(R (R (R Z7206 u24 24) u82 82) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z949,(R Z4527 u106 106),Z949,Z949⟩,⟨Z1977,(R Z5399 u106 106),Z1977,Z1977⟩,⟨(R (R Z2779 u38 38) u62 62),Z6319,(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩⟩,⟨⟨(R u79 Z346 79),Z3767,Z7361,(R u79 Z346 79)⟩,⟨Z1174,Z4772,Z1174,Z1174⟩,⟨Z2189,Z5727,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6556,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4004,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1470,Z5062,Z1470,Z1470⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z5974 u24 24) u88 88),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u126 (R Z3228 u118 118) 126),Z6778,(R u126 (R Z3228 u118 118) 126),(R u126 (R Z3228 u118 118) 126)⟩⟩,⟨⟨(R u15 Z731 15),Z4284,(R Z7823 u104 104),(R u15 Z731 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5215 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6127,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3393,Z7063,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3405,(R (R Z7082 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z739 15),Z4296,(R Z7842 u118 118),(R u15 Z739 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5244,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2609 49),Z6139,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3639,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u76 Z175 76)⟩,⟨Z967,Z4536,Z967,Z967⟩,⟨Z2002,Z5405,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R (R Z6350 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z360,Z3787,(R (R Z7400 u24 24) u88 88),Z360⟩,⟨Z1181,Z4779,Z1181,Z1181⟩,⟨Z2212,(R Z5733 u106 106),Z2212,Z2212⟩,⟨(R u127 Z3049 127),Z6571,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4022 u106 106),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1480,Z5073,Z1480,Z1480⟩,⟨(R u126 Z2390 126),Z5995,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3235 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,Z7104,(R u65 Z30 65)⟩,⟨(R u79 Z757 79),(R Z4343 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1847 100),(R Z5292 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2658,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2658,Z2658⟩⟩,⟨⟨Z218,Z3683,(R Z7244 u82 82),Z218⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨(R (R Z2053 u36 36) u38 38),Z5460,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2871,(R (R Z6380 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z408 1),Z3829,(R (R Z7472 u104 104) u118 118),(R u1 Z408 1)⟩,⟨(R u26 Z1293 26),Z4802,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2245,(R Z5820 u106 106),Z2245,Z2245⟩,⟨(R Z3093 u28 28),(R Z6623 u118 118),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z647 79),Z4132,Z7587,(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),Z5100,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2478,(R Z6024 u118 118),Z2478,Z2478⟩,⟨(R u127 Z3257 127),Z6873,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,Z7144,(R u65 Z63 65)⟩,⟨(R u79 Z793 79),Z4428,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z5316,Z1885,Z1885⟩,⟨Z2686,(R Z6216 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R Z272 u38 38),Z3713,(R Z7283 u82 82),(R Z272 u38 38)⟩,⟨Z1074,Z4680,Z1074,Z1074⟩,⟨(R Z2130 u106 106),(R Z5601 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),Z6412,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R (R Z7519 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1356,Z4854,Z1356,Z1356⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z5844 u106 106),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3118,Z6675,Z3118,Z3118⟩⟩,⟨⟨Z694,Z4176,Z7719,Z694⟩,⟨(R Z1547 u90 90),Z5168,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2528 113),Z6064,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z6950 u24 24) u88 88),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7177 u82 82),(R u65 Z126 65)⟩,⟨Z917,(R Z4486 u106 106),Z917,Z917⟩,⟨Z1923,Z5368,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6275,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R (R (R Z7318 u24 24) u88 88) u118 118),(R u15 Z308 15)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z4752,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2148,Z5659,Z2148,Z2148⟩,⟨Z2965,Z6512,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z3978,(R (R (R Z7537 u24 24) u88 88) u118 118),(R u15 Z531 15)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z4890,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,⟨Z2348,Z5918,Z2348,Z2348⟩,⟨(R u126 Z3209 126),Z6735,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z717,Z4244,Z7755,Z717⟩,⟨(R Z1656 u88 88),Z5197,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2544 49),Z6107,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R Z7043 u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R (R Z7087 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4304,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z5255,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),Z6155,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3645,(R Z7216 u82 82),(R u76 Z181 76)⟩,⟨Z974,Z4540,Z974,Z974⟩,⟨Z2022,Z5410,Z2022,Z2022⟩,⟨(R u127 Z2837 127),(R (R Z6362 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3795,(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z377 u24 24)⟩,⟨(R u26 Z1241 26),Z4784,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨(R u127 Z3057 127),Z6587,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4032,(R (R (R Z7559 u24 24) u88 88) u118 118),(R u76 Z609 76)⟩,⟨Z1491,Z5080,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R Z7121 u104 104),Z35⟩,⟨(R u15 Z762 15),Z4350,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1854 100),(R Z5296 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2670 u36 36),(R Z6191 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,(R Z7251 u82 82),(R u65 Z227 65)⟩,⟨Z1038,(R Z4650 u106 106),Z1038,Z1038⟩,⟨Z2086,Z5484,Z2086,Z2086⟩,⟨(R Z2883 u24 24),(R (R Z6390 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z420 1),Z3847,(R (R Z7493 u24 24) u88 88),(R u1 Z420 1)⟩,⟨(R u26 Z1297 26),Z4809,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5825,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3097 u28 28),(R Z6636 u104 104),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z658 79),Z4146,Z7631,(R u79 Z658 79)⟩,⟨Z1514,(R Z5131 u106 106),Z1514,Z1514⟩,⟨Z2503,Z6032,Z2503,Z2503⟩,⟨(R u127 Z3261 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z7158,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4444 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z5341,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2690 100),(R (R Z6227 u82 82) u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3719,(R (R Z7292 u82 82) u118 118),(R u102 Z283 102)⟩,⟨Z1082,Z4694,Z1082,Z1082⟩,⟨Z2135,(R Z5632 u106 106),Z2135,Z2135⟩,⟨(R u49 Z2930 49),Z6428,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u26 Z465 26),Z3884,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u26 Z465 26)⟩,⟨(R Z1366 u28 28),(R Z4876 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2304,(R Z5850 u106 106),Z2304,Z2304⟩,⟨(R u63 Z3139 63),Z6688,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z702,Z4190,Z7723,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5174 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6072,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R Z7194 u82 82),(R u65 Z130 65)⟩,⟨Z926,Z4498,Z926,Z926⟩,⟨(R u102 Z1968 102),(R Z5390 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2750 u118 118),Z6292,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R Z7346 u104 104),(R u79 Z331 79)⟩,⟨Z1141,Z4760,Z1141,Z1141⟩,⟨Z2152,(R Z5688 u106 106),Z2152,Z2152⟩,⟨(R u26 Z2981 26),Z6535,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3986,(R (R Z7542 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u92 (R Z1442 u90 90) 92),Z4896,(R u92 (R Z1442 u90 90) 92),(R u92 (R Z1442 u90 90) 92)⟩,⟨Z2361,Z5958,Z2361,Z2361⟩,⟨(R u126 Z3216 126),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z721,Z4254,(R Z7761 u118 118),Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5203,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R Z7049 u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R (R Z7091 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4320,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),Z5264,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),(R Z6163 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3661,(R Z7224 u82 82),(R u100 Z186 100)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4621 u106 106),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2028 u104 104),(R Z5436 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z6368 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,Z3811,(R (R Z7408 u24 24) u88 88),Z390⟩,⟨Z1274,Z4791,Z1274,Z1274⟩,⟨Z2230,Z5744,Z2230,Z2230⟩,⟨Z3068,Z6600,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4040,(R (R Z7563 u24 24) u88 88),Z618⟩,⟨Z1496,Z5084,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6011,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7127,(R u1 Z39 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4355,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1864 100),Z5303,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2678,(R Z6196 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3694,(R (R Z7255 u82 82) u118 118),(R u65 Z238 65)⟩,⟨Z1052,(R Z4658 u106 106),Z1052,Z1052⟩,⟨Z2099,(R Z5491 u106 106),Z2099,Z2099⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R (R Z6395 u24 24) u88 88) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z429,Z3859,(R (R Z7498 u24 24) u88 88),Z429⟩,⟨(R u26 Z1307 26),Z4836,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u100 Z2273 100),Z5830,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u92 Z3107 92),Z6655,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z671,(R Z4161 u106 106),Z7693,Z671⟩,⟨(R u126 Z1530 126),Z5140,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2510 49),Z6040,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R Z6904 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,Z7163,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4456,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z5349,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,(R (R Z6238 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z289 102),Z3729,(R (R Z7310 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1086,Z4704,Z1086,Z1086⟩,⟨Z2140,Z5639,Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z6438,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3902,(R (R Z7528 u24 24) u88 88),(R Z481 u12 12)⟩,⟨(R u92 Z1375 92),Z4880,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2326,Z5858,Z2326,Z2326⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6703 u118 118),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z707,Z4206,(R Z7728 u118 118),Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5180,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6083,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z6958 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3617,(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z162 u12 12)⟩,⟨Z941,Z4524,Z941,Z941⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5395,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R Z2776 u38 38),Z6307,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R Z7355 u104 104),(R u79 Z341 79)⟩,⟨Z1167,Z4765,Z1167,Z1167⟩,⟨Z2156,Z5705,Z2156,Z2156⟩,⟨(R (R Z3015 u90 90) u106 106),Z6551,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z3998,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1465,Z5057,Z1465,Z1465⟩,⟨(R (R Z2374 u38 38) u62 62),(R Z5964 u82 82),(R (R Z2374 u38 38) u62 62),(R (R Z2374 u38 38) u62 62)⟩,⟨(R u126 (R Z3225 u118 118) 126),(R Z6763 u82 82),(R u126 (R Z3225 u118 118) 126),(R u126 (R Z3225 u118 118) 126)⟩⟩,⟨⟨(R u15 Z727 15),Z4270,(R Z7818 u104 104),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5209,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2569 113),Z6119,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R (R Z7054 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,Z7096,(R u65 Z26 65)⟩,⟨(R u79 Z752 79),Z4338,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1800 100),Z5287,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2645,(R Z6172 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3668,(R Z7239 u82 82),(R u1 Z200 1)⟩,⟨(R u92 Z1005 92),Z4632,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2040,Z5450,Z2040,Z2040⟩,⟨Z2855,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3817,Z7422,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),Z4795,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2240,Z5750,Z2240,Z2240⟩,⟨Z3083,Z6612,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z631 15),Z4125,Z7578,(R u15 Z631 15)⟩,⟨(R u26 Z1501 26),Z5091,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2465,Z6016,Z2465,Z2465⟩,⟨(R u127 Z3253 127),Z6842,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3508,Z7132,(R u1 Z43 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4362,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1868 100),Z5308,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2682,(R Z6204 u82 82),Z2682,Z2682⟩⟩,⟨⟨Z250,Z3701,(R (R Z7277 u82 82) u104 104),Z250⟩,⟨Z1069,(R Z4666 u106 106),Z1069,Z1069⟩,⟨Z2121,Z5500,Z2121,Z2121⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z6400 u24 24) u88 88),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u65 Z441 65)⟩,⟨(R (R u26 Z1311 26) u28 28),Z4847,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨(R u76 Z2278 76),(R Z5838 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u92 Z3112 92),Z6663,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z690,Z4168,Z7707,Z690⟩,⟨Z1540,Z5145,Z1540,Z1540⟩,⟨(R u49 Z2524 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),(R Z6939 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7171,(R u1 Z104 1)⟩,⟨(R u26 Z879 26),Z4470,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u102 Z1906 102),Z5359,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),Z6252,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z294,Z3738,(R (R Z7314 u24 24) u88 88),Z294⟩,⟨Z1096,Z4716,Z1096,Z1096⟩,⟨Z2144,Z5650,Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z3946 u106 106),(R (R Z7533 u24 24) u88 88),Z512⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z4885 u106 106),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨Z2343,Z5866,Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,Z4230,Z7747,Z713⟩,⟨(R Z1630 u24 24),Z5188,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z7038 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3632,(R (R (R Z7207 u24 24) u82 82) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨Z960,(R Z4528 u106 106),Z960,Z960⟩,⟨Z1978,(R Z5400 u106 106),Z1978,Z1978⟩,⟨Z2806,Z6334,Z2806,Z2806⟩⟩,⟨⟨Z349,Z3769,(R (R Z7381 u104 104) u118 118),Z349⟩,⟨(R Z1176 u88 88),Z4773,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,Z5728,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z6559,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4006,(R (R (R (R Z7550 u24 24) u88 88) u104 104) u118 118),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1471,(R Z5066 u106 106),Z1471,Z1471⟩,⟨(R u102 Z2383 102),(R (R Z5976 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u126 (R Z3229 u118 118) 126),(R (R Z6779 u24 24) u88 88),(R u126 (R Z3229 u118 118) 126),(R u126 (R Z3229 u118 118) 126)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4286 u106 106),Z7833,(R u15 Z732 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5217,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,Z6128,Z2594,Z2594⟩,⟨Z3394,Z7067,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3408,(R (R Z7084 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4298,Z7845,(R u15 Z741 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5247,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3641,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z969,Z4537,Z969,Z969⟩,⟨Z2015,Z5406,Z2015,Z2015⟩,⟨(R u63 Z2823 63),(R (R Z6352 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z366,Z3791,(R (R Z7401 u24 24) u88 88),Z366⟩,⟨Z1235,Z4780,Z1235,Z1235⟩,⟨Z2214,(R Z5734 u106 106),Z2214,Z2214⟩,⟨(R u127 Z3050 127),Z6580,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4024 u106 106),(R (R Z7556 u24 24) u88 88),(R u76 Z606 76)⟩,⟨Z1481,Z5075,Z1481,Z1481⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5996,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u63 Z3238 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7105 u118 118),(R u65 Z31 65)⟩,⟨Z758,(R Z4344 u106 106),Z758,Z758⟩,⟨(R u100 Z1848 100),(R Z5293 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2660,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7245 u82 82),(R u65 Z221 65)⟩,⟨Z1025,Z4642,Z1025,Z1025⟩,⟨(R (R Z2056 u36 36) u38 38),Z5461,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2873,(R (R Z6382 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z411 1),Z3830,(R (R Z7490 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R u26 Z1294 26),Z4805,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2248,(R Z5821 u106 106),Z2248,Z2248⟩,⟨(R Z3094 u28 28),(R Z6624 u118 118),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z648 79),Z4140,Z7596,(R u79 Z648 79)⟩,⟨Z1508,(R Z5120 u106 106),Z1508,Z1508⟩,⟨Z2479,Z6028,Z2479,Z2479⟩,⟨(R u127 Z3258 127),Z6874,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,Z7147,(R u65 Z65 65)⟩,⟨(R u79 Z794 79),Z4438,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,(R Z5320 u106 106),Z1886,Z1886⟩,⟨(R u100 Z2687 100),(R Z6219 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u102 Z277 102),Z3715,(R Z7286 u82 82),(R u102 Z277 102)⟩,⟨Z1075,Z4682,Z1075,Z1075⟩,⟨(R Z2131 u106 106),Z5604,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u65 Z452 65)⟩,⟨Z1361,Z4855,Z1361,Z1361⟩,⟨Z2295,(R Z5845 u106 106),Z2295,Z2295⟩,⟨Z3124,Z6676,Z3124,Z3124⟩⟩,⟨⟨Z695,Z4178,Z7720,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5169,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z6067,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z6951 u24 24) u88 88),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7187 u82 82),(R u65 Z127 65)⟩,⟨Z922,(R Z4488 u106 106),Z922,Z922⟩,⟨(R u102 Z1955 102),Z5369,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2743 113),Z6276,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R (R Z7319 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1127 u82 82) u118 118),Z4753,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2149,Z5660,Z2149,Z2149⟩,⟨(R u26 Z2969 26),Z6516,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3980,(R (R Z7538 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u92 Z1438 92),Z4891,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2349,(R Z5947 u118 118),Z2349,Z2349⟩,⟨(R u126 Z3210 126),Z6738,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z718,Z4245,(R Z7757 u118 118),Z718⟩,⟨Z1659,Z5200,Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6108,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R (R Z7046 u82 82) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4306,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5256,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),Z6158,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3647,(R Z7217 u82 82),(R u100 (R u76 Z182 76) 100)⟩,⟨Z980,Z4542,Z980,Z980⟩,⟨(R Z2024 u104 104),Z5412,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z6363 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3799,(R (R Z7405 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u26 Z1242 26),Z4786,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2219,Z5739,Z2219,Z2219⟩,⟨(R u127 Z3061 127),Z6591,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4034,(R (R Z7560 u24 24) u88 88),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1492,(R Z5081 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6006,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7123,(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4352,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1858 100),Z5299,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2671 u36 36),(R Z6192 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R Z7252 u82 82),(R u65 Z232 65)⟩,⟨Z1045,(R Z4652 u106 106),Z1045,Z1045⟩,⟨Z2087,(R Z5488 u106 106),Z2087,Z2087⟩,⟨(R Z2884 u24 24),(R (R Z6391 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z421 1),Z3848,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u1 Z421 1)⟩,⟨(R u26 Z1298 26),Z4811,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5826,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3099,(R Z6640 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),Z4148,(R Z7632 u118 118),(R u79 Z659 79)⟩,⟨(R u26 Z1517 26),Z5134,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2504 u104 104),(R Z6034 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3262 127),Z6888,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3540,Z7159,(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4446,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z5344,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2692 100),(R (R Z6228 u82 82) u118 118),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u102 Z286 102),Z3722,(R (R Z7293 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1083,Z4696,Z1083,Z1083⟩,⟨Z2137,(R Z5633 u106 106),Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z6432,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z469 26),Z3885,(R (R Z7525 u24 24) u88 88),(R u26 Z469 26)⟩,⟨(R u92 Z1369 92),Z4877,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2317,Z5853,Z2317,Z2317⟩,⟨(R u63 Z3140 63),Z6691,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4192,Z7724,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6076 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R (R Z7195 u82 82) u104 104),Z139⟩,⟨Z934,Z4500,Z934,Z934⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5392,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2757,(R (R Z6294 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z334 79),Z3760,Z7348,(R u79 Z334 79)⟩,⟨Z1142,(R Z4761 u106 106),Z1142,Z1142⟩,⟨Z2153,(R Z5689 u106 106),Z2153,Z2153⟩,⟨(R Z2986 u62 62),Z6536,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 Z550 79),Z3988,(R (R Z7543 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1447,Z4898,Z1447,Z1447⟩,⟨(R (R Z2369 u38 38) u62 62),Z5959,(R (R Z2369 u38 38) u62 62),(R (R Z2369 u38 38) u62 62)⟩,⟨(R u126 Z3219 126),(R Z6751 u82 82),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z722,Z4262,Z7762,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5204,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3365,(R Z7050 u82 82),Z3365,Z3365⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R Z7092 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4322,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),Z5265,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),(R Z6164 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3663,(R (R Z7225 u82 82) u118 118),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4624 u106 106),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2029,Z5439,Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R (R Z6370 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3813,(R (R (R Z7409 u24 24) u88 88) u118 118),(R Z400 u88 88)⟩,⟨Z1277,(R Z4792 u106 106),Z1277,Z1277⟩,⟨Z2236,Z5745,Z2236,Z2236⟩,⟨Z3071,(R Z6604 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4042,(R (R (R Z7564 u24 24) u88 88) u118 118),(R u15 Z621 15)⟩,⟨Z1497,Z5085,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6012,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z6817,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z7128,(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4356,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5304,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u100 Z2679 100),(R Z6199 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3696,(R Z7256 u82 82),(R u65 Z239 65)⟩,⟨Z1053,(R Z4660 u106 106),Z1053,Z1053⟩,⟨Z2104,(R Z5492 u106 106),Z2104,Z2104⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z6396 u24 24) u88 88) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3860,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u65 Z434 65)⟩,⟨(R u26 Z1308 26),Z4838,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u76 Z2275 76),Z5832,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3108,Z6656,Z3108,Z3108⟩⟩,⟨⟨Z680,(R Z4162 u106 106),Z7696,Z680⟩,⟨Z1534,(R Z5141 u106 106),Z1534,Z1534⟩,⟨(R u49 Z2514 49),Z6042,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R Z7165 u118 118),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4458,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1900 102),Z5352,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2701 49),(R (R Z6239 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3730,(R (R Z7311 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1093,Z4710,Z1093,Z1093⟩,⟨Z2141,Z5640,Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R Z6442 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3910,(R (R (R Z7529 u24 24) u88 88) u118 118),(R u76 Z486 76)⟩,⟨(R u92 Z1376 92),Z4881,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2328,Z5860,Z2328,Z2328⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6712 u118 118),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z708,Z4210,Z7729,Z708⟩,⟨Z1606,Z5181,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6084,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7020 u104 104) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3618,(R (R (R Z7204 u24 24) u82 82) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z943,(R Z4525 u106 106),Z943,Z943⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5397 u106 106),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z2777 u38 38) u62 62),Z6311,(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,Z7356,(R u79 Z343 79)⟩,⟨Z1168,Z4768,Z1168,Z1168⟩,⟨Z2157,(R Z5725 u106 106),Z2157,Z2157⟩,⟨Z3018,Z6552,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4000,(R (R (R Z7547 u24 24) u88 88) u104 104),(R u79 Z557 79)⟩,⟨Z1468,Z5058,Z1468,Z1468⟩,⟨(R u102 Z2376 102),Z5968,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u126 Z3226 126),(R (R Z6765 u24 24) u88 88),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u15 Z728 15),Z4272,(R Z7819 u104 104),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5211,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2570 113),Z6120,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,Z7097,(R u65 Z27 65)⟩,⟨(R u79 Z753 79),Z4340,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z5288,Z1808,Z1808⟩,⟨Z2647,(R Z6174 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3670,(R (R Z7241 u82 82) u104 104),(R u1 Z201 1)⟩,⟨Z1006,Z4634,Z1006,Z1006⟩,⟨Z2050,Z5451,Z2050,Z2050⟩,⟨Z2859,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3823,(R Z7437 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1285 u90 90),Z4796,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R Z5817 u106 106),Z2241,Z2241⟩,⟨Z3085,Z6615,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z634 15),Z4126,(R Z7581 u104 104),(R u15 Z634 15)⟩,⟨Z1502,(R Z5095 u106 106),Z1502,Z1502⟩,⟨Z2475,Z6019,Z2475,Z2475⟩,⟨(R u127 Z3254 127),Z6847,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7133,(R u1 Z44 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4364,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5310,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u100 Z2683 100),(R (R Z6208 u82 82) u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z258,Z3703,(R Z7278 u82 82),Z258⟩,⟨Z1070,(R Z4668 u106 106),Z1070,Z1070⟩,⟨Z2122,Z5503,Z2122,Z2122⟩,⟨Z2912,Z6406,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R (R Z7516 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R (R u26 Z1314 26) u28 28),Z4851,(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩,⟨(R u100 Z2285 100),(R Z5839 u106 106),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u92 Z3113 92),(R Z6667 u118 118),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z691,Z4170,(R Z7714 u104 104),Z691⟩,⟨(R u126 Z1541 126),(R Z5165 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2525 113),Z6050,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3274 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7172 u118 118),(R u65 Z115 65)⟩,⟨(R u26 Z881 26),Z4472,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1911,Z5361,Z1911,Z1911⟩,⟨(R u49 Z2717 49),Z6256,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3739,(R (R Z7315 u24 24) u88 88),Z300⟩,⟨Z1110,Z4722,Z1110,Z1110⟩,⟨Z2145,Z5655,Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6495,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3950,(R (R Z7534 u24 24) u88 88),(R u15 Z524 15)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R Z4886 u106 106),(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨Z2344,Z5869,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6721,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,Z4238,(R Z7748 u104 104),Z714⟩,⟨(R (R Z1631 u24 24) u28 28),Z5193,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2541,(R Z6102 u82 82),Z2541,Z2541⟩,⟨Z3326,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3633,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R (R Z167 u12 12) u36 36)⟩,⟨Z964,Z4530,Z964,Z964⟩,⟨Z1980,(R Z5401 u106 106),Z1980,Z1980⟩,⟨(R u63 Z2808 63),Z6335,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z353,Z3771,Z7387,Z353⟩,⟨(R Z1177 u88 88),Z4776,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2197,Z5729,Z2197,Z2197⟩,⟨(R u63 Z3031 63),(R Z6563 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4008,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u92 (R u76 Z601 76) 92)⟩,⟨Z1473,Z5069,Z1473,Z1473⟩,⟨(R u126 Z2384 126),Z5980,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3232 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4288 u106 106),(R Z7835 u118 118),(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5218,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),Z6130,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R (R Z7068 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36808 ok36808)
